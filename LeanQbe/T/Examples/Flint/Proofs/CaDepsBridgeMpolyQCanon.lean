/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Flint.Src.FmpzMpoly
public import LeanQbe.T.Examples.Flint.Spec.FmpzMpolyFull
public import LeanQbe.T.Examples.Flint.Spec.CaDeps
public import LeanQbe.T.Examples.Flint.Proofs.FmpzMpolyMath
public import LeanQbe.T.Examples.Flint.Proofs.FmpzMpolyQCanonBody
public import LeanQbe.T.Examples.Flint.Proofs.FmpzMpolyQCanon
public import LeanQbe.T.Examples.Flint.Proofs.CaDepsBridgeMpolyBase
import LeanQbe.T.Examples.Flint.Proofs.FrameCalcKit
import LeanQbe.T.Examples.Flint.Proofs.PolyHeap
import LeanQbe.T.Examples.Flint.Proofs.RealAlgebra
import LeanQbe.T.Examples.Flint.Proofs.CaSoundness
import LeanQbe.T.Examples.Flint.Proofs.CaMath
import LeanQbe.T.Examples.Flint.Proofs.CaHeap
import LeanQbe.T.Examples.Flint.Proofs.FmpzMpolyHeap
import LeanQbe.T.Examples.Flint.Proofs.FmpzMpolyBin
import LeanQbe.T.Examples.Flint.Proofs.FmpzMpolyRing
import LeanQbe.T.Examples.Flint.Proofs.FmpzMpolyMul
import LeanQbe.T.Examples.Flint.Proofs.FmpzMpolyDiv
import LeanQbe.T.Examples.Flint.Proofs.FmpzMpolyIdealHelpers
import LeanQbe.T.Examples.Flint.Proofs.FmpzMpolyQCore
import LeanQbe.T.Examples.Flint.Proofs.FmpzMpolyQBin
import LeanQbe.T.Examples.Flint.Proofs.FmpzMpolyQCanonHelpers
import LeanQbe.T.Std.BigNum.Proofs.BigIntMath
import LeanQbe.T.Std.BigNum.Proofs.BigRatMath
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Native.Std3Guard

/-!
# Calcium Dependency Bridge for Pole-Preserving `fmpz_mpoly_q_canonicalise`

Proves `fmpz_mpoly_q_canonicalise_ca_wp` against `CaDeps.fmpzMpolyQCanonSpec` (`<= std3`, `0`
`sorry`, `set_option framecalc.check true`), preserving both finite values and poles across every
cancellation phase (sign flip, content GCD, monomial shift, exact divisibility, univariate GCD).
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.canonAddr true
set_option framecalc.foldPk true

namespace LeanQbe.T.Examples.Flint.Proofs

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.FC
open LeanQbe.T.FC.Ext
open LeanQbe.T.C0Grind
open LeanQbe.T.Std.BigNum
open LeanQbe.T.Std.BigNum.Proofs
open LeanQbe.T.Examples.Flint.Ref
open LeanQbe.T.Examples.Flint.Src.FmpzMpoly
open LeanQbe.T.Examples.Flint.Spec
open scoped LeanQbe.T.FC LeanQbe.T.FC.Ext LeanQbe.T.C0Grind

@[expose] public section

/-- Value-and-pole-preserving complex evaluation relation for `fmpz_mpoly_q_canonicalise`. -/
def mpolyQEvalRel (Xc X : FmpzMpolyQ) : Prop :=
  Xc.num.nvars = X.num.nvars ∧ Xc.den.nvars = X.den.nvars ∧
  (∀ v : Nat → CComplex, evalMpolyC X.den v ≠ (0, 0) →
    evalMpolyC Xc.den v ≠ (0, 0) ∧
    caComplexDiv (evalMpolyC Xc.num v) (evalMpolyC Xc.den v) =
      caComplexDiv (evalMpolyC X.num v) (evalMpolyC X.den v)) ∧
  (∀ v : Nat → CComplex, evalMpolyC X.num v ≠ (0, 0) → evalMpolyC X.den v = (0, 0) →
    evalMpolyC Xc.num v ≠ (0, 0) ∧ evalMpolyC Xc.den v = (0, 0))

end

public section

/-! ## 1. Common-Factor Closure Laws for `mpolyQEvalRel` -/

theorem mpolyQEvalRel_of_factor {Xc X : FmpzMpolyQ}
    (hnvN : Xc.num.nvars = X.num.nvars) (hnvD : Xc.den.nvars = X.den.nvars)
    (hFac : ∀ v : Nat → CComplex, ∃ g : CComplex,
      evalMpolyC X.num v = CComplex.cMul (evalMpolyC Xc.num v) g ∧
      evalMpolyC X.den v = CComplex.cMul (evalMpolyC Xc.den v) g) :
    mpolyQEvalRel Xc X := by
  refine ⟨hnvN, hnvD, fun v hDv => ?_, fun v hNv hDv => ?_⟩
  · rcases hFac v with ⟨g, hN, hD⟩
    have hBoth : evalMpolyC Xc.den v ≠ (0, 0) ∧ g ≠ (0, 0) := by
      rw [hD] at hDv
      exact ⟨fun h => hDv (CComplex.cMul_eq_zero_iff.mpr (Or.inl h)),
             fun h => hDv (CComplex.cMul_eq_zero_iff.mpr (Or.inr h))⟩
    refine ⟨hBoth.1, ?_⟩
    rw [hN, hD, cComplex_cDiv_cancel_right hBoth.1 hBoth.2]
  · rcases hFac v with ⟨g, hN, hD⟩
    have hBoth : evalMpolyC Xc.num v ≠ (0, 0) ∧ g ≠ (0, 0) := by
      rw [hN] at hNv
      exact ⟨fun h => hNv (CComplex.cMul_eq_zero_iff.mpr (Or.inl h)),
             fun h => hNv (CComplex.cMul_eq_zero_iff.mpr (Or.inr h))⟩
    refine ⟨hBoth.1, ?_⟩
    rw [hD] at hDv
    exact (CComplex.cMul_eq_zero_iff.mp hDv).elim id (fun hg => absurd hg hBoth.2)

theorem mpolyQEvalRel_refl (X : FmpzMpolyQ) : mpolyQEvalRel X X :=
  mpolyQEvalRel_of_factor rfl rfl fun _ =>
    ⟨(1, 0), (cMul_one_pair _).symm, (cMul_one_pair _).symm⟩

theorem mpolyQEvalRel_trans {X2 X1 X0 : FmpzMpolyQ}
    (h21 : mpolyQEvalRel X2 X1) (h10 : mpolyQEvalRel X1 X0) : mpolyQEvalRel X2 X0 := by
  refine ⟨h21.1.trans h10.1, h21.2.1.trans h10.2.1, fun v hD0 => ?_, fun v hN0 hD0 => ?_⟩
  · obtain ⟨hD1, hEq10⟩ := h10.2.2.1 v hD0
    obtain ⟨hD2, hEq21⟩ := h21.2.2.1 v hD1
    exact ⟨hD2, hEq21.trans hEq10⟩
  · obtain ⟨hN1, hD1⟩ := h10.2.2.2 v hN0 hD0
    exact h21.2.2.2 v hN1 hD1

private theorem mpolyQEvalRel_canon_step {X0 X1 X2 : FmpzMpolyQ}
    (_h1 : mpolyQIsCanonical X1) (_h2 : mpolyQIsCanonical X2)
    (_hNL : mpolyExpLenOk X0.num) (_hDL : mpolyExpLenOk X0.den)
    (_hnv : X0.num.nvars = X0.den.nvars)
    (h21 : mpolyQEvalRel X2 X1) (h10 : mpolyQEvalRel X1 X0) : mpolyQEvalRel X2 X0 :=
  mpolyQEvalRel_trans h21 h10

private theorem mpolyQEvalRel_trans_len {X2 X1 X0 : FmpzMpolyQ}
    (_ : mpolyExpLenOk X2.num) (_ : mpolyExpLenOk X2.den) (_ : X2.num.nvars = X2.den.nvars)
    (_ : mpolyExpLenOk X1.num) (_ : mpolyIsCanonical X1.den) (_ : X1.num.nvars = X1.den.nvars)
    (_ : X1.den.terms ≠ []) (_ : mpolyExpLenOk X0.num) (_ : mpolyExpLenOk X0.den)
    (_ : X0.num.nvars = X0.den.nvars)
    (h21 : mpolyQEvalRel X2 X1) (h10 : mpolyQEvalRel X1 X0) : mpolyQEvalRel X2 X0 :=
  mpolyQEvalRel_trans h21 h10

private theorem mpolyQEvalRel_zero (X : FmpzMpolyQ) (hnv : X.num.nvars = X.den.nvars)
    (_ : mpolyIsCanonical X.den) (hnil : X.num.terms = []) :
    mpolyQEvalRel ⟨mpolyZero X.num.nvars, mpolyOne X.num.nvars⟩ X := by
  have hN0 : ∀ v, evalMpolyC X.num v = (0, 0) := fun v => by
    unfold evalMpolyC; rw [hnil]; rfl
  have hOneNz : ((1 : CReal), (0 : CReal)) ≠ (0, 0) :=
    fun h => CReal.one_ne_zero (congrArg Prod.fst h)
  refine ⟨rfl, hnv, fun v _ => ?_, fun v hNv _ => absurd (hN0 v) hNv⟩
  rw [evalMpolyC_zero, evalMpolyC_one, hN0 v]
  exact ⟨hOneNz, by rw [cComplex_cDiv_zero_left, cComplex_cDiv_zero_left]⟩

private theorem mpolyQEvalRel_neg_len {N D : FmpzMpoly}
    (_ : mpolyExpLenOk N) (_ : mpolyExpLenOk D) (_ : N.nvars = D.nvars) :
    mpolyQEvalRel ⟨mpolyNeg N, mpolyNeg D⟩ ⟨N, D⟩ := by
  have hneg : ∀ z : CComplex,
      z = CComplex.cMul (caCNeg z) (CReal.ofRat (-1 : Rat), 0) := fun z => by
    have h1 : CComplex.cMul (caCNeg z) (CReal.ofRat (-1 : Rat), 0) =
        CComplex.cMul (CComplex.cNeg z) (CComplex.cNeg (1, 0)) := by
      congr 1; exact CComplex.ofRat_neg 1
    rw [h1, CComplex.cMul_cNeg, CComplex.cNeg_cMul, cMul_one_pair]
    rcases z with ⟨re, im⟩; simp [CComplex.cNeg, CReal.neg_neg]
  exact mpolyQEvalRel_of_factor rfl rfl fun v =>
    ⟨(CReal.ofRat (-1 : Rat), 0),
     by rw [evalMpolyC_neg]; exact hneg _,
     by rw [evalMpolyC_neg]; exact hneg _⟩

private theorem mpolyQEvalRel_div (X : FmpzMpolyQ) (cg : Int)
    (hcan : mpolyQIsCanonical X) (_ : X.num.terms ≠ []) (hcgPos : 0 < cg)
    (hdN : ∀ t ∈ X.num.terms, cg ∣ t.coeff) (hdD : ∀ t ∈ X.den.terms, cg ∣ t.coeff)
    (_ : cg ∣ (mpolyContentSpec X.num : Int)) (_ : cg ∣ (mpolyContentSpec X.den : Int)) :
    mpolyQEvalRel ⟨mpolyScalarDivSpec X.num cg, mpolyScalarDivSpec X.den cg⟩ X := by
  have hN := mpolyScale_scalarDiv_cancel hcan.2.1 (by omega : cg ≠ 0) hdN
  have hD := mpolyScale_scalarDiv_cancel hcan.2.2.1 (by omega : cg ≠ 0) hdD
  refine mpolyQEvalRel_of_factor rfl rfl fun v => ⟨(CReal.ofRat (cg : Rat), 0), ?_, ?_⟩
  · have h := congrArg (fun p => evalMpolyC p v) hN.symm
    change evalMpolyC X.num v = evalMpolyC (mpolyScaleSpec cg (mpolyScalarDivSpec X.num cg)) v at h
    rw [h, evalMpolyC_scale, CComplex.cMul_comm]
  · have h := congrArg (fun p => evalMpolyC p v) hD.symm
    change evalMpolyC X.den v = evalMpolyC (mpolyScaleSpec cg (mpolyScalarDivSpec X.den cg)) v at h
    rw [h, evalMpolyC_scale, CComplex.cMul_comm]

private theorem mpolyQEvalRel_factor_len {Qn Qd G : FmpzMpoly} {X3 : FmpzMpolyQ}
    (hQnL : mpolyExpLenOk Qn) (hQdL : mpolyExpLenOk Qd) (hGL : mpolyExpLenOk G)
    (hQnNv : Qn.nvars = G.nvars) (hQdNv : Qd.nvars = G.nvars)
    (hMulN : mpolyMul Qn G = X3.num) (hMulD : mpolyMul Qd G = X3.den) :
    mpolyQEvalRel ⟨Qn, Qd⟩ X3 := by
  refine mpolyQEvalRel_of_factor (by rw [← hMulN]; rfl) (by rw [← hMulD]; rfl) fun v =>
    ⟨evalMpolyC G v, ?_, ?_⟩
  · rw [← hMulN, evalMpolyC_mul hQnL (fun t ht => (hGL t ht).trans hQnNv.symm)]
  · rw [← hMulD, evalMpolyC_mul hQdL (fun t ht => (hGL t ht).trans hQdNv.symm)]

private theorem mpolyQEvalRel_shiftCoord {num den : FmpzMpoly} {v m : Nat}
    (hn : mpolyIsCanonical num) (hd : mpolyIsCanonical den)
    (hnv : num.nvars = den.nvars) (hv : v < num.nvars)
    (hmn : ∀ t ∈ num.terms, m ≤ t.exp.getD v 0) (hmd : ∀ t ∈ den.terms, m ≤ t.exp.getD v 0) :
    mpolyQEvalRel ⟨mpolyShiftCoord num v m, mpolyShiftCoord den v m⟩ ⟨num, den⟩ := by
  have hsn := mpolyShiftCoord_isCanonical hn hmn
  have hsd := mpolyShiftCoord_isCanonical hd hmd
  have hvp : mpolyExpLenOk (mpolyVarPow num.nvars v m) := fun t ht => by
    simp only [mpolyVarPow, List.mem_singleton] at ht; subst ht; simp
  exact mpolyQEvalRel_factor_len (fun t ht => (hsn.1 t ht).2) (fun t ht => (hsd.1 t ht).2) hvp
    rfl hnv.symm (mpolyShiftCoord_mul_varPow hn hv hmn)
    (by rw [hnv]; exact mpolyShiftCoord_mul_varPow hd (hnv ▸ hv) hmd)

private theorem mpolyQEvalRel_divexact_pn_pd {X : FmpzMpolyQ} {PN PD Q : FmpzMpoly} {rn rd : Int}
    (hXcan : mpolyQIsCanonical X) (hXne : X.num.terms ≠ []) (hrn : 0 < rn) (hrd : 0 < rd)
    (hPNcan : mpolyIsCanonical PN) (hPDcan : mpolyIsCanonical PD) (hQcan : mpolyIsCanonical Q)
    (hPNnv : PN.nvars = X.num.nvars) (hPDnv : PD.nvars = X.num.nvars) (hQnv : Q.nvars = X.num.nvars)
    (hScN : mpolyScaleSpec rn PN = X.num) (hScD : mpolyScaleSpec rd PD = X.den)
    (hMul : mpolyMul Q PD = PN) :
    mpolyQIsCanonical ⟨mpolyScaleSpec rn Q, mpolyConst X.num.nvars rd⟩ ∧
    mpolyQEvalRel ⟨mpolyScaleSpec rn Q, mpolyConst X.num.nvars rd⟩ X := by
  have hCan := (mpolyQEquiv_divexact_pn_pd hXcan hXne hrn hrd hPNcan hPDcan hQcan hPNnv hPDnv hQnv
    hScN hScD hMul).1
  refine ⟨hCan, mpolyQEvalRel_of_factor (by simp [mpolyScaleSpec, mpolyCanon, hQnv])
    (by simp [mpolyConst, show rd ≠ 0 by omega, hXcan.1]) fun v => ⟨evalMpolyC PD v, ?_, ?_⟩⟩
  · rw [← hScN, evalMpolyC_scale, ← hMul,
      evalMpolyC_mul (fun t ht => (hQcan.1 t ht).2)
        (fun t ht => (hPDcan.1 t ht).2.trans (hPDnv.trans hQnv.symm)),
      evalMpolyC_scale, CComplex.cMul_assoc]
  · rw [← hScD, evalMpolyC_scale]; dsimp only
    simp only [mpolyConst, show rd ≠ 0 by omega, ↓reduceIte, evalMpolyC_const]

private theorem mpolyQEvalRel_divexact_pd_pn {X : FmpzMpolyQ} {PN PD Q : FmpzMpoly} {rn rd : Int}
    (hXcan : mpolyQIsCanonical X) (hXne : X.num.terms ≠ []) (hrn : 0 < rn) (hrd : 0 < rd)
    (hPNcan : mpolyIsCanonical PN) (hPDcan : mpolyIsCanonical PD) (hQcan : mpolyIsCanonical Q)
    (hPNnv : PN.nvars = X.num.nvars) (hPDnv : PD.nvars = X.num.nvars) (hQnv : Q.nvars = X.num.nvars)
    (hScN : mpolyScaleSpec rn PN = X.num) (hScD : mpolyScaleSpec rd PD = X.den)
    (hMul : mpolyMul Q PN = PD) :
    (mpolyScaleSpec rd Q).terms ≠ [] ∧ (mpolyConst X.num.nvars rn).terms ≠ [] ∧
    mpolyQEvalRel ⟨mpolyConst X.num.nvars rn, mpolyScaleSpec rd Q⟩ X := by
  have hBase := mpolyQEquiv_divexact_pd_pn hXcan hXne hrn hrd hPNcan hPDcan hQcan hPNnv hPDnv hQnv
    hScN hScD hMul
  refine ⟨hBase.1, hBase.2.1, mpolyQEvalRel_of_factor
    (by simp [mpolyConst, show rn ≠ 0 by omega])
    (by simp [mpolyScaleSpec, mpolyCanon, hQnv, hXcan.1]) fun v => ⟨evalMpolyC PN v, ?_, ?_⟩⟩
  · rw [← hScN, evalMpolyC_scale]; dsimp only
    simp only [mpolyConst, show rn ≠ 0 by omega, ↓reduceIte, evalMpolyC_const]
  · rw [← hScD, evalMpolyC_scale, ← hMul,
      evalMpolyC_mul (fun t ht => (hQcan.1 t ht).2)
        (fun t ht => (hPNcan.1 t ht).2.trans (hPNnv.trans hQnv.symm)),
      evalMpolyC_scale, CComplex.cMul_assoc]

/-! ## 2. Value-and-Pole-Preserving Phase 3 & Phase 5a/5b Sub-Lemmas -/

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 2048 in
private theorem q_canon_branch5a_write_eval_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    (hSet : Γ.Has "fmpz_mpoly_set" fmpzMpolySetSpec)
    (hFit : Γ.Has "fmpz_mpoly_fit_length" fmpzMpolyFitLengthSpec)
    (hExpZero : Γ.Has "mpoly_exp_zero" mpolyExpZeroSpec)
    {ctx pool arena xPtr pn pd qPtr rd : Val i64}
    {st st5 st8 stS : PoolState} {ar ar6 : ArenaState}
    {X0 X3 : FmpzMpolyQ} {PN PD Q1 : FmpzMpoly}
    {rnVal rdVal : Int} {alN alD alPn4 alPd5 alQ6 : Nat}
    {dN dD dPn4 dPd5 dQ6 : BitVec 64 → Prop} {R : Mem 64 → Prop} {mSc : Mem 64}
    (_hwfSt : st.Wf) (_hwfAr : ar.Wf) (hX0nv : X0.num.nvars = X0.den.nvars)
    (_hX0Dne : X0.den.terms ≠ []) (hnvLt : X0.num.nvars < 2 ^ 64)
    (hX3nv : X3.num.nvars = X0.num.nvars) (hX3can : mpolyQIsCanonical X3)
    (_hX3ne : X3.num.terms ≠ []) (_hrnPos : 0 < rnVal) (hrdPos : 0 < rdVal)
    (hdrd : BigInt.Denotes st5 rd rdVal) (hQ1nv : Q1.nvars = X3.num.nvars)
    (hQ1LenNat : (BitVec.ofNat 64 Q1.terms.length).toNat = Q1.terms.length)
    (hLenEq : (mpolyScaleSpec rnVal Q1).terms.length = Q1.terms.length)
    (hNvEq : (mpolyScaleSpec rnVal Q1).nvars = Q1.nvars)
    (hCan5a : mpolyQIsCanonical ⟨mpolyScaleSpec rnVal Q1, mpolyConst X3.num.nvars rdVal⟩)
    (hEq5a : mpolyQEvalRel ⟨mpolyScaleSpec rnVal Q1, mpolyConst X3.num.nvars rdVal⟩ X3)
    (hX0NL : mpolyExpLenOk X0.num) (hX0DL : mpolyExpLenOk X0.den) (hX3eq : mpolyQEvalRel X3 X0)
    (hwfS : stS.Wf) (hExt08 : st.Extends st8) (hExt8S : st8.Extends stS)
    (hwf6a : ar6.Wf) (hExt06a : ar.clearRetired.Extends ar6)
    (hCons06a : ar.clearRetired.Conserves ar6 (fun _ => False) (fun k => dQ6 k ∨ dPd5 k ∨ dPn4 k))
    (halNNat : (BitVec.ofNat 64 alN).toNat = alN)
    (halDNat : (BitVec.ofNat 64 alD).toNat = alD)
    (hldAlN : loadVal mSc i64 (xPtr + 24#64) = some (BitVec.ofNat 64 alN))
    (hldAlD : loadVal mSc i64 (xPtr + 64#64) = some (BitVec.ofNat 64 alD))
    (hldLQ' : loadVal mSc i64 (qPtr + 16#64) =
      some (BitVec.ofNat 64 (mpolyScaleSpec rnVal Q1).terms.length))
    (hQscPack : (WithDom (FmpzMpolyAtCap stS qPtr (mpolyScaleSpec rnVal Q1) alQ6) dQ6 ⋆
      (FlintArenaAt arena ar6 ⋆ MemDom ar.retired ⋆
       cell64 ctx pool ⋆ cell64 (ctx + 8#64) arena ⋆ BiPool.At pool stS ⋆
       WithDom (FmpzMpolyAtCap stS xPtr X3.num alN) dN ⋆
       WithDom (FmpzMpolyAtCap stS (xPtr + 40#64) X3.den alD) dD ⋆
       WithDom (FmpzMpolyAtCap stS pn PN alPn4) dPn4 ⋆
       WithDom (FmpzMpolyAtCap stS pd PD alPd5) dPd5 ⋆ R)) mSc)
    (hExt57 : st5.Extends st8)
    (hFailNow : ∀ (stF : PoolState) (arF : ArenaState) (alNF alDF : Nat)
      (dNF dDF : BitVec 64 → Prop) (mF : Mem 64),
      stF.Wf → st.Extends stF → arF.Wf → ar.Extends arF →
      ar.Conserves arF (fun k => dN k ∨ dD k) (fun k => dNF k ∨ dDF k) →
      (cell64 ctx pool ⋆ cell64 (ctx + 8#64) arena ⋆ BiPool.At pool stF ⋆ FlintArenaAt arena arF ⋆
       WithDom (FmpzMpolySlotCap xPtr alNF) dNF ⋆
       WithDom (FmpzMpolySlotCap (xPtr + 40#64) alDF) dDF ⋆ R) mF → Q (0#64, ()) mF)
    (hOkNow : ∀ (stF : PoolState) (arF : ArenaState) (XF : FmpzMpolyQ) (alNF alDF : Nat)
      (dNF dDF : BitVec 64 → Prop) (mF : Mem 64),
      stF.Wf → st.Extends stF → arF.Wf → ar.Extends arF →
      mpolyQIsCanonical XF → mpolyQEvalRel XF X0 →
      ar.Conserves arF (fun k => dN k ∨ dD k) (fun k => dNF k ∨ dDF k) →
      (cell64 ctx pool ⋆ cell64 (ctx + 8#64) arena ⋆ BiPool.At pool stF ⋆ FlintArenaAt arena arF ⋆
       WithDom (FmpzMpolyAtCap stF xPtr XF.num alNF) dNF ⋆
       WithDom (FmpzMpolyAtCap stF (xPtr + 40#64) XF.den alDF) dDF ⋆ R) mF → Q (1#64, ()) mF)
    (hRewOk : ∀ (stF : PoolState) (arF' : ArenaState) (dDead : BitVec 64 → Prop)
      (XF : FmpzMpolyQ) (mF : Mem 64),
      stF.Wf → st.Extends stF → arF'.Wf → ar.clearRetired.Extends arF' →
      mpolyQIsCanonical XF → mpolyQEvalRel XF X0 →
      ar.clearRetired.Conserves arF' (fun _ => False) dDead →
      (FlintArenaAt arena arF' ⋆ MemDom dDead ⋆ MemDom ar.retired ⋆
       cell64 ctx pool ⋆ cell64 (ctx + 8#64) arena ⋆ BiPool.At pool stF ⋆
       WithDom (FmpzMpolyAtCap stF xPtr XF.num alN) dN ⋆
       WithDom (FmpzMpolyAtCap stF (xPtr + 40#64) XF.den alD) dD ⋆ R) mF →
      storeOk mF i64 (arena + 8#64) ∧
      Q (1#64, ()) (storeMem mF i64 (arena + 8#64) (BitVec.ofNat 64 ar.top))) :
    wp Γ Q X (qcBranch5aWriteExpr xPtr arena (BitVec.ofNat 64 X0.num.nvars) rd
      (BitVec.ofNat 64 ar.top) qPtr) mSc := by
  let Q1sc := mpolyScaleSpec rnVal Q1
  have hnvNat : (BitVec.ofNat 64 X0.num.nvars).toNat = X0.num.nvars := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hnvLt]
  have hp48 : xPtr + 40#64 + 8#64 = xPtr + 48#64 := by rw [BitVec.add_assoc]; rfl
  have hp56 : xPtr + 40#64 + 16#64 = xPtr + 56#64 := by rw [BitVec.add_assoc]; rfl
  have hp64 : xPtr + 40#64 + 24#64 = xPtr + 64#64 := by rw [BitVec.add_assoc]; rfl
  have hExt0S := PoolState.Extends.trans hExt08 hExt8S
  have hExt5S := PoolState.Extends.trans hExt57 hExt8S
  dsimp only [qcBranch5aWriteExpr, qcBranch5aExpr, qcAtDiv1, qcPhase45Expr, qcAfterPhase2,
    qcEThen, qcEElse, qcEGrp0Body, qcEGrp0Entry, qcEGrp1Body, qcEGrp2Body, qcECall64,
    qcELoad64, qcELet0, fmpz_mpoly_q_canonicalise, fmpz_mpoly_q_canonicalise_body, Blocks.get]
  fjoin_vars (inv := fun hadRoom mR =>
    mR = mSc ∧ (hadRoom = 0#64 ∨ hadRoom = 1#64) ∧
    (hadRoom = 1#64 → Q1sc.terms.length ≤ alN ∧ 1 ≤ alD))
  · rintro ⟨hmREq, hhr01, hhr1⟩; rcases hmREq.symm with rfl
    -- Call fmpz_mpoly_set(arena, &x->num, q)
    have hNeXQ : xPtr ≠ qPtr :=
      fmpzMpolyAtCap_withDom_disj_ne (m := mSc) (by framecalc using hQscPack)
    have hXNSl := withDom_mono_pred (fun _ ha => fmpzMpolyAtCap_to_slotCapNv ha)
      (by framecalc using hQscPack : (WithDom (FmpzMpolyAtCap stS xPtr X3.num alN) dN ⋆ _) mSc)
    have hPreSetN := fmpzMpolyUnaryCapPre_disj_q hNeXQ (by framecalc using hXNSl :
      (WithDom (FmpzMpolySlotCapNv xPtr X3.num.nvars alN) dN ⋆
       WithDom (FmpzMpolyAtCap stS qPtr Q1sc alQ6) dQ6 ⋆ _) mSc)
    refine wp_call_spec hSet ?_; dsimp only [vals, Arg.val]
    refine fmpzMpolySetSpec_merge hwfS hwf6a
      (by framecalc using hPreSetN :
        (FlintArenaAt arena ar6 ⋆
         FmpzMpolyUnaryCapPre stS xPtr qPtr Q1sc X3.num.nvars alN alQ6 dN dQ6 ⋆ _) mSc)
      fun ok1 ar7 alN7 dN7 m15 _ hwf7a hExt67a hCons67a hNoR1 hCase => ?_
    dsimp only
    -- Group 1: `if (ok != 0) ok = fmpz_mpoly_fit_length(arena, &x->den, 1ULL);`
    fjoin_vars (inv := fun okMid mMid =>
      ∃ (arM : ArenaState) (alNM alDM : Nat) (dNM dDM : BitVec 64 → Prop),
        (okMid = 0#64 ∨ okMid = 1#64) ∧ arM.Wf ∧ ar6.Extends arM ∧
        ar6.Conserves arM (fun k => dN k ∨ dD k) (fun k => dNM k ∨ dDM k) ∧
        (hadRoom = 1#64 → okMid = 1#64 ∧ arM = ar6 ∧ dNM = dN ∧ dDM = dD ∧ alNM = alN ∧
          alDM = alD) ∧
        (okMid = 1#64 →
          ∃ csD esD, csD.length = alDM ∧ 1 ≤ csD.length ∧
            (FlintArenaAt arena arM ⋆ MemDom ar.retired ⋆
             cell64 ctx pool ⋆ cell64 (ctx + 8#64) arena ⋆ BiPool.At pool stS ⋆
             WithDom (FmpzMpolyAtCap stS xPtr Q1sc alNM) dNM ⋆
             WithDom (FmpzMpolyBufAt (xPtr + 40#64) X3.den.nvars X3.den.terms.length csD esD) dDM ⋆
             WithDom (FmpzMpolyAtCap stS qPtr Q1sc alQ6) dQ6 ⋆
             WithDom (FmpzMpolyAtCap stS pn PN alPn4) dPn4 ⋆
             WithDom (FmpzMpolyAtCap stS pd PD alPd5) dPd5 ⋆ R) mMid) ∧
        (okMid = 0#64 →
          (FlintArenaAt arena arM ⋆ MemDom ar.retired ⋆
           cell64 ctx pool ⋆ cell64 (ctx + 8#64) arena ⋆ BiPool.At pool stS ⋆
           WithDom (FmpzMpolySlotCap xPtr alNM) dNM ⋆
           WithDom (FmpzMpolySlotCap (xPtr + 40#64) alDM) dDM ⋆
           WithDom (FmpzMpolyAtCap stS qPtr Q1sc alQ6) dQ6 ⋆
           WithDom (FmpzMpolyAtCap stS pn PN alPn4) dPn4 ⋆
           WithDom (FmpzMpolyAtCap stS pd PD alPd5) dPd5 ⋆ R) mMid))
    · rintro ⟨arM, alNM, alDM, dNM, dDM, hokM01, hwfM, hExt6M, hCons6M, hHrM, hOkM, hFailM⟩
      -- Group 2: `if (ok != 0) { x->den.coeffs[0]=rd; if (nv>0) exp_zero; x->den.length=1; }`
      refine wp_join0 (fun mDone =>
          (okMid = 1#64 →
            (FlintArenaAt arena arM ⋆ MemDom ar.retired ⋆
             cell64 ctx pool ⋆ cell64 (ctx + 8#64) arena ⋆ BiPool.At pool stS ⋆
             WithDom (FmpzMpolyAtCap stS xPtr Q1sc alNM) dNM ⋆
             WithDom (FmpzMpolyAtCap stS (xPtr + 40#64) (mpolyConst X0.num.nvars rdVal) alDM) dDM ⋆
             WithDom (FmpzMpolyAtCap stS qPtr Q1sc alQ6) dQ6 ⋆
             WithDom (FmpzMpolyAtCap stS pn PN alPn4) dPn4 ⋆
             WithDom (FmpzMpolyAtCap stS pd PD alPd5) dPd5 ⋆ R) mDone) ∧
          (okMid = 0#64 →
            (FlintArenaAt arena arM ⋆ MemDom ar.retired ⋆
             cell64 ctx pool ⋆ cell64 (ctx + 8#64) arena ⋆ BiPool.At pool stS ⋆
             WithDom (FmpzMpolySlotCap xPtr alNM) dNM ⋆
             WithDom (FmpzMpolySlotCap (xPtr + 40#64) alDM) dDM ⋆
             WithDom (FmpzMpolyAtCap stS qPtr Q1sc alQ6) dQ6 ⋆
             WithDom (FmpzMpolyAtCap stS pn PN alPn4) dPn4 ⋆
             WithDom (FmpzMpolyAtCap stS pd PD alPd5) dPd5 ⋆ R) mDone))
        (fun _ mDone ⟨hOkD, hFailD⟩ => by
          wp_unfold
          -- Group 3: `if (ok != 0 && had_room != 0) arena->top = saved_top; return ok;`
          refine wp_join0 (fun mRet => Q (okMid, ()) mRet)
            (fun _ _ h => by wp_unfold; exact h)
            (fun Jret hJret => ?_)
          fbranch hokNz hokZ
          · have hok1 : okMid = 1#64 := hokM01.elim (fun h => absurd h hokNz) id
            subst hok1
            have hmF := hOkD rfl
            fbranch hhrNz hhrZ
            · have hhrEq1 : hadRoom = 1#64 := hhr01.elim (fun h => absurd h hhrNz) id
              obtain ⟨_, harMEq, hdNMEq, hdDMEq, halNMEq, halDMEq⟩ := hHrM hhrEq1
              subst arM; subst dNM; subst dDM; subst alNM; subst alDM
              have h5 :=
                memDom_merge3_wd
                  (by framecalc using hmF : (WithDom (FmpzMpolyAtCap stS qPtr Q1sc alQ6) dQ6 ⋆
                        WithDom (FmpzMpolyAtCap stS pd PD alPd5) dPd5 ⋆
                          WithDom (FmpzMpolyAtCap stS pn PN alPn4) dPn4 ⋆ _) mDone)
              obtain ⟨hstTop, hQOk⟩ := hRewOk stS ar6 _ ⟨Q1sc,
                    mpolyConst X3.num.nvars rdVal⟩ mDone hwfS hExt0S
                hwf6a hExt06a hCan5a
                  (mpolyQEvalRel_canon_step hX3can hCan5a hX0NL hX0DL hX0nv hEq5a hX3eq)
                hCons06a (by rw [← hX3nv] at h5; framecalc using h5)
              exact ⟨hstTop, hJret _ hQOk⟩
            · have h5 :=
                memDom_merge3_wd
                  (by framecalc using hmF : (WithDom (FmpzMpolyAtCap stS qPtr Q1sc alQ6) dQ6 ⋆
                        WithDom (FmpzMpolyAtCap stS pd PD alPd5) dPd5 ⋆
                          WithDom (FmpzMpolyAtCap stS pn PN alPn4) dPn4 ⋆ _) mDone)
              have hA1 :=
                arena_absorb_memDom (by framecalc using h5 : (FlintArenaAt arena arM ⋆
                      MemDom ar.retired ⋆ _) mDone)
              have hA2 :=
                arena_absorb_memDom (by framecalc using hA1 : (FlintArenaAt arena _ ⋆
                      MemDom (fun k => dQ6 k ∨ dPd5 k ∨ dPn4 k) ⋆ _) mDone)
              have hExt0M := ArenaState.Extends.trans hExt06a hExt6M
              exact hJret mDone (hOkNow stS ((arM.retire ar.retired).retire (fun k =>
                dQ6 k ∨ dPd5 k ∨ dPn4 k))
                ⟨Q1sc, mpolyConst X3.num.nvars rdVal⟩ alNM alDM dNM dDM mDone hwfS hExt0S
                (ArenaState.Wf.retire (ArenaState.Wf.retire hwfM))
                ⟨hExt0M.1, hExt0M.2.1, hExt0M.2.2.1, fun _ hr => Or.inl (Or.inr hr)⟩
                hCan5a (mpolyQEvalRel_canon_step hX3can hCan5a hX0NL hX0DL hX0nv hEq5a hX3eq)
                (arena_conserves_qcanon_step2 hExt06a hExt6M hwfM hCons06a hCons6M)
                (by rw [← hX3nv] at hA2; framecalc using hA2))
          · subst hokZ
            have hmF := hFailD rfl
            have h5 :=
              memDom_merge3_wd
                (by framecalc using hmF : (WithDom (FmpzMpolyAtCap stS qPtr Q1sc alQ6) dQ6 ⋆
                      WithDom (FmpzMpolyAtCap stS pd PD alPd5) dPd5 ⋆
                        WithDom (FmpzMpolyAtCap stS pn PN alPn4) dPn4 ⋆ _) mDone)
            have hA1 :=
              arena_absorb_memDom (by framecalc using h5 : (FlintArenaAt arena arM ⋆
                    MemDom ar.retired ⋆ _) mDone)
            have hA2 :=
              arena_absorb_memDom (by framecalc using hA1 : (FlintArenaAt arena _ ⋆ MemDom (fun k =>
                dQ6 k ∨ dPd5 k ∨ dPn4 k) ⋆ _) mDone)
            have hExt0M := ArenaState.Extends.trans hExt06a hExt6M
            exact hJret mDone (hFailNow stS ((arM.retire ar.retired).retire (fun k =>
              dQ6 k ∨ dPd5 k ∨ dPn4 k))
              alNM alDM dNM dDM mDone hwfS hExt0S
              (ArenaState.Wf.retire (ArenaState.Wf.retire hwfM))
              ⟨hExt0M.1, hExt0M.2.1, hExt0M.2.2.1, fun _ hr => Or.inl (Or.inr hr)⟩
              (arena_conserves_qcanon_step2 hExt06a hExt6M hwfM hCons06a hCons6M)
              (by framecalc using hA2)))
        (fun Jw hJw => ?_)
      fbranch hokMNz hokMZ
      · have hokM1 : okMid = 1#64 := hokM01.elim (fun h => absurd h hokMNz) id
        subst hokM1
        obtain ⟨csD8, esD8, hcsD8Len, h1le, hm16⟩ := hOkM rfl
        obtain ⟨cD8, eD8, _, hcs8Lt, hnv8Lt, hes8Len, _, hDD8, hflD8⟩ :=
          fmpzMpolyBufAt_withDom_unpack (by framecalc using hm16 :
            (WithDom (FmpzMpolyBufAt (xPtr +
                  40#64) X3.den.nvars X3.den.terms.length csD8 esD8) dDM ⋆ _) mMid)
        have hldCD8 : loadVal mMid i64 (xPtr + 40#64) = some cD8 :=
          loadVal_cell64 (by framecalc using hflD8)
        obtain ⟨hstRd, hm16a⟩ := array64_store_idx_mp (i := 0#64) (v := rd)
          (by simp; omega) (by framecalc using hflD8 : (array64 cD8 csD8 ⋆ _) mMid)
        simp only [BitVec.toNat_ofNat, Nat.zero_mod] at hm16a
        refine ⟨cD8, hldCD8, hstRd, ?_⟩
        refine wp_join0 (fun m17 =>
            (cell64 (xPtr + 40#64) cD8 ⋆ cell64 (xPtr + 40#64 + 8#64) eD8 ⋆
             cell64 (xPtr + 40#64 + 16#64) (BitVec.ofNat 64 X3.den.terms.length) ⋆
             cell64 (xPtr + 40#64 + 24#64) (BitVec.ofNat 64 csD8.length) ⋆
             cell64 (xPtr + 40#64 + 32#64) (BitVec.ofNat 64 X3.den.nvars) ⋆
             array64 cD8 (csD8.set 0 rd) ⋆
             array (t := i32) eD8 (List.replicate X3.den.nvars 0#32 ++ esD8.drop X3.den.nvars) ⋆
             FlintArenaAt arena arM ⋆ MemDom ar.retired ⋆
             cell64 ctx pool ⋆ cell64 (ctx + 8#64) arena ⋆ BiPool.At pool stS ⋆
             WithDom (FmpzMpolyAtCap stS xPtr Q1sc alNM) dNM ⋆
             WithDom (FmpzMpolyAtCap stS qPtr Q1sc alQ6) dQ6 ⋆
             WithDom (FmpzMpolyAtCap stS pn PN alPn4) dPn4 ⋆
             WithDom (FmpzMpolyAtCap stS pd PD alPd5) dPd5 ⋆ R) m17)
          (fun _ m17 hm17 => by
            wp_unfold
            obtain ⟨hstL1, hm18⟩ := store_cell64 (m := m17) 1#64
              (by framecalc using hm17 : (cell64 (xPtr + 40#64 + 16#64) _ ⋆ _) m17)
            have hpackD := fmpzMpolyBufAt_write_const1 (st := stS) (p := xPtr + 40#64)
              (dP := dDM) (m := storeMem m17 i64 (xPtr + 40#64 + 16#64) 1#64)
              (val := rdVal) (show rdVal ≠ 0 by omega)
              (BigInt.Denotes.mono hExt5S hdrd)
              h1le hnv8Lt hcs8Lt hes8Len (by intro k; rw [hDD8 k, hes8Len])
              (by framecalc using hm18)
            rw [hX3can.1.symm.trans hX3nv, hcsD8Len, hp56] at hpackD
            rw [hp56] at hstL1
            exact ⟨hstL1, hJw _ ⟨fun _ => by framecalc using hpackD,
              fun h => absurd h (by decide)⟩⟩)
          (fun Jez hJez => ?_)
        fbranch hnvPos hnvZ
        · dsimp only [lift2]
          have hldED8 : loadVal (storeMem mMid i64 (cD8 + 0#64 * 8#64) rd) i64 (xPtr + 48#64) =
            some eD8 := by
            rw [← hp48]; exact loadVal_cell64 (by framecalc using hm16a)
          have h1e : X3.den.nvars ≤ esD8.length := by
            rw [hes8Len]; calc X3.den.nvars = 1 * X3.den.nvars := (Nat.one_mul _).symm
              _ ≤ csD8.length * X3.den.nvars := Nat.mul_le_mul_right _ h1le
          have hsp :=
            array32_slice_focus (a := eD8) (xs := esD8) (off := 0) (len := X3.den.nvars) (by omega)
          simp only [Nat.zero_add, Nat.mul_zero, BitVec.add_zero, List.take_zero,
                List.drop_zero] at hsp
          rw [array_nil (t := i32), emp_sep] at hsp
          have hmF := hm16a; rw [hsp] at hmF
          refine ⟨eD8, hldED8, ?_⟩
          refine wp_call_spec hExpZero ?_; dsimp only [vals, Arg.val]
          refine ⟨esD8.take X3.den.nvars, _,
            by rw [List.length_take_of_le h1e, hnvNat, ← hX3nv, hX3can.1],
            by framecalc using hmF, ?_⟩
          intro m17 hm17; wp_unfold
          have hrep := array32_slice_repack (a := eD8) (xs := esD8)
            (ys := List.replicate X3.den.nvars 0#32) (off := 0) (len :=
                  X3.den.nvars) (by omega) (by simp)
          simp only [Nat.zero_add, Nat.mul_zero, BitVec.add_zero, List.take_zero,
                List.nil_append] at hrep
          rw [array_nil (t := i32), emp_sep] at hrep
          exact hJez m17
            (by rw [← hrep]; rw [hnvNat, ← hX3nv, hX3can.1] at hm17; framecalc using hm17)
        · have hnv0 : X3.den.nvars = 0 := by
            have h : (BitVec.ofNat 64 X0.num.nvars).toNat ≤ 0 := by simpa using hnvZ
            rw [hnvNat] at h; rw [← hX3can.1, hX3nv]; omega
          exact hJez _ (by dsimp only [lift2]; simp [hnv0]; framecalc using hm16a)
      · subst hokMZ
        exact hJw mMid ⟨fun h => absurd h (by decide), fun _ => hFailM rfl⟩
    · -- Body of Group 1 (`if (ok1 != 0) ok = fmpz_mpoly_fit_length(arena, &x->den, 1ULL)`)
      have hConsN : ar6.Conserves ar7 (fun k => dN k ∨ dD k) (fun k => dN7 k ∨ dD k) :=
        arena_conserves_pair_left hCons67a
      rcases hCase with ⟨rfl, hm15⟩ | ⟨rfl, hm15⟩
      · wp_unfold; refine ⟨fun _ => ?_, fun h => absurd h (by decide)⟩
        have hm15a := fmpzMpolyUnaryCapPost_disj_q (m := m15) hNeXQ (by framecalc using hm15)
        obtain ⟨csD, esD, hcsDLen, hmBufD⟩ := fmpzMpolyAtCap_withDom_to_bufAt
          (by framecalc using hm15a :
            (WithDom (FmpzMpolyAtCap stS (xPtr + 40#64) X3.den alD) dD ⋆ _) m15)
        refine wp_call_spec hFit ?_; dsimp only [vals, Arg.val, lift2]
        refine ⟨ar7, X3.den.nvars, X3.den.terms.length, csD, esD, dD, _, hwf7a,
          by framecalc using hmBufD, ?_⟩
        dsimp only; intro ok2 ar8 csD8 esD8 dD8 m16 hok2 hwf8a hExt78a hCons78a hNoR2
        have hExt68a := ArenaState.Extends.trans hExt67a hExt78a
        have hConsND : ar6.Conserves ar8 (fun k => dN k ∨ dD k) (fun k => dN7 k ∨ dD8 k) :=
          arena_conserves_trans_dom hExt67a hExt78a hwf8a hConsN
            (arena_conserves_pair_right hCons78a)
        refine ⟨fun h1 _ h1le _ _ hm16 => ?_, fun h0 hdEq hm16 => ?_⟩
        · subst h1; wp_unfold
          exact hJ 1#64 m16 ⟨ar8, alN7, csD8.length, dN7, dD8, Or.inr rfl, hwf8a, hExt68a, hConsND,
            fun hhr => by
              have ⟨hNroom, hDroom⟩ := hhr1 hhr
              have ⟨_, har7Eq, hdN7Eq,
                    halN7Eq⟩ := hNoR1 (Or.inr ⟨by rw [hNvEq, hQ1nv], hNroom⟩)
              subst ar7; subst dN7; subst alN7
              have ⟨_, har8Eq, hdD8Eq, hcsEq, _⟩ := hNoR2 (by rw [hcsDLen]; simpa using hDroom)
              subst ar8; subst dD8; subst csD8
              exact ⟨rfl, rfl, rfl, rfl, rfl, hcsDLen⟩,
            fun _ => ⟨csD8, esD8, rfl, by simpa using h1le, by framecalc using hm16⟩,
            fun h => absurd h (by decide)⟩
        · subst h0; subst dD8; wp_unfold
          have hNSl :=
            fmpzMpolyAtCap_to_slotCap_wd
              (by framecalc using hm16 : (WithDom (FmpzMpolyAtCap stS xPtr Q1sc alN7) dN7 ⋆ _) m16)
          have hDSl := withDom_mono_pred (P' := FmpzMpolySlotCap (xPtr + 40#64) alD)
            (fun _ hb => fmpzMpolyBufAt_to_slotCap hcsDLen hb)
            (by framecalc using hNSl : (WithDom (FmpzMpolyBufAt (xPtr +
                  40#64) X3.den.nvars X3.den.terms.length csD esD) dD ⋆ _) m16)
          exact hJ 0#64 m16 ⟨ar8, alN7, alD, dN7, dD, Or.inl rfl, hwf8a, hExt68a, hConsND,
            fun hhr => by
              have ⟨hNroom, hDroom⟩ := hhr1 hhr
              have ⟨_, har7Eq, _, _⟩ := hNoR1 (Or.inr ⟨by rw [hNvEq, hQ1nv], hNroom⟩)
              subst ar7
              have ⟨h1, _⟩ := hNoR2 (by rw [hcsDLen]; simpa using hDroom)
              exact absurd h1 (by decide),
            fun h => absurd h (by decide), fun _ => by framecalc using hDSl⟩
      · wp_unfold; refine ⟨fun h => absurd rfl h, fun _ => ?_⟩
        have hm15a := fmpzMpolyUnaryCapFail_disj_q (m := m15) hNeXQ (by framecalc using hm15)
        have hDSl :=
          fmpzMpolyAtCap_to_slotCap_wd
            (by framecalc using hm15a : (WithDom (FmpzMpolyAtCap stS (xPtr + 40#64) X3.den alD) dD ⋆
                  _) m15)
        exact hJ 0#64 m15 ⟨ar7, alN7, alD, dN7, dD, Or.inl rfl, hwf7a, hExt67a, hConsN,
          fun hhr => by
            have ⟨hNroom, _⟩ := hhr1 hhr
            have ⟨h1, _⟩ := hNoR1 (Or.inr ⟨by rw [hNvEq, hQ1nv], hNroom⟩)
            exact absurd h1 (by decide),
          fun h => absurd h (by decide), fun _ => by framecalc using hDSl⟩
  · -- Evaluate `had_room = (x->num.alloc >= q->length && x->den.alloc >= 1) ? 1 : 0`
    refine ⟨BitVec.ofNat 64 alN, hldAlN, BitVec.ofNat 64 Q1sc.terms.length, hldLQ', ?_⟩
    fbranch hgeN hltN
    · refine ⟨BitVec.ofNat 64 alD, hldAlD, ?_⟩
      fbranch hgeD hltD
      · exact hJ 1#64 mSc ⟨rfl, Or.inr rfl, fun _ =>
          ⟨by rw [halNNat, hLenEq, hQ1LenNat] at hgeN; dsimp only [Q1sc]; omega,
           by rw [halDNat] at hgeD; simpa using hgeD⟩⟩
      · exact hJ 0#64 mSc ⟨rfl, Or.inl rfl, fun h => absurd h (by decide)⟩
    · exact hJ 0#64 mSc ⟨rfl, Or.inl rfl, fun h => absurd h (by decide)⟩

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 2048 in
theorem q_canon_branch5a_eval_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    (hMulOom : Γ.Has "bi_mul" biMulOomSpec)
    (hSet : Γ.Has "fmpz_mpoly_set" fmpzMpolySetSpec)
    (hFit : Γ.Has "fmpz_mpoly_fit_length" fmpzMpolyFitLengthSpec)
    (hExpZero : Γ.Has "mpoly_exp_zero" mpolyExpZeroSpec)
    {ctx pool arena xPtr pn pd qPtr rn rd : Val i64}
    {st st5 st7 st8 : PoolState} {ar ar6 : ArenaState}
    {X0 X3 : FmpzMpolyQ} {PN PD Q1 : FmpzMpoly}
    {rnVal rdVal : Int} {alN alD alPn4 alPd5 alQ6 : Nat}
    {dN dD dPn4 dPd5 dQ6 : BitVec 64 → Prop} {R : Mem 64 → Prop} {m14 : Mem 64}
    (hwfSt : st.Wf) (hwfAr : ar.Wf) (hX0nv : X0.num.nvars = X0.den.nvars)
    (hX0Dne : X0.den.terms ≠ []) (hnvLt : X0.num.nvars < 2 ^ 64)
    (hX3nv : X3.num.nvars = X0.num.nvars) (hX3can : mpolyQIsCanonical X3)
    (hX3ne : X3.num.terms ≠ []) (hrnPos : 0 < rnVal) (hrdPos : 0 < rdVal)
    (hdrn : BigInt.Denotes st5 rn rnVal) (hdrd : BigInt.Denotes st5 rd rdVal)
    (hcanPN : mpolyIsCanonical PN) (hcanPD : mpolyIsCanonical PD)
    (hPNnv : PN.nvars = X3.num.nvars) (hPDnv : PD.nvars = X3.den.nvars)
    (hScN : mpolyScaleSpec rnVal PN = X3.num) (hScD : mpolyScaleSpec rdVal PD = X3.den)
    (hQ1nv : Q1.nvars = PN.nvars) (hMul1 : mpolyMul Q1 PD = PN)
    (hX0NL : mpolyExpLenOk X0.num) (hX0DL : mpolyExpLenOk X0.den) (hX3eq : mpolyQEvalRel X3 X0)
    (hwf8 : st8.Wf) (hExt57 : st5.Extends st7) (hExt78 : st7.Extends st8)
    (hExt08 : st.Extends st8) (hwf6a : ar6.Wf) (hExt06a : ar.clearRetired.Extends ar6)
    (hCons06a : ar.clearRetired.Conserves ar6 (fun _ => False) (fun k => dQ6 k ∨ dPd5 k ∨ dPn4 k))
    (hNeQPn : qPtr ≠ pn) (hNeQPd : qPtr ≠ pd) (hNePnPd : pn ≠ pd)
    (hm14 : (MpolyCtxPtrs ctx pool arena st8 ar6 ⋆
      FmpzMpolyBinCapPost st8 qPtr pn pd PN PD Q1 alQ6 alPn4 alPd5 dQ6 dPn4 dPd5 ⋆
      (MemDom ar.retired ⋆ WithDom (FmpzMpolyAtCap st7 xPtr X3.num alN) dN ⋆
       WithDom (FmpzMpolyAtCap st7 (xPtr + 40#64) X3.den alD) dD ⋆ R)) m14)
    (hFailNow : ∀ (stF : PoolState) (arF : ArenaState) (alNF alDF : Nat)
      (dNF dDF : BitVec 64 → Prop) (mF : Mem 64),
      stF.Wf → st.Extends stF → arF.Wf → ar.Extends arF →
      ar.Conserves arF (fun k => dN k ∨ dD k) (fun k => dNF k ∨ dDF k) →
      (cell64 ctx pool ⋆ cell64 (ctx + 8#64) arena ⋆ BiPool.At pool stF ⋆ FlintArenaAt arena arF ⋆
       WithDom (FmpzMpolySlotCap xPtr alNF) dNF ⋆
       WithDom (FmpzMpolySlotCap (xPtr + 40#64) alDF) dDF ⋆ R) mF → Q (0#64, ()) mF)
    (hOkNow : ∀ (stF : PoolState) (arF : ArenaState) (XF : FmpzMpolyQ) (alNF alDF : Nat)
      (dNF dDF : BitVec 64 → Prop) (mF : Mem 64),
      stF.Wf → st.Extends stF → arF.Wf → ar.Extends arF →
      mpolyQIsCanonical XF → mpolyQEvalRel XF X0 →
      ar.Conserves arF (fun k => dN k ∨ dD k) (fun k => dNF k ∨ dDF k) →
      (cell64 ctx pool ⋆ cell64 (ctx + 8#64) arena ⋆ BiPool.At pool stF ⋆ FlintArenaAt arena arF ⋆
       WithDom (FmpzMpolyAtCap stF xPtr XF.num alNF) dNF ⋆
       WithDom (FmpzMpolyAtCap stF (xPtr + 40#64) XF.den alDF) dDF ⋆ R) mF → Q (1#64, ()) mF)
    (hRewFail : ∀ (stF : PoolState) (arF' : ArenaState) (dDead : BitVec 64 → Prop)
      (alNF alDF : Nat) (mF : Mem 64),
      stF.Wf → st.Extends stF → arF'.Wf → ar.clearRetired.Extends arF' →
      ar.clearRetired.Conserves arF' (fun _ => False) dDead →
      (FlintArenaAt arena arF' ⋆ MemDom dDead ⋆ MemDom ar.retired ⋆
       cell64 ctx pool ⋆ cell64 (ctx + 8#64) arena ⋆ BiPool.At pool stF ⋆
       WithDom (FmpzMpolySlotCap xPtr alNF) dN ⋆
       WithDom (FmpzMpolySlotCap (xPtr + 40#64) alDF) dD ⋆ R) mF →
      storeOk mF i64 (arena + 8#64) ∧
      Q (0#64, ()) (storeMem mF i64 (arena + 8#64) (BitVec.ofNat 64 ar.top)))
    (hRewOk : ∀ (stF : PoolState) (arF' : ArenaState) (dDead : BitVec 64 → Prop)
      (XF : FmpzMpolyQ) (mF : Mem 64),
      stF.Wf → st.Extends stF → arF'.Wf → ar.clearRetired.Extends arF' →
      mpolyQIsCanonical XF → mpolyQEvalRel XF X0 →
      ar.clearRetired.Conserves arF' (fun _ => False) dDead →
      (FlintArenaAt arena arF' ⋆ MemDom dDead ⋆ MemDom ar.retired ⋆
       cell64 ctx pool ⋆ cell64 (ctx + 8#64) arena ⋆ BiPool.At pool stF ⋆
       WithDom (FmpzMpolyAtCap stF xPtr XF.num alN) dN ⋆
       WithDom (FmpzMpolyAtCap stF (xPtr + 40#64) XF.den alD) dD ⋆ R) mF →
      storeOk mF i64 (arena + 8#64) ∧
      Q (1#64, ()) (storeMem mF i64 (arena + 8#64) (BitVec.ofNat 64 ar.top))) :
    wp Γ Q X (qcBranch5aExpr xPtr arena pool (BitVec.ofNat 64 X0.num.nvars) rn rd
      (BitVec.ofNat 64 ar.top) qPtr) m14 := by
  have hp64 : xPtr + 40#64 + 24#64 = xPtr + 64#64 := by rw [BitVec.add_assoc]; rfl
  have hExt58 := PoolState.Extends.trans hExt57 hExt78
  dsimp only [qcBranch5aExpr, qcAtDiv1, qcPhase45Expr, qcAfterPhase2,
    qcEThen, qcEElse, qcEGrp0Body, qcEGrp0Entry, qcEGrp2Body, qcECall64,
    qcELoad64, qcELet0, fmpz_mpoly_q_canonicalise, fmpz_mpoly_q_canonicalise_body, Blocks.get]
  have hm14p :=
    fmpzMpolyBinCapPost_disj_q (m := m14) hNeQPn hNeQPd hNePnPd (by framecalc using hm14)
  have hm14a :=
    mpolyCtxPtrs_unpack (by framecalc using hm14p : (MpolyCtxPtrs ctx pool arena st8 ar6 ⋆ _) m14)
  have hN14 := withDom_mono_pred (fun _ ha => FmpzMpolyAtCap.mono hExt78 ha)
    (by framecalc using hm14a : (WithDom (FmpzMpolyAtCap st7 xPtr X3.num alN) dN ⋆ _) m14)
  have hD14 := withDom_mono_pred (fun _ ha => FmpzMpolyAtCap.mono hExt78 ha)
    (by framecalc using hN14 : (WithDom (FmpzMpolyAtCap st7 (xPtr + 40#64) X3.den alD) dD ⋆ _) m14)
  have hcanQ1 : mpolyIsCanonical Q1 := by
    rcases sep_iff.mp (by framecalc using hD14 : (WithDom (FmpzMpolyAtCap st8 qPtr Q1 alQ6) dQ6 ⋆
          _) m14)
      with ⟨_, _, _, _, ⟨ha, _⟩, _⟩; exact ha.1
  obtain ⟨cQ1, eQ1, hsQ1, cTailQ1, eTailQ1, hlenEQ1, hu32Q1, hnvQ1Lt, hlenQ1,
      halQ1, hltQ1, hetQ1, _, hdenQ1, hDQ1, hflQ1⟩ :=
    fmpzMpolyRawAtCap_withDom_unpack (withDom_mono_pred (fun _ ha => ha.2)
      (by framecalc using hD14 : (WithDom (FmpzMpolyAtCap st8 qPtr Q1 alQ6) dQ6 ⋆ _) m14))
  have hQ1LenNat : (BitVec.ofNat 64 Q1.terms.length).toNat = Q1.terms.length := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hQ1scDir := mpolyScale_direct_nz hcanQ1 (show rnVal ≠ 0 by omega)
  let Q1sc := mpolyScaleSpec rnVal Q1
  have hcanQ1sc := mpolyScale_isCanonical rnVal (fun t ht => (hcanQ1.1 t ht).2)
  obtain ⟨hCan5a, hEq5a⟩ := mpolyQEvalRel_divexact_pn_pd hX3can hX3ne hrnPos hrdPos
    hcanPN hcanPD hcanQ1 hPNnv (hPDnv.trans hX3can.1.symm) (hQ1nv.trans hPNnv) hScN hScD hMul1
  -- Scale q by rn in-place: while (i < q->length && rn != BI_ONE)
  fwhile_vars (μ := fun i => Q1.terms.length - i.toNat)
    (inv := fun i mSc =>
      ∃ (stS : PoolState) (csS : List (BitVec 64)),
        i.toNat ≤ Q1.terms.length ∧ csS.length = Q1.terms.length ∧
        stS.Wf ∧ st8.Extends stS ∧
        BigIntListDenotes stS (csS.take i.toNat)
          ((Q1.terms.take i.toNat).map fun t => rnVal * t.coeff) ∧
        BigIntListDenotes stS (csS.drop i.toNat)
          ((Q1.terms.drop i.toNat).map (·.coeff)) ∧
        (cell64 qPtr cQ1 ⋆ cell64 (qPtr + 8#64) eQ1 ⋆
         cell64 (qPtr + 16#64) (BitVec.ofNat 64 Q1.terms.length) ⋆
         cell64 (qPtr + 24#64) (BitVec.ofNat 64 alQ6) ⋆
         cell64 (qPtr + 32#64) (BitVec.ofNat 64 Q1.nvars) ⋆
         array64 cQ1 (csS ++ cTailQ1) ⋆
         array (t := i32) eQ1 (mpolyEncodeExps Q1.terms ++ eTailQ1) ⋆
         FlintArenaAt arena ar6 ⋆ MemDom ar.retired ⋆
         cell64 ctx pool ⋆ cell64 (ctx + 8#64) arena ⋆ BiPool.At pool stS ⋆
         WithDom (FmpzMpolyAtCap stS xPtr X3.num alN) dN ⋆
         WithDom (FmpzMpolyAtCap stS (xPtr + 40#64) X3.den alD) dD ⋆
         WithDom (FmpzMpolyAtCap stS pn PN alPn4) dPn4 ⋆
         WithDom (FmpzMpolyAtCap stS pd PD alPd5) dPd5 ⋆ R) mSc)
  · rintro ⟨stS, csS, hiLe, hcsLen, hwfS, hExt8S, hdPre, hdPost, hmSc⟩
    have hExt5S := PoolState.Extends.trans hExt58 hExt8S
    have hExt0S := PoolState.Extends.trans hExt08 hExt8S
    have hldLQ : loadVal mSc i64 (qPtr + 16#64) = some (BitVec.ofNat 64 Q1.terms.length) :=
      loadVal_cell64 (by framecalc using hmSc)
    refine wp_join0 (fun mSc' => mSc' = mSc ∧
        (i.toNat = Q1.terms.length ∨ rnVal = 1))
      (fun _ mSc' ⟨hmEq, hDone⟩ => ?_) (fun Jsc hJsc => ?_)
    · rcases hmEq.symm with rfl; wp_unfold
      have hdenFull : BigIntListDenotes stS csS (Q1sc.terms.map (·.coeff)) := by
        dsimp only [Q1sc]; rw [hQ1scDir, List.map_map]
        rcases hDone with hiEq | hrn1
        · rw [hiEq, List.take_of_length_le (by omega), List.take_length] at hdPre
          exact hdPre
        · rw [← List.take_append_drop i.toNat csS, ← List.take_append_drop i.toNat Q1.terms,
            List.map_append]
          refine BigIntListDenotes.append hdPre ?_
          simpa [hrn1, Function.comp_def] using hdPost
      have hEncEq : mpolyEncodeExps Q1sc.terms = mpolyEncodeExps Q1.terms := by
        dsimp only [Q1sc]; rw [hQ1scDir]; unfold mpolyEncodeExps; simp [List.flatMap_map]
      have hLenEq : Q1sc.terms.length = Q1.terms.length := by
        dsimp only [Q1sc]; rw [hQ1scDir]; simp
      have hNvEq : Q1sc.nvars = Q1.nvars := by dsimp only [Q1sc]; rw [hQ1scDir]
      have hu32Sc : mpolyExpsU32 Q1sc.terms := by
        dsimp only [Q1sc]; rw [hQ1scDir]; intro u hu; simp only [List.mem_map] at hu
        rcases hu with ⟨t, ht, rfl⟩; exact hu32Q1 t ht
      have hQscPack := fmpzMpolyAtCap_withDom_pack (m := mSc) (D := dQ6)
        (p := qPtr) (cPtr := cQ1) (ePtr := eQ1) (P := Q1sc) (alloc := alQ6)
        (hs := csS) (cTail := cTailQ1) (eTail := eTailQ1)
        hcanQ1sc hu32Sc (by rw [hNvEq]; exact hnvQ1Lt) (by rw [hLenEq]; exact hcsLen)
        (by rw [hcsLen, ← hlenQ1]; exact halQ1) hltQ1 (by rw [hNvEq]; exact hetQ1)
        hdenFull (by intro k; rw [hDQ1 k, hNvEq])
        (by rw [hLenEq, hNvEq, hEncEq]; framecalc using hmSc)
      -- Compute had_room and write Q1sc -> x->num, mpolyConst nv rdVal -> x->den!
      obtain ⟨_, _, _, _, _, _, _, _, _, _, hltN_, _, _, _, _, hflNs⟩ :=
        fmpzMpolyRawAtCap_withDom_unpack (withDom_mono_pred (fun _ ha => ha.2)
          (by framecalc using hQscPack : (WithDom (FmpzMpolyAtCap stS xPtr X3.num alN) dN ⋆ _) mSc))
      obtain ⟨_, _, _, _, _, _, _, _, _, _, hltD_, _, _, _, _, hflDs⟩ :=
        fmpzMpolyRawAtCap_withDom_unpack (withDom_mono_pred (fun _ ha => ha.2)
          (by framecalc using hQscPack : (WithDom (FmpzMpolyAtCap stS (xPtr +
            40#64) X3.den alD) dD ⋆ _) mSc))
      have halNNat : (BitVec.ofNat 64 alN).toNat = alN := by
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      have halDNat : (BitVec.ofNat 64 alD).toNat = alD := by
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      have hldAlN : loadVal mSc i64 (xPtr + 24#64) = some (BitVec.ofNat 64 alN) :=
        loadVal_cell64 (by framecalc using hflNs)
      have hldAlD : loadVal mSc i64 (xPtr + 64#64) = some (BitVec.ofNat 64 alD) := by
        rw [← hp64]; exact loadVal_cell64 (by framecalc using hflDs)
      have hldLQ' : loadVal mSc i64 (qPtr + 16#64) = some (BitVec.ofNat 64 Q1sc.terms.length) := by
        rw [hLenEq]; exact hldLQ
      exact q_canon_branch5a_write_eval_wp hSet hFit hExpZero (pn := pn) (pd := pd) (PN := PN)
        (PD := PD) (alPn4 := alPn4) (alPd5 := alPd5) (alQ6 := alQ6) hwfSt hwfAr hX0nv hX0Dne hnvLt
        hX3nv hX3can hX3ne hrnPos hrdPos hdrd (hQ1nv.trans hPNnv) hQ1LenNat hLenEq hNvEq hCan5a
        hEq5a hX0NL hX0DL hX3eq hwfS hExt08 hExt8S hwf6a hExt06a hCons06a halNNat halDNat hldAlN
        hldAlD hldLQ' (by framecalc using hQscPack) hExt58 hFailNow hOkNow hRewOk
    · wp_unfold
      refine ⟨BitVec.ofNat 64 Q1.terms.length, hldLQ, ?_⟩
      fbranch hiLt hiGe
      · rw [hQ1LenNat] at hiLt
        fbranch hrnNe1 hrnEq1
        · have hldCQ : loadVal mSc i64 qPtr = some cQ1 := loadVal_cell64 (by framecalc using hmSc)
          have hldCi : loadVal mSc i64 (cQ1 + i * 8#64) = some (csS[i.toNat]'(by omega)) := by
            have h := array64_load_idx_mp (m := mSc) (a := cQ1) (xs := csS ++ cTailQ1) (i := i)
              (by rw [List.length_append, hcsLen]; omega) (by framecalc using hmSc)
            rw [List.getElem_append_left (by omega : i.toNat < csS.length)] at h; exact h
          have hdCi : BigInt.Denotes stS (csS[i.toNat]'(by omega)) (Q1.terms[i.toNat]'hiLt).coeff :=
            by
            have h := BigIntListDenotes.getElem hdPost 0 (by simp [hcsLen]; omega) (by simp; omega)
            simpa [List.getElem_drop, List.getElem_map] using h
          refine ⟨cQ1, hldCQ, csS[i.toNat]'(by omega), hldCi, ?_⟩
          refine wp_call_spec hMulOom ?_; dsimp only [vals, Arg.val]
          refine ⟨stS, (Q1.terms[i.toNat]'hiLt).coeff, rnVal, _, hwfS, hdCi,
            BigInt.Denotes.mono hExt5S hdrn,
            by framecalc using hmSc, ?_⟩
          dsimp only; intro sc stS1 mSc1 hwfS1 hExtSS1 hscRes hmSc1
          have hExt0S1 := PoolState.Extends.trans hExt0S hExtSS1
          fbranch hsc0 hscNz
          · have h0 :=
              fmpzMpolyBufAt_withDom_pack (m := mSc1) (p := qPtr) (cPtr := cQ1) (ePtr := eQ1)
              (nv := Q1.nvars) (n := Q1.terms.length) (cs := csS ++ cTailQ1)
              (es := mpolyEncodeExps Q1.terms ++ eTailQ1) (D := dQ6)
              (by simp [hcsLen]) (by simp [hcsLen]; omega) hnvQ1Lt
              (by rw [List.length_append, mpolyEncodeExps_length hlenEQ1, hetQ1,
                List.length_append, hcsLen, ← Nat.add_mul])
              (by intro k; rw [hDQ1 k, List.length_append, hcsLen,
                List.length_append, mpolyEncodeExps_length hlenEQ1, hetQ1, ← Nat.add_mul,
                show Q1.terms.length + cTailQ1.length = alQ6 by omega])
              (by
                rw [List.length_append, hcsLen,
                    show Q1.terms.length + cTailQ1.length = alQ6 by omega]
                framecalc using hmSc1)
            have h5 :=
              memDom_merge3_wd (by framecalc using h0 : (WithDom _ dQ6 ⋆
                    WithDom (FmpzMpolyAtCap stS pd PD alPd5) dPd5 ⋆
                      WithDom (FmpzMpolyAtCap stS pn PN alPn4) dPn4 ⋆ _) mSc1)
            have h6 :=
              fmpzMpolyAtCap_to_slotCap_wd
                (by framecalc using h5 : (WithDom (FmpzMpolyAtCap stS xPtr X3.num alN) dN ⋆ _) mSc1)
            have h7 :=
              fmpzMpolyAtCap_to_slotCap_wd
                (by framecalc using h6 : (WithDom (FmpzMpolyAtCap stS (xPtr +
                  40#64) X3.den alD) dD ⋆ _) mSc1)
            exact hRewFail stS1 ar6 _ alN alD mSc1 hwfS1 hExt0S1 hwf6a hExt06a hCons06a
              (by framecalc using h7)
          · have hdsc : BigInt.Denotes stS1 sc (rnVal * (Q1.terms[i.toNat]'hiLt).coeff) := by
              rw [Int.mul_comm]; exact hscRes.elim (fun h => absurd h hscNz) id
            have hldCQ1 : loadVal mSc1 i64 qPtr = some cQ1 :=
              loadVal_cell64 (by framecalc using hmSc1)
            obtain ⟨hstSc, hmSc2⟩ := array64_store_idx_mp (i := i) (v := sc)
              (by rw [List.length_append, hcsLen]; omega)
              (by framecalc using hmSc1 : (array64 cQ1 (csS ++ cTailQ1) ⋆ _) mSc1)
            rw [List.set_append_left (h := (by omega : i.toNat < csS.length))] at hmSc2
            have hi1 : (i + 1#64).toNat = i.toNat + 1 := by
              rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl,
                Nat.mod_eq_of_lt (by omega)]
            have hN' := withDom_mono_pred (fun _ ha => FmpzMpolyAtCap.mono hExtSS1 ha)
              (by framecalc using hmSc2 : (WithDom (FmpzMpolyAtCap stS xPtr X3.num alN) dN ⋆
                    _) (storeMem mSc1 i64 (cQ1 + i * 8#64) sc))
            have hD' := withDom_mono_pred (fun _ ha => FmpzMpolyAtCap.mono hExtSS1 ha)
              (by framecalc using hN' : (WithDom (FmpzMpolyAtCap stS (xPtr + 40#64) X3.den alD) dD ⋆
                    _) (storeMem mSc1 i64 (cQ1 + i * 8#64) sc))
            have hPn' := withDom_mono_pred (fun _ ha => FmpzMpolyAtCap.mono hExtSS1 ha)
              (by framecalc using hD' : (WithDom (FmpzMpolyAtCap stS pn PN alPn4) dPn4 ⋆
                    _) (storeMem mSc1 i64 (cQ1 + i * 8#64) sc))
            have hPd' := withDom_mono_pred (fun _ ha => FmpzMpolyAtCap.mono hExtSS1 ha)
              (by framecalc using hPn' : (WithDom (FmpzMpolyAtCap stS pd PD alPd5) dPd5 ⋆
                    _) (storeMem mSc1 i64 (cQ1 + i * 8#64) sc))
            refine ⟨cQ1, hldCQ1, hstSc, ?_⟩; wp_unfold
            exact hBack (i + 1#64) _ (by omega) ⟨stS1, csS.set i.toNat sc, by omega,
              by simp [hcsLen], hwfS1, PoolState.Extends.trans hExt8S hExtSS1,
              by have htake : (csS.set i.toNat sc).take i.toNat = csS.take i.toNat := by
                   apply List.ext_getElem (by simp); intro k hk _
                   simp only [List.length_take, List.length_set] at hk
                   simp [List.getElem_set_ne (by omega : i.toNat ≠ k)]
                 rw [hi1, List.take_succ_eq_append_getElem (by simp [hcsLen]; omega),
                   List.getElem_set_self, htake,
                   List.take_succ_eq_append_getElem hiLt, List.map_append,
                   List.map_cons, List.map_nil]
                 exact BigIntListDenotes.append (BigIntListDenotes.mono hExtSS1 hdPre) ⟨hdsc,
                   trivial⟩,
              by rw [hi1]
                 have hdrop : (csS.set i.toNat sc).drop (i.toNat + 1) = csS.drop (i.toNat + 1) := by
                   apply List.ext_getElem (by simp); intro k _ _
                   simp [List.getElem_set_ne (by omega : i.toNat ≠ i.toNat + 1 + k)]
                 rw [hdrop]
                 have h1 := BigIntListDenotes.mono hExtSS1 hdPost
                 rw [List.drop_eq_getElem_cons (by omega : i.toNat < csS.length),
                   List.drop_eq_getElem_cons hiLt, List.map_cons] at h1
                 exact h1.2,
              by framecalc using hPd'⟩
        · have hrn1 : rnVal = 1 :=
            (BigInt.Denotes.eq_three_iff (BigInt.Denotes.mono
              hExt5S hdrn)).mp hrnEq1
          exact hJsc mSc ⟨rfl, Or.inr hrn1⟩
      · rw [hQ1LenNat] at hiGe; exact hJsc mSc ⟨rfl, Or.inl (by omega)⟩
  · wp_unfold
    exact hJ 0#64 m14 ⟨st8, hsQ1, Nat.zero_le _, hlenQ1, hwf8,
      PoolState.Extends.refl st8, by simp [BigIntListDenotes],
      by simpa using hdenQ1, by framecalc using hflQ1⟩

private theorem q_canon_b5b_eval_mono_temps {stS stN : PoolState} {qPtr pn pd : BitVec 64}
    {Q2sc PN PD : FmpzMpoly} {alQ7 alPn4 alPd5 : Nat}
    {dQ7 dPn4 dPd5 : BitVec 64 → Prop} {R' : Mem 64 → Prop} {m : Mem 64}
    (hExt : stS.Extends stN)
    (hm : (WithDom (FmpzMpolyAtCap stS qPtr Q2sc alQ7) dQ7 ⋆
      WithDom (FmpzMpolyAtCap stS pn PN alPn4) dPn4 ⋆
      WithDom (FmpzMpolyAtCap stS pd PD alPd5) dPd5 ⋆ R') m) :
    (WithDom (FmpzMpolyAtCap stN qPtr Q2sc alQ7) dQ7 ⋆
     WithDom (FmpzMpolyAtCap stN pn PN alPn4) dPn4 ⋆
     WithDom (FmpzMpolyAtCap stN pd PD alPd5) dPd5 ⋆ R') m := by
  have h1 := withDom_mono_pred (fun _ ha => FmpzMpolyAtCap.mono hExt ha)
    (by framecalc using hm : (WithDom (FmpzMpolyAtCap stS qPtr Q2sc alQ7) dQ7 ⋆ _) m)
  have h2 := withDom_mono_pred (fun _ ha => FmpzMpolyAtCap.mono hExt ha)
    (by framecalc using h1 : (WithDom (FmpzMpolyAtCap stS pn PN alPn4) dPn4 ⋆ _) m)
  have h3 := withDom_mono_pred (fun _ ha => FmpzMpolyAtCap.mono hExt ha)
    (by framecalc using h2 : (WithDom (FmpzMpolyAtCap stS pd PD alPd5) dPd5 ⋆ _) m)
  framecalc using h3

private theorem q_canon_b5b_eval_neg_finish {X0 X3 : FmpzMpolyQ} {Q2sc : FmpzMpoly} {rnVal : Int}
    (hX0nv : X0.num.nvars = X0.den.nvars) (hX0NL : mpolyExpLenOk X0.num)
    (hX0DL : mpolyExpLenOk X0.den) (hX3can : mpolyQIsCanonical X3) (hX3eq : mpolyQEvalRel X3 X0)
    (hQ2scNv : (mpolyConst X3.num.nvars rnVal).nvars = Q2sc.nvars)
    (hcanQ2sc : mpolyIsCanonical Q2sc) (hNum2Ne : (mpolyConst X3.num.nvars rnVal).terms ≠ [])
    (hQ2scNe : Q2sc.terms ≠ [])
    (hnegLead : match Q2sc.terms with | t :: _ => t.coeff < 0 | [] => False)
    (hEq5b : mpolyQEvalRel ⟨mpolyConst X3.num.nvars rnVal, Q2sc⟩ X3) :
    let XF : FmpzMpolyQ := ⟨mpolyNeg (mpolyConst X3.num.nvars rnVal), mpolyNeg Q2sc⟩
    mpolyQIsCanonical XF ∧ mpolyQEvalRel XF X0 := by
  have hCanNeg := mpolyQIsCanonical_neg_of_neg_lead hQ2scNv
    (mpolyConst_isCanonical _ rnVal) hcanQ2sc hNum2Ne hQ2scNe hnegLead
  have hEqNeg := mpolyQEvalRel_neg_len
    (fun t ht => ((mpolyConst_isCanonical _ rnVal).1 t ht).2)
    (fun t ht => (hcanQ2sc.1 t ht).2) hQ2scNv
  have hEqAll := mpolyQEvalRel_trans_len
    (fun t ht => (hCanNeg.2.1.1 t ht).2) (fun t ht => (hCanNeg.2.2.1.1 t ht).2) hCanNeg.1
    (fun t ht => ((mpolyConst_isCanonical _ rnVal).1 t ht).2)
    hcanQ2sc hQ2scNv hQ2scNe
    (fun t ht => (hX3can.2.1.1 t ht).2) (fun t ht => (hX3can.2.2.1.1 t ht).2) hX3can.1
    hEqNeg hEq5b
  exact ⟨hCanNeg, mpolyQEvalRel_canon_step hX3can hCanNeg hX0NL hX0DL hX0nv hEqAll hX3eq⟩

private theorem q_canon_b5b_eval_absorb_temps {arena qPtr pn pd : BitVec 64}
    {ar ar7 arM : ArenaState} {stF : PoolState} {Q2sc PN PD : FmpzMpoly}
    {alQ7 alPn4 alPd5 : Nat} {dN dD dNM dDM dQ7 dPn4 dPd5 : BitVec 64 → Prop}
    {R' : Mem 64 → Prop} {m : Mem 64}
    (hwfM : arM.Wf) (hExt07a : ar.clearRetired.Extends ar7) (hExt7M : ar7.Extends arM)
    (hCons07a : ar.clearRetired.Conserves ar7 (fun _ => False)
      (fun k => dQ7 k ∨ dPd5 k ∨ dPn4 k))
    (hCons7M : ar7.Conserves arM (fun k => dN k ∨ dD k) (fun k => dNM k ∨ dDM k))
    (hm : (FlintArenaAt arena arM ⋆ MemDom ar.retired ⋆
      WithDom (FmpzMpolyAtCap stF qPtr Q2sc alQ7) dQ7 ⋆
      WithDom (FmpzMpolyAtCap stF pd PD alPd5) dPd5 ⋆
      WithDom (FmpzMpolyAtCap stF pn PN alPn4) dPn4 ⋆ R') m) :
    let arF := (arM.retire ar.retired).retire (fun k => dQ7 k ∨ dPd5 k ∨ dPn4 k)
    arF.Wf ∧ ar.Extends arF ∧
    ar.Conserves arF (fun k => dN k ∨ dD k) (fun k => dNM k ∨ dDM k) ∧
    (FlintArenaAt arena arF ⋆ R') m := by
  have h5 := memDom_merge3_wd (by framecalc using hm :
    (WithDom (FmpzMpolyAtCap stF qPtr Q2sc alQ7) dQ7 ⋆
     WithDom (FmpzMpolyAtCap stF pd PD alPd5) dPd5 ⋆
     WithDom (FmpzMpolyAtCap stF pn PN alPn4) dPn4 ⋆ _) m)
  have hA1 := arena_absorb_memDom (by framecalc using h5 :
    (FlintArenaAt arena arM ⋆ MemDom ar.retired ⋆ _) m)
  have hA2 := arena_absorb_memDom (by framecalc using hA1 :
    (FlintArenaAt arena _ ⋆ MemDom (fun k => dQ7 k ∨ dPd5 k ∨ dPn4 k) ⋆ _) m)
  have hExt0M := ArenaState.Extends.trans hExt07a hExt7M
  exact ⟨ArenaState.Wf.retire (ArenaState.Wf.retire hwfM),
    ⟨hExt0M.1, hExt0M.2.1, hExt0M.2.2.1, fun _ hr => Or.inl (Or.inr hr)⟩,
    arena_conserves_qcanon_step2 hExt07a hExt7M hwfM hCons07a hCons7M,
    by framecalc using hA2⟩

private theorem q_canon_b5b_eval_exp_zero_spec {eN8 nvBv : BitVec 64} {nv : Nat}
    {esN8 : List (BitVec 32)} {R' : Mem 64 → Prop} {m : Mem 64} {Q' : Post []} {X : XPost}
    (hnvBv : nvBv.toNat = nv) (h1e : nv ≤ esN8.length)
    (hm : (array (t := i32) eN8 esN8 ⋆ R') m)
    (hCont : ∀ m17, (array (t := i32) eN8 (List.replicate nv 0#32 ++ esN8.drop nv) ⋆ R') m17 →
      Q' () m17) :
    mpolyExpZeroSpec (eN8, nvBv, ()) m Q' X := by
  have hsp := array32_slice_focus (a := eN8) (xs := esN8) (off := 0) (len := nv) (by omega)
  simp only [Nat.zero_add, Nat.mul_zero, BitVec.add_zero, List.take_zero, List.drop_zero] at hsp
  rw [array_nil (t := i32), emp_sep] at hsp
  have hmF := hm; rw [hsp] at hmF
  refine ⟨esN8.take nv, _, by rw [List.length_take_of_le h1e, hnvBv], by framecalc using hmF, ?_⟩
  intro m17 hm17
  have hrep := array32_slice_repack (a := eN8) (xs := esN8)
    (ys := List.replicate nv 0#32) (off := 0) (len := nv) (by omega) (by simp)
  simp only [Nat.zero_add, Nat.mul_zero, BitVec.add_zero, List.take_zero, List.nil_append] at hrep
  rw [array_nil (t := i32), emp_sep] at hrep
  exact hCont m17 (by rw [← hrep]; rw [hnvBv] at hm17; framecalc using hm17)

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 2048 in
private theorem q_canon_branch5b_write_eval_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    (hFit : Γ.Has "fmpz_mpoly_fit_length" fmpzMpolyFitLengthSpec)
    (hExpZero : Γ.Has "mpoly_exp_zero" mpolyExpZeroSpec)
    (hSet : Γ.Has "fmpz_mpoly_set" fmpzMpolySetSpec)
    (hIsNeg : Γ.Has "bi_is_neg" biIsNegSpec)
    (hNeg : Γ.Has "fmpz_mpoly_neg" fmpzMpolyNegSpec)
    {ctx pool arena xPtr pn pd qPtr rn : Val i64}
    {st st5 st9 stS : PoolState} {ar ar7 : ArenaState}
    {X0 X3 : FmpzMpolyQ} {PN PD Q2 : FmpzMpoly}
    {rnVal rdVal : Int} {alN alD alPn4 alPd5 alQ7 : Nat}
    {dN dD dPn4 dPd5 dQ7 : BitVec 64 → Prop} {R : Mem 64 → Prop} {mSc : Mem 64}
    (_hwfSt : st.Wf) (_hwfAr : ar.Wf) (hX0nv : X0.num.nvars = X0.den.nvars)
    (_hX0Dne : X0.den.terms ≠ []) (hnvLt : X0.num.nvars < 2 ^ 64)
    (hX3nv : X3.num.nvars = X0.num.nvars) (hX3can : mpolyQIsCanonical X3)
    (_hX3ne : X3.num.terms ≠ []) (hrnPos : 0 < rnVal) (_hrdPos : 0 < rdVal)
    (hdrn : BigInt.Denotes st5 rn rnVal) (hQ2nv : Q2.nvars = PD.nvars) (hPDnv :
      PD.nvars = X3.den.nvars)
    (hQ2LenNat : (BitVec.ofNat 64 Q2.terms.length).toNat = Q2.terms.length)
    (hLenEq : (mpolyScaleSpec rdVal Q2).terms.length = Q2.terms.length)
    (hNvEq : (mpolyScaleSpec rdVal Q2).nvars = Q2.nvars)
    (hcanQ2sc : mpolyIsCanonical (mpolyScaleSpec rdVal Q2))
    (hQ2scNe : (mpolyScaleSpec rdVal Q2).terms ≠ [])
    (hNum2Ne : (mpolyConst X3.num.nvars rnVal).terms ≠ [])
    (hEq5b : mpolyQEvalRel ⟨mpolyConst X3.num.nvars rnVal, mpolyScaleSpec rdVal Q2⟩ X3)
    (hX0NL : mpolyExpLenOk X0.num) (hX0DL : mpolyExpLenOk X0.den) (hX3eq : mpolyQEvalRel X3 X0)
    (hwfS : stS.Wf) (hExt09 : st.Extends st9) (hExt9S : st9.Extends stS)
    (hwf7a : ar7.Wf) (hExt07a : ar.clearRetired.Extends ar7)
    (hCons07a : ar.clearRetired.Conserves ar7 (fun _ => False) (fun k => dQ7 k ∨ dPd5 k ∨ dPn4 k))
    (halNNat : (BitVec.ofNat 64 alN).toNat = alN)
    (halDNat : (BitVec.ofNat 64 alD).toNat = alD)
    (hldAlN : loadVal mSc i64 (xPtr + 24#64) = some (BitVec.ofNat 64 alN))
    (hldAlD : loadVal mSc i64 (xPtr + 64#64) = some (BitVec.ofNat 64 alD))
    (hldLQ' : loadVal mSc i64 (qPtr + 16#64) =
      some (BitVec.ofNat 64 (mpolyScaleSpec rdVal Q2).terms.length))
    (hQscPack : (WithDom (FmpzMpolyAtCap stS qPtr (mpolyScaleSpec rdVal Q2) alQ7) dQ7 ⋆
      (FlintArenaAt arena ar7 ⋆ MemDom ar.retired ⋆
       cell64 ctx pool ⋆ cell64 (ctx + 8#64) arena ⋆ BiPool.At pool stS ⋆
       WithDom (FmpzMpolyAtCap stS xPtr X3.num alN) dN ⋆
       WithDom (FmpzMpolyAtCap stS (xPtr + 40#64) X3.den alD) dD ⋆
       WithDom (FmpzMpolyAtCap stS pn PN alPn4) dPn4 ⋆
       WithDom (FmpzMpolyAtCap stS pd PD alPd5) dPd5 ⋆ R)) mSc)
    (hExt59 : st5.Extends st9)
    (hFailNow : ∀ (stF : PoolState) (arF : ArenaState) (alNF alDF : Nat)
      (dNF dDF : BitVec 64 → Prop) (mF : Mem 64),
      stF.Wf → st.Extends stF → arF.Wf → ar.Extends arF →
      ar.Conserves arF (fun k => dN k ∨ dD k) (fun k => dNF k ∨ dDF k) →
      (cell64 ctx pool ⋆ cell64 (ctx + 8#64) arena ⋆ BiPool.At pool stF ⋆ FlintArenaAt arena arF ⋆
       WithDom (FmpzMpolySlotCap xPtr alNF) dNF ⋆
       WithDom (FmpzMpolySlotCap (xPtr + 40#64) alDF) dDF ⋆ R) mF → Q (0#64, ()) mF)
    (hOkNow : ∀ (stF : PoolState) (arF : ArenaState) (XF : FmpzMpolyQ) (alNF alDF : Nat)
      (dNF dDF : BitVec 64 → Prop) (mF : Mem 64),
      stF.Wf → st.Extends stF → arF.Wf → ar.Extends arF →
      mpolyQIsCanonical XF → mpolyQEvalRel XF X0 →
      ar.Conserves arF (fun k => dN k ∨ dD k) (fun k => dNF k ∨ dDF k) →
      (cell64 ctx pool ⋆ cell64 (ctx + 8#64) arena ⋆ BiPool.At pool stF ⋆ FlintArenaAt arena arF ⋆
       WithDom (FmpzMpolyAtCap stF xPtr XF.num alNF) dNF ⋆
       WithDom (FmpzMpolyAtCap stF (xPtr + 40#64) XF.den alDF) dDF ⋆ R) mF → Q (1#64, ()) mF)
    (hRewOk : ∀ (stF : PoolState) (arF' : ArenaState) (dDead : BitVec 64 → Prop)
      (XF : FmpzMpolyQ) (mF : Mem 64),
      stF.Wf → st.Extends stF → arF'.Wf → ar.clearRetired.Extends arF' →
      mpolyQIsCanonical XF → mpolyQEvalRel XF X0 →
      ar.clearRetired.Conserves arF' (fun _ => False) dDead →
      (FlintArenaAt arena arF' ⋆ MemDom dDead ⋆ MemDom ar.retired ⋆
       cell64 ctx pool ⋆ cell64 (ctx + 8#64) arena ⋆ BiPool.At pool stF ⋆
       WithDom (FmpzMpolyAtCap stF xPtr XF.num alN) dN ⋆
       WithDom (FmpzMpolyAtCap stF (xPtr + 40#64) XF.den alD) dD ⋆ R) mF →
      storeOk mF i64 (arena + 8#64) ∧
      Q (1#64, ()) (storeMem mF i64 (arena + 8#64) (BitVec.ofNat 64 ar.top))) :
    wp Γ Q X (qcBranch5bWriteExpr ctx xPtr arena pool (BitVec.ofNat 64 X0.num.nvars) rn
      (BitVec.ofNat 64 ar.top) qPtr) mSc := by
  let Q2sc := mpolyScaleSpec rdVal Q2
  have hnvNat : (BitVec.ofNat 64 X0.num.nvars).toNat = X0.num.nvars := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hnvLt]
  have hp48 : xPtr + 40#64 + 8#64 = xPtr + 48#64 := by rw [BitVec.add_assoc]; rfl
  have hp56 : xPtr + 40#64 + 16#64 = xPtr + 56#64 := by rw [BitVec.add_assoc]; rfl
  have hp64 : xPtr + 40#64 + 24#64 = xPtr + 64#64 := by rw [BitVec.add_assoc]; rfl
  have hExt0S := PoolState.Extends.trans hExt09 hExt9S
  have hExt5S := PoolState.Extends.trans hExt59 hExt9S
  dsimp only [qcBranch5bWriteExpr, qcBranch5bExpr, qcAtDiv1, qcPhase45Expr, qcAfterPhase2,
    qcEThen, qcEElse, qcEGrp0Body, qcEGrp0Entry, qcEGrp1Body, qcEGrp2Body, qcECall64,
    qcELoad64, qcELet0, fmpz_mpoly_q_canonicalise, fmpz_mpoly_q_canonicalise_body, Blocks.get]
  fjoin_vars (inv := fun hadRoom mR =>
    mR = mSc ∧ (hadRoom = 0#64 ∨ hadRoom = 1#64) ∧
    (hadRoom = 1#64 → 1 ≤ alN ∧ Q2sc.terms.length ≤ alD))
  · rintro ⟨hmREq, hhr01, hhr1⟩; rcases hmREq.symm with rfl
    -- Fit num to 1, write rn, set den = q, negate both if den lead < 0!
    obtain ⟨csN, esN, hcsNLen, hmBufN⟩ := fmpzMpolyAtCap_withDom_to_bufAt
      (by framecalc using hQscPack : (WithDom (FmpzMpolyAtCap stS xPtr X3.num alN) dN ⋆ _) mSc)
    refine wp_call_spec hFit ?_; dsimp only [vals, Arg.val]
    refine fmpzMpolyFitLengthSpec_merge hwf7a
      (by framecalc using hmBufN :
        (FlintArenaAt arena ar7 ⋆
         WithDom (FmpzMpolyBufAt xPtr X3.num.nvars X3.num.terms.length csN esN) dN ⋆ _) mSc)
      fun ok1 ar8 csN8 esN8 dN8 m16 _ hwf8a hExt78a hCons78a hNoR1 hCase => ?_
    dsimp only
    fjoin_vars (inv := fun okMid mMid =>
      ∃ (arM : ArenaState) (alNM alDM : Nat) (dNM dDM : BitVec 64 → Prop),
        (okMid = 0#64 ∨ okMid = 1#64) ∧ arM.Wf ∧ ar7.Extends arM ∧
        ar7.Conserves arM (fun k => dN k ∨ dD k) (fun k => dNM k ∨ dDM k) ∧
        (hadRoom = 1#64 → okMid = 1#64 ∧ arM = ar7 ∧ dNM = dN ∧ dDM = dD ∧ alNM = alN ∧
          alDM = alD) ∧
        (okMid = 1#64 →
          (FlintArenaAt arena arM ⋆ MemDom ar.retired ⋆
           cell64 ctx pool ⋆ cell64 (ctx + 8#64) arena ⋆ BiPool.At pool stS ⋆
           WithDom (FmpzMpolyAtCap stS xPtr (mpolyConst X3.num.nvars rnVal) alNM) dNM ⋆
           WithDom (FmpzMpolyAtCap stS (xPtr + 40#64) Q2sc alDM) dDM ⋆
           WithDom (FmpzMpolyAtCap stS qPtr Q2sc alQ7) dQ7 ⋆
           WithDom (FmpzMpolyAtCap stS pn PN alPn4) dPn4 ⋆
           WithDom (FmpzMpolyAtCap stS pd PD alPd5) dPd5 ⋆ R) mMid) ∧
        (okMid = 0#64 →
          (FlintArenaAt arena arM ⋆ MemDom ar.retired ⋆
           cell64 ctx pool ⋆ cell64 (ctx + 8#64) arena ⋆ BiPool.At pool stS ⋆
           WithDom (FmpzMpolySlotCap xPtr alNM) dNM ⋆
           WithDom (FmpzMpolySlotCap (xPtr + 40#64) alDM) dDM ⋆
           WithDom (FmpzMpolyAtCap stS qPtr Q2sc alQ7) dQ7 ⋆
           WithDom (FmpzMpolyAtCap stS pn PN alPn4) dPn4 ⋆
           WithDom (FmpzMpolyAtCap stS pd PD alPd5) dPd5 ⋆ R) mMid))
    · rintro ⟨arM, alNM, alDM, dNM, dDM, hokM01, hwfM, hExt7M, hCons7M, hHrM, hOkM, hFailM⟩
      -- `if (ok != 0 && bi_is_neg(pool, x->den.coeffs[0]) != 0) neg both`
      fjoin_vars (inv := fun okFinal mFin =>
        ∃ (stF : PoolState) (XF : FmpzMpolyQ),
          (okFinal = 0#64 ∨ okFinal = 1#64) ∧ stF.Wf ∧ st.Extends stF ∧
          (okFinal = 1#64 → mpolyQIsCanonical XF ∧ mpolyQEvalRel XF X0 ∧
            (FlintArenaAt arena arM ⋆ MemDom ar.retired ⋆
             cell64 ctx pool ⋆ cell64 (ctx + 8#64) arena ⋆ BiPool.At pool stF ⋆
             WithDom (FmpzMpolyAtCap stF xPtr XF.num alNM) dNM ⋆
             WithDom (FmpzMpolyAtCap stF (xPtr + 40#64) XF.den alDM) dDM ⋆
             WithDom (FmpzMpolyAtCap stF qPtr Q2sc alQ7) dQ7 ⋆
             WithDom (FmpzMpolyAtCap stF pn PN alPn4) dPn4 ⋆
             WithDom (FmpzMpolyAtCap stF pd PD alPd5) dPd5 ⋆ R) mFin) ∧
          (okFinal = 0#64 →
            (FlintArenaAt arena arM ⋆ MemDom ar.retired ⋆
             cell64 ctx pool ⋆ cell64 (ctx + 8#64) arena ⋆ BiPool.At pool stF ⋆
             WithDom (FmpzMpolySlotCap xPtr alNM) dNM ⋆
             WithDom (FmpzMpolySlotCap (xPtr + 40#64) alDM) dDM ⋆
             WithDom (FmpzMpolyAtCap stF qPtr Q2sc alQ7) dQ7 ⋆
             WithDom (FmpzMpolyAtCap stF pn PN alPn4) dPn4 ⋆
             WithDom (FmpzMpolyAtCap stF pd PD alPd5) dPd5 ⋆ R) mFin))
      · rintro ⟨stF, XF, hokF01, hwfF, hExt0F, hOkF, hFailF⟩
        refine wp_join0 (fun mRet => Q (okFinal, ()) mRet)
          (fun _ _ h => by wp_unfold; exact h)
          (fun Jret hJret => ?_)
        fbranch hokNz hokZ
        · have hok1 : okFinal = 1#64 := hokF01.elim (fun h => absurd h hokNz) id
          subst hok1
          obtain ⟨hCanF, hEqF, hmF⟩ := hOkF rfl
          fbranch hhrNz hhrZ
          · have hhrEq1 : hadRoom = 1#64 := hhr01.elim (fun h => absurd h hhrNz) id
            obtain ⟨_, harMEq, hdNMEq, hdDMEq, halNMEq, halDMEq⟩ := hHrM hhrEq1
            subst arM; subst dNM; subst dDM; subst alNM; subst alDM
            have h5 :=
              memDom_merge3_wd
                (by framecalc using hmF : (WithDom (FmpzMpolyAtCap stF qPtr Q2sc alQ7) dQ7 ⋆
                      WithDom (FmpzMpolyAtCap stF pd PD alPd5) dPd5 ⋆
                        WithDom (FmpzMpolyAtCap stF pn PN alPn4) dPn4 ⋆ _) mFin)
            obtain ⟨hstTop,
                  hQOk⟩ :=
                    hRewOk stF ar7 _ XF mFin hwfF hExt0F hwf7a hExt07a hCanF hEqF hCons07a
                      (by framecalc using h5)
            exact ⟨hstTop, hJret _ hQOk⟩
          · obtain ⟨hwfAb, hExtAb, hConsAb, hA2⟩ := q_canon_b5b_eval_absorb_temps (m := mFin)
              (qPtr := qPtr) (pn := pn) (pd := pd) (stF := stF) (Q2sc := Q2sc) (PN := PN)
              (PD := PD) (alQ7 := alQ7) (alPn4 := alPn4) (alPd5 := alPd5) hwfM hExt07a hExt7M
              hCons07a hCons7M (by framecalc using hmF)
            exact hJret mFin (hOkNow stF _ XF alNM alDM dNM dDM mFin hwfF hExt0F hwfAb hExtAb
              hCanF hEqF hConsAb (by framecalc using hA2))
        · subst hokZ
          have hmF := hFailF rfl
          obtain ⟨hwfAb, hExtAb, hConsAb, hA2⟩ := q_canon_b5b_eval_absorb_temps (m := mFin)
            (qPtr := qPtr) (pn := pn) (pd := pd) (stF := stF) (Q2sc := Q2sc) (PN := PN)
            (PD := PD) (alQ7 := alQ7) (alPn4 := alPn4) (alPd5 := alPd5) hwfM hExt07a hExt7M
            hCons07a hCons7M (by framecalc using hmF)
          exact hJret mFin (hFailNow stF _ alNM alDM dNM dDM mFin hwfF hExt0F hwfAb hExtAb
            hConsAb (by framecalc using hA2))
      · -- Evaluate `if (ok != 0 && bi_is_neg(pool, x->den.coeffs[0]) != 0)`
        have hJOut := hJ
        fbranch hokMNz hokMZ
        · have hokM1 : okMid = 1#64 := hokM01.elim (fun h => absurd h hokMNz) id
          subst hokM1
          have hmM := hOkM rfl
          rcases hQ2H : Q2sc.terms with _ | ⟨q20, q2Rest⟩
          · exact absurd hQ2H hQ2scNe
          obtain ⟨cQ2m, _, hsQ2m, cTailQ2m, _, _, _, _, hlenQ2m, _, _, _, _, hdenQ2m, _, hflQ2m⟩ :=
            fmpzMpolyRawAtCap_withDom_unpack (withDom_mono_pred (fun _ ha => ha.2)
              (by framecalc using hmM : (WithDom (FmpzMpolyAtCap stS (xPtr + 40#64) Q2sc alDM) dDM ⋆
                    _) mMid))
          have hldCDm : loadVal mMid i64 (xPtr + 40#64) = some cQ2m :=
            loadVal_cell64 (by framecalc using hflQ2m)
          have hldC0m : loadVal mMid i64 (cQ2m + 0#64 * 8#64) =
            some (hsQ2m[0]'(by rw [hlenQ2m, hQ2H]; simp)) := by
            have h :=
              array64_load_idx_mp (m := mMid) (a := cQ2m) (xs := hsQ2m ++ cTailQ2m) (i := 0#64)
              (by rw [List.length_append, hlenQ2m, hQ2H]; simp; omega) (by framecalc using hflQ2m)
            simp only [BitVec.toNat_ofNat, Nat.zero_mod,
              List.getElem_append_left
                (by rw [hlenQ2m, hQ2H]; simp : 0 < hsQ2m.length)] at h; exact h
          have hdC0m : BigInt.Denotes stS (hsQ2m[0]'(by rw [hlenQ2m, hQ2H]; simp)) q20.coeff := by
            have h :=
              BigIntListDenotes.getElem hdenQ2m 0 (by rw [hlenQ2m, hQ2H]; simp) (by simp [hQ2H])
            simpa [hQ2H, List.getElem_map] using h
          refine ⟨cQ2m, hldCDm, hsQ2m[0]'(by rw [hlenQ2m, hQ2H]; simp), hldC0m, ?_⟩
          refine wp_call_spec hIsNeg ?_; dsimp only [vals, Arg.val]
          refine ⟨stS, q20.coeff, _, hwfS, hdC0m, by framecalc using hmM, ?_⟩
          have hQ2scNv : (mpolyConst X3.num.nvars rnVal).nvars = Q2sc.nvars := by
            rw [mpolyConst_nvars, hNvEq, hQ2nv, hPDnv]; exact hX3can.1
          by_cases hnegQ : q20.coeff < 0
          · simp only [hnegQ, ↓reduceIte]
            wp_unfold
            refine ⟨fun _ => ?_, fun h => absurd h (by decide)⟩
            -- Inner group for `if (neg(num)==0 || neg(den)==0) { ok = 0; }`
            fjoin_vars (inv := fun okNeg mNeg =>
              ∃ (stF : PoolState) (XF : FmpzMpolyQ),
                (okNeg = 0#64 ∨ okNeg = 1#64) ∧ stF.Wf ∧ st.Extends stF ∧
                (okNeg = 1#64 → mpolyQIsCanonical XF ∧ mpolyQEvalRel XF X0 ∧
                  (FlintArenaAt arena arM ⋆ MemDom ar.retired ⋆
                   cell64 ctx pool ⋆ cell64 (ctx + 8#64) arena ⋆ BiPool.At pool stF ⋆
                   WithDom (FmpzMpolyAtCap stF xPtr XF.num alNM) dNM ⋆
                   WithDom (FmpzMpolyAtCap stF (xPtr + 40#64) XF.den alDM) dDM ⋆
                   WithDom (FmpzMpolyAtCap stF qPtr Q2sc alQ7) dQ7 ⋆
                   WithDom (FmpzMpolyAtCap stF pn PN alPn4) dPn4 ⋆
                   WithDom (FmpzMpolyAtCap stF pd PD alPd5) dPd5 ⋆ R) mNeg) ∧
                (okNeg = 0#64 →
                  (FlintArenaAt arena arM ⋆ MemDom ar.retired ⋆
                   cell64 ctx pool ⋆ cell64 (ctx + 8#64) arena ⋆ BiPool.At pool stF ⋆
                   WithDom (FmpzMpolySlotCap xPtr alNM) dNM ⋆
                   WithDom (FmpzMpolySlotCap (xPtr + 40#64) alDM) dDM ⋆
                   WithDom (FmpzMpolyAtCap stF qPtr Q2sc alQ7) dQ7 ⋆
                   WithDom (FmpzMpolyAtCap stF pn PN alPn4) dPn4 ⋆
                   WithDom (FmpzMpolyAtCap stF pd PD alPd5) dPd5 ⋆ R) mNeg))
            · intro hNegInv; wp_unfold; exact hJOut okNeg mNeg hNegInv
            · have hCtxM := mpolyCtxPtrs_pack (m := mMid) (by framecalc using hmM)
              have hPreN := fmpzMpolyUnaryCapPre_self_q (by framecalc using hCtxM :
                (WithDom (FmpzMpolyAtCap stS xPtr (mpolyConst X3.num.nvars rnVal) alNM) dNM ⋆
                  _) mMid)
              refine wp_call_spec hNeg ?_; dsimp only [vals, Arg.val]
              refine ⟨pool, arena, stS, arM, mpolyConst X3.num.nvars rnVal,
                (mpolyConst X3.num.nvars rnVal).nvars, alNM, alNM, dNM, dNM, _,
                hwfS, hwfM, by framecalc using hPreN, ?_⟩
              dsimp only; intro rcN1 stN1 arN1 alN1 dN1 mN1 _ hwfN1 hExtSN1 _ _ _ hNoRN1
              have ⟨harN1, hdN1, halN1⟩ := hNoRN1 (Or.inl rfl)
              subst arN1; subst dN1; subst alN1
              have hExt0N1 := PoolState.Extends.trans hExt0S hExtSN1
              refine ⟨fun h1 hmN1 => ?_, fun h0 hmN1 => ?_⟩
              · subst h1; wp_unfold; refine ⟨fun h => absurd h (by decide), fun _ => ?_⟩
                have hmN1a := fmpzMpolyUnaryCapPost_self_q (m := mN1) (by framecalc using hmN1)
                have hDN1 := withDom_mono_pred (fun _ ha => FmpzMpolyAtCap.mono hExtSN1 ha)
                  (by framecalc using hmN1a : (WithDom (FmpzMpolyAtCap stS (xPtr +
                    40#64) Q2sc alDM) dDM ⋆ _) mN1)
                have hPreD := fmpzMpolyUnaryCapPre_self_q (by framecalc using hDN1 :
                  (WithDom (FmpzMpolyAtCap stN1 (xPtr + 40#64) Q2sc alDM) dDM ⋆ _) mN1)
                refine wp_call_spec hNeg ?_; dsimp only [vals, Arg.val, lift2]
                refine ⟨pool, arena, stN1, arM, Q2sc, Q2sc.nvars, alDM, alDM, dDM, dDM, _,
                  hwfN1, hwfM, by framecalc using hPreD, ?_⟩
                dsimp only; intro rcN2 stN2 arN2 alD2 dD2 mN2 _ hwfN2 hExtN12 _ _ _ hNoRN2
                have ⟨harN2, hdD2, halD2⟩ := hNoRN2 (Or.inl rfl)
                subst arN2; subst dD2; subst alD2
                have hExt0N2 := PoolState.Extends.trans hExt0N1 hExtN12
                have hExtSN2 := PoolState.Extends.trans hExtSN1 hExtN12
                refine ⟨fun h1 hmN2 => ?_, fun h0 hmN2 => ?_⟩
                · subst h1; wp_unfold; refine ⟨fun h => absurd h (by decide), fun _ => ?_⟩
                  have hmN2p := fmpzMpolyUnaryCapPost_self_q (m := mN2) (by framecalc using hmN2)
                  have hmN2a :=
                    mpolyCtxPtrs_unpack
                      (by framecalc using hmN2p : (MpolyCtxPtrs ctx pool arena stN2 arM ⋆ _) mN2)
                  have hN' := withDom_mono_pred (fun _ ha => FmpzMpolyAtCap.mono hExtN12 ha)
                    (by framecalc using hmN2a : (WithDom (FmpzMpolyAtCap stN1 xPtr _ alNM) dNM ⋆
                          _) mN2)
                  have hPd' :=
              q_canon_b5b_eval_mono_temps (m := mN2) hExtSN2 (by framecalc using hN')
                  have ⟨hCanNeg, hEqFin⟩ := q_canon_b5b_eval_neg_finish (Q2sc := Q2sc) hX0nv
                    hX0NL hX0DL hX3can hX3eq hQ2scNv hcanQ2sc hNum2Ne hQ2scNe
                    (by rw [hQ2H]; exact hnegQ) hEq5b
                  exact hJ 1#64 mN2 ⟨stN2,
                        ⟨mpolyNeg (mpolyConst X3.num.nvars rnVal), mpolyNeg Q2sc⟩,
                    Or.inr rfl, hwfN2, hExt0N2, fun _ => ⟨hCanNeg, hEqFin, by framecalc using hPd'⟩,
                    fun h => absurd h (by decide)⟩
                · subst h0; wp_unfold; refine ⟨fun _ => ?_, fun h => absurd rfl h⟩
                  have hmN2p := fmpzMpolyUnaryCapFail_self_q (m := mN2) (by framecalc using hmN2)
                  have hmN2a :=
                    mpolyCtxPtrs_unpack
                      (by framecalc using hmN2p : (MpolyCtxPtrs ctx pool arena stN2 arM ⋆ _) mN2)
                  have hN' :=
                    fmpzMpolyAtCap_to_slotCap_wd
                      (by framecalc using hmN2a : (WithDom (FmpzMpolyAtCap stN1 xPtr _ alNM) dNM ⋆
                            _) mN2)
                  have hPd' :=
              q_canon_b5b_eval_mono_temps (m := mN2) hExtSN2 (by framecalc using hN')
                  exact hJ 0#64 mN2 ⟨stN2, X3, Or.inl rfl, hwfN2, hExt0N2,
                    fun h => absurd h (by decide), fun _ => by framecalc using hPd'⟩
              · subst h0; wp_unfold; refine ⟨fun _ => ?_, fun h => absurd rfl h⟩
                have hmN1p := fmpzMpolyUnaryCapFail_self_q (m := mN1) (by framecalc using hmN1)
                have hmN1a :=
                  mpolyCtxPtrs_unpack
                    (by framecalc using hmN1p : (MpolyCtxPtrs ctx pool arena stN1 arM ⋆ _) mN1)
                have hD' :=
                  fmpzMpolyAtCap_to_slotCap_wd
                    (by framecalc using hmN1a : (WithDom (FmpzMpolyAtCap stS (xPtr +
                      40#64) Q2sc alDM) dDM ⋆ _) mN1)
                have hPd' := q_canon_b5b_eval_mono_temps (m := mN1) hExtSN1 (by framecalc using hD')
                exact hJ 0#64 mN1 ⟨stN1, X3, Or.inl rfl, hwfN1, hExt0N1,
                  fun h => absurd h (by decide), fun _ => by framecalc using hPd'⟩
          · simp only [hnegQ, ↓reduceIte]
            wp_unfold
            refine ⟨fun h => absurd rfl h, fun _ => ?_⟩
            have hposQ : 0 < q20.coeff := by
              have hnz :=
                (hcanQ2sc.1 q20
                  (by change q20 ∈ Q2sc.terms; rw [hQ2H]; exact List.mem_cons_self ..)).1; omega
            have hCanPos := mpolyQIsCanonical_of_pos_lead hQ2scNv
              (mpolyConst_isCanonical _ rnVal) hcanQ2sc hNum2Ne hQ2scNe
              (by rw [hQ2H]; exact hposQ)
            exact hJOut 1#64 mMid ⟨stS, ⟨mpolyConst X3.num.nvars rnVal, Q2sc⟩, Or.inr rfl, hwfS,
                  hExt0S,
              fun _ => ⟨hCanPos,
                    mpolyQEvalRel_canon_step hX3can hCanPos hX0NL hX0DL hX0nv hEq5b hX3eq, hmM⟩,
              fun h => absurd h (by decide)⟩
        · subst hokMZ
          exact hJOut 0#64 mMid ⟨stS, X3, Or.inl rfl, hwfS, hExt0S,
            fun h => absurd h (by decide), fun _ => hFailM rfl⟩
    · -- Body after `fmpz_mpoly_fit_length(arena, &x->num, 1)`
      have hConsN : ar7.Conserves ar8 (fun k => dN k ∨ dD k) (fun k => dN8 k ∨ dD k) :=
        arena_conserves_pair_left hCons78a
      rcases hCase with ⟨rfl, _, h1le, _, _, hm16⟩ | ⟨rfl, hdEq, hm16⟩
      · wp_unfold; refine ⟨fun _ => ?_, fun h => absurd h (by decide)⟩
        obtain ⟨cN8, eN8, _, hcs8Lt, hnv8Lt, hes8Len, _, hDN8, hflN8⟩ :=
          fmpzMpolyBufAt_withDom_unpack (by framecalc using hm16 :
            (WithDom (FmpzMpolyBufAt xPtr X3.num.nvars X3.num.terms.length csN8 esN8) dN8 ⋆ _) m16)
        have hldCN8 : loadVal m16 i64 xPtr = some cN8 := loadVal_cell64 (by framecalc using hflN8)
        have h1CsN : 1 ≤ csN8.length := by simpa using h1le
        obtain ⟨hstRn, hm16a⟩ := array64_store_idx_mp (i := 0#64) (v := rn)
          (by simp; omega)
          (by framecalc using hflN8 : (array64 cN8 csN8 ⋆ _) m16)
        simp only [BitVec.toNat_ofNat, Nat.zero_mod] at hm16a
        refine ⟨cN8, hldCN8, hstRn, ?_⟩
        refine wp_join0 (fun m17 =>
            (cell64 xPtr cN8 ⋆ cell64 (xPtr + 8#64) eN8 ⋆
             cell64 (xPtr + 16#64) (BitVec.ofNat 64 X3.num.terms.length) ⋆
             cell64 (xPtr + 24#64) (BitVec.ofNat 64 csN8.length) ⋆
             cell64 (xPtr + 32#64) (BitVec.ofNat 64 X3.num.nvars) ⋆
             array64 cN8 (csN8.set 0 rn) ⋆
             array (t := i32) eN8 (List.replicate X3.num.nvars 0#32 ++ esN8.drop X3.num.nvars) ⋆
             FlintArenaAt arena ar8 ⋆ MemDom ar.retired ⋆
             cell64 ctx pool ⋆ cell64 (ctx + 8#64) arena ⋆ BiPool.At pool stS ⋆
             WithDom (FmpzMpolyAtCap stS (xPtr + 40#64) X3.den alD) dD ⋆
             WithDom (FmpzMpolyAtCap stS qPtr Q2sc alQ7) dQ7 ⋆
             WithDom (FmpzMpolyAtCap stS pn PN alPn4) dPn4 ⋆
             WithDom (FmpzMpolyAtCap stS pd PD alPd5) dPd5 ⋆ R) m17)
          (fun _ m17 hm17 => by
            wp_unfold
            obtain ⟨hstL1, hm18⟩ := store_cell64 (m := m17) 1#64
              (by framecalc using hm17 : (cell64 (xPtr + 16#64) _ ⋆ _) m17)
            have hpackN := fmpzMpolyBufAt_write_const1 (st := stS) (p := xPtr) (dP := dN8)
              (m := storeMem m17 i64 (xPtr + 16#64) 1#64)
              (val := rnVal) (show rnVal ≠ 0 by omega)
              (BigInt.Denotes.mono hExt5S hdrn)
              (by simpa using h1le) hnv8Lt hcs8Lt hes8Len
              (by intro k; rw [hDN8 k, hes8Len]) (by framecalc using hm18)
            have hNeDQ : xPtr + 40#64 ≠ qPtr :=
              fmpzMpolyAtCap_withDom_disj_ne (m :=
                    storeMem m17 i64 (xPtr + 16#64) 1#64) (by framecalc using hpackN)
            have hDSl := withDom_mono_pred (fun _ ha => fmpzMpolyAtCap_to_slotCapNv ha)
              (by framecalc using hpackN : (WithDom (FmpzMpolyAtCap stS (xPtr +
                40#64) X3.den alD) dD ⋆ _) (storeMem m17 i64 (xPtr + 16#64) 1#64))
            have hPreSetD := fmpzMpolyUnaryCapPre_disj_q hNeDQ (by framecalc using hDSl :
              (WithDom (FmpzMpolySlotCapNv (xPtr + 40#64) X3.den.nvars alD) dD ⋆
               WithDom (FmpzMpolyAtCap stS qPtr Q2sc alQ7) dQ7 ⋆
                 _) (storeMem m17 i64 (xPtr + 16#64) 1#64))
            refine ⟨hstL1, ?_⟩
            refine wp_call_spec hSet ?_; dsimp only [vals, Arg.val, lift2]
            refine ⟨stS, ar8, Q2sc, X3.den.nvars, alD, alQ7, dD, dQ7, _, hwfS, hwf8a,
              by framecalc using hPreSetD, ?_⟩
            dsimp only; intro ok2 ar9 alD9 dD9 m19 hok2 hwf9a hExt89a hCons89a hNoR2
            have hExt79a := ArenaState.Extends.trans hExt78a hExt89a
            have hConsND : ar7.Conserves ar9 (fun k => dN k ∨ dD k) (fun k => dN8 k ∨ dD9 k) :=
              arena_conserves_trans_dom hExt78a hExt89a hwf9a hConsN
                (arena_conserves_pair_right hCons89a)
            have hNeDQ' : xPtr + 40 ≠ qPtr := hNeDQ
            refine ⟨fun h1 hm19 => ?_, fun h0 hm19 => ?_⟩
            · subst h1; wp_unfold;
              have hm19a := fmpzMpolyUnaryCapPost_disj_q (m := m19) hNeDQ' (by framecalc using hm19)
              exact hJ 1#64 m19 ⟨ar9, csN8.length, alD9, dN8, dD9, Or.inr rfl,
                hwf9a, hExt79a, hConsND, fun hhr => by
                  have ⟨hNroom, hDroom⟩ := hhr1 hhr
                  have ⟨_, har8Eq, hdN8Eq, hcsEq, _⟩ := hNoR1 (by rw [hcsNLen]; simpa using hNroom)
                  subst ar8; subst dN8; subst csN8
                  have ⟨_, har9Eq, hdD9Eq,
                        halD9Eq⟩ := hNoR2 (Or.inr ⟨by rw [hNvEq, hQ2nv, hPDnv], hDroom⟩)
                  subst ar9; subst dD9; subst alD9
                  exact ⟨rfl, rfl, rfl, rfl, hcsNLen, rfl⟩,
                fun _ => by framecalc using hm19a, fun h => absurd h (by decide)⟩
            · subst h0; wp_unfold;
              have hm19a := fmpzMpolyUnaryCapFail_disj_q (m := m19) hNeDQ' (by framecalc using hm19)
              have hNSl :=
                fmpzMpolyAtCap_to_slotCap_wd
                  (by framecalc using hm19a : (WithDom (FmpzMpolyAtCap stS xPtr _ csN8.length) dN8 ⋆
                        _) m19)
              exact hJ 0#64 m19 ⟨ar9, csN8.length, alD9, dN8, dD9, Or.inl rfl,
                hwf9a, hExt79a, hConsND, fun hhr => by
                  have ⟨hNroom, hDroom⟩ := hhr1 hhr
                  have ⟨_, har8Eq, _, _, _⟩ := hNoR1 (by rw [hcsNLen]; simpa using hNroom)
                  subst ar8
                  have ⟨h1, _⟩ := hNoR2 (Or.inr ⟨by rw [hNvEq, hQ2nv, hPDnv], hDroom⟩)
                  exact absurd h1 (by decide),
                fun h => absurd h (by decide), fun _ => by framecalc using hNSl⟩)
          (fun Jez hJez => ?_)
        fbranch hnvPos hnvZ
        · dsimp only [lift2]
          have hldEN8 : loadVal (storeMem m16 i64 (cN8 + 0#64 * 8#64) rn) i64 (xPtr + 8#64) =
            some eN8 :=
            loadVal_cell64 (by framecalc using hm16a)
          have h1e : X3.num.nvars ≤ esN8.length := by
            rw [hes8Len]; calc X3.num.nvars = 1 * X3.num.nvars := (Nat.one_mul _).symm
              _ ≤ csN8.length * X3.num.nvars := Nat.mul_le_mul_right _ (by simpa using h1le)
          refine ⟨eN8, hldEN8, ?_⟩
          refine wp_call_spec hExpZero ?_; dsimp only [vals, Arg.val]
          exact q_canon_b5b_eval_exp_zero_spec (hnvNat.trans hX3nv.symm) h1e
            (by framecalc using hm16a)
            fun m17 hm17 => by wp_unfold; exact hJez m17 (by framecalc using hm17)
        · have hnv0 : X3.num.nvars = 0 := by
            have h : (BitVec.ofNat 64 X0.num.nvars).toNat ≤ 0 := by simpa using hnvZ
            rw [hnvNat] at h; omega
          exact hJez _ (by simp [hnv0]; framecalc using hm16a)
      · subst dN8; wp_unfold
        refine ⟨fun h => absurd rfl h, fun _ => ?_⟩
        have hDSl :=
          fmpzMpolyAtCap_to_slotCap_wd
            (by framecalc using hm16 : (WithDom (FmpzMpolyAtCap stS (xPtr + 40#64) X3.den alD) dD ⋆
                  _) m16)
        have hNSl := withDom_mono_pred (P' := FmpzMpolySlotCap xPtr alN)
          (fun _ hb => fmpzMpolyBufAt_to_slotCap hcsNLen hb)
          (by framecalc using hDSl : (WithDom
                (FmpzMpolyBufAt xPtr X3.num.nvars X3.num.terms.length csN esN) dN ⋆ _) m16)
        exact hJ 0#64 m16 ⟨ar8, alN, alD, dN, dD, Or.inl rfl, hwf8a, hExt78a, hConsN,
          fun hhr => by
            have ⟨hNroom, _⟩ := hhr1 hhr
            have ⟨h1, _⟩ := hNoR1 (by rw [hcsNLen]; simpa using hNroom)
            exact absurd h1 (by decide),
          fun h => absurd h (by decide), fun _ => by framecalc using hNSl⟩
  · refine ⟨BitVec.ofNat 64 alN, hldAlN, ?_⟩
    fbranch hgeN hltN
    · refine ⟨BitVec.ofNat 64 alD, hldAlD, BitVec.ofNat 64 Q2sc.terms.length, hldLQ', ?_⟩
      fbranch hgeD hltD
      · exact hJ 1#64 mSc ⟨rfl, Or.inr rfl, fun _ =>
          ⟨by rw [halNNat] at hgeN; simpa using hgeN,
           by rw [halDNat, hLenEq, hQ2LenNat] at hgeD; dsimp only [Q2sc]; omega⟩⟩
      · exact hJ 0#64 mSc ⟨rfl, Or.inl rfl, fun h => absurd h (by decide)⟩
    · exact hJ 0#64 mSc ⟨rfl, Or.inl rfl, fun h => absurd h (by decide)⟩

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 2048 in
theorem q_canon_branch5b_eval_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    (hMulOom : Γ.Has "bi_mul" biMulOomSpec)
    (hFit : Γ.Has "fmpz_mpoly_fit_length" fmpzMpolyFitLengthSpec)
    (hExpZero : Γ.Has "mpoly_exp_zero" mpolyExpZeroSpec)
    (hSet : Γ.Has "fmpz_mpoly_set" fmpzMpolySetSpec)
    (hIsNeg : Γ.Has "bi_is_neg" biIsNegSpec)
    (hNeg : Γ.Has "fmpz_mpoly_neg" fmpzMpolyNegSpec)
    {ctx pool arena xPtr pn pd qPtr rn rd : Val i64}
    {st st5 st7 st8 st9 : PoolState} {ar ar7 : ArenaState}
    {X0 X3 : FmpzMpolyQ} {PN PD Q2 : FmpzMpoly}
    {rnVal rdVal : Int} {alN alD alPn4 alPd5 alQ7 : Nat}
    {dN dD dPn4 dPd5 dQ7 : BitVec 64 → Prop} {R : Mem 64 → Prop} {m15 : Mem 64}
    (hwfSt : st.Wf) (hwfAr : ar.Wf) (hX0nv : X0.num.nvars = X0.den.nvars)
    (hX0Dne : X0.den.terms ≠ []) (hnvLt : X0.num.nvars < 2 ^ 64)
    (hX3nv : X3.num.nvars = X0.num.nvars) (hX3can : mpolyQIsCanonical X3)
    (hX3ne : X3.num.terms ≠ []) (hrnPos : 0 < rnVal) (hrdPos : 0 < rdVal)
    (hdrn : BigInt.Denotes st5 rn rnVal) (hdrd : BigInt.Denotes st5 rd rdVal)
    (hcanPN : mpolyIsCanonical PN) (hcanPD : mpolyIsCanonical PD)
    (hPNnv : PN.nvars = X3.num.nvars) (hPDnv : PD.nvars = X3.den.nvars)
    (hScN : mpolyScaleSpec rnVal PN = X3.num) (hScD : mpolyScaleSpec rdVal PD = X3.den)
    (hQ2nv : Q2.nvars = PD.nvars) (hMul2 : mpolyMul Q2 PN = PD)
    (hX0NL : mpolyExpLenOk X0.num) (hX0DL : mpolyExpLenOk X0.den) (hX3eq : mpolyQEvalRel X3 X0)
    (hwf9 : st9.Wf) (hExt57 : st5.Extends st7) (hExt78 : st7.Extends st8)
    (hExt89 : st8.Extends st9) (hExt09 : st.Extends st9)
    (hwf7a : ar7.Wf) (hExt07a : ar.clearRetired.Extends ar7)
    (hCons07a : ar.clearRetired.Conserves ar7 (fun _ => False) (fun k => dQ7 k ∨ dPd5 k ∨ dPn4 k))
    (hNeQPn : qPtr ≠ pn) (hNeQPd : qPtr ≠ pd) (hNePnPd : pn ≠ pd)
    (hm15 : (MpolyCtxPtrs ctx pool arena st9 ar7 ⋆
      FmpzMpolyBinCapPost st9 qPtr pd pn PD PN Q2 alQ7 alPd5 alPn4 dQ7 dPd5 dPn4 ⋆
      (MemDom ar.retired ⋆ WithDom (FmpzMpolyAtCap st8 xPtr X3.num alN) dN ⋆
       WithDom (FmpzMpolyAtCap st8 (xPtr + 40#64) X3.den alD) dD ⋆ R)) m15)
    (hFailNow : ∀ (stF : PoolState) (arF : ArenaState) (alNF alDF : Nat)
      (dNF dDF : BitVec 64 → Prop) (mF : Mem 64),
      stF.Wf → st.Extends stF → arF.Wf → ar.Extends arF →
      ar.Conserves arF (fun k => dN k ∨ dD k) (fun k => dNF k ∨ dDF k) →
      (cell64 ctx pool ⋆ cell64 (ctx + 8#64) arena ⋆ BiPool.At pool stF ⋆ FlintArenaAt arena arF ⋆
       WithDom (FmpzMpolySlotCap xPtr alNF) dNF ⋆
       WithDom (FmpzMpolySlotCap (xPtr + 40#64) alDF) dDF ⋆ R) mF → Q (0#64, ()) mF)
    (hOkNow : ∀ (stF : PoolState) (arF : ArenaState) (XF : FmpzMpolyQ) (alNF alDF : Nat)
      (dNF dDF : BitVec 64 → Prop) (mF : Mem 64),
      stF.Wf → st.Extends stF → arF.Wf → ar.Extends arF →
      mpolyQIsCanonical XF → mpolyQEvalRel XF X0 →
      ar.Conserves arF (fun k => dN k ∨ dD k) (fun k => dNF k ∨ dDF k) →
      (cell64 ctx pool ⋆ cell64 (ctx + 8#64) arena ⋆ BiPool.At pool stF ⋆ FlintArenaAt arena arF ⋆
       WithDom (FmpzMpolyAtCap stF xPtr XF.num alNF) dNF ⋆
       WithDom (FmpzMpolyAtCap stF (xPtr + 40#64) XF.den alDF) dDF ⋆ R) mF → Q (1#64, ()) mF)
    (hRewFail : ∀ (stF : PoolState) (arF' : ArenaState) (dDead : BitVec 64 → Prop)
      (alNF alDF : Nat) (mF : Mem 64),
      stF.Wf → st.Extends stF → arF'.Wf → ar.clearRetired.Extends arF' →
      ar.clearRetired.Conserves arF' (fun _ => False) dDead →
      (FlintArenaAt arena arF' ⋆ MemDom dDead ⋆ MemDom ar.retired ⋆
       cell64 ctx pool ⋆ cell64 (ctx + 8#64) arena ⋆ BiPool.At pool stF ⋆
       WithDom (FmpzMpolySlotCap xPtr alNF) dN ⋆
       WithDom (FmpzMpolySlotCap (xPtr + 40#64) alDF) dD ⋆ R) mF →
      storeOk mF i64 (arena + 8#64) ∧
      Q (0#64, ()) (storeMem mF i64 (arena + 8#64) (BitVec.ofNat 64 ar.top)))
    (hRewOk : ∀ (stF : PoolState) (arF' : ArenaState) (dDead : BitVec 64 → Prop)
      (XF : FmpzMpolyQ) (mF : Mem 64),
      stF.Wf → st.Extends stF → arF'.Wf → ar.clearRetired.Extends arF' →
      mpolyQIsCanonical XF → mpolyQEvalRel XF X0 →
      ar.clearRetired.Conserves arF' (fun _ => False) dDead →
      (FlintArenaAt arena arF' ⋆ MemDom dDead ⋆ MemDom ar.retired ⋆
       cell64 ctx pool ⋆ cell64 (ctx + 8#64) arena ⋆ BiPool.At pool stF ⋆
       WithDom (FmpzMpolyAtCap stF xPtr XF.num alN) dN ⋆
       WithDom (FmpzMpolyAtCap stF (xPtr + 40#64) XF.den alD) dD ⋆ R) mF →
      storeOk mF i64 (arena + 8#64) ∧
      Q (1#64, ()) (storeMem mF i64 (arena + 8#64) (BitVec.ofNat 64 ar.top))) :
    wp Γ Q X (qcBranch5bExpr ctx xPtr arena pool (BitVec.ofNat 64 X0.num.nvars) rn rd
      (BitVec.ofNat 64 ar.top) qPtr) m15 := by
  have hp64 : xPtr + 40#64 + 24#64 = xPtr + 64#64 := by rw [BitVec.add_assoc]; rfl
  have hExt59 := PoolState.Extends.trans hExt57 (PoolState.Extends.trans hExt78 hExt89)
  dsimp only [qcBranch5bExpr, qcAtDiv1, qcPhase45Expr, qcAfterPhase2,
    qcEThen, qcEElse, qcEGrp0Body, qcEGrp0Entry, qcEGrp2Body, qcECall64,
    qcELoad64, qcELet0, fmpz_mpoly_q_canonicalise, fmpz_mpoly_q_canonicalise_body, Blocks.get]
  have hm15p :=
    fmpzMpolyBinCapPost_disj_q (m := m15) hNeQPd hNeQPn hNePnPd.symm (by framecalc using hm15)
  have hm15a :=
    mpolyCtxPtrs_unpack (by framecalc using hm15p : (MpolyCtxPtrs ctx pool arena st9 ar7 ⋆ _) m15)
  have hN15 := withDom_mono_pred (fun _ ha => FmpzMpolyAtCap.mono hExt89 ha)
    (by framecalc using hm15a : (WithDom (FmpzMpolyAtCap st8 xPtr X3.num alN) dN ⋆ _) m15)
  have hD15 := withDom_mono_pred (fun _ ha => FmpzMpolyAtCap.mono hExt89 ha)
    (by framecalc using hN15 : (WithDom (FmpzMpolyAtCap st8 (xPtr + 40#64) X3.den alD) dD ⋆ _) m15)
  have hcanQ2 : mpolyIsCanonical Q2 := by
    rcases sep_iff.mp (by framecalc using hD15 : (WithDom (FmpzMpolyAtCap st9 qPtr Q2 alQ7) dQ7 ⋆
          _) m15)
      with ⟨_, _, _, _, ⟨ha, _⟩, _⟩; exact ha.1
  obtain ⟨cQ2, eQ2, hsQ2, cTailQ2, eTailQ2, hlenEQ2, hu32Q2, hnvQ2Lt, hlenQ2,
      halQ2, hltQ2, hetQ2, _, hdenQ2, hDQ2, hflQ2⟩ :=
    fmpzMpolyRawAtCap_withDom_unpack (withDom_mono_pred (fun _ ha => ha.2)
      (by framecalc using hD15 : (WithDom (FmpzMpolyAtCap st9 qPtr Q2 alQ7) dQ7 ⋆ _) m15))
  have hQ2LenNat : (BitVec.ofNat 64 Q2.terms.length).toNat = Q2.terms.length := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hQ2scDir := mpolyScale_direct_nz hcanQ2 (show rdVal ≠ 0 by omega)
  let Q2sc := mpolyScaleSpec rdVal Q2
  have hcanQ2sc := mpolyScale_isCanonical rdVal (fun t ht => (hcanQ2.1 t ht).2)
  obtain ⟨hQ2scNe, hNum2Ne, hEq5b⟩ := mpolyQEvalRel_divexact_pd_pn hX3can hX3ne hrnPos hrdPos
    hcanPN hcanPD hcanQ2 hPNnv (hPDnv.trans hX3can.1.symm)
      (by rw [hQ2nv, hPDnv]; exact hX3can.1.symm) hScN hScD hMul2
  -- Scale q by rd in-place
  fwhile_vars (μ := fun i => Q2.terms.length - i.toNat)
    (inv := fun i mSc =>
      ∃ (stS : PoolState) (csS : List (BitVec 64)),
        i.toNat ≤ Q2.terms.length ∧ csS.length = Q2.terms.length ∧
        stS.Wf ∧ st9.Extends stS ∧
        BigIntListDenotes stS (csS.take i.toNat)
          ((Q2.terms.take i.toNat).map fun t => rdVal * t.coeff) ∧
        BigIntListDenotes stS (csS.drop i.toNat)
          ((Q2.terms.drop i.toNat).map (·.coeff)) ∧
        (cell64 qPtr cQ2 ⋆ cell64 (qPtr + 8#64) eQ2 ⋆
         cell64 (qPtr + 16#64) (BitVec.ofNat 64 Q2.terms.length) ⋆
         cell64 (qPtr + 24#64) (BitVec.ofNat 64 alQ7) ⋆
         cell64 (qPtr + 32#64) (BitVec.ofNat 64 Q2.nvars) ⋆
         array64 cQ2 (csS ++ cTailQ2) ⋆
         array (t := i32) eQ2 (mpolyEncodeExps Q2.terms ++ eTailQ2) ⋆
         FlintArenaAt arena ar7 ⋆ MemDom ar.retired ⋆
         cell64 ctx pool ⋆ cell64 (ctx + 8#64) arena ⋆ BiPool.At pool stS ⋆
         WithDom (FmpzMpolyAtCap stS xPtr X3.num alN) dN ⋆
         WithDom (FmpzMpolyAtCap stS (xPtr + 40#64) X3.den alD) dD ⋆
         WithDom (FmpzMpolyAtCap stS pn PN alPn4) dPn4 ⋆
         WithDom (FmpzMpolyAtCap stS pd PD alPd5) dPd5 ⋆ R) mSc)
  · rintro ⟨stS, csS, hiLe, hcsLen, hwfS, hExt9S, hdPre, hdPost, hmSc⟩
    have hExt5S := PoolState.Extends.trans hExt59 hExt9S
    have hExt0S := PoolState.Extends.trans hExt09 hExt9S
    have hldLQ : loadVal mSc i64 (qPtr + 16#64) = some (BitVec.ofNat 64 Q2.terms.length) :=
      loadVal_cell64 (by framecalc using hmSc)
    refine wp_join0 (fun mSc' => mSc' = mSc ∧ (i.toNat = Q2.terms.length ∨ rdVal = 1))
      (fun _ mSc' ⟨hmEq, hDone⟩ => ?_) (fun Jsc hJsc => ?_)
    · rcases hmEq.symm with rfl; wp_unfold
      have hdenFull : BigIntListDenotes stS csS (Q2sc.terms.map (·.coeff)) := by
        dsimp only [Q2sc]; rw [hQ2scDir, List.map_map]
        rcases hDone with hiEq | hrd1
        · rw [hiEq, List.take_of_length_le (by omega), List.take_length] at hdPre; exact hdPre
        · rw [← List.take_append_drop i.toNat csS, ← List.take_append_drop i.toNat Q2.terms,
              List.map_append]
          refine BigIntListDenotes.append hdPre (by simpa [hrd1, Function.comp_def] using hdPost)
      have hEncEq : mpolyEncodeExps Q2sc.terms = mpolyEncodeExps Q2.terms := by
        dsimp only [Q2sc]; rw [hQ2scDir]; unfold mpolyEncodeExps; simp [List.flatMap_map]
      have hLenEq : Q2sc.terms.length = Q2.terms.length := by dsimp only [Q2sc]; rw [hQ2scDir]; simp
      have hNvEq : Q2sc.nvars = Q2.nvars := by dsimp only [Q2sc]; rw [hQ2scDir]
      have hu32Sc : mpolyExpsU32 Q2sc.terms := by
        dsimp only [Q2sc]; rw [hQ2scDir]; intro u hu; simp only [List.mem_map] at hu
        rcases hu with ⟨t, ht, rfl⟩; exact hu32Q2 t ht
      have hQscPack := fmpzMpolyAtCap_withDom_pack (m := mSc) (D := dQ7)
        (p := qPtr) (cPtr := cQ2) (ePtr := eQ2) (P := Q2sc) (alloc := alQ7)
        (hs := csS) (cTail := cTailQ2) (eTail := eTailQ2)
        hcanQ2sc hu32Sc (by rw [hNvEq]; exact hnvQ2Lt) (by rw [hLenEq]; exact hcsLen)
        (by rw [hcsLen, ← hlenQ2]; exact halQ2) hltQ2 (by rw [hNvEq]; exact hetQ2)
        hdenFull (by intro k; rw [hDQ2 k, hNvEq])
        (by rw [hLenEq, hNvEq, hEncEq]; framecalc using hmSc)
      obtain ⟨_, _, _, _, _, _, _, _, _, _, hltN_, _, _, _, _, hflNs⟩ :=
        fmpzMpolyRawAtCap_withDom_unpack (withDom_mono_pred (fun _ ha => ha.2)
          (by framecalc using hQscPack : (WithDom (FmpzMpolyAtCap stS xPtr X3.num alN) dN ⋆ _) mSc))
      obtain ⟨_, _, _, _, _, _, _, _, _, _, hltD_, _, _, _, _, hflDs⟩ :=
        fmpzMpolyRawAtCap_withDom_unpack (withDom_mono_pred (fun _ ha => ha.2)
          (by framecalc using hQscPack : (WithDom (FmpzMpolyAtCap stS (xPtr +
            40#64) X3.den alD) dD ⋆ _) mSc))
      have halNNat : (BitVec.ofNat 64 alN).toNat = alN := by
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      have halDNat : (BitVec.ofNat 64 alD).toNat = alD := by
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      have hldAlN : loadVal mSc i64 (xPtr + 24#64) = some (BitVec.ofNat 64 alN) :=
        loadVal_cell64 (by framecalc using hflNs)
      have hldAlD : loadVal mSc i64 (xPtr + 64#64) = some (BitVec.ofNat 64 alD) := by
        rw [← hp64]; exact loadVal_cell64 (by framecalc using hflDs)
      have hldLQ' : loadVal mSc i64 (qPtr + 16#64) = some (BitVec.ofNat 64 Q2sc.terms.length) := by
        rw [hLenEq]; exact hldLQ
      exact q_canon_branch5b_write_eval_wp hFit hExpZero hSet hIsNeg hNeg (pn := pn) (pd := pd)
        (PN := PN) (alPn4 := alPn4) (alPd5 := alPd5) (alQ7 := alQ7) hwfSt hwfAr hX0nv hX0Dne hnvLt
        hX3nv hX3can hX3ne hrnPos hrdPos hdrn hQ2nv hPDnv hQ2LenNat hLenEq hNvEq hcanQ2sc hQ2scNe
        hNum2Ne hEq5b hX0NL hX0DL hX3eq hwfS hExt09 hExt9S hwf7a hExt07a hCons07a halNNat halDNat
        hldAlN hldAlD hldLQ' (by framecalc using hQscPack) hExt59 hFailNow hOkNow hRewOk
    · wp_unfold
      refine ⟨BitVec.ofNat 64 Q2.terms.length, hldLQ, ?_⟩
      fbranch hiLt hiGe
      · rw [hQ2LenNat] at hiLt
        fbranch hrdNe1 hrdEq1
        · have hldCQ : loadVal mSc i64 qPtr = some cQ2 := loadVal_cell64 (by framecalc using hmSc)
          have hldCi : loadVal mSc i64 (cQ2 + i * 8#64) = some (csS[i.toNat]'(by omega)) := by
            have h := array64_load_idx_mp (m := mSc) (a := cQ2) (xs := csS ++ cTailQ2) (i := i)
              (by rw [List.length_append, hcsLen]; omega) (by framecalc using hmSc)
            rw [List.getElem_append_left (by omega : i.toNat < csS.length)] at h; exact h
          have hdCi : BigInt.Denotes stS (csS[i.toNat]'(by omega)) (Q2.terms[i.toNat]'hiLt).coeff :=
            by
            have h := BigIntListDenotes.getElem hdPost 0 (by simp [hcsLen]; omega) (by simp; omega)
            simpa [List.getElem_drop, List.getElem_map] using h
          refine ⟨cQ2, hldCQ, csS[i.toNat]'(by omega), hldCi, ?_⟩
          refine wp_call_spec hMulOom ?_; dsimp only [vals, Arg.val]
          refine ⟨stS, (Q2.terms[i.toNat]'hiLt).coeff, rdVal, _, hwfS, hdCi,
            BigInt.Denotes.mono hExt5S hdrd,
            by framecalc using hmSc, ?_⟩
          dsimp only; intro sc stS1 mSc1 hwfS1 hExtSS1 hscRes hmSc1
          have hExt0S1 := PoolState.Extends.trans hExt0S hExtSS1
          fbranch hsc0 hscNz
          · have h0 :=
              fmpzMpolyBufAt_withDom_pack (m := mSc1) (p := qPtr) (cPtr := cQ2) (ePtr := eQ2)
              (nv := Q2.nvars) (n := Q2.terms.length) (cs := csS ++ cTailQ2)
              (es := mpolyEncodeExps Q2.terms ++ eTailQ2) (D := dQ7)
              (by simp [hcsLen]) (by simp [hcsLen]; omega) hnvQ2Lt
              (by rw [List.length_append, mpolyEncodeExps_length hlenEQ2, hetQ2,
                List.length_append, hcsLen, ← Nat.add_mul])
              (by intro k; rw [hDQ2 k, List.length_append, hcsLen,
                List.length_append, mpolyEncodeExps_length hlenEQ2, hetQ2, ← Nat.add_mul,
                show Q2.terms.length + cTailQ2.length = alQ7 by omega])
              (by
                rw [List.length_append, hcsLen,
                    show Q2.terms.length + cTailQ2.length = alQ7 by omega]
                framecalc using hmSc1)
            have h5 :=
              memDom_merge3_wd (by framecalc using h0 : (WithDom _ dQ7 ⋆
                    WithDom (FmpzMpolyAtCap stS pd PD alPd5) dPd5 ⋆
                      WithDom (FmpzMpolyAtCap stS pn PN alPn4) dPn4 ⋆ _) mSc1)
            have h6 :=
              fmpzMpolyAtCap_to_slotCap_wd
                (by framecalc using h5 : (WithDom (FmpzMpolyAtCap stS xPtr X3.num alN) dN ⋆ _) mSc1)
            have h7 :=
              fmpzMpolyAtCap_to_slotCap_wd
                (by framecalc using h6 : (WithDom (FmpzMpolyAtCap stS (xPtr +
                  40#64) X3.den alD) dD ⋆ _) mSc1)
            exact hRewFail stS1 ar7 _ alN alD mSc1 hwfS1 hExt0S1 hwf7a hExt07a hCons07a
              (by framecalc using h7)
          · have hdsc : BigInt.Denotes stS1 sc (rdVal * (Q2.terms[i.toNat]'hiLt).coeff) := by
              rw [Int.mul_comm]; exact hscRes.elim (fun h => absurd h hscNz) id
            have hldCQ1 : loadVal mSc1 i64 qPtr = some cQ2 :=
              loadVal_cell64 (by framecalc using hmSc1)
            obtain ⟨hstSc, hmSc2⟩ := array64_store_idx_mp (i := i) (v := sc)
              (by rw [List.length_append, hcsLen]; omega)
              (by framecalc using hmSc1 : (array64 cQ2 (csS ++ cTailQ2) ⋆ _) mSc1)
            rw [List.set_append_left (h := (by omega : i.toNat < csS.length))] at hmSc2
            have hi1 : (i + 1#64).toNat = i.toNat + 1 := by
              rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl,
                Nat.mod_eq_of_lt (by omega)]
            have hN' := withDom_mono_pred (fun _ ha => FmpzMpolyAtCap.mono hExtSS1 ha)
              (by framecalc using hmSc2 : (WithDom (FmpzMpolyAtCap stS xPtr X3.num alN) dN ⋆
                    _) (storeMem mSc1 i64 (cQ2 + i * 8#64) sc))
            have hD' := withDom_mono_pred (fun _ ha => FmpzMpolyAtCap.mono hExtSS1 ha)
              (by framecalc using hN' : (WithDom (FmpzMpolyAtCap stS (xPtr + 40#64) X3.den alD) dD ⋆
                    _) (storeMem mSc1 i64 (cQ2 + i * 8#64) sc))
            have hPn' := withDom_mono_pred (fun _ ha => FmpzMpolyAtCap.mono hExtSS1 ha)
              (by framecalc using hD' : (WithDom (FmpzMpolyAtCap stS pn PN alPn4) dPn4 ⋆
                    _) (storeMem mSc1 i64 (cQ2 + i * 8#64) sc))
            have hPd' := withDom_mono_pred (fun _ ha => FmpzMpolyAtCap.mono hExtSS1 ha)
              (by framecalc using hPn' : (WithDom (FmpzMpolyAtCap stS pd PD alPd5) dPd5 ⋆
                    _) (storeMem mSc1 i64 (cQ2 + i * 8#64) sc))
            refine ⟨cQ2, hldCQ1, hstSc, ?_⟩; wp_unfold
            exact hBack (i + 1#64) _ (by omega) ⟨stS1, csS.set i.toNat sc, by omega,
              by simp [hcsLen], hwfS1, PoolState.Extends.trans hExt9S hExtSS1,
              by have htake : (csS.set i.toNat sc).take i.toNat = csS.take i.toNat := by
                   apply List.ext_getElem (by simp); intro k hk _
                   simp only [List.length_take, List.length_set] at hk
                   simp [List.getElem_set_ne (by omega : i.toNat ≠ k)]
                 rw [hi1, List.take_succ_eq_append_getElem (by simp [hcsLen]; omega),
                   List.getElem_set_self, htake,
                   List.take_succ_eq_append_getElem hiLt, List.map_append,
                   List.map_cons, List.map_nil]
                 exact BigIntListDenotes.append (BigIntListDenotes.mono hExtSS1 hdPre) ⟨hdsc,
                   trivial⟩,
              by rw [hi1]
                 have hdrop : (csS.set i.toNat sc).drop (i.toNat + 1) = csS.drop (i.toNat + 1) := by
                   apply List.ext_getElem (by simp); intro k _ _
                   simp [List.getElem_set_ne (by omega : i.toNat ≠ i.toNat + 1 + k)]
                 rw [hdrop]
                 have h1 := BigIntListDenotes.mono hExtSS1 hdPost
                 rw [List.drop_eq_getElem_cons (by omega : i.toNat < csS.length),
                   List.drop_eq_getElem_cons hiLt, List.map_cons] at h1
                 exact h1.2,
              by framecalc using hPd'⟩
        · have hrd1 : rdVal = 1 :=
            (BigInt.Denotes.eq_three_iff (BigInt.Denotes.mono
              hExt5S hdrd)).mp hrdEq1
          exact hJsc mSc ⟨rfl, Or.inr hrd1⟩
      · rw [hQ2LenNat] at hiGe; exact hJsc mSc ⟨rfl, Or.inl (by omega)⟩
  · wp_unfold
    exact hJ 0#64 m15 ⟨st9, hsQ2, Nat.zero_le _, hlenQ2, hwf9,
      PoolState.Extends.refl st9, by simp [BigIntListDenotes],
      by simpa using hdenQ2, by framecalc using hflQ2⟩

private theorem q_canon_phase3_eval_getRow {nv : Nat} {v : BitVec 64} {mv : Mem 64}
    (hnvNat : (BitVec.ofNat 64 nv).toNat = nv) (hvLt : v.toNat < nv)
    (P : FmpzMpoly) (ePtr : BitVec 64) (al : Nat) (eTail : List (BitVec 32))
    (R' : Mem 64 → Prop)
    (hPnv : P.nvars = nv) (hPE : ∀ t ∈ P.terms, t.exp.length = P.nvars)
    (hPle : P.terms.length ≤ al) (hesL : (mpolyEncodeExps P.terms ++ eTail).length = al * nv)
    (hby : 4 * (al * nv) < 2 ^ 64)
    (hArr : (array (t := i32) ePtr (mpolyEncodeExps P.terms ++ eTail) ⋆ R') mv)
    (idx : BitVec 64) (hi : idx.toNat < P.terms.length) :
    loadVal mv i32 (ePtr + (idx * BitVec.ofNat 64 nv + v) * 4#64) =
      some (BitVec.ofNat 32 ((P.terms[idx.toNat]'hi).exp.getD v.toNat 0)) := by
  have h1 : (idx.toNat + 1) * nv ≤ al * nv := Nat.mul_le_mul_right _ (by omega)
  have hsum : idx.toNat * nv + nv = (idx.toNat + 1) * nv := by rw [Nat.add_mul, Nat.one_mul]
  have hidxBv : (idx * BitVec.ofNat 64 nv + v).toNat = idx.toNat * nv + v.toNat := by
    rw [BitVec.toNat_add, BitVec.toNat_mul, hnvNat,
      Nat.mod_eq_of_lt (by omega : idx.toNat * nv < 2 ^ 64), Nat.mod_eq_of_lt (by omega)]
  have hld := array32_load_idx (i := idx * BitVec.ofNat 64 nv + v)
    (by rw [hidxBv, hesL]; omega) hArr
  rw [hld]; congr 1
  have hrow := mpolyEncodeExps_row (eTail := eTail) hPE idx.toNat hi
  have h1' := congrArg (·[v.toNat]?) hrow
  rw [List.getElem?_take_of_lt (by rw [hPnv]; exact hvLt), List.getElem?_drop,
    List.getElem?_eq_getElem (by rw [hPnv, hesL]; omega), List.getElem?_map,
    List.getElem?_eq_getElem (by rw [hPE _ (List.getElem_mem hi), hPnv]; exact hvLt)] at h1'
  injection h1' with h2'
  have h2'' : (mpolyEncodeExps P.terms ++ eTail)[(idx * BitVec.ofNat 64 nv + v).toNat]'
      (by rw [hidxBv, hesL]; omega) =
      BitVec.ofNat 32 ((P.terms[idx.toNat]'hi).exp[v.toNat]'
        (by rw [hPE _ (List.getElem_mem hi), hPnv]; exact hvLt)) := by
    simpa only [hidxBv, hPnv] using h2'
  rw [h2'']; congr 1
  simp [List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem (by rw [hPE _ (List.getElem_mem hi), hPnv]; exact hvLt)]

private theorem q_canon_phase3_eval_exp_toNat {P : FmpzMpoly} {nv : Nat} {v : BitVec 64}
    (hPnv : P.nvars = nv) (hvLt : v.toNat < nv)
    (hlenE : ∀ t ∈ P.terms, t.exp.length = P.nvars)
    (hu32 : ∀ t ∈ P.terms, ∀ e ∈ t.exp, e < 2 ^ 32)
    (idx : Nat) (hi : idx < P.terms.length) :
    (BitVec.ofNat 32 ((P.terms[idx]'hi).exp.getD v.toNat 0)).toNat =
      (P.terms[idx]'hi).exp.getD v.toNat 0 := by
  have ht := hu32 _ (List.getElem_mem hi)
  have hlt32 : (P.terms[idx]'hi).exp.getD v.toNat 0 < 2 ^ 32 := by
    have hmem : (P.terms[idx]'hi).exp.getD v.toNat 0 ∈ (P.terms[idx]'hi).exp := by
      rw [List.getD_eq_getElem?_getD,
        List.getElem?_eq_getElem (by rw [hlenE _ (List.getElem_mem hi), hPnv]; exact hvLt)]
      exact List.getElem_mem _
    exact ht _ hmem
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt32]

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 2048 in
theorem q_canon_phase3_eval_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    {ctx pool arena xPtr : Val i64} {Jsh : Cont []}
    {st5 : PoolState} {ar : ArenaState} {X0 X2 : FmpzMpolyQ}
    {rnVal rdVal : Int} {alN alD : Nat} {dN dD : BitVec 64 → Prop}
    {R : Mem 64 → Prop} {m5 : Mem 64}
    (hX0nv : X0.num.nvars = X0.den.nvars) (hnvLt : X0.num.nvars < 2 ^ 64)
    (hX0NL : mpolyExpLenOk X0.num) (hX0DL : mpolyExpLenOk X0.den)
    (hX2nv : X2.num.nvars = X0.num.nvars) (hX2can : mpolyQIsCanonical X2)
    (hX2ne : X2.num.terms ≠ []) (hX2eq : mpolyQEvalRel X2 X0)
    (hdvdN2 : ∀ t ∈ X2.num.terms, rnVal ∣ t.coeff)
    (hdvdD2 : ∀ t ∈ X2.den.terms, rdVal ∣ t.coeff)
    (hm5 : (cell64 ctx pool ⋆ cell64 (ctx + 8#64) arena ⋆ BiPool.At pool st5 ⋆
          FlintArenaAt arena ar ⋆
      WithDom (FmpzMpolyAtCap st5 xPtr X2.num alN) dN ⋆
      WithDom (FmpzMpolyAtCap st5 (xPtr + 40#64) X2.den alD) dD ⋆ R) m5)
    (hJsh : ∀ m6,
      (∃ X3 : FmpzMpolyQ,
        X3.num.nvars = X0.num.nvars ∧ mpolyQIsCanonical X3 ∧ X3.num.terms ≠ [] ∧
        mpolyQEvalRel X3 X0 ∧
        (∀ t ∈ X3.num.terms, rnVal ∣ t.coeff) ∧ (∀ t ∈ X3.den.terms, rdVal ∣ t.coeff) ∧
        (cell64 ctx pool ⋆ cell64 (ctx + 8#64) arena ⋆ BiPool.At pool st5 ⋆ FlintArenaAt arena ar ⋆
         WithDom (FmpzMpolyAtCap st5 xPtr X3.num alN) dN ⋆
         WithDom (FmpzMpolyAtCap st5 (xPtr + 40#64) X3.den alD) dD ⋆ R) m6) → Jsh () m6) :
    wp Γ Q X (qcPhase3Expr xPtr (BitVec.ofNat 64 X0.num.nvars) Jsh) m5 := by
  have hnvNat : (BitVec.ofNat 64 X0.num.nvars).toNat = X0.num.nvars := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hnvLt]
  have hp48 : xPtr + 40#64 + 8#64 = xPtr + 48#64 := by rw [BitVec.add_assoc]; rfl
  have hp56 : xPtr + 40#64 + 16#64 = xPtr + 56#64 := by rw [BitVec.add_assoc]; rfl
  dsimp only [qcPhase3Expr, qcAfterPhase2, qcEThen, qcEElse, qcEGrp0Body, qcEGrp0Entry,
    qcEGrp2Body, qcECall64, qcELoad64, qcELet0, fmpz_mpoly_q_canonicalise,
    fmpz_mpoly_q_canonicalise_body, Blocks.get]
  fbranch hnvPos hnvZ
  · have hnvGt0 : 0 < X0.num.nvars := by rw [← hnvNat]; exact hnvPos
    fwhile_vars (μ := fun v => X0.num.nvars - v.toNat)
      (inv := fun v mv =>
        ∃ Xv : FmpzMpolyQ,
          v.toNat ≤ X0.num.nvars ∧ Xv.num.nvars = X0.num.nvars ∧
          mpolyQIsCanonical Xv ∧ Xv.num.terms ≠ [] ∧ mpolyQEvalRel Xv X0 ∧
          (∀ t ∈ Xv.num.terms, rnVal ∣ t.coeff) ∧ (∀ t ∈ Xv.den.terms, rdVal ∣ t.coeff) ∧
          (cell64 ctx pool ⋆ cell64 (ctx + 8#64) arena ⋆ BiPool.At pool st5 ⋆
            FlintArenaAt arena ar ⋆
           WithDom (FmpzMpolyAtCap st5 xPtr Xv.num alN) dN ⋆
           WithDom (FmpzMpolyAtCap st5 (xPtr + 40#64) Xv.den alD) dD ⋆ R) mv)
    · rintro ⟨Xv, hvLe, hXvnv, hXvcan, hXvne, hXveq, hdvdNv, hdvdDv, hmv⟩
      have hBackV := hBack
      fbranch hvLt hvGe
      · rw [hnvNat] at hvLt
        have hv1 : (v + 1#64).toNat = v.toNat + 1 := by
          rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl,
            Nat.mod_eq_of_lt (by omega)]
        obtain ⟨cN, eN, hsN, cTailN, eTailN, hlenEN, hu32N, hnvNLt, hlenN, halN, hltN,
            hetN, hbytesN, hdenN, hDN, hflN⟩ :=
          fmpzMpolyRawAtCap_withDom_unpack (withDom_mono_pred (fun _ ha => ha.2)
            (by framecalc using hmv : (WithDom (FmpzMpolyAtCap st5 xPtr Xv.num alN) dN ⋆ _) mv))
        obtain ⟨cD, eD, hsD, cTailD, eTailD, hlenED, hu32D, hnvDLt, hlenD, halD, hltD,
            hetD, hbytesD, hdenD, hDD, hflD⟩ :=
          fmpzMpolyRawAtCap_withDom_unpack (withDom_mono_pred (fun _ ha => ha.2)
            (by framecalc using hflN : (WithDom (FmpzMpolyAtCap st5 (xPtr + 40#64) Xv.den alD) dD ⋆
                  _) mv))
        have hXvDnv : Xv.den.nvars = X0.num.nvars := hXvcan.1.symm.trans hXvnv
        have hesNLen : (mpolyEncodeExps Xv.num.terms ++ eTailN).length = alN * X0.num.nvars := by
          rw [List.length_append, mpolyEncodeExps_length hlenEN, hetN, ← Nat.add_mul,
            ← hlenN, halN, hXvnv]
        have hesDLen : (mpolyEncodeExps Xv.den.terms ++ eTailD).length = alD * X0.num.nvars := by
          rw [List.length_append, mpolyEncodeExps_length hlenED, hetD, ← Nat.add_mul,
            ← hlenD, halD, hXvDnv]
        have hNLenNat : (BitVec.ofNat 64 Xv.num.terms.length).toNat = Xv.num.terms.length := by
          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
        have hDLenNat : (BitVec.ofNat 64 Xv.den.terms.length).toNat = Xv.den.terms.length := by
          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
        have hNPos : 0 < Xv.num.terms.length := by
          cases h : Xv.num.terms with | nil => exact absurd h hXvne | cons _ _ => simp
        have hDPos : 0 < Xv.den.terms.length := by
          cases h : Xv.den.terms with | nil => exact absurd h hXvcan.2.2.2.1 | cons _ _ => simp
        have hldEN : loadVal mv i64 (xPtr + 8#64) = some eN :=
          loadVal_cell64 (by framecalc using hflD)
        have hldED : loadVal mv i64 (xPtr + 48#64) = some eD := by
          rw [← hp48]; exact loadVal_cell64 (by framecalc using hflD)
        have hldLenN : loadVal mv i64 (xPtr + 16#64) = some (BitVec.ofNat 64 Xv.num.terms.length) :=
          loadVal_cell64 (by framecalc using hflD)
        have hldLenD : loadVal mv i64 (xPtr + 56#64) = some (BitVec.ofNat 64 Xv.den.terms.length) :=
          by
          rw [← hp56]; exact loadVal_cell64 (by framecalc using hflD)
        have hgetRow :=
          q_canon_phase3_eval_getRow (nv := X0.num.nvars) (v := v) (mv := mv) hnvNat hvLt
        have hldE0 : loadVal mv i32 (eN + v * 4#64) =
            some (BitVec.ofNat 32 ((Xv.num.terms[0]'hNPos).exp.getD v.toNat 0)) := by
          have h := hgetRow Xv.num eN alN eTailN _ hXvnv hlenEN (by omega) hesNLen
            (by rw [hXvnv] at hbytesN; exact hbytesN) (by framecalc using hflD) 0#64 hNPos
          simpa using h
        have hmin0Nat := q_canon_phase3_eval_exp_toNat hXvnv hvLt hlenEN hu32N 0 hNPos
        refine ⟨eN, hldEN, BitVec.ofNat 32 ((Xv.num.terms[0]'hNPos).exp.getD v.toNat 0), hldE0, ?_⟩
        -- Inner loop 1: scan num.exps
        fwhile_vars (μ := fun _ i => Xv.num.terms.length - i.toNat)
          (inv := fun minE i m1 =>
            m1 = mv ∧ 1 ≤ i.toNat ∧
            ∃ hiLe : i.toNat ≤ Xv.num.terms.length,
            (∀ j (hj : j < i.toNat),
              minE.toNat ≤ (Xv.num.terms[j]'(Nat.lt_of_lt_of_le hj hiLe)).exp.getD v.toNat 0))
        · rintro ⟨hm1Eq, hiGe, hiLe, hminInv⟩; rcases hm1Eq.symm with rfl
          refine wp_join0 (fun m1' => m1' = mv ∧
              ∀ t ∈ Xv.num.terms, minE.toNat ≤ t.exp.getD v.toNat 0)
            (fun _ m1' ⟨hm1', hminNum⟩ => ?_) (fun Jm1 hJm1 => ?_)
          · rcases hm1'.symm with rfl; wp_unfold
            -- Inner loop 2: scan den.exps
            fwhile_vars (μ := fun _ i => Xv.den.terms.length - i.toNat)
              (inv := fun minE2 i m2 =>
                m2 = mv ∧
                (∀ t ∈ Xv.num.terms, minE2.toNat ≤ t.exp.getD v.toNat 0) ∧
                ∃ hi2Le : i.toNat ≤ Xv.den.terms.length,
                (∀ j (hj : j < i.toNat),
                  minE2.toNat ≤ (Xv.den.terms[j]'(Nat.lt_of_lt_of_le hj hi2Le)).exp.getD v.toNat 0))
            · rintro ⟨hm2Eq, hminN2, hi2Le, hminD2⟩; rcases hm2Eq.symm with rfl
              refine wp_join0 (fun m2' => m2' = mv ∧
                  (∀ t ∈ Xv.num.terms, minE2.toNat ≤ t.exp.getD v.toNat 0) ∧
                  (∀ t ∈ Xv.den.terms, minE2.toNat ≤ t.exp.getD v.toNat 0))
                (fun _ m2' ⟨hm2', hminAllN, hminAllD⟩ => ?_) (fun Jm2 hJm2 => ?_)
              · rcases hm2'.symm with rfl; wp_unfold
                -- `if (min_e > 0u)` shift both num and den!
                fjoin_vars (inv := fun iOut mv' =>
                  iOut = iOut ∧
                  ∃ Xv' : FmpzMpolyQ,
                    Xv'.num.nvars = X0.num.nvars ∧ mpolyQIsCanonical Xv' ∧
                    Xv'.num.terms ≠ [] ∧ mpolyQEvalRel Xv' X0 ∧
                    (∀ t ∈ Xv'.num.terms, rnVal ∣ t.coeff) ∧
                    (∀ t ∈ Xv'.den.terms, rdVal ∣ t.coeff) ∧
                    (cell64 ctx pool ⋆ cell64 (ctx + 8#64) arena ⋆ BiPool.At pool st5 ⋆
                     FlintArenaAt arena ar ⋆
                     WithDom (FmpzMpolyAtCap st5 xPtr Xv'.num alN) dN ⋆
                     WithDom (FmpzMpolyAtCap st5 (xPtr + 40#64) Xv'.den alD) dD ⋆ R) mv')
                · rintro ⟨_, Xv', h1, h2, h3, h4, h5, h6, hmv'⟩; wp_unfold
                  exact hBackV (v + 1#64) mv' (by rw [hv1]; omega)
                    ⟨Xv', by rw [hv1]; omega, h1, h2, h3, h4, h5, h6, hmv'⟩
                · have hJsv := hJ
                  fbranch hmePos hmeZ
                  · -- Subtract minE2 from num.exps and den.exps!
                    fwhile_vars (μ := fun i => Xv.num.terms.length - i.toNat)
                      (inv := fun i mN =>
                        ∃ esN : List (BitVec 32),
                          i.toNat ≤ Xv.num.terms.length ∧ esN.length = alN * X0.num.nvars ∧
                          esN.take (i.toNat * X0.num.nvars) =
                            mpolyEncodeExps ((Xv.num.terms.take i.toNat).map fun t =>
                              ⟨t.coeff, mpolyExpSubCoord t.exp v.toNat minE2.toNat⟩) ∧
                          esN.drop (i.toNat * X0.num.nvars) =
                            mpolyEncodeExps (Xv.num.terms.drop i.toNat) ++ eTailN ∧
                          (cell64 xPtr cN ⋆ cell64 (xPtr + 8#64) eN ⋆
                           cell64 (xPtr + 16#64) (BitVec.ofNat 64 Xv.num.terms.length) ⋆
                           cell64 (xPtr + 24#64) (BitVec.ofNat 64 alN) ⋆
                           cell64 (xPtr + 32#64) (BitVec.ofNat 64 Xv.num.nvars) ⋆
                           array64 cN (hsN ++ cTailN) ⋆ array (t := i32) eN esN ⋆
                           cell64 (xPtr + 40#64) cD ⋆ cell64 (xPtr + 40#64 + 8#64) eD ⋆
                           cell64 (xPtr + 40#64 + 16#64) (BitVec.ofNat 64 Xv.den.terms.length) ⋆
                           cell64 (xPtr + 40#64 + 24#64) (BitVec.ofNat 64 alD) ⋆
                           cell64 (xPtr + 40#64 + 32#64) (BitVec.ofNat 64 Xv.den.nvars) ⋆
                           array64 cD (hsD ++ cTailD) ⋆
                           array (t := i32) eD (mpolyEncodeExps Xv.den.terms ++ eTailD) ⋆
                           cell64 ctx pool ⋆ cell64 (ctx + 8#64) arena ⋆
                           BiPool.At pool st5 ⋆ FlintArenaAt arena ar ⋆ R) mN)
                    · rintro ⟨esN, hiLeN, hesNL, hprefN, hsuffN, hmN⟩
                      have hldLN : loadVal mN i64 (xPtr + 16#64) =
                          some (BitVec.ofNat 64 Xv.num.terms.length) :=
                            loadVal_cell64 (by framecalc using hmN)
                      refine ⟨BitVec.ofNat 64 Xv.num.terms.length, hldLN, ?_⟩
                      fbranch hiLtN hiGeN
                      · rw [hNLenNat] at hiLtN
                        have hi1 : (i + 1#64).toNat = i.toNat + 1 := by
                          rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl,
                            Nat.mod_eq_of_lt (by omega)]
                        have h1 : (i.toNat + 1) * X0.num.nvars ≤ alN * X0.num.nvars :=
                          Nat.mul_le_mul_right _ (by omega)
                        have hsum : i.toNat * X0.num.nvars + X0.num.nvars =
                          (i.toNat + 1) * X0.num.nvars := by
                          rw [Nat.add_mul, Nat.one_mul]
                        have hidxBv : (i * BitVec.ofNat 64 X0.num.nvars + v).toNat =
                            i.toNat * X0.num.nvars + v.toNat := by
                          rw [BitVec.toNat_add, BitVec.toNat_mul, hnvNat,
                            Nat.mod_eq_of_lt (by rw [hXvnv] at hbytesN; omega),
                            Nat.mod_eq_of_lt (by rw [hXvnv] at hbytesN; omega)]
                        have hldEN' : loadVal mN i64 (xPtr + 8#64) = some eN :=
                          loadVal_cell64 (by framecalc using hmN)
                        have hldOld := array32_load_idx (i := i * BitVec.ofNat 64 X0.num.nvars + v)
                          (by rw [hidxBv, hesNL]; omega) (by framecalc using hmN : (array (t :=
                            i32) eN esN ⋆ _) mN)
                        obtain ⟨hstNew,
                              hmN1⟩ := array32_store_idx (i := i * BitVec.ofNat 64 X0.num.nvars + v)
                          (v := esN[(i * BitVec.ofNat 64 X0.num.nvars +
                                v).toNat]'(by rw [hidxBv, hesNL]; omega) - minE2)
                          (by rw [hidxBv, hesNL]; omega) (by framecalc using hmN : (array (t :=
                            i32) eN esN ⋆ _) mN)
                        obtain ⟨_, hlen', hpref', hsuff'⟩ := mpolyEncodeExps_subCoord_step
                          (m := minE2.toNat) hiLtN hvLt (fun t ht => (hlenEN t ht).trans hXvnv)
                          hu32N (hminAllN _ (List.getElem_mem hiLtN)) hesNL (by omega) hprefN hsuffN
                        have hminEq : BitVec.ofNat 32 minE2.toNat = minE2 := by
                          rw [BitVec.ofNat_toNat]; simp
                        refine ⟨eN, hldEN', eN, hldEN', _, hldOld, hstNew, ?_⟩; wp_unfold
                        simp only [hidxBv] at hmN1
                        rw [← hminEq] at hmN1
                        exact hBack (i + 1#64) _ (by omega)
                          ⟨_, by omega, hlen', by rw [hi1]; exact hpref', by rw [hi1]; exact hsuff',
                           by framecalc using hmN1⟩
                      · rw [hNLenNat] at hiGeN
                        have hiEqN : i.toNat = Xv.num.terms.length := by omega
                        have hesNEq : esN =
                          mpolyEncodeExps (mpolyShiftCoord Xv.num v.toNat minE2.toNat).terms ++
                            eTailN := by
                          rw [← List.take_append_drop (Xv.num.terms.length * X0.num.nvars) esN,
                            ← hiEqN, hprefN, hsuffN, hiEqN, List.take_length, List.drop_length]
                          rfl
                        -- Now shift den.exps!
                        fwhile_vars (μ := fun i => Xv.den.terms.length - i.toNat)
                          (inv := fun i mD =>
                            ∃ esD : List (BitVec 32),
                              i.toNat ≤ Xv.den.terms.length ∧ esD.length = alD * X0.num.nvars ∧
                              esD.take (i.toNat * X0.num.nvars) =
                                mpolyEncodeExps ((Xv.den.terms.take i.toNat).map fun t =>
                                  ⟨t.coeff, mpolyExpSubCoord t.exp v.toNat minE2.toNat⟩) ∧
                              esD.drop (i.toNat * X0.num.nvars) =
                                mpolyEncodeExps (Xv.den.terms.drop i.toNat) ++ eTailD ∧
                              (cell64 xPtr cN ⋆ cell64 (xPtr + 8#64) eN ⋆
                               cell64 (xPtr + 16#64) (BitVec.ofNat 64 Xv.num.terms.length) ⋆
                               cell64 (xPtr + 24#64) (BitVec.ofNat 64 alN) ⋆
                               cell64 (xPtr + 32#64) (BitVec.ofNat 64 Xv.num.nvars) ⋆
                               array64 cN (hsN ++ cTailN) ⋆ array (t := i32) eN esN ⋆
                               cell64 (xPtr + 40#64) cD ⋆ cell64 (xPtr + 40#64 + 8#64) eD ⋆
                               cell64 (xPtr + 40#64 + 16#64) (BitVec.ofNat 64 Xv.den.terms.length) ⋆
                               cell64 (xPtr + 40#64 + 24#64) (BitVec.ofNat 64 alD) ⋆
                               cell64 (xPtr + 40#64 + 32#64) (BitVec.ofNat 64 Xv.den.nvars) ⋆
                               array64 cD (hsD ++ cTailD) ⋆ array (t := i32) eD esD ⋆
                               cell64 ctx pool ⋆ cell64 (ctx + 8#64) arena ⋆
                               BiPool.At pool st5 ⋆ FlintArenaAt arena ar ⋆ R) mD)
                        · rintro ⟨esD, hiLeD, hesDL, hprefD, hsuffD, hmD⟩
                          have hldLD : loadVal mD i64 (xPtr + 56#64) =
                              some (BitVec.ofNat 64 Xv.den.terms.length) := by
                            rw [← hp56]; exact loadVal_cell64 (by framecalc using hmD)
                          refine ⟨BitVec.ofNat 64 Xv.den.terms.length, hldLD, ?_⟩
                          fbranch hiLtD hiGeD
                          · rw [hDLenNat] at hiLtD
                            have hi1 : (i + 1#64).toNat = i.toNat + 1 := by
                              rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl,
                                Nat.mod_eq_of_lt (by omega)]
                            have h1 : (i.toNat + 1) * X0.num.nvars ≤ alD * X0.num.nvars :=
                              Nat.mul_le_mul_right _ (by omega)
                            have hsum : i.toNat * X0.num.nvars + X0.num.nvars =
                              (i.toNat + 1) * X0.num.nvars := by
                              rw [Nat.add_mul, Nat.one_mul]
                            have hidxBv : (i * BitVec.ofNat 64 X0.num.nvars + v).toNat =
                                i.toNat * X0.num.nvars + v.toNat := by
                              rw [BitVec.toNat_add, BitVec.toNat_mul, hnvNat,
                                Nat.mod_eq_of_lt (by rw [hXvDnv] at hbytesD; omega),
                                Nat.mod_eq_of_lt (by rw [hXvDnv] at hbytesD; omega)]
                            have hldED' : loadVal mD i64 (xPtr + 48#64) = some eD := by
                              rw [← hp48]; exact loadVal_cell64 (by framecalc using hmD)
                            have hldOld :=
                              array32_load_idx (i := i * BitVec.ofNat 64 X0.num.nvars + v)
                              (by rw [hidxBv, hesDL]; omega) (by framecalc using hmD : (array (t :=
                                i32) eD esD ⋆ _) mD)
                            obtain ⟨hstNew,
                                  hmD1⟩ :=
                                    array32_store_idx (i := i * BitVec.ofNat 64 X0.num.nvars + v)
                              (v := esD[(i * BitVec.ofNat 64 X0.num.nvars +
                                    v).toNat]'(by rw [hidxBv, hesDL]; omega) - minE2)
                              (by rw [hidxBv, hesDL]; omega) (by framecalc using hmD : (array (t :=
                                i32) eD esD ⋆ _) mD)
                            obtain ⟨_, hlen', hpref', hsuff'⟩ := mpolyEncodeExps_subCoord_step
                              (m := minE2.toNat) hiLtD hvLt (fun t ht => (hlenED t ht).trans hXvDnv)
                              hu32D (hminAllD _ (List.getElem_mem hiLtD)) hesDL
                                (by omega) hprefD hsuffD
                            have hminEq : BitVec.ofNat 32 minE2.toNat = minE2 := by
                              rw [BitVec.ofNat_toNat]; simp
                            refine ⟨eD, hldED', eD, hldED', _, hldOld, hstNew, ?_⟩; wp_unfold
                            simp only [hidxBv] at hmD1
                            rw [← hminEq] at hmD1
                            exact hBack (i + 1#64) _ (by omega)
                              ⟨_, by omega, hlen', by rw [hi1]; exact hpref',
                                by rw [hi1]; exact hsuff',
                               by framecalc using hmD1⟩
                          · rw [hDLenNat] at hiGeD
                            have hiEqD : i.toNat = Xv.den.terms.length := by omega
                            have hesDEq : esD =
                              mpolyEncodeExps (mpolyShiftCoord Xv.den v.toNat minE2.toNat).terms ++
                                eTailD := by
                              rw [← List.take_append_drop (Xv.den.terms.length * X0.num.nvars) esD,
                                ← hiEqD, hprefD, hsuffD, hiEqD, List.take_length, List.drop_length]
                              rfl
                            have hpkN :=
                              mpolyQCanon_shift_pack (mem := mD) hXvcan.2.1 hu32N hnvNLt hminAllN
                              hlenN halN hltN hetN hdenN hesNEq hDN (by framecalc using hmD)
                            have hpkD :=
                              mpolyQCanon_shift_pack (mem := mD) hXvcan.2.2.1 hu32D hnvDLt hminAllD
                              hlenD halD hltD hetD hdenD hesDEq hDD (by framecalc using hpkN)
                            let Xv' : FmpzMpolyQ := ⟨mpolyShiftCoord Xv.num v.toNat minE2.toNat,
                              mpolyShiftCoord Xv.den v.toNat minE2.toNat⟩
                            have hCan' : mpolyQIsCanonical Xv' := by
                              refine ⟨hXvcan.1, mpolyShiftCoord_isCanonical hXvcan.2.1 hminAllN,
                                mpolyShiftCoord_isCanonical hXvcan.2.2.1 hminAllD,
                                by unfold Xv' mpolyShiftCoord; simpa using hXvcan.2.2.2.1,
                                fun h =>
                                  absurd (by unfold Xv' mpolyShiftCoord at h; simpa using h) hXvne,
                                    ?_⟩
                              unfold Xv' mpolyShiftCoord
                              cases hd : Xv.den.terms with
                              | nil => exact absurd hd hXvcan.2.2.2.1
                              | cons t0 tr =>
                                have hpos := hXvcan.2.2.2.2.2
                                rw [hd] at hpos; exact hpos
                            have hEqStep :=
                              mpolyQEvalRel_shiftCoord hXvcan.2.1 hXvcan.2.2.1 hXvcan.1
                              (by rw [hXvnv]; exact hvLt) hminAllN hminAllD
                            exact hJsv i mD ⟨rfl, Xv', hXvnv, hCan',
                                  by unfold Xv' mpolyShiftCoord; simpa using hXvne,
                              mpolyQEvalRel_canon_step hXvcan hCan' hX0NL hX0DL hX0nv hEqStep hXveq,
                              fun u hu => by
                                unfold Xv' mpolyShiftCoord at hu; simp only [List.mem_map] at hu
                                rcases hu with ⟨t, ht, rfl⟩; exact hdvdNv t ht,
                              fun u hu => by
                                unfold Xv' mpolyShiftCoord at hu; simp only [List.mem_map] at hu
                                rcases hu with ⟨t, ht, rfl⟩; exact hdvdDv t ht,
                              by framecalc using hpkD⟩
                        · wp_unfold
                          exact hJ 0#64 mN ⟨mpolyEncodeExps Xv.den.terms ++ eTailD, Nat.zero_le _,
                            hesDLen, by simp [mpolyEncodeExps], by simp, hmN⟩
                    · wp_unfold
                      exact hJ 0#64 mv ⟨mpolyEncodeExps Xv.num.terms ++ eTailN, Nat.zero_le _,
                        hesNLen, by simp [mpolyEncodeExps], by simp, by framecalc using hflD⟩
                  · exact hJsv i mv ⟨rfl, Xv, hXvnv, hXvcan, hXvne, hXveq, hdvdNv, hdvdDv, hmv⟩
              · wp_unfold
                refine ⟨BitVec.ofNat 64 Xv.den.terms.length, hldLenD, ?_⟩
                fbranch hi2Lt hi2Ge
                · rw [hDLenNat] at hi2Lt
                  fbranch hme2Pos hme2Z
                  · have hldEv := hgetRow Xv.den eD alD eTailD _ hXvDnv hlenED (by omega)
                      hesDLen (by rw [hXvDnv] at hbytesD; exact hbytesD)
                        (by framecalc using hflD) i hi2Lt
                    have hevNat :=
          q_canon_phase3_eval_exp_toNat hXvDnv hvLt hlenED hu32D i.toNat hi2Lt
                    have hi21 : (i + 1#64).toNat = i.toNat + 1 := by
                      rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl,
                        Nat.mod_eq_of_lt (by omega)]
                    refine ⟨eD, hldED,
                          BitVec.ofNat 32 ((Xv.den.terms[i.toNat]'hi2Lt).exp.getD v.toNat 0), hldEv,
                            ?_⟩
                    fjoin_vars (inv := fun minE2' m2' =>
                      m2' = mv ∧ (∀ t ∈ Xv.num.terms, minE2'.toNat ≤ t.exp.getD v.toNat 0) ∧
                      ∀ j (hj : j < i.toNat + 1),
                        minE2'.toNat ≤ (Xv.den.terms[j]'(by omega)).exp.getD v.toNat 0)
                    · rintro ⟨hm2Eq, hN', hD'⟩; rcases hm2Eq.symm with rfl; wp_unfold
                      exact hBack minE2' (i + 1#64) mv (by rw [hi21]; omega) ⟨rfl, hN',
                        by rw [hi21]; omega,
                        fun j hj => hD' j (by rw [hi21] at hj; exact hj)⟩
                    · fbranch hevLt hevGe
                      · exact hJ _ mv ⟨rfl,
                            fun t ht => Nat.le_trans (Nat.le_of_lt hevLt) (hminN2 t ht),
                          fun j hj => by
                            by_cases hjeq : j = i.toNat
                            · subst hjeq; dsimp only [Arg.val]; rw [hevNat]; exact Nat.le_refl _
                            · exact Nat.le_trans (Nat.le_of_lt hevLt) (hminD2 j (by omega))⟩
                      · exact hJ minE2 mv ⟨rfl, hminN2, fun j hj => by
                          by_cases hjeq : j = i.toNat
                          · subst hjeq; rw [← hevNat]; exact hevGe
                          · exact hminD2 j (by omega)⟩
                  · have hme0 : minE2.toNat = 0 := by
                      have : minE2.toNat ≤ 0 := by simpa using hme2Z
                      omega
                    exact hJm2 mv ⟨rfl, fun _ _ => by omega, fun _ _ => by omega⟩
                · rw [hDLenNat] at hi2Ge
                  have hi2Eq : i.toNat = Xv.den.terms.length := by omega
                  exact hJm2 mv ⟨rfl, hminN2, fun t ht => by
                    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp ht
                    exact hminD2 j (by omega)⟩
            · wp_unfold
              exact hJ minE 0#64 mv ⟨rfl, hminNum, Nat.zero_le _, fun _ hj => by simp at hj⟩
          · wp_unfold
            refine ⟨BitVec.ofNat 64 Xv.num.terms.length, hldLenN, ?_⟩
            fbranch hi1Lt hi1Ge
            · rw [hNLenNat] at hi1Lt
              fbranch hme1Pos hme1Z
              · have hldEv := hgetRow Xv.num eN alN eTailN _ hXvnv hlenEN (by omega)
                  hesNLen (by rw [hXvnv] at hbytesN; exact hbytesN)
                    (by framecalc using hflD) i hi1Lt
                have hevNat := q_canon_phase3_eval_exp_toNat hXvnv hvLt hlenEN hu32N i.toNat hi1Lt
                have hi11 : (i + 1#64).toNat = i.toNat + 1 := by
                  rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl,
                    Nat.mod_eq_of_lt (by omega)]
                refine ⟨eN, hldEN,
                      BitVec.ofNat 32 ((Xv.num.terms[i.toNat]'hi1Lt).exp.getD v.toNat 0), hldEv, ?_⟩
                fjoin_vars (inv := fun minE' m1' =>
                  m1' = mv ∧ ∀ j (hj : j < i.toNat + 1),
                    minE'.toNat ≤ (Xv.num.terms[j]'(by omega)).exp.getD v.toNat 0)
                · rintro ⟨hm1Eq, hN'⟩; rcases hm1Eq.symm with rfl; wp_unfold
                  exact hBack minE' (i + 1#64) mv (by rw [hi11]; omega) ⟨rfl, by rw [hi11]; omega,
                    by rw [hi11]; omega,
                    fun j hj => hN' j (by rw [hi11] at hj; exact hj)⟩
                · fbranch hevLt hevGe
                  · exact hJ _ mv ⟨rfl, fun j hj => by
                      by_cases hjeq : j = i.toNat
                      · subst hjeq; dsimp only [Arg.val]; rw [hevNat]; exact Nat.le_refl _
                      · exact Nat.le_trans (Nat.le_of_lt hevLt) (hminInv j (by omega))⟩
                  · exact hJ minE mv ⟨rfl, fun j hj => by
                      by_cases hjeq : j = i.toNat
                      · subst hjeq; rw [← hevNat]; exact hevGe
                      · exact hminInv j (by omega)⟩
              · have hme0 : minE.toNat = 0 := by
                  have : minE.toNat ≤ 0 := by simpa using hme1Z
                  omega
                exact hJm1 mv ⟨rfl, fun _ _ => by omega⟩
            · rw [hNLenNat] at hi1Ge
              have hi1Eq : i.toNat = Xv.num.terms.length := by omega
              exact hJm1 mv ⟨rfl, fun t ht => by
                obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp ht
                exact hminInv j (by omega)⟩
        · wp_unfold
          exact hJ (BitVec.ofNat 32 ((Xv.num.terms[0]'hNPos).exp.getD v.toNat 0)) 1#64 mv
            ⟨rfl, by decide, hNPos, fun j hj => by
              have : j = 0 := by simp at hj; omega
              subst this; rw [hmin0Nat]; exact Nat.le_refl _⟩
      · exact hJsh mv ⟨Xv, hXvnv, hXvcan, hXvne, hXveq, hdvdNv, hdvdDv, hmv⟩
    · wp_unfold
      exact hJ 0#64 m5 ⟨X2, Nat.zero_le _, hX2nv, hX2can, hX2ne, hX2eq, hdvdN2, hdvdD2, hm5⟩
  · exact hJsh m5 ⟨X2, hX2nv, hX2can, hX2ne, hX2eq, hdvdN2, hdvdD2, hm5⟩


/-! ## 3. Calcium-Dependency WP Proof for `fmpz_mpoly_q_canonicalise` (`36`) -/

/-- Value-and-pole-preserving Calcium-dependency WP proof for `fmpz_mpoly_q_canonicalise`. -/
theorem fmpz_mpoly_q_canonicalise_ca_wp (Γ : Env)
    (hOne : Γ.Has "fmpz_mpoly_one" fmpzMpolyOneSpec)
    (hIsNeg : Γ.Has "bi_is_neg" biIsNegSpec)
    (hNeg : Γ.Has "fmpz_mpoly_neg" fmpzMpolyNegSpec)
    (hContent : Γ.Has "fmpz_mpoly_content" fmpzMpolyContentSpec)
    (hGcdBi : Γ.Has "bi_gcd" biGcdOomSpec)
    (hScDiv : Γ.Has "fmpz_mpoly_scalar_divexact_fmpz" fmpzMpolyScalarDivexactFmpzSpec)
    (hDivMod : Γ.Has "bi_divmod" biDivModOomSpec)
    (hIsOne : Γ.Has "fmpz_mpoly_is_one" fmpzMpolyIsOneSpec)
    (hExpZeroQ : Γ.Has "mpoly_exp_is_zero" mpolyExpIsZeroSpec)
    (hAllocTemp : Γ.Has "fmpz_mpoly_alloc_temp" fmpzMpolyAllocTempSpec)
    (hSet : Γ.Has "fmpz_mpoly_set" fmpzMpolySetSpec)
    (hDivexact : Γ.Has "fmpz_mpoly_divexact" fmpzMpolyDivexactSpec)
    (hMulOom : Γ.Has "bi_mul" biMulOomSpec)
    (hFit : Γ.Has "fmpz_mpoly_fit_length" fmpzMpolyFitLengthSpec)
    (hExpZero : Γ.Has "mpoly_exp_zero" mpolyExpZeroSpec)
    (hGcdUnivar : Γ.Has "fmpz_mpoly_gcd_univar" fmpzMpolyGcdUnivarSpec) :
    ∀ xs m Q X, CaDeps.fmpzMpolyQCanonSpec xs m Q X →
      Func.wp Γ fmpz_mpoly_q_canonicalise.body xs m Q X := by
  rintro ⟨ctx, xPtr, ⟨⟩⟩ m Q X ⟨pool, arena, st, ar, X0, R, hwfSt, hwfAr, hm, hQ⟩
  rcases sep_iff.mp (by
      have h : (MpolyCtxPtrs ctx pool arena st ar ⋆ FmpzMpolyQRawAt st xPtr X0 ⋆ R) m := hm
      framecalc using h : (FmpzMpolyQRawAt st xPtr X0 ⋆ (MpolyCtxPtrs ctx pool arena st ar ⋆ R)) m)
    with ⟨mX, mRest, hu, hd, hRaw, hRest⟩
  have hmWd : (MpolyCtxPtrs ctx pool arena st ar ⋆
      WithDom (FmpzMpolyQRawAt st xPtr X0) (fun k => k ∈ mX) ⋆ R) m := by
    have h1 : (WithDom (FmpzMpolyQRawAt st xPtr X0) (fun k => k ∈ mX) ⋆
        (MpolyCtxPtrs ctx pool arena st ar ⋆ R)) m :=
      sep_iff.mpr ⟨mX, mRest, hu, hd, ⟨hRaw, fun _ => Iff.rfl⟩, hRest⟩
    framecalc using h1
  have hHooks : QCanonRelHooks Γ mpolyQEvalRel :=
    { refl := mpolyQEvalRel_refl
      trans := fun _ _ _ _ _ _ _ _ => mpolyQEvalRel_trans
      zero := mpolyQEvalRel_zero
      neg := fun _ _ hN hD hnv =>
        mpolyQEvalRel_neg_len (fun t ht => (hN.1 t ht).2) (fun t ht => (hD.1 t ht).2) hnv
      trans3 := fun _ _ _ _ _ _ _ _ _ _ _ => mpolyQEvalRel_trans
      div := mpolyQEvalRel_div
      factor := fun _ _ _ _ hQn hQd hG =>
        mpolyQEvalRel_factor_len (fun t ht => (hQn.1 t ht).2)
          (fun t ht => (hQd.1 t ht).2) (fun t ht => (hG.1 t ht).2)
      phase3 := fun h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 =>
        q_canon_phase3_eval_wp h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12
      branch5a := fun h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19 h20
          h21 h22 h23 h24 h25 h26 h27 h28 h29 h30 h31 h32 h33 h34 h35 h36 h37 h38 =>
        q_canon_branch5a_eval_wp hMulOom hSet hFit hExpZero h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12
          h13 h14 h15 h16 h17 h18 h19 h20 h21 h22 h23 h24 h25 h26 h27 h28 h29 h30 h31 h32 h33
          h34 h35 h36 h37 h38
      branch5b := fun h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19 h20
          h21 h22 h23 h24 h25 h26 h27 h28 h29 h30 h31 h32 h33 h34 h35 h36 h37 h38 h39 =>
        q_canon_branch5b_eval_wp hMulOom hFit hExpZero hSet hIsNeg hNeg h1 h2 h3 h4 h5 h6 h7 h8 h9
          h10 h11 h12 h13 h14 h15 h16 h17 h18 h19 h20 h21 h22 h23 h24 h25 h26 h27 h28 h29 h30
          h31 h32 h33 h34 h35 h36 h37 h38 h39 }
  refine fmpz_mpoly_q_canonicalise_rel_wp Γ mpolyQEvalRel hHooks hOne hIsNeg hNeg hContent hGcdBi
    hScDiv hDivMod hIsOne hExpZeroQ hAllocTemp hSet hDivexact hGcdUnivar
    ctx xPtr m Q X pool arena st ar X0 (fun k => k ∈ mX) R hwfSt hwfAr hmWd ?_
  intro rc st' ar' dX' m' hrc hwfSt' hExtSt' hwfAr' hExtAr' _
  refine ⟨fun h1 Xc hRel hm' => ?_, fun h0 hm' => ?_⟩
  · have hDrop := sep_mono (P' := FmpzMpolyQAt st' xPtr Xc) (fun _ hw => hw.1)
      (by framecalc using hm' : (WithDom (FmpzMpolyQAt st' xPtr Xc) dX' ⋆ _) m')
    exact (hQ 1#64 st' ar' Xc m' (Or.inr rfl) ⟨hwfSt', hExtSt', hwfAr', hExtAr'⟩).1 rfl
      hRel.1 hRel.2.1 hRel.2.2.1 hRel.2.2.2
      (by change (MpolyCtxPtrs ctx pool arena st' ar' ⋆ FmpzMpolyQAt st' xPtr Xc ⋆ R) m'
          framecalc using hDrop)
  · have hDrop := sep_mono (P' := FmpzMpolyQSlot xPtr) (fun _ hw => hw.1)
      (by framecalc using hm' : (WithDom (FmpzMpolyQSlot xPtr) dX' ⋆ _) m')
    exact (hQ 0#64 st' ar' X0 m' (Or.inl rfl) ⟨hwfSt', hExtSt', hwfAr', hExtAr'⟩).2 rfl
      (by change (MpolyCtxPtrs ctx pool arena st' ar' ⋆ FmpzMpolyQSlot xPtr ⋆ R) m'
          framecalc using hDrop)

#assert_std3 q_canon_branch5a_eval_wp
#assert_std3 q_canon_branch5b_eval_wp
#assert_std3 q_canon_phase3_eval_wp
#assert_std3 fmpz_mpoly_q_canonicalise_ca_wp

end

end LeanQbe.T.Examples.Flint.Proofs
