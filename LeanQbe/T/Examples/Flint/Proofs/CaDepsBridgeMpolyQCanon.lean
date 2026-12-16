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
import LeanQbe.T.Logic.FrameCalc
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
      (BitVec.ofNat 64 ar.top) qPtr) m14 :=
  q_canon_branch5a_wp_rel mpolyQEvalRel hMulOom hSet hFit hExpZero hwfSt hwfAr hX0nv hX0Dne hnvLt
    hX3nv hX3can hX3ne hrnPos hrdPos hdrn hdrd hPNnv hQ1nv
    (fun hcanQ1 =>
      let ⟨hCan5a, hEq5a⟩ := mpolyQEvalRel_divexact_pn_pd hX3can hX3ne hrnPos hrdPos
        hcanPN hcanPD hcanQ1 hPNnv (hPDnv.trans hX3can.1.symm) (hQ1nv.trans hPNnv) hScN hScD hMul1
      ⟨hCan5a, mpolyQEvalRel_canon_step hX3can hCan5a hX0NL hX0DL hX0nv hEq5a hX3eq⟩)
    hwf8 hExt57 hExt78 hExt08 hwf6a hExt06a hCons06a hNeQPn hNeQPd hNePnPd hm14
    hFailNow hOkNow hRewFail hRewOk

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
      (BitVec.ofNat 64 ar.top) qPtr) m15 :=
  q_canon_branch5b_wp_rel mpolyQEvalRel hMulOom hFit hExpZero hSet hIsNeg hNeg hwfSt hwfAr hX0nv
    hX0Dne hnvLt hX3nv hX3can hX3ne hrnPos hrdPos hdrn hdrd hPDnv hQ2nv
    (fun hcanQ2 => by
      have hcanQ2sc := mpolyScale_isCanonical rdVal (fun t ht => (hcanQ2.1 t ht).2)
      have hQ2scNv : (mpolyConst X3.num.nvars rnVal).nvars = (mpolyScaleSpec rdVal Q2).nvars := by
        have hdir := mpolyScale_direct_nz hcanQ2 (show rdVal ≠ 0 by omega)
        rw [mpolyConst_nvars, hdir, hQ2nv, hPDnv]; exact hX3can.1
      obtain ⟨hQ2scNe, hNum2Ne, hEq5b⟩ := mpolyQEvalRel_divexact_pd_pn hX3can hX3ne hrnPos hrdPos
        hcanPN hcanPD hcanQ2 hPNnv (hPDnv.trans hX3can.1.symm)
          (by rw [hQ2nv, hPDnv]; exact hX3can.1.symm) hScN hScD hMul2
      refine ⟨hQ2scNe, hNum2Ne,
        fun hCanPos => mpolyQEvalRel_canon_step hX3can hCanPos hX0NL hX0DL hX0nv hEq5b hX3eq,
        fun hnegLead => ?_⟩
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
      exact ⟨hCanNeg, mpolyQEvalRel_canon_step hX3can hCanNeg hX0NL hX0DL hX0nv hEqAll hX3eq⟩)
    hwf9 hExt57 hExt78 hExt89 hExt09 hwf7a hExt07a hCons07a hNeQPn hNeQPd hNePnPd hm15
    hFailNow hOkNow hRewFail hRewOk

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
    wp Γ Q X (qcPhase3Expr xPtr (BitVec.ofNat 64 X0.num.nvars) Jsh) m5 :=
  q_canon_phase3_wp_rel mpolyQEvalRel hX0nv hnvLt hX2nv hX2can hX2ne hX2eq
    (fun _ _ _ hXvcan hvLt hminN hminD hCan' hXveq =>
      mpolyQEvalRel_canon_step hXvcan hCan' hX0NL hX0DL hX0nv
        (mpolyQEvalRel_shiftCoord hXvcan.2.1 hXvcan.2.2.1 hXvcan.1 hvLt hminN hminD) hXveq)
    hdvdN2 hdvdD2 hm5 hJsh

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
      fperm h : (FmpzMpolyQRawAt st xPtr X0 ⋆ (MpolyCtxPtrs ctx pool arena st ar ⋆ R)) m)
    with ⟨mX, mRest, hu, hd, hRaw, hRest⟩
  have hmWd : (MpolyCtxPtrs ctx pool arena st ar ⋆
      WithDom (FmpzMpolyQRawAt st xPtr X0) (fun k => k ∈ mX) ⋆ R) m := by
    have h1 : (WithDom (FmpzMpolyQRawAt st xPtr X0) (fun k => k ∈ mX) ⋆
        (MpolyCtxPtrs ctx pool arena st ar ⋆ R)) m :=
      sep_iff.mpr ⟨mX, mRest, hu, hd, ⟨hRaw, fun _ => Iff.rfl⟩, hRest⟩
    fperm h1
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
      (by fperm hm' : (WithDom (FmpzMpolyQAt st' xPtr Xc) dX' ⋆ _) m')
    exact (hQ 1#64 st' ar' Xc m' (Or.inr rfl) ⟨hwfSt', hExtSt', hwfAr', hExtAr'⟩).1 rfl
      hRel.1 hRel.2.1 hRel.2.2.1 hRel.2.2.2
      (by change (MpolyCtxPtrs ctx pool arena st' ar' ⋆ FmpzMpolyQAt st' xPtr Xc ⋆ R) m'
          fperm hDrop)
  · have hDrop := sep_mono (P' := FmpzMpolyQSlot xPtr) (fun _ hw => hw.1)
      (by fperm hm' : (WithDom (FmpzMpolyQSlot xPtr) dX' ⋆ _) m')
    exact (hQ 0#64 st' ar' X0 m' (Or.inl rfl) ⟨hwfSt', hExtSt', hwfAr', hExtAr'⟩).2 rfl
      (by change (MpolyCtxPtrs ctx pool arena st' ar' ⋆ FmpzMpolyQSlot xPtr ⋆ R) m'
          fperm hDrop)

#assert_std3 q_canon_branch5a_eval_wp
#assert_std3 q_canon_branch5b_eval_wp
#assert_std3 q_canon_phase3_eval_wp
#assert_std3 fmpz_mpoly_q_canonicalise_ca_wp

end

end LeanQbe.T.Examples.Flint.Proofs
