/-
Copyright (c) 2026 LeanQbe Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanQbe Contributors
-/
module

public import LeanQbe.T.Examples.Flint.Src.FmpzMpoly
public import LeanQbe.T.Examples.Flint.Spec.FmpzMpolyFull
import LeanQbe.T.Examples.Flint.Proofs.FrameCalcKit
import LeanQbe.T.Examples.Flint.Proofs.PolyHeap
import LeanQbe.T.Examples.Flint.Proofs.FmpzMpolyMath
import LeanQbe.T.Examples.Flint.Proofs.FmpzMpolyHeap
import LeanQbe.T.Examples.Flint.Proofs.FmpzMpolyBin
import LeanQbe.T.Examples.Flint.Proofs.FmpzMpolyRing
import LeanQbe.T.Examples.Flint.Proofs.FmpzMpolyMul
import LeanQbe.T.Examples.Flint.Proofs.FmpzMpolyDiv
import LeanQbe.T.Examples.Flint.Proofs.FmpzMpolyIdealHelpers
import LeanQbe.T.Examples.Flint.Proofs.FmpzMpolyQCore
import LeanQbe.T.Std.BigNum.Proofs.BigIntMath
import LeanQbe.T.Std.BigNum.Proofs.BigRatMath

/-!
# FLINT `fmpz_mpoly_q`: Aliasing & Fraction-Equivalence Toolkit

Pure `mpolyQEquiv` fraction-field laws and aliasing-safe `FmpzMpolyQBinPre` /
`FmpzMpolyQUnaryPre` separation-logic helpers (`<= std3`, `0` `sorry`) supporting
`fmpz_mpoly_q_addsub`, `q_add`, `q_sub`, `q_mul`, `q_inv`, and `q_div` (`38`–`43`).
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

public section

/-! ## 1. Pure `mpolyQEquiv` Fraction-Field Laws for `q_addsub`, `q_mul`, `q_div` -/

private theorem mpolyExpLenOk_of_can {p : FmpzMpoly} (h : mpolyIsCanonical p) : mpolyExpLenOk p :=
  fun t ht => (h.1 t ht).2

theorem mpolyQEquiv_addsub_zero_right {A B : FmpzMpolyQ} {isSub : BitVec 64}
    (hA : mpolyQIsCanonical A) (hB : mpolyQIsCanonical B) (hnv : A.num.nvars = B.num.nvars)
    (hB0 : B.num.terms = []) :
    let raw : FmpzMpolyQ :=
      if isSub = 0#64 then
        ⟨mpolyAdd (mpolyMul A.num B.den) (mpolyMul B.num A.den), mpolyMul A.den B.den⟩
      else
        ⟨mpolySub (mpolyMul A.num B.den) (mpolyMul B.num A.den), mpolyMul A.den B.den⟩
    mpolyQEquiv A raw := by
  have hBn : B.num = mpolyZero A.num.nvars := by
    cases h : B.num with
    | mk nv ts => simp [h] at hB0 hnv; subst hB0; subst hnv; rfl
  have h1 := mpolyExpLenOk_of_can hA.2.1
  have h2 := mpolyExpLenOk_of_can hA.2.2.1
  have h3 := mpolyExpLenOk_of_can hB.2.1
  have h4 := mpolyExpLenOk_of_can hB.2.2.1
  have hnvAD : A.den.nvars = A.num.nvars := hA.1.symm
  have hnvBD : B.den.nvars = A.num.nvars := hB.1.symm.trans hnv.symm
  have hzm : mpolyMul B.num A.den = mpolyZero A.num.nvars := by
    rw [hBn, ← hnvAD]; exact mpolyZero_mul h2
  have hABcan : mpolyIsCanonical (mpolyMul A.num B.den) :=
    mpolyMul_isCanonical h1 h4 hnvBD.symm
  have hABnv : (mpolyMul A.num B.den).nvars = A.num.nvars := rfl
  have hEq' : mpolyMul A.num (mpolyMul A.den B.den) = mpolyMul (mpolyMul A.num B.den) A.den := by
    rw [mpolyMul_comm h2 h4 (hnvAD.trans hnvBD.symm),
      ← mpolyMul_assoc h1 h4 h2 hnvBD.symm (hnvBD.trans hnvAD.symm)]
  dsimp only; unfold mpolyQEquiv
  split
  · rw [hzm, ← hABnv, mpolyAdd_zero hABcan]; exact ⟨rfl, hEq'⟩
  · rw [hzm, ← hABnv, mpolySub_zero hABcan]; exact ⟨rfl, hEq'⟩

theorem mpolyQEquiv_addsub_zero_left {A B : FmpzMpolyQ} {isSub : BitVec 64}
    (hA : mpolyQIsCanonical A) (hB : mpolyQIsCanonical B) (hnv : A.num.nvars = B.num.nvars)
    (hA0 : A.num.terms = []) :
    let out : FmpzMpolyQ := if isSub = 0#64 then B else ⟨mpolyNeg B.num, B.den⟩
    let raw : FmpzMpolyQ :=
      if isSub = 0#64 then
        ⟨mpolyAdd (mpolyMul A.num B.den) (mpolyMul B.num A.den), mpolyMul A.den B.den⟩
      else
        ⟨mpolySub (mpolyMul A.num B.den) (mpolyMul B.num A.den), mpolyMul A.den B.den⟩
    mpolyQEquiv out raw := by
  have hAn : A.num = mpolyZero B.num.nvars := by
    cases h : A.num with
    | mk nv ts => simp [h] at hA0 hnv; subst hA0; subst hnv; rfl
  have h2 := mpolyExpLenOk_of_can hA.2.2.1
  have h3 := mpolyExpLenOk_of_can hB.2.1
  have h4 := mpolyExpLenOk_of_can hB.2.2.1
  have hnvAD : A.den.nvars = B.num.nvars := hA.1.symm.trans hnv
  have hnvBD : B.den.nvars = B.num.nvars := hB.1.symm
  have hzm : mpolyMul A.num B.den = mpolyZero B.num.nvars := by
    rw [hAn, ← hnvBD]; exact mpolyZero_mul h4
  have hBAcan : mpolyIsCanonical (mpolyMul B.num A.den) :=
    mpolyMul_isCanonical h3 h2 hnvAD.symm
  have hBAnv : (mpolyMul B.num A.den).nvars = B.num.nvars := rfl
  have hEq : mpolyMul B.num (mpolyMul A.den B.den) = mpolyMul (mpolyMul B.num A.den) B.den := by
    rw [← mpolyMul_assoc h3 h2 h4 hnvAD.symm (hnvAD.trans hnvBD.symm)]
  dsimp only; unfold mpolyQEquiv
  split
  · rw [hzm, ← hBAnv, mpolyZero_add hBAcan]; exact ⟨rfl, hEq⟩
  · refine ⟨by dsimp [mpolyNeg, mpolySub, mpolyMul, mpolyCanon]; exact hnv.symm, ?_⟩
    rw [hzm, ← hBAnv, mpolyZero_sub (mpolyExpLenOk_of_can hBAcan),
      mpolyNeg_mul h3 (fun t ht => ((mpolyMul_isCanonical h2 h4 (hnvAD.trans hnvBD.symm)).1 t ht).2)
        (by dsimp [mpolyMul, mpolyCanon]; exact hnvAD.symm),
      mpolyNeg_mul (mpolyExpLenOk_of_can hBAcan) h4
        (by dsimp [mpolyMul, mpolyCanon]; exact hnvBD.symm),
      hEq]

theorem mpolyQEquiv_addsub_eq_den {A B : FmpzMpolyQ} {isSub : BitVec 64}
    (hA : mpolyQIsCanonical A) (hB : mpolyQIsCanonical B) (hnv : A.num.nvars = B.num.nvars)
    (hdenEq : A.den = B.den) :
    let out : FmpzMpolyQ :=
      ⟨if isSub = 0#64 then mpolyAdd A.num B.num else mpolySub A.num B.num, A.den⟩
    let raw : FmpzMpolyQ :=
      if isSub = 0#64 then
        ⟨mpolyAdd (mpolyMul A.num B.den) (mpolyMul B.num A.den), mpolyMul A.den B.den⟩
      else
        ⟨mpolySub (mpolyMul A.num B.den) (mpolyMul B.num A.den), mpolyMul A.den B.den⟩
    mpolyQEquiv out raw := by
  have h1 := mpolyExpLenOk_of_can hA.2.1
  have h2 := mpolyExpLenOk_of_can hA.2.2.1
  have h3 := mpolyExpLenOk_of_can hB.2.1
  have hnvAD : A.den.nvars = A.num.nvars := hA.1.symm
  dsimp only; unfold mpolyQEquiv; rw [← hdenEq]
  split
  · refine ⟨rfl, ?_⟩
    rw [← mpolyAdd_mul h1 h3 h2 hnv (hnv.symm.trans hnvAD.symm),
      mpolyMul_assoc (fun t ht => ((mpolyAdd_isCanonical h1 h3 hnv).1 t ht).2) h2 h2
        (by dsimp [mpolyAdd, mpolyCanon]; exact hnvAD.symm) rfl]
  · refine ⟨rfl, ?_⟩
    rw [← mpolySub_mul h1 h3 h2 hnv (hnv.symm.trans hnvAD.symm),
      mpolyMul_assoc (fun t ht => ((mpolySub_isCanonical h1 h3 hnv).1 t ht).2) h2 h2
        (by dsimp [mpolySub, mpolyCanon]; exact hnvAD.symm) rfl]

theorem mpolyQEquiv_addsub_div_b {A B : FmpzMpolyQ} {Q1 : FmpzMpoly} {isSub : BitVec 64}
    (hA : mpolyQIsCanonical A) (hB : mpolyQIsCanonical B) (hnv : A.num.nvars = B.num.nvars)
    (hQ1Can : mpolyIsCanonical Q1) (hQ1Nv : Q1.nvars = A.num.nvars)
    (hDiv : mpolyMul Q1 A.den = B.den) :
    let out : FmpzMpolyQ :=
      ⟨if isSub =
        0#64 then mpolyAdd (mpolyMul A.num Q1) B.num else mpolySub (mpolyMul A.num Q1) B.num, B.den⟩
    let raw : FmpzMpolyQ :=
      if isSub = 0#64 then
        ⟨mpolyAdd (mpolyMul A.num B.den) (mpolyMul B.num A.den), mpolyMul A.den B.den⟩
      else
        ⟨mpolySub (mpolyMul A.num B.den) (mpolyMul B.num A.den), mpolyMul A.den B.den⟩
    mpolyQEquiv out raw := by
  have h1 := mpolyExpLenOk_of_can hA.2.1
  have h2 := mpolyExpLenOk_of_can hA.2.2.1
  have h3 := mpolyExpLenOk_of_can hB.2.1
  have h4 := mpolyExpLenOk_of_can hB.2.2.1
  have hQ := mpolyExpLenOk_of_can hQ1Can
  have hnvAD : A.den.nvars = A.num.nvars := hA.1.symm
  have hnvBD : B.den.nvars = A.num.nvars := hB.1.symm.trans hnv.symm
  have hAQ : mpolyExpLenOk (mpolyMul A.num Q1) :=
    mpolyExpLenOk_of_can (mpolyMul_isCanonical h1 hQ hQ1Nv.symm)
  have hstep : mpolyMul (mpolyMul A.num Q1) A.den = mpolyMul A.num B.den := by
    rw [mpolyMul_assoc h1 hQ h2 hQ1Nv.symm (hQ1Nv.trans hnvAD.symm), hDiv]
  dsimp only; unfold mpolyQEquiv
  split
  · refine ⟨rfl, ?_⟩
    rw [← mpolyMul_assoc (fun t ht => ((mpolyAdd_isCanonical hAQ h3 hnv).1 t ht).2) h2 h4
        (by dsimp [mpolyAdd, mpolyCanon]; exact hnvAD.symm) (hnvAD.trans hnvBD.symm),
      mpolyAdd_mul hAQ h3 h2 hnv (hnv.symm.trans hnvAD.symm), hstep]
  · refine ⟨rfl, ?_⟩
    rw [← mpolyMul_assoc (fun t ht => ((mpolySub_isCanonical hAQ h3 hnv).1 t ht).2) h2 h4
        (by dsimp [mpolySub, mpolyCanon]; exact hnvAD.symm) (hnvAD.trans hnvBD.symm),
      mpolySub_mul hAQ h3 h2 hnv (hnv.symm.trans hnvAD.symm), hstep]

theorem mpolyQEquiv_addsub_div_a {A B : FmpzMpolyQ} {Q1 : FmpzMpoly} {isSub : BitVec 64}
    (hA : mpolyQIsCanonical A) (hB : mpolyQIsCanonical B) (hnv : A.num.nvars = B.num.nvars)
    (hQ1Can : mpolyIsCanonical Q1) (hQ1Nv : Q1.nvars = A.num.nvars)
    (hDiv : mpolyMul Q1 B.den = A.den) :
    let out : FmpzMpolyQ :=
      ⟨if isSub =
        0#64 then mpolyAdd A.num (mpolyMul B.num Q1) else mpolySub A.num (mpolyMul B.num Q1), A.den⟩
    let raw : FmpzMpolyQ :=
      if isSub = 0#64 then
        ⟨mpolyAdd (mpolyMul A.num B.den) (mpolyMul B.num A.den), mpolyMul A.den B.den⟩
      else
        ⟨mpolySub (mpolyMul A.num B.den) (mpolyMul B.num A.den), mpolyMul A.den B.den⟩
    mpolyQEquiv out raw := by
  have h1 := mpolyExpLenOk_of_can hA.2.1
  have h2 := mpolyExpLenOk_of_can hA.2.2.1
  have h3 := mpolyExpLenOk_of_can hB.2.1
  have h4 := mpolyExpLenOk_of_can hB.2.2.1
  have hQ := mpolyExpLenOk_of_can hQ1Can
  have hnvAD : A.den.nvars = A.num.nvars := hA.1.symm
  have hnvBD : B.den.nvars = A.num.nvars := hB.1.symm.trans hnv.symm
  have hBQ : mpolyExpLenOk (mpolyMul B.num Q1) :=
    mpolyExpLenOk_of_can (mpolyMul_isCanonical h3 hQ (hnv.symm.trans hQ1Nv.symm))
  have hstep : mpolyMul (mpolyMul B.num Q1) B.den = mpolyMul B.num A.den := by
    rw [mpolyMul_assoc h3 hQ h4 (hnv.symm.trans hQ1Nv.symm) (hQ1Nv.trans hnvBD.symm), hDiv]
  dsimp only; unfold mpolyQEquiv
  rw [mpolyMul_comm h2 h4 (hnvAD.trans hnvBD.symm)]
  split
  · refine ⟨rfl, ?_⟩
    rw [← mpolyMul_assoc (fun t ht => ((mpolyAdd_isCanonical h1 hBQ hnv).1 t ht).2) h4 h2
        (by dsimp [mpolyAdd, mpolyCanon]; exact hnvBD.symm) (hnvBD.trans hnvAD.symm),
      mpolyAdd_mul h1 hBQ h4 hnv (hnv.symm.trans hnvBD.symm), hstep]
  · refine ⟨rfl, ?_⟩
    rw [← mpolyMul_assoc (fun t ht => ((mpolySub_isCanonical h1 hBQ hnv).1 t ht).2) h4 h2
        (by dsimp [mpolySub, mpolyCanon]; exact hnvBD.symm) (hnvBD.trans hnvAD.symm),
      mpolySub_mul h1 hBQ h4 hnv (hnv.symm.trans hnvBD.symm), hstep]

theorem mpolyQEquiv_mul_zero {A B : FmpzMpolyQ}
    (hA : mpolyQIsCanonical A) (hB : mpolyQIsCanonical B) (hnv : A.num.nvars = B.num.nvars)
    (hz : A.num.terms = [] ∨ B.num.terms = []) :
    mpolyQEquiv ⟨mpolyZero A.num.nvars, mpolyOne A.num.nvars⟩
      ⟨mpolyMul A.num B.num, mpolyMul A.den B.den⟩ := by
  have h1 := mpolyExpLenOk_of_can hA.2.1
  have h2 := mpolyExpLenOk_of_can hA.2.2.1
  have h3 := mpolyExpLenOk_of_can hB.2.1
  have h4 := mpolyExpLenOk_of_can hB.2.2.1
  have hnvAD : A.den.nvars = A.num.nvars := hA.1.symm
  have hnvBD : B.den.nvars = A.num.nvars := hB.1.symm.trans hnv.symm
  have hmul0 : mpolyMul A.num B.num = mpolyZero A.num.nvars := by
    rcases hz with hA0 | hB0
    · have hAn : A.num = mpolyZero B.num.nvars := by
        cases h : A.num with | mk nv ts => simp [h] at hA0 hnv; subst hA0; subst hnv; rfl
      rw [hAn, mpolyZero_mul h3, ← hnv]; rfl
    · have hBn : B.num = mpolyZero A.num.nvars := by
        cases h : B.num with | mk nv ts => simp [h] at hB0 hnv; subst hB0; subst hnv; rfl
      rw [hBn, mpolyMul_zero h1]
  unfold mpolyQEquiv; refine ⟨rfl, ?_⟩
  have hDcan := mpolyMul_isCanonical h2 h4 (hnvAD.trans hnvBD.symm)
  have hDnv : (mpolyMul A.den B.den).nvars = A.num.nvars := hnvAD
  dsimp only; rw [hmul0]
  have hL : mpolyMul (mpolyZero A.num.nvars) (mpolyMul A.den B.den) = mpolyZero A.num.nvars := by
    rw [← hDnv]; exact mpolyZero_mul (mpolyExpLenOk_of_can hDcan)
  have hR : mpolyMul (mpolyZero A.num.nvars) (mpolyOne A.num.nvars) = mpolyZero A.num.nvars :=
    mpolyZero_mul (a :=
          mpolyOne A.num.nvars) (mpolyExpLenOk_of_can (mpolyOne_isCanonical A.num.nvars))
  rw [hL, hR]

theorem mpolyQEquiv_div_zero {A B : FmpzMpolyQ}
    (hA : mpolyQIsCanonical A) (hB : mpolyQIsCanonical B) (hnv : A.num.nvars = B.num.nvars)
    (hA0 : A.num.terms = []) :
    mpolyQEquiv ⟨mpolyZero A.num.nvars, mpolyOne A.num.nvars⟩
      ⟨mpolyMul A.num B.den, mpolyMul A.den B.num⟩ := by
  have h2 := mpolyExpLenOk_of_can hA.2.2.1
  have h3 := mpolyExpLenOk_of_can hB.2.1
  have h4 := mpolyExpLenOk_of_can hB.2.2.1
  have hnvAD : A.den.nvars = A.num.nvars := hA.1.symm
  have hnvBD : B.den.nvars = A.num.nvars := hB.1.symm.trans hnv.symm
  have hAn : A.num = mpolyZero A.num.nvars := by
    cases h : A.num with | mk nv ts => simp [h] at hA0; subst hA0; rfl
  have hmul0 : mpolyMul A.num B.den = mpolyZero A.num.nvars := by
    rw [hAn, ← hnvBD]; exact mpolyZero_mul h4
  unfold mpolyQEquiv; refine ⟨rfl, ?_⟩
  have hDcan := mpolyMul_isCanonical h2 h3 (hnvAD.trans hnv)
  have hDnv : (mpolyMul A.den B.num).nvars = A.num.nvars := hnvAD
  dsimp only; rw [hmul0]
  have hL : mpolyMul (mpolyZero A.num.nvars) (mpolyMul A.den B.num) = mpolyZero A.num.nvars := by
    rw [← hDnv]; exact mpolyZero_mul (mpolyExpLenOk_of_can hDcan)
  have hR : mpolyMul (mpolyZero A.num.nvars) (mpolyOne A.num.nvars) = mpolyZero A.num.nvars :=
    mpolyZero_mul (a :=
          mpolyOne A.num.nvars) (mpolyExpLenOk_of_can (mpolyOne_isCanonical A.num.nvars))
  rw [hL, hR]

/-! ## 2. Aliasing-Safe `FmpzMpolyQBinPre` & `FmpzMpolyQUnaryPre` Helpers -/

theorem fmpzMpolyQAt_mono {st st' : PoolState} {p : BitVec 64} {A : FmpzMpolyQ} {m : Mem 64}
    (hExt : st.Extends st') (hm : FmpzMpolyQAt st p A m) : FmpzMpolyQAt st' p A m :=
  ⟨hm.1, sep_mono2_mp (fun _ h => FmpzMpolyAt.mono hExt h)
    (fun _ h => FmpzMpolyAt.mono hExt h) hm.2⟩

theorem FmpzMpolyQBinPre.mono {st st' : PoolState} {resPtr aPtr bPtr : BitVec 64}
    {A B : FmpzMpolyQ} {dRes : BitVec 64 → Prop} {m : Mem 64}
    (hExt : st.Extends st') (hm : FmpzMpolyQBinPre st resPtr aPtr bPtr A B dRes m) :
    FmpzMpolyQBinPre st' resPtr aPtr bPtr A B dRes m := by
  unfold FmpzMpolyQBinPre at hm ⊢
  by_cases hra : resPtr = aPtr
  · subst hra; by_cases hrb : resPtr = bPtr
    · subst hrb; simp only [↓reduceIte] at hm ⊢
      exact ⟨hm.1, fmpzMpolyQAt_mono hExt hm.2.1, hm.2.2⟩
    · simp only [hrb, ↓reduceIte] at hm ⊢
      exact sep_mono2_mp (fun _ hw => ⟨fmpzMpolyQAt_mono hExt hw.1, hw.2⟩)
        (fun _ h => fmpzMpolyQAt_mono hExt h) hm
  · by_cases hrb : resPtr = bPtr
    · subst hrb; simp only [hra, ↓reduceIte] at hm ⊢
      exact sep_mono2_mp (fun _ hw => ⟨fmpzMpolyQAt_mono hExt hw.1, hw.2⟩)
        (fun _ h => fmpzMpolyQAt_mono hExt h) hm
    · by_cases hab : aPtr = bPtr
      · subst hab; simp only [hra, ↓reduceIte] at hm ⊢
        exact ⟨hm.1, sep_mono2_mp (fun _ h => h) (fun _ h => fmpzMpolyQAt_mono hExt h) hm.2⟩
      · simp only [hra, hrb, hab, ↓reduceIte] at hm ⊢
        exact sep_mono2_mp (fun _ h => h)
          (fun _ h => fmpzMpolyQAt_mono hExt h)
          (sep_mono2_mp (fun _ h => sep_mono2_mp (fun _ h1 => h1)
            (fun _ h2 => fmpzMpolyQAt_mono hExt h2) h) (fun _ h => h) hm)

theorem fmpzMpolyQBinPre_read_a {st : PoolState} {resPtr aPtr bPtr : BitVec 64}
    {A B : FmpzMpolyQ} {dRes : BitVec 64 → Prop} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (FmpzMpolyQBinPre st resPtr aPtr bPtr A B dRes ⋆ R) m) :
    mpolyQIsCanonical A ∧ A.num.nvars < 2 ^ 64 ∧ A.num.terms.length < 2 ^ 56 ∧
    A.den.terms.length < 2 ^ 56 ∧
    loadVal m i64 (aPtr + 32#64) = some (BitVec.ofNat 64 A.num.nvars) ∧
    loadVal m i64 (aPtr + 16#64) = some (BitVec.ofNat 64 A.num.terms.length) ∧
    loadVal m i64 (aPtr + 40#64 + 16#64) = some (BitVec.ofNat 64 A.den.terms.length) := by
  have hQ : ∃ F, (FmpzMpolyQAt st aPtr A ⋆ F) m := by
    unfold FmpzMpolyQBinPre at hm
    by_cases hra : resPtr = aPtr
    · subst hra; by_cases hrb : resPtr = bPtr
      · subst hrb; simp only [↓reduceIte] at hm
        rcases sep_iff.mp hm with ⟨m1, m2, hu, hd, ⟨_, hAt, _⟩, hR⟩
        exact ⟨R, sep_iff.mpr ⟨m1, m2, hu, hd, hAt, hR⟩⟩
      · simp only [hrb, ↓reduceIte] at hm
        have h0 := sep_mono (M := m) (P := WithDom (FmpzMpolyQAt st resPtr A) dRes)
          (P' := FmpzMpolyQAt st resPtr A) (fun _ hw => hw.1) (by framecalc using hm)
        exact ⟨_, h0⟩
    · by_cases hrb : resPtr = bPtr
      · subst hrb; simp only [hra, ↓reduceIte] at hm; exact ⟨_, by framecalc using hm⟩
      · by_cases hab : aPtr = bPtr
        · subst hab; simp only [hra, ↓reduceIte] at hm
          rcases sep_iff.mp hm with ⟨m1, m2, hu, hd, ⟨_, hRest⟩, hR⟩
          have h0 := sep_iff.mpr ⟨m1, m2, hu, hd, hRest, hR⟩
          exact ⟨_, by framecalc using h0⟩
        · simp only [hra, hrb, hab, ↓reduceIte] at hm; exact ⟨_, by framecalc using hm⟩
  obtain ⟨F, hF⟩ := hQ
  have ⟨_, hnvLt⟩ := fmpzMpolyQAt_nvars_lt hF
  rcases sep_iff.mp hF with ⟨m1, m2, hu, hd, ⟨hcan, hND⟩, h2⟩
  have hSp := sep_iff.mpr ⟨m1, m2, hu, hd, hND, h2⟩
  obtain ⟨_, _, hCapN⟩ :=
    fmpzMpolyAt_to_cap_withDom hnvLt (by framecalc using hSp : (FmpzMpolyAt st aPtr A.num ⋆ _) m)
  obtain ⟨_, _, hCapD⟩ := fmpzMpolyAt_to_cap_withDom (by rw [← hcan.1]; exact hnvLt)
    (by framecalc using hSp : (FmpzMpolyAt st (aPtr + 40#64) A.den ⋆ _) m)
  obtain ⟨_, _, _, _, _, _, _, _, hlenN, halN, hltN, _, _, _, _, hflN⟩ :=
    fmpzMpolyRawAtCap_withDom_unpack (withDom_mono_pred (fun _ ha => ha.2) hCapN)
  obtain ⟨_, _, _, _, _, _, _, _, hlenD, halD, hltD, _, _, _, _, hflD⟩ :=
    fmpzMpolyRawAtCap_withDom_unpack (withDom_mono_pred (fun _ ha => ha.2) hCapD)
  exact ⟨hcan, hnvLt, by omega, by omega,
    loadVal_cell64 (by framecalc using hflN),
    loadVal_cell64 (by framecalc using hflN),
    loadVal_cell64 (by framecalc using hflD)⟩

theorem fmpzMpolyQBinPre_read_b {st : PoolState} {resPtr aPtr bPtr : BitVec 64}
    {A B : FmpzMpolyQ} {dRes : BitVec 64 → Prop} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (FmpzMpolyQBinPre st resPtr aPtr bPtr A B dRes ⋆ R) m) :
    mpolyQIsCanonical B ∧ B.num.nvars < 2 ^ 64 ∧ B.num.terms.length < 2 ^ 56 ∧
    B.den.terms.length < 2 ^ 56 ∧
    loadVal m i64 (bPtr + 32#64) = some (BitVec.ofNat 64 B.num.nvars) ∧
    loadVal m i64 (bPtr + 16#64) = some (BitVec.ofNat 64 B.num.terms.length) ∧
    loadVal m i64 (bPtr + 40#64 + 16#64) = some (BitVec.ofNat 64 B.den.terms.length) := by
  have hQ : ∃ F, (FmpzMpolyQAt st bPtr B ⋆ F) m := by
    unfold FmpzMpolyQBinPre at hm
    by_cases hra : resPtr = aPtr
    · subst hra; by_cases hrb : resPtr = bPtr
      · subst hrb; simp only [↓reduceIte] at hm
        rcases sep_iff.mp hm with ⟨m1, m2, hu, hd, ⟨hAB, hAt, _⟩, hR⟩
        subst hAB; exact ⟨R, sep_iff.mpr ⟨m1, m2, hu, hd, hAt, hR⟩⟩
      · simp only [hrb, ↓reduceIte] at hm; exact ⟨_, by framecalc using hm⟩
    · by_cases hrb : resPtr = bPtr
      · subst hrb; simp only [hra, ↓reduceIte] at hm
        have h0 := sep_mono (M := m) (P := WithDom (FmpzMpolyQAt st resPtr B) dRes)
          (P' := FmpzMpolyQAt st resPtr B) (fun _ hw => hw.1) (by framecalc using hm)
        exact ⟨_, h0⟩
      · by_cases hab : aPtr = bPtr
        · subst hab; simp only [hra, ↓reduceIte] at hm
          rcases sep_iff.mp hm with ⟨m1, m2, hu, hd, ⟨hAB, hRest⟩, hR⟩
          subst hAB; have h0 := sep_iff.mpr ⟨m1, m2, hu, hd, hRest, hR⟩
          exact ⟨_, by framecalc using h0⟩
        · simp only [hra, hrb, hab, ↓reduceIte] at hm; exact ⟨_, by framecalc using hm⟩
  obtain ⟨F, hF⟩ := hQ
  have ⟨_, hnvLt⟩ := fmpzMpolyQAt_nvars_lt hF
  rcases sep_iff.mp hF with ⟨m1, m2, hu, hd, ⟨hcan, hND⟩, h2⟩
  have hSp := sep_iff.mpr ⟨m1, m2, hu, hd, hND, h2⟩
  obtain ⟨_, _, hCapN⟩ :=
    fmpzMpolyAt_to_cap_withDom hnvLt (by framecalc using hSp : (FmpzMpolyAt st bPtr B.num ⋆ _) m)
  obtain ⟨_, _, hCapD⟩ := fmpzMpolyAt_to_cap_withDom (by rw [← hcan.1]; exact hnvLt)
    (by framecalc using hSp : (FmpzMpolyAt st (bPtr + 40#64) B.den ⋆ _) m)
  obtain ⟨_, _, _, _, _, _, _, _, hlenN, halN, hltN, _, _, _, _, hflN⟩ :=
    fmpzMpolyRawAtCap_withDom_unpack (withDom_mono_pred (fun _ ha => ha.2) hCapN)
  obtain ⟨_, _, _, _, _, _, _, _, hlenD, halD, hltD, _, _, _, _, hflD⟩ :=
    fmpzMpolyRawAtCap_withDom_unpack (withDom_mono_pred (fun _ ha => ha.2) hCapD)
  exact ⟨hcan, hnvLt, by omega, by omega,
    loadVal_cell64 (by framecalc using hflN),
    loadVal_cell64 (by framecalc using hflN),
    loadVal_cell64 (by framecalc using hflD)⟩

theorem fmpzMpolyQBinPre_extract_res {st : PoolState} {resPtr aPtr bPtr : BitVec 64}
    {A B : FmpzMpolyQ} {dRes : BitVec 64 → Prop} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (FmpzMpolyQBinPre st resPtr aPtr bPtr A B dRes ⋆ R) m) :
    (WithDom (FmpzMpolyQSlot resPtr) dRes ⋆
     FmpzMpolyQBinRest st resPtr aPtr bPtr A B ⋆ R) m := by
  have hQAtToSlot : ∀ {p Q0 m0}, FmpzMpolyQAt st p Q0 m0 → FmpzMpolyQSlot p m0 := fun h =>
    sep_mono2_mp (fun _ ha => fmpzMpolyAt_to_slot ha) (fun _ ha => fmpzMpolyAt_to_slot ha) h.2
  unfold FmpzMpolyQBinPre at hm; unfold FmpzMpolyQBinRest
  by_cases hra : resPtr = aPtr
  · subst hra; by_cases hrb : resPtr = bPtr
    · subst hrb; simp only [↓reduceIte] at hm ⊢
      rcases sep_iff.mp hm with ⟨m1, m2, hu, hd, ⟨_, hAt, hdR⟩, hR⟩
      have h0 : (WithDom (FmpzMpolyQSlot resPtr) dRes ⋆ R) m :=
        sep_iff.mpr ⟨m1, m2, hu, hd, ⟨hQAtToSlot hAt, hdR⟩, hR⟩
      framecalc using h0
    · simp only [hrb, ↓reduceIte] at hm ⊢
      have h0 := sep_mono (M := m) (P := WithDom (FmpzMpolyQAt st resPtr A) dRes)
        (P' := WithDom (FmpzMpolyQSlot resPtr) dRes)
        (fun _ hw => ⟨hQAtToSlot hw.1, hw.2⟩) (by framecalc using hm)
      framecalc using h0
  · by_cases hrb : resPtr = bPtr
    · subst hrb; simp only [hra, ↓reduceIte] at hm ⊢
      have h0 := sep_mono (M := m) (P := WithDom (FmpzMpolyQAt st resPtr B) dRes)
        (P' := WithDom (FmpzMpolyQSlot resPtr) dRes)
        (fun _ hw => ⟨hQAtToSlot hw.1, hw.2⟩) (by framecalc using hm)
      framecalc using h0
    · by_cases hab : aPtr = bPtr
      · subst hab; simp only [hra, ↓reduceIte] at hm ⊢
        rcases sep_iff.mp hm with ⟨m1, m2, hu, hd, ⟨_, hRest⟩, hR⟩
        have h0 := sep_iff.mpr ⟨m1, m2, hu, hd, hRest, hR⟩
        framecalc using h0
      · simp only [hra, hrb, hab, ↓reduceIte] at hm ⊢; framecalc using hm

theorem fmpzMpolyQBinPre_to_fail {st : PoolState} {resPtr aPtr bPtr : BitVec 64}
    {A B : FmpzMpolyQ} {dRes : BitVec 64 → Prop} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (FmpzMpolyQBinPre st resPtr aPtr bPtr A B dRes ⋆ R) m) :
    (FmpzMpolyQBinFail st resPtr aPtr bPtr A B dRes ⋆ R) m := by
  unfold FmpzMpolyQBinFail; exact fmpzMpolyQBinPre_extract_res hm

theorem fmpzMpolyQBinPre_a_eq_b {st : PoolState} {resPtr aPtr bPtr : BitVec 64}
    {A B : FmpzMpolyQ} {dRes : BitVec 64 → Prop} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (FmpzMpolyQBinPre st resPtr aPtr bPtr A B dRes ⋆ R) m) : aPtr = bPtr → A = B := by
  intro hab; subst hab; unfold FmpzMpolyQBinPre at hm
  by_cases hra : resPtr = aPtr
  · subst hra; simp only [↓reduceIte] at hm
    rcases sep_iff.mp hm with ⟨_, _, _, _, ⟨hAB, _⟩, _⟩; exact hAB
  · simp only [hra, ↓reduceIte] at hm
    rcases sep_iff.mp hm with ⟨_, _, _, _, ⟨hAB, _⟩, _⟩; exact hAB

/-- Retire a temporary domain `dTmp` into `ar`, updating `ar0.Conserves ar dRes (dRes' ∨ dTmp)`
to `ar0.Conserves (ar.retire dTmp) dRes dRes'`. -/
theorem arena_conserves_retire_tmp {ar0 ar : ArenaState} {dRes dRes' dTmp : BitVec 64 → Prop}
    (hC : ar0.Conserves ar dRes (fun k => dRes' k ∨ dTmp k)) :
    ar0.Conserves (ar.retire dTmp) dRes dRes' := by
  intro k; have hc := hC k; dsimp only [ArenaState.retire, ArenaState.Delta] at hc ⊢; grind

theorem arena_conserves_q_init {ar0 ar1 : ArenaState} {dRes dOut dON dOD : BitVec 64 → Prop}
    (hExt : ar0.Extends ar1) (hC : ar0.Conserves ar1 (fun _ => False) dOut)
    (hEq : ∀ k, dOut k ↔ dON k ∨ dOD k) :
    ar0.Conserves ar1 dRes (fun k => dRes k ∨ dON k ∨ dOD k) := by
  intro k; have hc := hC k; have he := hEq k; have hr := hExt.2.2.2 k; grind

theorem arena_conserves_q_add1 {ar0 ar1 ar2 : ArenaState} {dRes dNew dRest : BitVec 64 → Prop}
    (hExt01 : ar0.Extends ar1) (hExt12 : ar1.Extends ar2) (hwf2 : ar2.Wf)
    (hC1 : ar0.Conserves ar1 dRes (fun k => dRes k ∨ dRest k))
    (hC2 : ar1.Conserves ar2 (fun _ => False) dNew) :
    ar0.Conserves ar2 dRes (fun k => dRes k ∨ dNew k ∨ dRest k) := by
  intro k; have h1 := hC1 k; have h2 := hC2 k
  have hd := ArenaState.Delta.trans hExt01 hExt12 hwf2 k; grind

theorem arena_conserves_q_upd5_2 {ar0 ar1 ar2 : ArenaState}
    {dRes d2 d2' d3 d4 d5 : BitVec 64 → Prop}
    (hExt01 : ar0.Extends ar1) (hExt12 : ar1.Extends ar2) (hwf2 : ar2.Wf)
    (hC1 : ar0.Conserves ar1 dRes (fun k => dRes k ∨ d2 k ∨ d3 k ∨ d4 k ∨ d5 k))
    (hC2 : ar1.Conserves ar2 d2 d2') :
    ar0.Conserves ar2 dRes (fun k => dRes k ∨ d2' k ∨ d3 k ∨ d4 k ∨ d5 k) := by
  intro k; have h1 := hC1 k; have h2 := hC2 k
  have hd := ArenaState.Delta.trans hExt01 hExt12 hwf2 k; grind

theorem arena_conserves_q_upd5_3 {ar0 ar1 ar2 : ArenaState}
    {dRes d2 d3 d3' d4 d5 : BitVec 64 → Prop}
    (hExt01 : ar0.Extends ar1) (hExt12 : ar1.Extends ar2) (hwf2 : ar2.Wf)
    (hC1 : ar0.Conserves ar1 dRes (fun k => dRes k ∨ d2 k ∨ d3 k ∨ d4 k ∨ d5 k))
    (hC2 : ar1.Conserves ar2 d3 d3') :
    ar0.Conserves ar2 dRes (fun k => dRes k ∨ d2 k ∨ d3' k ∨ d4 k ∨ d5 k) := by
  intro k; have h1 := hC1 k; have h2 := hC2 k
  have hd := ArenaState.Delta.trans hExt01 hExt12 hwf2 k; grind

theorem arena_conserves_q_upd5_4 {ar0 ar1 ar2 : ArenaState}
    {dRes d2 d3 d4 d4' d5 : BitVec 64 → Prop}
    (hExt01 : ar0.Extends ar1) (hExt12 : ar1.Extends ar2) (hwf2 : ar2.Wf)
    (hC1 : ar0.Conserves ar1 dRes (fun k => dRes k ∨ d2 k ∨ d3 k ∨ d4 k ∨ d5 k))
    (hC2 : ar1.Conserves ar2 d4 d4') :
    ar0.Conserves ar2 dRes (fun k => dRes k ∨ d2 k ∨ d3 k ∨ d4' k ∨ d5 k) := by
  intro k; have h1 := hC1 k; have h2 := hC2 k
  have hd := ArenaState.Delta.trans hExt01 hExt12 hwf2 k; grind

theorem arena_conserves_q_upd5_5 {ar0 ar1 ar2 : ArenaState}
    {dRes d2 d3 d4 d5 d5' : BitVec 64 → Prop}
    (hExt01 : ar0.Extends ar1) (hExt12 : ar1.Extends ar2) (hwf2 : ar2.Wf)
    (hC1 : ar0.Conserves ar1 dRes (fun k => dRes k ∨ d2 k ∨ d3 k ∨ d4 k ∨ d5 k))
    (hC2 : ar1.Conserves ar2 d5 d5') :
    ar0.Conserves ar2 dRes (fun k => dRes k ∨ d2 k ∨ d3 k ∨ d4 k ∨ d5' k) := by
  intro k; have h1 := hC1 k; have h2 := hC2 k
  have hd := ArenaState.Delta.trans hExt01 hExt12 hwf2 k; grind

theorem arena_conserves_q_retire2 {ar0 ar : ArenaState} {dRes d1 d2 d4 d5 : BitVec 64 → Prop}
    (hC : ar0.Conserves ar dRes (fun k => dRes k ∨ d2 k ∨ d1 k ∨ d4 k ∨ d5 k)) :
    ar0.Conserves ((ar.retire d1).retire d2) dRes (fun k => dRes k ∨ (d4 k ∨ d5 k)) := by
  intro k; have hc := hC k; dsimp only [ArenaState.retire, ArenaState.Delta] at hc ⊢; grind

theorem or_swap_hdr_dom (a b c d e f : Prop) :
    ((a ∨ b ∨ c) ∨ (d ∨ e ∨ f)) ↔ ((a ∨ e ∨ f) ∨ (d ∨ b ∨ c)) := by grind

theorem fmpzMpolyQBinPre_to_unary_a {st : PoolState} {resPtr aPtr bPtr : BitVec 64}
    {A B : FmpzMpolyQ} {dRes : BitVec 64 → Prop} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (FmpzMpolyQBinPre st resPtr aPtr bPtr A B dRes ⋆ R) m) :
    ∃ (dA' : BitVec 64 → Prop) (F : PoolState → Mem 64 → Prop),
      (FmpzMpolyQUnaryPre st resPtr aPtr A dRes dA' ⋆ F st ⋆ R) m ∧
      (∀ st1 st2 m1, st1.Extends st2 → F st1 m1 → F st2 m1) ∧
      (∀ (st' : PoolState) (Res : FmpzMpolyQ) (dRes' : BitVec 64 → Prop) (m' : Mem 64)
          (R' : Mem 64 → Prop), st.Extends st' →
        (FmpzMpolyQUnaryPost st' resPtr aPtr A Res dRes' dA' ⋆ F st' ⋆ R') m' →
        (FmpzMpolyQBinPost st' resPtr aPtr bPtr A B Res dRes' ⋆ R') m') ∧
      (∀ (st' : PoolState) (dRes' : BitVec 64 → Prop) (m' : Mem 64) (R' : Mem 64 → Prop),
        st.Extends st' →
        (FmpzMpolyQUnaryFail st' resPtr aPtr A dRes' dA' ⋆ F st' ⋆ R') m' →
        (FmpzMpolyQBinFail st' resPtr aPtr bPtr A B dRes' ⋆ R') m') := by
  unfold FmpzMpolyQBinPre at hm
  by_cases hra : resPtr = aPtr
  · subst hra; by_cases hrb : resPtr = bPtr
    · subst hrb; simp only [↓reduceIte] at hm
      rcases sep_iff.mp hm with ⟨m1, m2, hu, hd, ⟨_, hAt⟩, hR⟩
      have h0 : (WithDom (FmpzMpolyQAt st resPtr A) dRes ⋆ R) m :=
        sep_iff.mpr ⟨m1, m2, hu, hd, hAt, hR⟩
      refine ⟨dRes, fun _ => emp,
            by unfold FmpzMpolyQUnaryPre; simp only [↓reduceIte]; framecalc using h0,
        fun _ _ _ _ h => h,
        fun st' Res dRes' m' R' _ hm' => by
          dsimp only at hm'; unfold FmpzMpolyQUnaryPost FmpzMpolyQUnaryRest at hm'
          unfold FmpzMpolyQBinPost FmpzMpolyQBinRest; simp only [↓reduceIte] at hm' ⊢;
          framecalc using hm',
        fun st' dRes' m' R' _ hm' => by
          dsimp only at hm'; unfold FmpzMpolyQUnaryFail FmpzMpolyQUnaryRest at hm'
          unfold FmpzMpolyQBinFail FmpzMpolyQBinRest; simp only [↓reduceIte] at hm' ⊢;
          framecalc using hm'⟩
    · simp only [hrb, ↓reduceIte] at hm
      refine ⟨dRes, fun st' => FmpzMpolyQAt st' bPtr B,
        by dsimp only; unfold FmpzMpolyQUnaryPre; simp only [↓reduceIte]; framecalc using hm,
        fun _ _ _ hExt h => fmpzMpolyQAt_mono hExt h,
        fun st' Res dRes' m' R' _ hm' => by
          dsimp only at hm'; unfold FmpzMpolyQUnaryPost FmpzMpolyQUnaryRest at hm'
          unfold FmpzMpolyQBinPost FmpzMpolyQBinRest; simp only [hrb, ↓reduceIte] at hm' ⊢;
          framecalc using hm',
        fun st' dRes' m' R' _ hm' => by
          dsimp only at hm'; unfold FmpzMpolyQUnaryFail FmpzMpolyQUnaryRest at hm'
          unfold FmpzMpolyQBinFail FmpzMpolyQBinRest; simp only [hrb, ↓reduceIte] at hm' ⊢;
          framecalc using hm'⟩
  · by_cases hrb : resPtr = bPtr
    · subst hrb; simp only [hra, ↓reduceIte] at hm
      obtain ⟨dA', hADom⟩ := withDom_intro (by framecalc using hm : (FmpzMpolyQAt st aPtr A ⋆ _) m)
      have hSl := sep_mono (M := m) (P := WithDom (FmpzMpolyQAt st resPtr B) dRes)
        (P' := WithDom (FmpzMpolyQSlot resPtr) dRes)
        (fun _ hw =>
          ⟨sep_mono2_mp (fun _ h => fmpzMpolyAt_to_slot h) (fun _ h =>
                fmpzMpolyAt_to_slot h) hw.1.2, hw.2⟩)
        (by framecalc using hADom)
      refine ⟨dA', fun _ => emp,
        by dsimp only; unfold FmpzMpolyQUnaryPre; simp only [hra, ↓reduceIte]; framecalc using hSl,
        fun _ _ _ _ h => h,
        fun st' Res dRes' m' R' _ hm' => by
          dsimp only at hm'; unfold FmpzMpolyQUnaryPost FmpzMpolyQUnaryRest at hm'
          unfold FmpzMpolyQBinPost FmpzMpolyQBinRest; simp only [hra, ↓reduceIte] at hm' ⊢
          have h1 := sep_mono (M := m') (P := WithDom (FmpzMpolyQAt st' aPtr A) dA')
            (P' := FmpzMpolyQAt st' aPtr A) (fun _ hw => hw.1) (by framecalc using hm')
          framecalc using h1,
        fun st' dRes' m' R' _ hm' => by
          dsimp only at hm'; unfold FmpzMpolyQUnaryFail FmpzMpolyQUnaryRest at hm'
          unfold FmpzMpolyQBinFail FmpzMpolyQBinRest; simp only [hra, ↓reduceIte] at hm' ⊢
          have h1 := sep_mono (M := m') (P := WithDom (FmpzMpolyQAt st' aPtr A) dA')
            (P' := FmpzMpolyQAt st' aPtr A) (fun _ hw => hw.1) (by framecalc using hm')
          framecalc using h1⟩
    · by_cases hab : aPtr = bPtr
      · subst hab; simp only [hra, ↓reduceIte] at hm
        rcases sep_iff.mp hm with ⟨m1, m2, hu, hd, ⟨_, hRest⟩, hR⟩
        have h0 := sep_iff.mpr ⟨m1, m2, hu, hd, hRest, hR⟩
        obtain ⟨dA', hADom⟩ :=
          withDom_intro (by framecalc using h0 : (FmpzMpolyQAt st aPtr A ⋆ _) m)
        refine ⟨dA', fun _ => emp,
          by dsimp only; unfold FmpzMpolyQUnaryPre; simp only [hra,
                ↓reduceIte]; framecalc using hADom,
          fun _ _ _ _ h => h,
          fun st' Res dRes' m' R' _ hm' => by
            dsimp only at hm'; unfold FmpzMpolyQUnaryPost FmpzMpolyQUnaryRest at hm'
            unfold FmpzMpolyQBinPost FmpzMpolyQBinRest; simp only [hra, ↓reduceIte] at hm' ⊢
            have h1 := sep_mono (M := m') (P := WithDom (FmpzMpolyQAt st' aPtr A) dA')
              (P' := FmpzMpolyQAt st' aPtr A) (fun _ hw => hw.1) (by framecalc using hm')
            framecalc using h1,
          fun st' dRes' m' R' _ hm' => by
            dsimp only at hm'; unfold FmpzMpolyQUnaryFail FmpzMpolyQUnaryRest at hm'
            unfold FmpzMpolyQBinFail FmpzMpolyQBinRest; simp only [hra, ↓reduceIte] at hm' ⊢
            have h1 := sep_mono (M := m') (P := WithDom (FmpzMpolyQAt st' aPtr A) dA')
              (P' := FmpzMpolyQAt st' aPtr A) (fun _ hw => hw.1) (by framecalc using hm')
            framecalc using h1⟩
      · simp only [hra, hrb, hab, ↓reduceIte] at hm
        obtain ⟨dA', hADom⟩ :=
          withDom_intro (by framecalc using hm : (FmpzMpolyQAt st aPtr A ⋆ _) m)
        refine ⟨dA', fun st' => FmpzMpolyQAt st' bPtr B,
          by dsimp only; unfold FmpzMpolyQUnaryPre; simp only [hra,
                ↓reduceIte]; framecalc using hADom,
          fun _ _ _ hExt h => fmpzMpolyQAt_mono hExt h,
          fun st' Res dRes' m' R' _ hm' => by
            dsimp only at hm'; unfold FmpzMpolyQUnaryPost FmpzMpolyQUnaryRest at hm'
            unfold FmpzMpolyQBinPost FmpzMpolyQBinRest;
            simp only [hra, hrb, hab, ↓reduceIte] at hm' ⊢
            have h1 := sep_mono (M := m') (P := WithDom (FmpzMpolyQAt st' aPtr A) dA')
              (P' := FmpzMpolyQAt st' aPtr A) (fun _ hw => hw.1) (by framecalc using hm')
            framecalc using h1,
          fun st' dRes' m' R' _ hm' => by
            dsimp only at hm'; unfold FmpzMpolyQUnaryFail FmpzMpolyQUnaryRest at hm'
            unfold FmpzMpolyQBinFail FmpzMpolyQBinRest;
            simp only [hra, hrb, hab, ↓reduceIte] at hm' ⊢
            have h1 := sep_mono (M := m') (P := WithDom (FmpzMpolyQAt st' aPtr A) dA')
              (P' := FmpzMpolyQAt st' aPtr A) (fun _ hw => hw.1) (by framecalc using hm')
            framecalc using h1⟩

theorem fmpzMpolyQBinPre_swap_ab {st : PoolState} {resPtr aPtr bPtr : BitVec 64}
    {A B : FmpzMpolyQ} {dRes : BitVec 64 → Prop} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (FmpzMpolyQBinPre st resPtr aPtr bPtr A B dRes ⋆ R) m) :
    (FmpzMpolyQBinPre st resPtr bPtr aPtr B A dRes ⋆ R) m := by
  unfold FmpzMpolyQBinPre at hm ⊢
  by_cases hra : resPtr = aPtr
  · subst hra; by_cases hrb : resPtr = bPtr
    · subst hrb; simp only [↓reduceIte] at hm ⊢
      rcases sep_iff.mp hm with ⟨m1, m2, hu, hd, ⟨hAB, hAt⟩, hR⟩
      subst hAB; exact sep_iff.mpr ⟨m1, m2, hu, hd, ⟨rfl, hAt⟩, hR⟩
    · have hbr : resPtr ≠ bPtr := hrb
      simp only [hbr, ↓reduceIte] at hm ⊢; framecalc using hm
  · by_cases hrb : resPtr = bPtr
    · subst hrb; simp only [hra, ↓reduceIte] at hm ⊢; framecalc using hm
    · by_cases hab : aPtr = bPtr
      · subst hab; simp only [hra, ↓reduceIte] at hm ⊢
        rcases sep_iff.mp hm with ⟨m1, m2, hu, hd, ⟨hAB, hRest⟩, hR⟩
        subst hAB; exact sep_iff.mpr ⟨m1, m2, hu, hd, ⟨rfl, hRest⟩, hR⟩
      · have hba : bPtr ≠ aPtr := Ne.symm hab
        simp only [hra, hrb, hab, hba, ↓reduceIte] at hm ⊢; framecalc using hm

theorem fmpzMpolyQBinRest_swap_ab {st : PoolState} {resPtr aPtr bPtr : BitVec 64}
    {A B : FmpzMpolyQ} {R : Mem 64 → Prop} {m : Mem 64}
    (hAB : aPtr = bPtr → A = B)
    (hm : (FmpzMpolyQBinRest st resPtr bPtr aPtr B A ⋆ R) m) :
    (FmpzMpolyQBinRest st resPtr aPtr bPtr A B ⋆ R) m := by
  unfold FmpzMpolyQBinRest at hm ⊢
  by_cases hra : resPtr = aPtr
  · subst hra; by_cases hrb : resPtr = bPtr
    · subst hrb; simp only [↓reduceIte] at hm ⊢; exact hm
    · simp only [hrb, ↓reduceIte] at hm ⊢; exact hm
  · by_cases hrb : resPtr = bPtr
    · subst hrb; simp only [hra, ↓reduceIte] at hm ⊢; exact hm
    · by_cases hab : aPtr = bPtr
      · subst hab; have h := hAB rfl; subst h; simp only [hra, ↓reduceIte] at hm ⊢; exact hm
      · have hba : bPtr ≠ aPtr := Ne.symm hab
        simp only [hra, hrb, hab, hba, ↓reduceIte] at hm ⊢; framecalc using hm

/-- View `aPtr` and `bPtr` inside `FmpzMpolyQBinPre` (collapsing the 5 aliasing modes to 2:
`aPtr = bPtr ∧ A = B` vs `aPtr ≠ bPtr`) with a `PoolState`-monotone restorer. -/
theorem fmpzMpolyQBinPre_view_ab {st : PoolState} {resPtr aPtr bPtr : BitVec 64}
    {A B : FmpzMpolyQ} {dRes : BitVec 64 → Prop} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (FmpzMpolyQBinPre st resPtr aPtr bPtr A B dRes ⋆ R) m) :
    (aPtr = bPtr ∧ A = B ∧
      ∃ (dA' : BitVec 64 → Prop) (F : PoolState → Mem 64 → Prop),
        (WithDom (FmpzMpolyQAt st aPtr A) dA' ⋆ F st ⋆ R) m ∧
        (∀ st1 st2 m1, st1.Extends st2 → F st1 m1 → F st2 m1) ∧
        ∀ st' m' R', st.Extends st' →
          (WithDom (FmpzMpolyQAt st' aPtr A) dA' ⋆ F st' ⋆ R') m' →
          (FmpzMpolyQBinPre st' resPtr aPtr bPtr A B dRes ⋆ R') m') ∨
    (aPtr ≠ bPtr ∧
      ∃ (dA' dB' : BitVec 64 → Prop) (F : PoolState → Mem 64 → Prop),
        (WithDom (FmpzMpolyQAt st aPtr A) dA' ⋆ WithDom (FmpzMpolyQAt st bPtr B) dB' ⋆ F st ⋆ R) m ∧
        (∀ st1 st2 m1, st1.Extends st2 → F st1 m1 → F st2 m1) ∧
        ∀ st' m' R', st.Extends st' →
          (WithDom (FmpzMpolyQAt st' aPtr A) dA' ⋆ WithDom (FmpzMpolyQAt st' bPtr B) dB' ⋆ F st' ⋆
            R') m' →
          (FmpzMpolyQBinPre st' resPtr aPtr bPtr A B dRes ⋆ R') m') := by
  unfold FmpzMpolyQBinPre at hm
  by_cases hra : resPtr = aPtr
  · subst hra; by_cases hrb : resPtr = bPtr
    · subst hrb; simp only [↓reduceIte] at hm
      rcases sep_iff.mp hm with ⟨m1, m2, hu, hd, ⟨hAB, hAt⟩, hR⟩
      subst hAB
      have h0 : (WithDom (FmpzMpolyQAt st resPtr A) dRes ⋆ R) m :=
        sep_iff.mpr ⟨m1, m2, hu, hd, hAt, hR⟩
      left; refine ⟨rfl, rfl, dRes, fun _ => emp, by dsimp only; framecalc using h0,
        fun _ _ _ _ h => h, fun st' m' R' _ hm' => ?_⟩
      dsimp only at hm'; unfold FmpzMpolyQBinPre; simp only [↓reduceIte]
      rcases sep_iff.mp (by framecalc using hm' : (WithDom (FmpzMpolyQAt st' resPtr A) dRes ⋆
            R') m')
        with ⟨mA, mB, hu', hd', h1, h2⟩
      exact sep_iff.mpr ⟨mA, mB, hu', hd', ⟨trivial, h1⟩, h2⟩
    · simp only [hrb, ↓reduceIte] at hm
      obtain ⟨dB', hBDom⟩ := withDom_intro (by framecalc using hm : (FmpzMpolyQAt st bPtr B ⋆ _) m)
      right; refine ⟨hrb, dRes, dB', fun _ => emp, by dsimp only; framecalc using hBDom,
        fun _ _ _ _ h => h, fun st' m' R' _ hm' => ?_⟩
      dsimp only at hm'; unfold FmpzMpolyQBinPre; simp only [hrb, ↓reduceIte]
      have h1 :=
        sep_mono (M := m') (P := WithDom (FmpzMpolyQAt st' bPtr B) dB') (P' :=
          FmpzMpolyQAt st' bPtr B)
        (fun _ hw => hw.1) (by framecalc using hm')
      framecalc using h1
  · by_cases hrb : resPtr = bPtr
    · subst hrb; simp only [hra, ↓reduceIte] at hm
      obtain ⟨dA', hADom⟩ := withDom_intro (by framecalc using hm : (FmpzMpolyQAt st aPtr A ⋆ _) m)
      right; refine ⟨Ne.symm hra, dA', dRes, fun _ => emp, by dsimp only; framecalc using hADom,
        fun _ _ _ _ h => h, fun st' m' R' _ hm' => ?_⟩
      dsimp only at hm'; unfold FmpzMpolyQBinPre; simp only [hra, ↓reduceIte]
      have h1 :=
        sep_mono (M := m') (P := WithDom (FmpzMpolyQAt st' aPtr A) dA') (P' :=
          FmpzMpolyQAt st' aPtr A)
        (fun _ hw => hw.1) (by framecalc using hm')
      framecalc using h1
    · by_cases hab : aPtr = bPtr
      · subst hab; simp only [hra, ↓reduceIte] at hm
        rcases sep_iff.mp hm with ⟨m1, m2, hu, hd, ⟨hAB, hRest⟩, hR⟩
        subst hAB
        have h0 := sep_iff.mpr ⟨m1, m2, hu, hd, hRest, hR⟩
        obtain ⟨dA', hADom⟩ :=
          withDom_intro (by framecalc using h0 : (FmpzMpolyQAt st aPtr A ⋆ _) m)
        left; refine ⟨rfl, rfl, dA', fun _ => WithDom (FmpzMpolyQSlot resPtr) dRes,
          by dsimp only; framecalc using hADom, fun _ _ _ _ h => h, fun st' m' R' _ hm' => ?_⟩
        dsimp only at hm'; unfold FmpzMpolyQBinPre; simp only [hra, ↓reduceIte]
        have h1 :=
          sep_mono (M := m') (P := WithDom (FmpzMpolyQAt st' aPtr A) dA') (P' :=
            FmpzMpolyQAt st' aPtr A)
          (fun _ hw => hw.1) (by framecalc using hm')
        rcases sep_iff.mp (by framecalc using h1 :
            ((WithDom (FmpzMpolyQSlot resPtr) dRes ⋆ FmpzMpolyQAt st' aPtr A) ⋆ R') m')
          with ⟨mA, mB, hu', hd', h1', h2'⟩
        exact sep_iff.mpr ⟨mA, mB, hu', hd', ⟨trivial, h1'⟩, h2'⟩
      · simp only [hra, hrb, hab, ↓reduceIte] at hm
        obtain ⟨dA', hADom⟩ :=
          withDom_intro (by framecalc using hm : (FmpzMpolyQAt st aPtr A ⋆ _) m)
        obtain ⟨dB', hBDom⟩ :=
          withDom_intro (by framecalc using hADom : (FmpzMpolyQAt st bPtr B ⋆ _) m)
        right; refine ⟨hab, dA', dB', fun _ => WithDom (FmpzMpolyQSlot resPtr) dRes,
          by dsimp only; framecalc using hBDom, fun _ _ _ _ h => h, fun st' m' R' _ hm' => ?_⟩
        dsimp only at hm'; unfold FmpzMpolyQBinPre; simp only [hra, hrb, hab, ↓reduceIte]
        have h1 :=
          sep_mono (M := m') (P := WithDom (FmpzMpolyQAt st' aPtr A) dA') (P' :=
            FmpzMpolyQAt st' aPtr A)
          (fun _ hw => hw.1) (by framecalc using hm')
        have h2 :=
          sep_mono (M := m') (P := WithDom (FmpzMpolyQAt st' bPtr B) dB') (P' :=
            FmpzMpolyQAt st' bPtr B)
          (fun _ hw => hw.1) (by framecalc using h1)
        framecalc using h2

theorem fmpzMpolyQBinPre_single_num_a {st : PoolState} {resPtr aPtr bPtr : BitVec 64}
    {A B : FmpzMpolyQ} {dRes : BitVec 64 → Prop} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (FmpzMpolyQBinPre st resPtr aPtr bPtr A B dRes ⋆ R) m) :
    ∃ (alA : Nat) (dA : BitVec 64 → Prop) (F : PoolState → Mem 64 → Prop),
      (WithDom (FmpzMpolyAtCap st aPtr A.num alA) dA ⋆ F st ⋆ R) m ∧
      (∀ st1 st2 m1, st1.Extends st2 → F st1 m1 → F st2 m1) ∧
      ∀ st' m' R', st.Extends st' →
        (WithDom (FmpzMpolyAtCap st' aPtr A.num alA) dA ⋆ F st' ⋆ R') m' →
        (FmpzMpolyQBinPre st' resPtr aPtr bPtr A B dRes ⋆ R') m' := by
  rcases fmpzMpolyQBinPre_view_ab hm with ⟨hab, hAB, dA', F0, hA, hF0m, hRest⟩ |
      ⟨_, dA', dB', F0, hABm, hF0m, hRest⟩
  · have ⟨_, hnvA⟩ :=
      fmpzMpolyQAt_withDom_nvars_lt (by framecalc using hA : (WithDom (FmpzMpolyQAt st aPtr A) dA' ⋆
            _) m)
    have hcanA : mpolyQIsCanonical A := by
      rcases sep_iff.mp (by framecalc using hA : (WithDom (FmpzMpolyQAt st aPtr A) dA' ⋆ _) m)
        with ⟨_, _, _, _, ⟨ha, _⟩, _⟩; exact ha.1
    obtain ⟨dN, dD, hdEq, hSp⟩ := withDom_sep_split (withDom_mono_pred
      (P' := FmpzMpolyAt st aPtr A.num ⋆ FmpzMpolyAt st (aPtr + 40#64) A.den) (fun _ h => h.2)
      (by framecalc using hA : (WithDom (FmpzMpolyQAt st aPtr A) dA' ⋆ _) m))
    obtain ⟨alN, hNCap⟩ :=
      fmpzMpolyAt_withDom_to_cap hnvA
        (by framecalc using hSp : (WithDom (FmpzMpolyAt st aPtr A.num) dN ⋆ _) m)
    refine ⟨alN, dN, fun st' => WithDom (FmpzMpolyAt st' (aPtr + 40#64) A.den) dD ⋆ F0 st',
      by dsimp only; framecalc using hNCap,
      fun st1 st2 m1 hExt h => sep_mono2_mp (fun _ hw => ⟨FmpzMpolyAt.mono hExt hw.1, hw.2⟩)
        (fun _ hf => hF0m st1 st2 _ hExt hf) h,
      fun st' m' R' hExt hm' => ?_⟩
    dsimp only at hm'
    have hN1 := withDom_mono_pred (fun _ ha => fmpzMpolyAtCap_to_at ha)
      (by framecalc using hm' : (WithDom (FmpzMpolyAtCap st' aPtr A.num alN) dN ⋆ _) m')
    have hM := withDom_sep_merge (by framecalc using hN1 :
      (WithDom (FmpzMpolyAt st' aPtr A.num) dN ⋆ WithDom (FmpzMpolyAt st' (aPtr + 40#64) A.den) dD ⋆
        _) m')
    have hAQ :=
      sep_mono (P :=
            WithDom (FmpzMpolyAt st' aPtr A.num ⋆ FmpzMpolyAt st' (aPtr + 40#64) A.den) (fun k =>
              dN k ∨ dD k))
      (P' := WithDom (FmpzMpolyQAt st' aPtr A) dA')
      (fun _ hw => ⟨⟨hcanA, hw.1⟩, fun k => (hw.2 k).trans (hdEq k).symm⟩) hM
    exact hRest st' m' R' hExt (by framecalc using hAQ)
  · have ⟨_, hnvA⟩ :=
      fmpzMpolyQAt_withDom_nvars_lt
        (by framecalc using hABm : (WithDom (FmpzMpolyQAt st aPtr A) dA' ⋆ _) m)
    have hcanA : mpolyQIsCanonical A := by
      rcases sep_iff.mp (by framecalc using hABm : (WithDom (FmpzMpolyQAt st aPtr A) dA' ⋆ _) m)
        with ⟨_, _, _, _, ⟨ha, _⟩, _⟩; exact ha.1
    obtain ⟨dN, dD, hdEq, hSp⟩ := withDom_sep_split (withDom_mono_pred
      (P' := FmpzMpolyAt st aPtr A.num ⋆ FmpzMpolyAt st (aPtr + 40#64) A.den) (fun _ h => h.2)
      (by framecalc using hABm : (WithDom (FmpzMpolyQAt st aPtr A) dA' ⋆ _) m))
    obtain ⟨alN, hNCap⟩ :=
      fmpzMpolyAt_withDom_to_cap hnvA
        (by framecalc using hSp : (WithDom (FmpzMpolyAt st aPtr A.num) dN ⋆ _) m)
    refine ⟨alN, dN, fun st' => WithDom (FmpzMpolyAt st' (aPtr + 40#64) A.den) dD ⋆
        WithDom (FmpzMpolyQAt st' bPtr B) dB' ⋆ F0 st',
      by dsimp only; framecalc using hNCap,
      fun st1 st2 m1 hExt h =>
        sep_mono2_mp (fun _ h1 => sep_mono2_mp (fun _ hw => ⟨FmpzMpolyAt.mono hExt hw.1, hw.2⟩)
          (fun _ hw => ⟨fmpzMpolyQAt_mono hExt hw.1, hw.2⟩) h1)
          (fun _ hf => hF0m st1 st2 _ hExt hf) h,
      fun st' m' R' hExt hm' => ?_⟩
    dsimp only at hm'
    have hN1 := withDom_mono_pred (fun _ ha => fmpzMpolyAtCap_to_at ha)
      (by framecalc using hm' : (WithDom (FmpzMpolyAtCap st' aPtr A.num alN) dN ⋆ _) m')
    have hM := withDom_sep_merge (by framecalc using hN1 :
      (WithDom (FmpzMpolyAt st' aPtr A.num) dN ⋆ WithDom (FmpzMpolyAt st' (aPtr + 40#64) A.den) dD ⋆
        _) m')
    have hAQ :=
      sep_mono (P :=
            WithDom (FmpzMpolyAt st' aPtr A.num ⋆ FmpzMpolyAt st' (aPtr + 40#64) A.den) (fun k =>
              dN k ∨ dD k))
      (P' := WithDom (FmpzMpolyQAt st' aPtr A) dA')
      (fun _ hw => ⟨⟨hcanA, hw.1⟩, fun k => (hw.2 k).trans (hdEq k).symm⟩) hM
    exact hRest st' m' R' hExt (by framecalc using hAQ)

theorem fmpzMpolyQBinPre_single_den_a {st : PoolState} {resPtr aPtr bPtr : BitVec 64}
    {A B : FmpzMpolyQ} {dRes : BitVec 64 → Prop} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (FmpzMpolyQBinPre st resPtr aPtr bPtr A B dRes ⋆ R) m) :
    ∃ (alA : Nat) (dA : BitVec 64 → Prop) (F : PoolState → Mem 64 → Prop),
      (WithDom (FmpzMpolyAtCap st (aPtr + 40#64) A.den alA) dA ⋆ F st ⋆ R) m ∧
      (∀ st1 st2 m1, st1.Extends st2 → F st1 m1 → F st2 m1) ∧
      ∀ st' m' R', st.Extends st' →
        (WithDom (FmpzMpolyAtCap st' (aPtr + 40#64) A.den alA) dA ⋆ F st' ⋆ R') m' →
        (FmpzMpolyQBinPre st' resPtr aPtr bPtr A B dRes ⋆ R') m' := by
  rcases fmpzMpolyQBinPre_view_ab hm with ⟨hab, hAB, dA', F0, hA, hF0m, hRest⟩ |
      ⟨_, dA', dB', F0, hABm, hF0m, hRest⟩
  · have ⟨_, hnvA⟩ :=
      fmpzMpolyQAt_withDom_nvars_lt (by framecalc using hA : (WithDom (FmpzMpolyQAt st aPtr A) dA' ⋆
            _) m)
    have hcanA : mpolyQIsCanonical A := by
      rcases sep_iff.mp (by framecalc using hA : (WithDom (FmpzMpolyQAt st aPtr A) dA' ⋆ _) m)
        with ⟨_, _, _, _, ⟨ha, _⟩, _⟩; exact ha.1
    obtain ⟨dN, dD, hdEq, hSp⟩ := withDom_sep_split (withDom_mono_pred
      (P' := FmpzMpolyAt st aPtr A.num ⋆ FmpzMpolyAt st (aPtr + 40#64) A.den) (fun _ h => h.2)
      (by framecalc using hA : (WithDom (FmpzMpolyQAt st aPtr A) dA' ⋆ _) m))
    obtain ⟨alD, hDCap⟩ := fmpzMpolyAt_withDom_to_cap (by rw [← hcanA.1]; exact hnvA)
      (by framecalc using hSp : (WithDom (FmpzMpolyAt st (aPtr + 40#64) A.den) dD ⋆ _) m)
    refine ⟨alD, dD, fun st' => WithDom (FmpzMpolyAt st' aPtr A.num) dN ⋆ F0 st',
      by dsimp only; framecalc using hDCap,
      fun st1 st2 m1 hExt h => sep_mono2_mp (fun _ hw => ⟨FmpzMpolyAt.mono hExt hw.1, hw.2⟩)
        (fun _ hf => hF0m st1 st2 _ hExt hf) h,
      fun st' m' R' hExt hm' => ?_⟩
    dsimp only at hm'
    have hD1 := withDom_mono_pred (fun _ ha => fmpzMpolyAtCap_to_at ha)
      (by framecalc using hm' : (WithDom (FmpzMpolyAtCap st' (aPtr + 40#64) A.den alD) dD ⋆ _) m')
    have hM := withDom_sep_merge (by framecalc using hD1 :
      (WithDom (FmpzMpolyAt st' aPtr A.num) dN ⋆ WithDom (FmpzMpolyAt st' (aPtr + 40#64) A.den) dD ⋆
        _) m')
    have hAQ :=
      sep_mono (P :=
            WithDom (FmpzMpolyAt st' aPtr A.num ⋆ FmpzMpolyAt st' (aPtr + 40#64) A.den) (fun k =>
              dN k ∨ dD k))
      (P' := WithDom (FmpzMpolyQAt st' aPtr A) dA')
      (fun _ hw => ⟨⟨hcanA, hw.1⟩, fun k => (hw.2 k).trans (hdEq k).symm⟩) hM
    exact hRest st' m' R' hExt (by framecalc using hAQ)
  · have ⟨_, hnvA⟩ :=
      fmpzMpolyQAt_withDom_nvars_lt
        (by framecalc using hABm : (WithDom (FmpzMpolyQAt st aPtr A) dA' ⋆ _) m)
    have hcanA : mpolyQIsCanonical A := by
      rcases sep_iff.mp (by framecalc using hABm : (WithDom (FmpzMpolyQAt st aPtr A) dA' ⋆ _) m)
        with ⟨_, _, _, _, ⟨ha, _⟩, _⟩; exact ha.1
    obtain ⟨dN, dD, hdEq, hSp⟩ := withDom_sep_split (withDom_mono_pred
      (P' := FmpzMpolyAt st aPtr A.num ⋆ FmpzMpolyAt st (aPtr + 40#64) A.den) (fun _ h => h.2)
      (by framecalc using hABm : (WithDom (FmpzMpolyQAt st aPtr A) dA' ⋆ _) m))
    obtain ⟨alD, hDCap⟩ := fmpzMpolyAt_withDom_to_cap (by rw [← hcanA.1]; exact hnvA)
      (by framecalc using hSp : (WithDom (FmpzMpolyAt st (aPtr + 40#64) A.den) dD ⋆ _) m)
    refine ⟨alD, dD, fun st' => WithDom (FmpzMpolyAt st' aPtr A.num) dN ⋆
        WithDom (FmpzMpolyQAt st' bPtr B) dB' ⋆ F0 st',
      by dsimp only; framecalc using hDCap,
      fun st1 st2 m1 hExt h =>
        sep_mono2_mp (fun _ h1 => sep_mono2_mp (fun _ hw => ⟨FmpzMpolyAt.mono hExt hw.1, hw.2⟩)
          (fun _ hw => ⟨fmpzMpolyQAt_mono hExt hw.1, hw.2⟩) h1)
          (fun _ hf => hF0m st1 st2 _ hExt hf) h,
      fun st' m' R' hExt hm' => ?_⟩
    dsimp only at hm'
    have hD1 := withDom_mono_pred (fun _ ha => fmpzMpolyAtCap_to_at ha)
      (by framecalc using hm' : (WithDom (FmpzMpolyAtCap st' (aPtr + 40#64) A.den alD) dD ⋆ _) m')
    have hM := withDom_sep_merge (by framecalc using hD1 :
      (WithDom (FmpzMpolyAt st' aPtr A.num) dN ⋆ WithDom (FmpzMpolyAt st' (aPtr + 40#64) A.den) dD ⋆
        _) m')
    have hAQ :=
      sep_mono (P :=
            WithDom (FmpzMpolyAt st' aPtr A.num ⋆ FmpzMpolyAt st' (aPtr + 40#64) A.den) (fun k =>
              dN k ∨ dD k))
      (P' := WithDom (FmpzMpolyQAt st' aPtr A) dA')
      (fun _ hw => ⟨⟨hcanA, hw.1⟩, fun k => (hw.2 k).trans (hdEq k).symm⟩) hM
    exact hRest st' m' R' hExt (by framecalc using hAQ)

/-- Build `FmpzMpolyBinCapPre` for a fresh `dstPtr` reading `(aPtr + off, bPtr + off)`
(same field: `num/num` with `off = 0` or `den/den` with `off = 40`). -/
theorem fmpzMpolyQBinPre_pair_num {st : PoolState} {dstPtr resPtr aPtr bPtr : BitVec 64}
    {A B : FmpzMpolyQ} {alDst : Nat} {dDst dRes : BitVec 64 → Prop}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (WithDom (FmpzMpolySlotCap dstPtr alDst) dDst ⋆
      FmpzMpolyQBinPre st resPtr aPtr bPtr A B dRes ⋆ R) m) :
    ∃ (al1 al2 : Nat) (d1 d2 : BitVec 64 → Prop) (F : PoolState → Mem 64 → Prop),
      (FmpzMpolyBinCapPre st dstPtr aPtr bPtr A.num B.num alDst al1 al2 dDst d1 d2 ⋆ F st ⋆ R) m ∧
      (∀ st1 st2 m1, st1.Extends st2 → F st1 m1 → F st2 m1) ∧
      (∀ st' Res alDst' dDst' m' R', st.Extends st' →
        (FmpzMpolyBinCapPost st' dstPtr aPtr bPtr A.num B.num Res alDst' al1 al2 dDst' d1 d2 ⋆
          F st' ⋆ R') m' →
        (WithDom (FmpzMpolyAtCap st' dstPtr Res alDst') dDst' ⋆
         FmpzMpolyQBinPre st' resPtr aPtr bPtr A B dRes ⋆ R') m') ∧
      (∀ st' alDst' dDst' m' R', st.Extends st' →
        (FmpzMpolyBinCapFail st' dstPtr aPtr bPtr A.num B.num alDst' al1 al2 dDst' d1 d2 ⋆ F st' ⋆
          R') m' →
        (WithDom (FmpzMpolySlotCap dstPtr alDst') dDst' ⋆
         FmpzMpolyQBinPre st' resPtr aPtr bPtr A B dRes ⋆ R') m') := by
  rcases fmpzMpolyQBinPre_view_ab (by framecalc using hm :
      (FmpzMpolyQBinPre st resPtr aPtr bPtr A B dRes ⋆
        (WithDom (FmpzMpolySlotCap dstPtr alDst) dDst ⋆ R)) m)
    with ⟨hab, hAB, dA', F0, hA, hF0m, hRest⟩ | ⟨habNe, dA', dB', F0, hABm, hF0m, hRest⟩
  · subst hab; subst hAB
    have ⟨_, hnvA⟩ :=
      fmpzMpolyQAt_withDom_nvars_lt (by framecalc using hA : (WithDom (FmpzMpolyQAt st aPtr A) dA' ⋆
            _) m)
    have hcanA : mpolyQIsCanonical A := by
      rcases sep_iff.mp (by framecalc using hA : (WithDom (FmpzMpolyQAt st aPtr A) dA' ⋆ _) m)
        with ⟨_, _, _, _, ⟨ha, _⟩, _⟩; exact ha.1
    obtain ⟨dN, dD, hdEq, hSp⟩ := withDom_sep_split (withDom_mono_pred
      (P' := FmpzMpolyAt st aPtr A.num ⋆ FmpzMpolyAt st (aPtr + 40#64) A.den) (fun _ h => h.2)
      (by framecalc using hA : (WithDom (FmpzMpolyQAt st aPtr A) dA' ⋆ _) m))
    obtain ⟨alN, hNCap⟩ :=
      fmpzMpolyAt_withDom_to_cap hnvA
        (by framecalc using hSp : (WithDom (FmpzMpolyAt st aPtr A.num) dN ⋆ _) m)
    have hNeDA : dstPtr ≠ aPtr := fmpzMpolySlot_at_ne (m := m) (by
      have h0 :=
        sep_mono (M := m) (P := WithDom (FmpzMpolySlotCap dstPtr alDst) dDst) (P' :=
          FmpzMpolySlot dstPtr)
        (fun _ hw => fmpzMpolySlotCap_to_slot hw.1) (by framecalc using hNCap)
      have h1 :=
        sep_mono (M := m) (P := WithDom (FmpzMpolyAtCap st aPtr A.num alN) dN) (P' :=
          FmpzMpolyAt st aPtr A.num)
        (fun _ hw => fmpzMpolyAtCap_to_at hw.1) (by framecalc using h0)
      framecalc using h1)
    refine ⟨alN, alN, dN, dN, fun st' => WithDom (FmpzMpolyAt st' (aPtr + 40#64) A.den) dD ⋆ F0 st',
      by dsimp only; unfold FmpzMpolyBinCapPre; simp only [hNeDA, ↓reduceIte]
         have h0 : ((WithDom (FmpzMpolySlotCap dstPtr alDst) dDst ⋆
           WithDom (FmpzMpolyAtCap st aPtr A.num alN) dN) ⋆
           ((WithDom (FmpzMpolyAt st (aPtr + 40#64) A.den) dD ⋆ F0 st) ⋆ R)) m := by
             framecalc using hNCap
         rcases sep_iff.mp h0 with ⟨m1, m2, hu, hd, h1, h2⟩
         rw [sep_assoc]; exact sep_iff.mpr ⟨m1, m2, hu, hd, ⟨trivial, h1⟩, h2⟩,
      fun st1 st2 m1 hExt h => sep_mono2_mp (fun _ hw => ⟨FmpzMpolyAt.mono hExt hw.1, hw.2⟩)
        (fun _ hf => hF0m st1 st2 _ hExt hf) h,
      fun st' Res alDst' dDst' m' R' hExt hm' => by
        dsimp only at hm'; unfold FmpzMpolyBinCapPost FmpzMpolyBinCapRest at hm'
        simp only [hNeDA, ↓reduceIte] at hm'
        have hN1 := withDom_mono_pred (fun _ ha => fmpzMpolyAtCap_to_at ha)
          (by framecalc using hm' : (WithDom (FmpzMpolyAtCap st' aPtr A.num alN) dN ⋆ _) m')
        have hM := withDom_sep_merge (by framecalc using hN1 :
          (WithDom (FmpzMpolyAt st' aPtr A.num) dN ⋆
            WithDom (FmpzMpolyAt st' (aPtr + 40#64) A.den) dD ⋆ _) m')
        have hAQ :=
          sep_mono (P :=
                WithDom (FmpzMpolyAt st' aPtr A.num ⋆
                      FmpzMpolyAt st' (aPtr + 40#64) A.den) (fun k => dN k ∨ dD k))
          (P' := WithDom (FmpzMpolyQAt st' aPtr A) dA')
          (fun _ hw => ⟨⟨hcanA, hw.1⟩, fun k => (hw.2 k).trans (hdEq k).symm⟩) hM
        have hQ :=
          hRest st' m' (WithDom (FmpzMpolyAtCap st' dstPtr Res alDst') dDst' ⋆
                R') hExt (by framecalc using hAQ)
        framecalc using hQ,
      fun st' alDst' dDst' m' R' hExt hm' => by
        dsimp only at hm'; unfold FmpzMpolyBinCapFail FmpzMpolyBinCapRest at hm'
        simp only [hNeDA, ↓reduceIte] at hm'
        have hN1 := withDom_mono_pred (fun _ ha => fmpzMpolyAtCap_to_at ha)
          (by framecalc using hm' : (WithDom (FmpzMpolyAtCap st' aPtr A.num alN) dN ⋆ _) m')
        have hM := withDom_sep_merge (by framecalc using hN1 :
          (WithDom (FmpzMpolyAt st' aPtr A.num) dN ⋆
            WithDom (FmpzMpolyAt st' (aPtr + 40#64) A.den) dD ⋆ _) m')
        have hAQ :=
          sep_mono (P :=
                WithDom (FmpzMpolyAt st' aPtr A.num ⋆
                      FmpzMpolyAt st' (aPtr + 40#64) A.den) (fun k => dN k ∨ dD k))
          (P' := WithDom (FmpzMpolyQAt st' aPtr A) dA')
          (fun _ hw => ⟨⟨hcanA, hw.1⟩, fun k => (hw.2 k).trans (hdEq k).symm⟩) hM
        have hQ :=
          hRest st' m' (WithDom (FmpzMpolySlotCap dstPtr alDst') dDst' ⋆
                R') hExt (by framecalc using hAQ)
        framecalc using hQ⟩
  · have ⟨_, hnvA⟩ :=
      fmpzMpolyQAt_withDom_nvars_lt
        (by framecalc using hABm : (WithDom (FmpzMpolyQAt st aPtr A) dA' ⋆ _) m)
    have ⟨_, hnvB⟩ :=
      fmpzMpolyQAt_withDom_nvars_lt
        (by framecalc using hABm : (WithDom (FmpzMpolyQAt st bPtr B) dB' ⋆ _) m)
    have hcanA : mpolyQIsCanonical A := by
      rcases sep_iff.mp (by framecalc using hABm : (WithDom (FmpzMpolyQAt st aPtr A) dA' ⋆ _) m)
        with ⟨_, _, _, _, ⟨ha, _⟩, _⟩; exact ha.1
    have hcanB : mpolyQIsCanonical B := by
      rcases sep_iff.mp (by framecalc using hABm : (WithDom (FmpzMpolyQAt st bPtr B) dB' ⋆ _) m)
        with ⟨_, _, _, _, ⟨hb, _⟩, _⟩; exact hb.1
    obtain ⟨dAN, dAD, hdAEq, hSpA⟩ := withDom_sep_split (withDom_mono_pred
      (P' := FmpzMpolyAt st aPtr A.num ⋆ FmpzMpolyAt st (aPtr + 40#64) A.den) (fun _ h => h.2)
      (by framecalc using hABm : (WithDom (FmpzMpolyQAt st aPtr A) dA' ⋆ _) m))
    obtain ⟨dBN, dBD, hdBEq, hSpB⟩ := withDom_sep_split (withDom_mono_pred
      (P' := FmpzMpolyAt st bPtr B.num ⋆ FmpzMpolyAt st (bPtr + 40#64) B.den) (fun _ h => h.2)
      (by framecalc using hSpA : (WithDom (FmpzMpolyQAt st bPtr B) dB' ⋆ _) m))
    obtain ⟨alAN, hANC⟩ :=
      fmpzMpolyAt_withDom_to_cap hnvA
        (by framecalc using hSpB : (WithDom (FmpzMpolyAt st aPtr A.num) dAN ⋆ _) m)
    obtain ⟨alBN, hBNC⟩ :=
      fmpzMpolyAt_withDom_to_cap hnvB
        (by framecalc using hANC : (WithDom (FmpzMpolyAt st bPtr B.num) dBN ⋆ _) m)
    have hNeDA : dstPtr ≠ aPtr := fmpzMpolySlot_at_ne (m := m) (by
      have h0 :=
        sep_mono (M := m) (P := WithDom (FmpzMpolySlotCap dstPtr alDst) dDst) (P' :=
          FmpzMpolySlot dstPtr)
        (fun _ hw => fmpzMpolySlotCap_to_slot hw.1) (by framecalc using hBNC)
      have h1 :=
        sep_mono (M := m) (P := WithDom (FmpzMpolyAtCap st aPtr A.num alAN) dAN) (P' :=
          FmpzMpolyAt st aPtr A.num)
        (fun _ hw => fmpzMpolyAtCap_to_at hw.1) (by framecalc using h0)
      framecalc using h1)
    have hNeDB : dstPtr ≠ bPtr := fmpzMpolySlot_at_ne (m := m) (by
      have h0 :=
        sep_mono (M := m) (P := WithDom (FmpzMpolySlotCap dstPtr alDst) dDst) (P' :=
          FmpzMpolySlot dstPtr)
        (fun _ hw => fmpzMpolySlotCap_to_slot hw.1) (by framecalc using hBNC)
      have h1 :=
        sep_mono (M := m) (P := WithDom (FmpzMpolyAtCap st bPtr B.num alBN) dBN) (P' :=
          FmpzMpolyAt st bPtr B.num)
        (fun _ hw => fmpzMpolyAtCap_to_at hw.1) (by framecalc using h0)
      framecalc using h1)
    refine ⟨alAN, alBN, dAN, dBN, fun st' => WithDom (FmpzMpolyAt st' (aPtr + 40#64) A.den) dAD ⋆
        WithDom (FmpzMpolyAt st' (bPtr + 40#64) B.den) dBD ⋆ F0 st',
      by dsimp only; unfold FmpzMpolyBinCapPre; simp only [hNeDA, hNeDB, habNe,
            ↓reduceIte]; framecalc using hBNC,
      fun st1 st2 m1 hExt h =>
        sep_mono2_mp (fun _ h1 => sep_mono2_mp (fun _ hw => ⟨FmpzMpolyAt.mono hExt hw.1, hw.2⟩)
          (fun _ hw => ⟨FmpzMpolyAt.mono hExt hw.1, hw.2⟩) h1)
          (fun _ hf => hF0m st1 st2 _ hExt hf) h,
      fun st' Res alDst' dDst' m' R' hExt hm' => by
        dsimp only at hm'; unfold FmpzMpolyBinCapPost FmpzMpolyBinCapRest at hm'
        simp only [hNeDA, hNeDB, habNe, ↓reduceIte] at hm'
        have hAN1 := withDom_mono_pred (fun _ ha => fmpzMpolyAtCap_to_at ha)
          (by framecalc using hm' : (WithDom (FmpzMpolyAtCap st' aPtr A.num alAN) dAN ⋆ _) m')
        have hBN1 := withDom_mono_pred (fun _ hb => fmpzMpolyAtCap_to_at hb)
          (by framecalc using hAN1 : (WithDom (FmpzMpolyAtCap st' bPtr B.num alBN) dBN ⋆ _) m')
        have hAM := withDom_sep_merge (by framecalc using hBN1 :
          (WithDom (FmpzMpolyAt st' aPtr A.num) dAN ⋆
            WithDom (FmpzMpolyAt st' (aPtr + 40#64) A.den) dAD ⋆ _) m')
        have hBM := withDom_sep_merge (by framecalc using hAM :
          (WithDom (FmpzMpolyAt st' bPtr B.num) dBN ⋆
            WithDom (FmpzMpolyAt st' (bPtr + 40#64) B.den) dBD ⋆ _) m')
        have hAQ :=
          sep_mono (M := m') (P :=
                WithDom (FmpzMpolyAt st' aPtr A.num ⋆
                      FmpzMpolyAt st' (aPtr + 40#64) A.den) (fun k => dAN k ∨ dAD k))
          (P' := WithDom (FmpzMpolyQAt st' aPtr A) dA')
          (fun _ hw => ⟨⟨hcanA, hw.1⟩,
                fun k => (hw.2 k).trans (hdAEq k).symm⟩) (by framecalc using hBM)
        have hBQ :=
          sep_mono (M := m') (P :=
                WithDom (FmpzMpolyAt st' bPtr B.num ⋆
                      FmpzMpolyAt st' (bPtr + 40#64) B.den) (fun k => dBN k ∨ dBD k))
          (P' := WithDom (FmpzMpolyQAt st' bPtr B) dB')
          (fun _ hw => ⟨⟨hcanB, hw.1⟩,
                fun k => (hw.2 k).trans (hdBEq k).symm⟩) (by framecalc using hAQ)
        have hQ :=
          hRest st' m' (WithDom (FmpzMpolyAtCap st' dstPtr Res alDst') dDst' ⋆
                R') hExt (by framecalc using hBQ)
        framecalc using hQ,
      fun st' alDst' dDst' m' R' hExt hm' => by
        dsimp only at hm'; unfold FmpzMpolyBinCapFail FmpzMpolyBinCapRest at hm'
        simp only [hNeDA, hNeDB, habNe, ↓reduceIte] at hm'
        have hAN1 := withDom_mono_pred (fun _ ha => fmpzMpolyAtCap_to_at ha)
          (by framecalc using hm' : (WithDom (FmpzMpolyAtCap st' aPtr A.num alAN) dAN ⋆ _) m')
        have hBN1 := withDom_mono_pred (fun _ hb => fmpzMpolyAtCap_to_at hb)
          (by framecalc using hAN1 : (WithDom (FmpzMpolyAtCap st' bPtr B.num alBN) dBN ⋆ _) m')
        have hAM := withDom_sep_merge (by framecalc using hBN1 :
          (WithDom (FmpzMpolyAt st' aPtr A.num) dAN ⋆
            WithDom (FmpzMpolyAt st' (aPtr + 40#64) A.den) dAD ⋆ _) m')
        have hBM := withDom_sep_merge (by framecalc using hAM :
          (WithDom (FmpzMpolyAt st' bPtr B.num) dBN ⋆
            WithDom (FmpzMpolyAt st' (bPtr + 40#64) B.den) dBD ⋆ _) m')
        have hAQ :=
          sep_mono (M := m') (P :=
                WithDom (FmpzMpolyAt st' aPtr A.num ⋆
                      FmpzMpolyAt st' (aPtr + 40#64) A.den) (fun k => dAN k ∨ dAD k))
          (P' := WithDom (FmpzMpolyQAt st' aPtr A) dA')
          (fun _ hw => ⟨⟨hcanA, hw.1⟩,
                fun k => (hw.2 k).trans (hdAEq k).symm⟩) (by framecalc using hBM)
        have hBQ :=
          sep_mono (M := m') (P :=
                WithDom (FmpzMpolyAt st' bPtr B.num ⋆
                      FmpzMpolyAt st' (bPtr + 40#64) B.den) (fun k => dBN k ∨ dBD k))
          (P' := WithDom (FmpzMpolyQAt st' bPtr B) dB')
          (fun _ hw => ⟨⟨hcanB, hw.1⟩,
                fun k => (hw.2 k).trans (hdBEq k).symm⟩) (by framecalc using hAQ)
        have hQ :=
          hRest st' m' (WithDom (FmpzMpolySlotCap dstPtr alDst') dDst' ⋆
                R') hExt (by framecalc using hBQ)
        framecalc using hQ⟩

theorem fmpzMpolyQBinPre_pair_den {st : PoolState} {dstPtr resPtr aPtr bPtr : BitVec 64}
    {A B : FmpzMpolyQ} {alDst : Nat} {dDst dRes : BitVec 64 → Prop}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (WithDom (FmpzMpolySlotCap dstPtr alDst) dDst ⋆
      FmpzMpolyQBinPre st resPtr aPtr bPtr A B dRes ⋆ R) m) :
    ∃ (al1 al2 : Nat) (d1 d2 : BitVec 64 → Prop) (F : PoolState → Mem 64 → Prop),
      (FmpzMpolyBinCapPre st dstPtr (aPtr + 40#64) (bPtr +
            40#64) A.den B.den alDst al1 al2 dDst d1 d2 ⋆
       F st ⋆ R) m ∧
      (∀ st1 st2 m1, st1.Extends st2 → F st1 m1 → F st2 m1) ∧
      (∀ st' Res alDst' dDst' m' R', st.Extends st' →
        (FmpzMpolyBinCapPost st' dstPtr (aPtr + 40#64) (bPtr + 40#64) A.den B.den Res alDst' al1 al2
          dDst' d1 d2 ⋆ F st' ⋆ R') m' →
        (WithDom (FmpzMpolyAtCap st' dstPtr Res alDst') dDst' ⋆
         FmpzMpolyQBinPre st' resPtr aPtr bPtr A B dRes ⋆ R') m') ∧
      (∀ st' alDst' dDst' m' R', st.Extends st' →
        (FmpzMpolyBinCapFail st' dstPtr (aPtr + 40#64) (bPtr + 40#64) A.den B.den alDst' al1 al2
          dDst' d1 d2 ⋆ F st' ⋆ R') m' →
        (WithDom (FmpzMpolySlotCap dstPtr alDst') dDst' ⋆
         FmpzMpolyQBinPre st' resPtr aPtr bPtr A B dRes ⋆ R') m') := by
  rcases fmpzMpolyQBinPre_view_ab (by framecalc using hm :
      (FmpzMpolyQBinPre st resPtr aPtr bPtr A B dRes ⋆
        (WithDom (FmpzMpolySlotCap dstPtr alDst) dDst ⋆ R)) m)
    with ⟨hab, hAB, dA', F0, hA, hF0m, hRest⟩ | ⟨habNe, dA', dB', F0, hABm, hF0m, hRest⟩
  · subst hab; subst hAB
    have ⟨_, hnvA⟩ :=
      fmpzMpolyQAt_withDom_nvars_lt (by framecalc using hA : (WithDom (FmpzMpolyQAt st aPtr A) dA' ⋆
            _) m)
    have hcanA : mpolyQIsCanonical A := by
      rcases sep_iff.mp (by framecalc using hA : (WithDom (FmpzMpolyQAt st aPtr A) dA' ⋆ _) m)
        with ⟨_, _, _, _, ⟨ha, _⟩, _⟩; exact ha.1
    obtain ⟨dN, dD, hdEq, hSp⟩ := withDom_sep_split (withDom_mono_pred
      (P' := FmpzMpolyAt st aPtr A.num ⋆ FmpzMpolyAt st (aPtr + 40#64) A.den) (fun _ h => h.2)
      (by framecalc using hA : (WithDom (FmpzMpolyQAt st aPtr A) dA' ⋆ _) m))
    obtain ⟨alD, hDCap⟩ := fmpzMpolyAt_withDom_to_cap (by rw [← hcanA.1]; exact hnvA)
      (by framecalc using hSp : (WithDom (FmpzMpolyAt st (aPtr + 40#64) A.den) dD ⋆ _) m)
    have hNeDA : dstPtr ≠ aPtr + 40#64 := fmpzMpolySlot_at_ne (m := m) (by
      have h0 :=
        sep_mono (M := m) (P := WithDom (FmpzMpolySlotCap dstPtr alDst) dDst) (P' :=
          FmpzMpolySlot dstPtr)
        (fun _ hw => fmpzMpolySlotCap_to_slot hw.1) (by framecalc using hDCap)
      have h1 := sep_mono (M := m) (P := WithDom (FmpzMpolyAtCap st (aPtr + 40#64) A.den alD) dD)
        (P' := FmpzMpolyAt st (aPtr + 40#64) A.den) (fun _ hw =>
              fmpzMpolyAtCap_to_at hw.1) (by framecalc using h0)
      framecalc using h1)
    refine ⟨alD, alD, dD, dD, fun st' => WithDom (FmpzMpolyAt st' aPtr A.num) dN ⋆ F0 st',
      by dsimp only; unfold FmpzMpolyBinCapPre; simp only [hNeDA, ↓reduceIte]
         have h0 : ((WithDom (FmpzMpolySlotCap dstPtr alDst) dDst ⋆
           WithDom (FmpzMpolyAtCap st (aPtr + 40#64) A.den alD) dD) ⋆
           ((WithDom (FmpzMpolyAt st aPtr A.num) dN ⋆ F0 st) ⋆ R)) m := by framecalc using hDCap
         rcases sep_iff.mp h0 with ⟨m1, m2, hu, hd, h1, h2⟩
         rw [sep_assoc]; exact sep_iff.mpr ⟨m1, m2, hu, hd, ⟨trivial, h1⟩, h2⟩,
      fun st1 st2 m1 hExt h => sep_mono2_mp (fun _ hw => ⟨FmpzMpolyAt.mono hExt hw.1, hw.2⟩)
        (fun _ hf => hF0m st1 st2 _ hExt hf) h,
      fun st' Res alDst' dDst' m' R' hExt hm' => by
        dsimp only at hm'; unfold FmpzMpolyBinCapPost FmpzMpolyBinCapRest at hm'
        simp only [hNeDA, ↓reduceIte] at hm'
        have hD1 := withDom_mono_pred (fun _ ha => fmpzMpolyAtCap_to_at ha)
          (by framecalc using hm' : (WithDom (FmpzMpolyAtCap st' (aPtr + 40#64) A.den alD) dD ⋆
                _) m')
        have hM := withDom_sep_merge (by framecalc using hD1 :
          (WithDom (FmpzMpolyAt st' aPtr A.num) dN ⋆
            WithDom (FmpzMpolyAt st' (aPtr + 40#64) A.den) dD ⋆ _) m')
        have hAQ :=
          sep_mono (P :=
                WithDom (FmpzMpolyAt st' aPtr A.num ⋆
                      FmpzMpolyAt st' (aPtr + 40#64) A.den) (fun k => dN k ∨ dD k))
          (P' := WithDom (FmpzMpolyQAt st' aPtr A) dA')
          (fun _ hw => ⟨⟨hcanA, hw.1⟩, fun k => (hw.2 k).trans (hdEq k).symm⟩) hM
        have hQ :=
          hRest st' m' (WithDom (FmpzMpolyAtCap st' dstPtr Res alDst') dDst' ⋆
                R') hExt (by framecalc using hAQ)
        framecalc using hQ,
      fun st' alDst' dDst' m' R' hExt hm' => by
        dsimp only at hm'; unfold FmpzMpolyBinCapFail FmpzMpolyBinCapRest at hm'
        simp only [hNeDA, ↓reduceIte] at hm'
        have hD1 := withDom_mono_pred (fun _ ha => fmpzMpolyAtCap_to_at ha)
          (by framecalc using hm' : (WithDom (FmpzMpolyAtCap st' (aPtr + 40#64) A.den alD) dD ⋆
                _) m')
        have hM := withDom_sep_merge (by framecalc using hD1 :
          (WithDom (FmpzMpolyAt st' aPtr A.num) dN ⋆
            WithDom (FmpzMpolyAt st' (aPtr + 40#64) A.den) dD ⋆ _) m')
        have hAQ :=
          sep_mono (P :=
                WithDom (FmpzMpolyAt st' aPtr A.num ⋆
                      FmpzMpolyAt st' (aPtr + 40#64) A.den) (fun k => dN k ∨ dD k))
          (P' := WithDom (FmpzMpolyQAt st' aPtr A) dA')
          (fun _ hw => ⟨⟨hcanA, hw.1⟩, fun k => (hw.2 k).trans (hdEq k).symm⟩) hM
        have hQ :=
          hRest st' m' (WithDom (FmpzMpolySlotCap dstPtr alDst') dDst' ⋆
                R') hExt (by framecalc using hAQ)
        framecalc using hQ⟩
  · have ⟨_, hnvA⟩ :=
      fmpzMpolyQAt_withDom_nvars_lt
        (by framecalc using hABm : (WithDom (FmpzMpolyQAt st aPtr A) dA' ⋆ _) m)
    have ⟨_, hnvB⟩ :=
      fmpzMpolyQAt_withDom_nvars_lt
        (by framecalc using hABm : (WithDom (FmpzMpolyQAt st bPtr B) dB' ⋆ _) m)
    have hcanA : mpolyQIsCanonical A := by
      rcases sep_iff.mp (by framecalc using hABm : (WithDom (FmpzMpolyQAt st aPtr A) dA' ⋆ _) m)
        with ⟨_, _, _, _, ⟨ha, _⟩, _⟩; exact ha.1
    have hcanB : mpolyQIsCanonical B := by
      rcases sep_iff.mp (by framecalc using hABm : (WithDom (FmpzMpolyQAt st bPtr B) dB' ⋆ _) m)
        with ⟨_, _, _, _, ⟨hb, _⟩, _⟩; exact hb.1
    obtain ⟨dAN, dAD, hdAEq, hSpA⟩ := withDom_sep_split (withDom_mono_pred
      (P' := FmpzMpolyAt st aPtr A.num ⋆ FmpzMpolyAt st (aPtr + 40#64) A.den) (fun _ h => h.2)
      (by framecalc using hABm : (WithDom (FmpzMpolyQAt st aPtr A) dA' ⋆ _) m))
    obtain ⟨dBN, dBD, hdBEq, hSpB⟩ := withDom_sep_split (withDom_mono_pred
      (P' := FmpzMpolyAt st bPtr B.num ⋆ FmpzMpolyAt st (bPtr + 40#64) B.den) (fun _ h => h.2)
      (by framecalc using hSpA : (WithDom (FmpzMpolyQAt st bPtr B) dB' ⋆ _) m))
    obtain ⟨alAD, hADC⟩ := fmpzMpolyAt_withDom_to_cap (by rw [← hcanA.1]; exact hnvA)
      (by framecalc using hSpB : (WithDom (FmpzMpolyAt st (aPtr + 40#64) A.den) dAD ⋆ _) m)
    obtain ⟨alBD, hBDC⟩ := fmpzMpolyAt_withDom_to_cap (by rw [← hcanB.1]; exact hnvB)
      (by framecalc using hADC : (WithDom (FmpzMpolyAt st (bPtr + 40#64) B.den) dBD ⋆ _) m)
    have hNeDA : dstPtr ≠ aPtr + 40#64 := fmpzMpolySlot_at_ne (m := m) (by
      have h0 :=
        sep_mono (M := m) (P := WithDom (FmpzMpolySlotCap dstPtr alDst) dDst) (P' :=
          FmpzMpolySlot dstPtr)
        (fun _ hw => fmpzMpolySlotCap_to_slot hw.1) (by framecalc using hBDC)
      have h1 := sep_mono (M := m) (P := WithDom (FmpzMpolyAtCap st (aPtr + 40#64) A.den alAD) dAD)
        (P' := FmpzMpolyAt st (aPtr + 40#64) A.den) (fun _ hw =>
              fmpzMpolyAtCap_to_at hw.1) (by framecalc using h0)
      framecalc using h1)
    have hNeDB : dstPtr ≠ bPtr + 40#64 := fmpzMpolySlot_at_ne (m := m) (by
      have h0 :=
        sep_mono (M := m) (P := WithDom (FmpzMpolySlotCap dstPtr alDst) dDst) (P' :=
          FmpzMpolySlot dstPtr)
        (fun _ hw => fmpzMpolySlotCap_to_slot hw.1) (by framecalc using hBDC)
      have h1 := sep_mono (M := m) (P := WithDom (FmpzMpolyAtCap st (bPtr + 40#64) B.den alBD) dBD)
        (P' := FmpzMpolyAt st (bPtr + 40#64) B.den) (fun _ hw =>
              fmpzMpolyAtCap_to_at hw.1) (by framecalc using h0)
      framecalc using h1)
    have hNeAB40 : aPtr + 40#64 ≠ bPtr + 40#64 := fun h => habNe (by
      have := congrArg (· - 40#64) h; simpa using this)
    refine ⟨alAD, alBD, dAD, dBD, fun st' => WithDom (FmpzMpolyAt st' aPtr A.num) dAN ⋆
        WithDom (FmpzMpolyAt st' bPtr B.num) dBN ⋆ F0 st',
      by dsimp only; unfold FmpzMpolyBinCapPre; simp only [hNeDA, hNeDB, hNeAB40,
            ↓reduceIte]; framecalc using hBDC,
      fun st1 st2 m1 hExt h =>
        sep_mono2_mp (fun _ h1 => sep_mono2_mp (fun _ hw => ⟨FmpzMpolyAt.mono hExt hw.1, hw.2⟩)
          (fun _ hw => ⟨FmpzMpolyAt.mono hExt hw.1, hw.2⟩) h1)
          (fun _ hf => hF0m st1 st2 _ hExt hf) h,
      fun st' Res alDst' dDst' m' R' hExt hm' => by
        dsimp only at hm'; unfold FmpzMpolyBinCapPost FmpzMpolyBinCapRest at hm'
        simp only [hNeDA, hNeDB, hNeAB40, ↓reduceIte] at hm'
        have hAD1 := withDom_mono_pred (fun _ ha => fmpzMpolyAtCap_to_at ha)
          (by framecalc using hm' : (WithDom (FmpzMpolyAtCap st' (aPtr + 40#64) A.den alAD) dAD ⋆
                _) m')
        have hBD1 := withDom_mono_pred (fun _ hb => fmpzMpolyAtCap_to_at hb)
          (by framecalc using hAD1 : (WithDom (FmpzMpolyAtCap st' (bPtr + 40#64) B.den alBD) dBD ⋆
                _) m')
        have hAM := withDom_sep_merge (by framecalc using hBD1 :
          (WithDom (FmpzMpolyAt st' aPtr A.num) dAN ⋆
            WithDom (FmpzMpolyAt st' (aPtr + 40#64) A.den) dAD ⋆ _) m')
        have hBM := withDom_sep_merge (by framecalc using hAM :
          (WithDom (FmpzMpolyAt st' bPtr B.num) dBN ⋆
            WithDom (FmpzMpolyAt st' (bPtr + 40#64) B.den) dBD ⋆ _) m')
        have hAQ :=
          sep_mono (M := m') (P :=
                WithDom (FmpzMpolyAt st' aPtr A.num ⋆
                      FmpzMpolyAt st' (aPtr + 40#64) A.den) (fun k => dAN k ∨ dAD k))
          (P' := WithDom (FmpzMpolyQAt st' aPtr A) dA')
          (fun _ hw => ⟨⟨hcanA, hw.1⟩,
                fun k => (hw.2 k).trans (hdAEq k).symm⟩) (by framecalc using hBM)
        have hBQ :=
          sep_mono (M := m') (P :=
                WithDom (FmpzMpolyAt st' bPtr B.num ⋆
                      FmpzMpolyAt st' (bPtr + 40#64) B.den) (fun k => dBN k ∨ dBD k))
          (P' := WithDom (FmpzMpolyQAt st' bPtr B) dB')
          (fun _ hw => ⟨⟨hcanB, hw.1⟩,
                fun k => (hw.2 k).trans (hdBEq k).symm⟩) (by framecalc using hAQ)
        have hQ :=
          hRest st' m' (WithDom (FmpzMpolyAtCap st' dstPtr Res alDst') dDst' ⋆
                R') hExt (by framecalc using hBQ)
        framecalc using hQ,
      fun st' alDst' dDst' m' R' hExt hm' => by
        dsimp only at hm'; unfold FmpzMpolyBinCapFail FmpzMpolyBinCapRest at hm'
        simp only [hNeDA, hNeDB, hNeAB40, ↓reduceIte] at hm'
        have hAD1 := withDom_mono_pred (fun _ ha => fmpzMpolyAtCap_to_at ha)
          (by framecalc using hm' : (WithDom (FmpzMpolyAtCap st' (aPtr + 40#64) A.den alAD) dAD ⋆
                _) m')
        have hBD1 := withDom_mono_pred (fun _ hb => fmpzMpolyAtCap_to_at hb)
          (by framecalc using hAD1 : (WithDom (FmpzMpolyAtCap st' (bPtr + 40#64) B.den alBD) dBD ⋆
                _) m')
        have hAM := withDom_sep_merge (by framecalc using hBD1 :
          (WithDom (FmpzMpolyAt st' aPtr A.num) dAN ⋆
            WithDom (FmpzMpolyAt st' (aPtr + 40#64) A.den) dAD ⋆ _) m')
        have hBM := withDom_sep_merge (by framecalc using hAM :
          (WithDom (FmpzMpolyAt st' bPtr B.num) dBN ⋆
            WithDom (FmpzMpolyAt st' (bPtr + 40#64) B.den) dBD ⋆ _) m')
        have hAQ :=
          sep_mono (M := m') (P :=
                WithDom (FmpzMpolyAt st' aPtr A.num ⋆
                      FmpzMpolyAt st' (aPtr + 40#64) A.den) (fun k => dAN k ∨ dAD k))
          (P' := WithDom (FmpzMpolyQAt st' aPtr A) dA')
          (fun _ hw => ⟨⟨hcanA, hw.1⟩,
                fun k => (hw.2 k).trans (hdAEq k).symm⟩) (by framecalc using hBM)
        have hBQ :=
          sep_mono (M := m') (P :=
                WithDom (FmpzMpolyAt st' bPtr B.num ⋆
                      FmpzMpolyAt st' (bPtr + 40#64) B.den) (fun k => dBN k ∨ dBD k))
          (P' := WithDom (FmpzMpolyQAt st' bPtr B) dB')
          (fun _ hw => ⟨⟨hcanB, hw.1⟩,
                fun k => (hw.2 k).trans (hdBEq k).symm⟩) (by framecalc using hAQ)
        have hQ :=
          hRest st' m' (WithDom (FmpzMpolySlotCap dstPtr alDst') dDst' ⋆
                R') hExt (by framecalc using hBQ)
        framecalc using hQ⟩

theorem fmpzMpolyQBinPre_pair_numA_denB {st : PoolState} {dstPtr resPtr aPtr bPtr : BitVec 64}
    {A B : FmpzMpolyQ} {alDst : Nat} {dDst dRes : BitVec 64 → Prop}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (WithDom (FmpzMpolySlotCap dstPtr alDst) dDst ⋆
      FmpzMpolyQBinPre st resPtr aPtr bPtr A B dRes ⋆ R) m) :
    ∃ (al1 al2 : Nat) (d1 d2 : BitVec 64 → Prop) (F : PoolState → Mem 64 → Prop),
      (FmpzMpolyBinCapPre st dstPtr aPtr (bPtr + 40#64) A.num B.den alDst al1 al2 dDst d1 d2 ⋆
       F st ⋆ R) m ∧
      (∀ st1 st2 m1, st1.Extends st2 → F st1 m1 → F st2 m1) ∧
      (∀ st' Res alDst' dDst' m' R', st.Extends st' →
        (FmpzMpolyBinCapPost st' dstPtr aPtr (bPtr + 40#64) A.num B.den Res alDst' al1 al2
          dDst' d1 d2 ⋆ F st' ⋆ R') m' →
        (WithDom (FmpzMpolyAtCap st' dstPtr Res alDst') dDst' ⋆
         FmpzMpolyQBinPre st' resPtr aPtr bPtr A B dRes ⋆ R') m') ∧
      (∀ st' alDst' dDst' m' R', st.Extends st' →
        (FmpzMpolyBinCapFail st' dstPtr aPtr (bPtr + 40#64) A.num B.den alDst' al1 al2
          dDst' d1 d2 ⋆ F st' ⋆ R') m' →
        (WithDom (FmpzMpolySlotCap dstPtr alDst') dDst' ⋆
         FmpzMpolyQBinPre st' resPtr aPtr bPtr A B dRes ⋆ R') m') := by
  rcases fmpzMpolyQBinPre_view_ab (by framecalc using hm :
      (FmpzMpolyQBinPre st resPtr aPtr bPtr A B dRes ⋆
        (WithDom (FmpzMpolySlotCap dstPtr alDst) dDst ⋆ R)) m)
    with ⟨hab, hAB, dA', F0, hA, hF0m, hRest⟩ | ⟨_, dA', dB', F0, hABm, hF0m, hRest⟩
  · subst hab; subst hAB
    have ⟨_, hnvA⟩ :=
      fmpzMpolyQAt_withDom_nvars_lt (by framecalc using hA : (WithDom (FmpzMpolyQAt st aPtr A) dA' ⋆
            _) m)
    have hcanA : mpolyQIsCanonical A := by
      rcases sep_iff.mp (by framecalc using hA : (WithDom (FmpzMpolyQAt st aPtr A) dA' ⋆ _) m)
        with ⟨_, _, _, _, ⟨ha, _⟩, _⟩; exact ha.1
    obtain ⟨dN, dD, hdEq, hSp⟩ := withDom_sep_split (withDom_mono_pred
      (P' := FmpzMpolyAt st aPtr A.num ⋆ FmpzMpolyAt st (aPtr + 40#64) A.den) (fun _ h => h.2)
      (by framecalc using hA : (WithDom (FmpzMpolyQAt st aPtr A) dA' ⋆ _) m))
    obtain ⟨alN, hNC⟩ :=
      fmpzMpolyAt_withDom_to_cap hnvA
        (by framecalc using hSp : (WithDom (FmpzMpolyAt st aPtr A.num) dN ⋆ _) m)
    obtain ⟨alD, hDC⟩ := fmpzMpolyAt_withDom_to_cap (by rw [← hcanA.1]; exact hnvA)
      (by framecalc using hNC : (WithDom (FmpzMpolyAt st (aPtr + 40#64) A.den) dD ⋆ _) m)
    have hNeDA : dstPtr ≠ aPtr := fmpzMpolySlot_at_ne (m := m) (by
      have h0 :=
        sep_mono (M := m) (P := WithDom (FmpzMpolySlotCap dstPtr alDst) dDst) (P' :=
          FmpzMpolySlot dstPtr)
        (fun _ hw => fmpzMpolySlotCap_to_slot hw.1) (by framecalc using hDC)
      have h1 :=
        sep_mono (M := m) (P := WithDom (FmpzMpolyAtCap st aPtr A.num alN) dN) (P' :=
          FmpzMpolyAt st aPtr A.num)
        (fun _ hw => fmpzMpolyAtCap_to_at hw.1) (by framecalc using h0)
      framecalc using h1)
    have hNeDB : dstPtr ≠ aPtr + 40#64 := fmpzMpolySlot_at_ne (m := m) (by
      have h0 :=
        sep_mono (M := m) (P := WithDom (FmpzMpolySlotCap dstPtr alDst) dDst) (P' :=
          FmpzMpolySlot dstPtr)
        (fun _ hw => fmpzMpolySlotCap_to_slot hw.1) (by framecalc using hDC)
      have h1 := sep_mono (M := m) (P := WithDom (FmpzMpolyAtCap st (aPtr + 40#64) A.den alD) dD)
        (P' := FmpzMpolyAt st (aPtr + 40#64) A.den) (fun _ hw =>
              fmpzMpolyAtCap_to_at hw.1) (by framecalc using h0)
      framecalc using h1)
    have hNeAB : aPtr ≠ aPtr + 40#64 :=
      fmpzMpolyAtCap_withDom_disj_ne (m := m) (by framecalc using hDC)
    refine ⟨alN, alD, dN, dD, F0,
      by unfold FmpzMpolyBinCapPre; simp only [hNeDA, hNeDB, hNeAB,
            ↓reduceIte]; framecalc using hDC,
      hF0m,
      fun st' Res alDst' dDst' m' R' hExt hm' => by
        unfold FmpzMpolyBinCapPost FmpzMpolyBinCapRest at hm'
        simp only [hNeDA, hNeDB, hNeAB, ↓reduceIte] at hm'
        have hN1 := withDom_mono_pred (fun _ ha => fmpzMpolyAtCap_to_at ha)
          (by framecalc using hm' : (WithDom (FmpzMpolyAtCap st' aPtr A.num alN) dN ⋆ _) m')
        have hD1 := withDom_mono_pred (fun _ ha => fmpzMpolyAtCap_to_at ha)
          (by framecalc using hN1 : (WithDom (FmpzMpolyAtCap st' (aPtr + 40#64) A.den alD) dD ⋆
                _) m')
        have hM := withDom_sep_merge (by framecalc using hD1 :
          (WithDom (FmpzMpolyAt st' aPtr A.num) dN ⋆
            WithDom (FmpzMpolyAt st' (aPtr + 40#64) A.den) dD ⋆ _) m')
        have hAQ :=
          sep_mono (P :=
                WithDom (FmpzMpolyAt st' aPtr A.num ⋆
                      FmpzMpolyAt st' (aPtr + 40#64) A.den) (fun k => dN k ∨ dD k))
          (P' := WithDom (FmpzMpolyQAt st' aPtr A) dA')
          (fun _ hw => ⟨⟨hcanA, hw.1⟩, fun k => (hw.2 k).trans (hdEq k).symm⟩) hM
        have hQ :=
          hRest st' m' (WithDom (FmpzMpolyAtCap st' dstPtr Res alDst') dDst' ⋆
                R') hExt (by framecalc using hAQ)
        framecalc using hQ,
      fun st' alDst' dDst' m' R' hExt hm' => by
        unfold FmpzMpolyBinCapFail FmpzMpolyBinCapRest at hm'
        simp only [hNeDA, hNeDB, hNeAB, ↓reduceIte] at hm'
        have hN1 := withDom_mono_pred (fun _ ha => fmpzMpolyAtCap_to_at ha)
          (by framecalc using hm' : (WithDom (FmpzMpolyAtCap st' aPtr A.num alN) dN ⋆ _) m')
        have hD1 := withDom_mono_pred (fun _ ha => fmpzMpolyAtCap_to_at ha)
          (by framecalc using hN1 : (WithDom (FmpzMpolyAtCap st' (aPtr + 40#64) A.den alD) dD ⋆
                _) m')
        have hM := withDom_sep_merge (by framecalc using hD1 :
          (WithDom (FmpzMpolyAt st' aPtr A.num) dN ⋆
            WithDom (FmpzMpolyAt st' (aPtr + 40#64) A.den) dD ⋆ _) m')
        have hAQ :=
          sep_mono (P :=
                WithDom (FmpzMpolyAt st' aPtr A.num ⋆
                      FmpzMpolyAt st' (aPtr + 40#64) A.den) (fun k => dN k ∨ dD k))
          (P' := WithDom (FmpzMpolyQAt st' aPtr A) dA')
          (fun _ hw => ⟨⟨hcanA, hw.1⟩, fun k => (hw.2 k).trans (hdEq k).symm⟩) hM
        have hQ :=
          hRest st' m' (WithDom (FmpzMpolySlotCap dstPtr alDst') dDst' ⋆
                R') hExt (by framecalc using hAQ)
        framecalc using hQ⟩
  · have ⟨_, hnvA⟩ :=
      fmpzMpolyQAt_withDom_nvars_lt
        (by framecalc using hABm : (WithDom (FmpzMpolyQAt st aPtr A) dA' ⋆ _) m)
    have ⟨_, hnvB⟩ :=
      fmpzMpolyQAt_withDom_nvars_lt
        (by framecalc using hABm : (WithDom (FmpzMpolyQAt st bPtr B) dB' ⋆ _) m)
    have hcanA : mpolyQIsCanonical A := by
      rcases sep_iff.mp (by framecalc using hABm : (WithDom (FmpzMpolyQAt st aPtr A) dA' ⋆ _) m)
        with ⟨_, _, _, _, ⟨ha, _⟩, _⟩; exact ha.1
    have hcanB : mpolyQIsCanonical B := by
      rcases sep_iff.mp (by framecalc using hABm : (WithDom (FmpzMpolyQAt st bPtr B) dB' ⋆ _) m)
        with ⟨_, _, _, _, ⟨hb, _⟩, _⟩; exact hb.1
    obtain ⟨dAN, dAD, hdAEq, hSpA⟩ := withDom_sep_split (withDom_mono_pred
      (P' := FmpzMpolyAt st aPtr A.num ⋆ FmpzMpolyAt st (aPtr + 40#64) A.den) (fun _ h => h.2)
      (by framecalc using hABm : (WithDom (FmpzMpolyQAt st aPtr A) dA' ⋆ _) m))
    obtain ⟨dBN, dBD, hdBEq, hSpB⟩ := withDom_sep_split (withDom_mono_pred
      (P' := FmpzMpolyAt st bPtr B.num ⋆ FmpzMpolyAt st (bPtr + 40#64) B.den) (fun _ h => h.2)
      (by framecalc using hSpA : (WithDom (FmpzMpolyQAt st bPtr B) dB' ⋆ _) m))
    obtain ⟨alAN, hANC⟩ :=
      fmpzMpolyAt_withDom_to_cap hnvA
        (by framecalc using hSpB : (WithDom (FmpzMpolyAt st aPtr A.num) dAN ⋆ _) m)
    obtain ⟨alBD, hBDC⟩ := fmpzMpolyAt_withDom_to_cap (by rw [← hcanB.1]; exact hnvB)
      (by framecalc using hANC : (WithDom (FmpzMpolyAt st (bPtr + 40#64) B.den) dBD ⋆ _) m)
    have hNeDA : dstPtr ≠ aPtr := fmpzMpolySlot_at_ne (m := m) (by
      have h0 :=
        sep_mono (M := m) (P := WithDom (FmpzMpolySlotCap dstPtr alDst) dDst) (P' :=
          FmpzMpolySlot dstPtr)
        (fun _ hw => fmpzMpolySlotCap_to_slot hw.1) (by framecalc using hBDC)
      have h1 :=
        sep_mono (M := m) (P := WithDom (FmpzMpolyAtCap st aPtr A.num alAN) dAN) (P' :=
          FmpzMpolyAt st aPtr A.num)
        (fun _ hw => fmpzMpolyAtCap_to_at hw.1) (by framecalc using h0)
      framecalc using h1)
    have hNeDB : dstPtr ≠ bPtr + 40#64 := fmpzMpolySlot_at_ne (m := m) (by
      have h0 :=
        sep_mono (M := m) (P := WithDom (FmpzMpolySlotCap dstPtr alDst) dDst) (P' :=
          FmpzMpolySlot dstPtr)
        (fun _ hw => fmpzMpolySlotCap_to_slot hw.1) (by framecalc using hBDC)
      have h1 := sep_mono (M := m) (P := WithDom (FmpzMpolyAtCap st (bPtr + 40#64) B.den alBD) dBD)
        (P' := FmpzMpolyAt st (bPtr + 40#64) B.den) (fun _ hw =>
              fmpzMpolyAtCap_to_at hw.1) (by framecalc using h0)
      framecalc using h1)
    have hNeAB : aPtr ≠ bPtr + 40#64 :=
      fmpzMpolyAtCap_withDom_disj_ne (m := m) (by framecalc using hBDC)
    refine ⟨alAN, alBD, dAN, dBD, fun st' => WithDom (FmpzMpolyAt st' (aPtr + 40#64) A.den) dAD ⋆
        WithDom (FmpzMpolyAt st' bPtr B.num) dBN ⋆ F0 st',
      by dsimp only; unfold FmpzMpolyBinCapPre; simp only [hNeDA, hNeDB, hNeAB,
            ↓reduceIte]; framecalc using hBDC,
      fun st1 st2 m1 hExt h =>
        sep_mono2_mp (fun _ h1 => sep_mono2_mp (fun _ hw => ⟨FmpzMpolyAt.mono hExt hw.1, hw.2⟩)
          (fun _ hw => ⟨FmpzMpolyAt.mono hExt hw.1, hw.2⟩) h1)
          (fun _ hf => hF0m st1 st2 _ hExt hf) h,
      fun st' Res alDst' dDst' m' R' hExt hm' => by
        dsimp only at hm'; unfold FmpzMpolyBinCapPost FmpzMpolyBinCapRest at hm'
        simp only [hNeDA, hNeDB, hNeAB, ↓reduceIte] at hm'
        have hAN1 := withDom_mono_pred (fun _ ha => fmpzMpolyAtCap_to_at ha)
          (by framecalc using hm' : (WithDom (FmpzMpolyAtCap st' aPtr A.num alAN) dAN ⋆ _) m')
        have hBD1 := withDom_mono_pred (fun _ hb => fmpzMpolyAtCap_to_at hb)
          (by framecalc using hAN1 : (WithDom (FmpzMpolyAtCap st' (bPtr + 40#64) B.den alBD) dBD ⋆
                _) m')
        have hAM := withDom_sep_merge (by framecalc using hBD1 :
          (WithDom (FmpzMpolyAt st' aPtr A.num) dAN ⋆
            WithDom (FmpzMpolyAt st' (aPtr + 40#64) A.den) dAD ⋆ _) m')
        have hBM := withDom_sep_merge (by framecalc using hAM :
          (WithDom (FmpzMpolyAt st' bPtr B.num) dBN ⋆
            WithDom (FmpzMpolyAt st' (bPtr + 40#64) B.den) dBD ⋆ _) m')
        have hAQ :=
          sep_mono (M := m') (P :=
                WithDom (FmpzMpolyAt st' aPtr A.num ⋆
                      FmpzMpolyAt st' (aPtr + 40#64) A.den) (fun k => dAN k ∨ dAD k))
          (P' := WithDom (FmpzMpolyQAt st' aPtr A) dA')
          (fun _ hw => ⟨⟨hcanA, hw.1⟩,
                fun k => (hw.2 k).trans (hdAEq k).symm⟩) (by framecalc using hBM)
        have hBQ :=
          sep_mono (M := m') (P :=
                WithDom (FmpzMpolyAt st' bPtr B.num ⋆
                      FmpzMpolyAt st' (bPtr + 40#64) B.den) (fun k => dBN k ∨ dBD k))
          (P' := WithDom (FmpzMpolyQAt st' bPtr B) dB')
          (fun _ hw => ⟨⟨hcanB, hw.1⟩,
                fun k => (hw.2 k).trans (hdBEq k).symm⟩) (by framecalc using hAQ)
        have hQ :=
          hRest st' m' (WithDom (FmpzMpolyAtCap st' dstPtr Res alDst') dDst' ⋆
                R') hExt (by framecalc using hBQ)
        framecalc using hQ,
      fun st' alDst' dDst' m' R' hExt hm' => by
        dsimp only at hm'; unfold FmpzMpolyBinCapFail FmpzMpolyBinCapRest at hm'
        simp only [hNeDA, hNeDB, hNeAB, ↓reduceIte] at hm'
        have hAN1 := withDom_mono_pred (fun _ ha => fmpzMpolyAtCap_to_at ha)
          (by framecalc using hm' : (WithDom (FmpzMpolyAtCap st' aPtr A.num alAN) dAN ⋆ _) m')
        have hBD1 := withDom_mono_pred (fun _ hb => fmpzMpolyAtCap_to_at hb)
          (by framecalc using hAN1 : (WithDom (FmpzMpolyAtCap st' (bPtr + 40#64) B.den alBD) dBD ⋆
                _) m')
        have hAM := withDom_sep_merge (by framecalc using hBD1 :
          (WithDom (FmpzMpolyAt st' aPtr A.num) dAN ⋆
            WithDom (FmpzMpolyAt st' (aPtr + 40#64) A.den) dAD ⋆ _) m')
        have hBM := withDom_sep_merge (by framecalc using hAM :
          (WithDom (FmpzMpolyAt st' bPtr B.num) dBN ⋆
            WithDom (FmpzMpolyAt st' (bPtr + 40#64) B.den) dBD ⋆ _) m')
        have hAQ :=
          sep_mono (M := m') (P :=
                WithDom (FmpzMpolyAt st' aPtr A.num ⋆
                      FmpzMpolyAt st' (aPtr + 40#64) A.den) (fun k => dAN k ∨ dAD k))
          (P' := WithDom (FmpzMpolyQAt st' aPtr A) dA')
          (fun _ hw => ⟨⟨hcanA, hw.1⟩,
                fun k => (hw.2 k).trans (hdAEq k).symm⟩) (by framecalc using hBM)
        have hBQ :=
          sep_mono (M := m') (P :=
                WithDom (FmpzMpolyAt st' bPtr B.num ⋆
                      FmpzMpolyAt st' (bPtr + 40#64) B.den) (fun k => dBN k ∨ dBD k))
          (P' := WithDom (FmpzMpolyQAt st' bPtr B) dB')
          (fun _ hw => ⟨⟨hcanB, hw.1⟩,
                fun k => (hw.2 k).trans (hdBEq k).symm⟩) (by framecalc using hAQ)
        have hQ :=
          hRest st' m' (WithDom (FmpzMpolySlotCap dstPtr alDst') dDst' ⋆
                R') hExt (by framecalc using hBQ)
        framecalc using hQ⟩

theorem fmpzMpolyQBinPre_equal_den {st : PoolState} {pool resPtr aPtr bPtr : BitVec 64}
    {A B : FmpzMpolyQ} {dRes : BitVec 64 → Prop} {R : Mem 64 → Prop} {m : Mem 64}
    {Q : Post [i64]} {X : XPost}
    (hwfSt : st.Wf)
    (hm : (BiPool.At pool st ⋆ FmpzMpolyQBinPre st resPtr aPtr bPtr A B dRes ⋆ R) m)
    (hCont : Q (if A.den = B.den then 1#64 else 0#64, ()) m) :
    fmpzMpolyEqualSpec (pool, aPtr + 40#64, bPtr + 40#64, ()) m Q X := by
  rcases fmpzMpolyQBinPre_view_ab (by framecalc using hm :
      (FmpzMpolyQBinPre st resPtr aPtr bPtr A B dRes ⋆ (BiPool.At pool st ⋆ R)) m)
    with ⟨hab, hAB, dA', F0, hA, _, _⟩ | ⟨_, dA', dB', F0, hABm, _, _⟩
  · subst hab; subst hAB; right
    have hcanA : mpolyQIsCanonical A := by
      rcases sep_iff.mp (by framecalc using hA : (WithDom (FmpzMpolyQAt st aPtr A) dA' ⋆ _) m)
        with ⟨_, _, _, _, ⟨ha, _⟩, _⟩; exact ha.1
    have ⟨_, hnvA⟩ :=
      fmpzMpolyQAt_withDom_nvars_lt (by framecalc using hA : (WithDom (FmpzMpolyQAt st aPtr A) dA' ⋆
            _) m)
    have hAt := sep_mono (M := m) (P := WithDom (FmpzMpolyQAt st aPtr A) dA')
      (P' := FmpzMpolyAt st aPtr A.num ⋆ FmpzMpolyAt st (aPtr + 40#64) A.den)
      (fun _ hw => hw.1.2) (by framecalc using hA)
    refine ⟨st, A.den, _, rfl, hwfSt, by rw [← hcanA.1]; exact hnvA, by framecalc using hAt,
          by simpa using hCont⟩
  · left
    have hcanA : mpolyQIsCanonical A := by
      rcases sep_iff.mp (by framecalc using hABm : (WithDom (FmpzMpolyQAt st aPtr A) dA' ⋆ _) m)
        with ⟨_, _, _, _, ⟨ha, _⟩, _⟩; exact ha.1
    have hcanB : mpolyQIsCanonical B := by
      rcases sep_iff.mp (by framecalc using hABm : (WithDom (FmpzMpolyQAt st bPtr B) dB' ⋆ _) m)
        with ⟨_, _, _, _, ⟨hb, _⟩, _⟩; exact hb.1
    have ⟨_, hnvA⟩ :=
      fmpzMpolyQAt_withDom_nvars_lt
        (by framecalc using hABm : (WithDom (FmpzMpolyQAt st aPtr A) dA' ⋆ _) m)
    have ⟨_, hnvB⟩ :=
      fmpzMpolyQAt_withDom_nvars_lt
        (by framecalc using hABm : (WithDom (FmpzMpolyQAt st bPtr B) dB' ⋆ _) m)
    have hAt1 := sep_mono (M := m) (P := WithDom (FmpzMpolyQAt st aPtr A) dA')
      (P' := FmpzMpolyAt st aPtr A.num ⋆ FmpzMpolyAt st (aPtr + 40#64) A.den)
      (fun _ hw => hw.1.2) (by framecalc using hABm)
    have hAt2 := sep_mono (M := m) (P := WithDom (FmpzMpolyQAt st bPtr B) dB')
      (P' := FmpzMpolyAt st bPtr B.num ⋆ FmpzMpolyAt st (bPtr + 40#64) B.den)
      (fun _ hw => hw.1.2) (by framecalc using hAt1)
    exact ⟨st, A.den, B.den, _, hwfSt, by rw [← hcanA.1]; exact hnvA, by rw [← hcanB.1]; exact hnvB,
      by framecalc using hAt2, hCont⟩

end

end LeanQbe.T.Examples.Flint.Proofs
