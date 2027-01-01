/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Subr.MathBridge
import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Ecdh4Bio.FpField

/-!
# Short Weierstrass Affine Group Law on NIST P-256 (`Ecdh4Bio.WeierstrassGroup`)

Pure algebraic group-law foundation (`<= std3`, zero `sorry`, zero Kraken TCB types) for NIST
P-256 (`y² ≡ x³ - 3x + b256 (mod p256)`):
1. Complete affine negation (`affNeg`), complete affine chord/tangent addition (`affAdd`), and
   `Nat`/`Int` scalar multiplication (`affMulNat`, `affMulInt`) on `FiatCrypto.P256Ecc.AffPt`.
2. Full abelian group axioms on `AffPt.onCurve`: `affAdd_comm`, `affAdd_neg_self`,
   `affAdd_assoc`, `affNeg_add`, `affMulNat_add`, `affMulInt_add`, `affMulInt_mul_nat`.
-/

set_option autoImplicit false
set_option exponentiation.threshold 600

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Ecdh4Bio

open LeanQbe.T.Examples.FiatCrypto.P256Ecc
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Subr

/-! ## 2. Affine Negation, Addition & Scalar Multiplication on NIST P-256 -/

@[expose] public section

/-- Canonical affine negation on NIST P-256. -/
def affNeg : AffPt → AffPt
  | .inf => .inf
  | .pt x y => .pt (x % p256) (fpOpp y)

/-- Complete short-Weierstrass affine addition on NIST P-256 (chord/tangent + identity/inverse). -/
def affAdd : AffPt → AffPt → AffPt
  | .inf, Q => Q
  | P, .inf => P
  | .pt x1 y1, .pt x2 y2 =>
    if x1 = x2 then
      if y1 = y2 ∧ y1 ≠ 0 then
        let lam := fpMul (fpSub (fpMul 3 (fpSqr x1)) 3) (fpInv (fpAdd y1 y1))
        let x3 := fpSub (fpSqr lam) (fpAdd x1 x1)
        let y3 := fpSub (fpMul lam (fpSub x1 x3)) y1
        .pt x3 y3
      else
        .inf
    else
      let lam := fpMul (fpSub y2 y1) (fpInv (fpSub x2 x1))
      let x3 := fpSub (fpSub (fpSqr lam) x1) x2
      let y3 := fpSub (fpMul lam (fpSub x1 x3)) y1
      .pt x3 y3

/-- Affine doubling `2 * P = P + P`. -/
def affDbl (P : AffPt) : AffPt := affAdd P P

/-- Non-negative scalar multiplication `n * P` (structural recursion). -/
def affMulNat : Nat → AffPt → AffPt
  | 0, _ => .inf
  | n + 1, P => affAdd (affMulNat n P) P

/-- Signed integer scalar multiplication `z * P`. -/
def affMulInt : Int → AffPt → AffPt
  | Int.ofNat n, P => affMulNat n P
  | Int.negSucc n, P => affNeg (affMulNat (n + 1) P)

/-- Prime-order predicate for a NIST P-256 affine point `P`: on-curve and `m * P ≠ inf` for all
`1 ≤ m < n256` (holds mathematically for every non-identity point on NIST P-256 since `#E = n256`
is prime). -/
def P256PrimeOrder (P : AffPt) : Prop :=
  P.onCurve ∧ P ≠ .inf ∧ ∀ m : Nat, 1 ≤ m → m < n256 → affMulNat m P ≠ .inf

end

/-! ## 3. Field-Level Affine Addition & Complete Abelian Group Proofs -/

private inductive FpPt where
  | inf
  | pt (x y : Fp)
  deriving DecidableEq

private def FpPt.onCurve : FpPt → Prop
  | .inf => True
  | .pt x y => y ^ 2 = x ^ 3 - 3 * x + Fp.ofNat b256

private def FpPt.neg : FpPt → FpPt
  | .inf => .inf
  | .pt x y => .pt x (-y)

private def FpPt.add : FpPt → FpPt → FpPt
  | .inf, Q => Q
  | P, .inf => P
  | .pt x1 y1, .pt x2 y2 =>
    if x1 = x2 then
      if y1 = y2 ∧ y1 ≠ 0 then
        let lam := (3 * x1 ^ 2 - 3) / (2 * y1)
        let x3 := lam ^ 2 - 2 * x1
        let y3 := lam * (x1 - x3) - y1
        .pt x3 y3
      else .inf
    else
      let lam := (y2 - y1) / (x2 - x1)
      let x3 := lam ^ 2 - x1 - x2
      let y3 := lam * (x1 - x3) - y1
      .pt x3 y3

private def affToFp : AffPt → FpPt
  | .inf => .inf
  | .pt x y => .pt (Fp.ofNat x) (Fp.ofNat y)

private def FpPt.toAff : FpPt → AffPt
  | .inf => .inf
  | .pt x y => .pt x.val y.val

private theorem toAff_affToFp {P : AffPt} (hP : P.onCurve) : (affToFp P).toAff = P := by
  cases P with
  | inf => rfl
  | pt x y =>
    simp [affToFp, FpPt.toAff, Fp.val_ofNat, Nat.mod_eq_of_lt hP.1, Nat.mod_eq_of_lt hP.2.1]

private theorem affToFp_onCurve {P : AffPt} (hP : P.onCurve) : (affToFp P).onCurve := by
  cases P with
  | inf => trivial
  | pt x y => exact (fp_onCurve_iff hP.1 hP.2.1).mp hP

private theorem FpPt.toAff_onCurve {P : FpPt} (hP : P.onCurve) : P.toAff.onCurve := by
  cases P with
  | inf => trivial
  | pt x y =>
    refine (fp_onCurve_iff x.lt y.lt).mpr ?_
    have hx : Fp.ofNat x.val = x := Fp.ext (Nat.mod_eq_of_lt x.lt)
    have hy : Fp.ofNat y.val = y := Fp.ext (Nat.mod_eq_of_lt y.lt)
    rw [hx, hy]; exact hP

private theorem affToFp_affNeg (P : AffPt) : affToFp (affNeg P) = (affToFp P).neg := by
  cases P with
  | inf => rfl
  | pt x y =>
    simp only [affNeg, affToFp, FpPt.neg, Fp.ofNat_fpOpp]
    congr 1
    exact Fp.ext (by simp [Fp.val_ofNat])

private theorem affToFp_affAdd {P Q : AffPt} (hP : P.onCurve) (hQ : Q.onCurve) :
    affToFp (affAdd P Q) = FpPt.add (affToFp P) (affToFp Q) := by
  cases P with
  | inf => rfl
  | pt x1 y1 =>
    cases Q with
    | inf => rfl
    | pt x2 y2 =>
      have hxEq : (Fp.ofNat x1 = Fp.ofNat x2) ↔ (x1 = x2) := by
        rw [Fp.ofNat_eq_iff, Nat.mod_eq_of_lt hP.1, Nat.mod_eq_of_lt hQ.1]
      have hyEq : (Fp.ofNat y1 = Fp.ofNat y2) ↔ (y1 = y2) := by
        rw [Fp.ofNat_eq_iff, Nat.mod_eq_of_lt hP.2.1, Nat.mod_eq_of_lt hQ.2.1]
      have hy0 : (Fp.ofNat y1 = 0) ↔ (y1 = 0) := by
        change Fp.ofNat y1 = Fp.ofNat 0 ↔ y1 = 0
        rw [Fp.ofNat_eq_iff, Nat.mod_eq_of_lt hP.2.1, Nat.zero_mod]
      simp only [affAdd, FpPt.add]
      by_cases hx : x1 = x2
      · subst hx
        simp only [affToFp, ↓reduceIte]
        by_cases hy : y1 = y2 ∧ y1 ≠ 0
        · have hyf : Fp.ofNat y1 = Fp.ofNat y2 ∧ Fp.ofNat y1 ≠ 0 :=
            ⟨hyEq.mpr hy.1, fun h => hy.2 (hy0.mp h)⟩
          rw [ite_eq_left_iff.mpr (fun h => absurd hy h),
            ite_eq_left_iff.mpr (fun h => absurd hyf h)]
          have hlam : Fp.ofNat (fpMul (fpSub (fpMul 3 (fpSqr x1)) 3) (fpInv (fpAdd y1 y1))) =
              (3 * Fp.ofNat x1 ^ 2 - 3) / (2 * Fp.ofNat y1) := by
            simp only [Fp.ofNat_fpMul, Fp.ofNat_fpSub, Fp.ofNat_fpSqr, Fp.ofNat_fpInv,
              Fp.ofNat_fpAdd]
            change ((3 : Fp) * (Fp.ofNat x1 * Fp.ofNat x1) - (3 : Fp)) *
                (Fp.ofNat y1 + Fp.ofNat y1)⁻¹ =
              (3 * Fp.ofNat x1 ^ 2 - 3) * (2 * Fp.ofNat y1)⁻¹
            have h1 : (3 : Fp) * (Fp.ofNat x1 * Fp.ofNat x1) - (3 : Fp) =
                3 * Fp.ofNat x1 ^ 2 - 3 := by grobner
            have h2 : Fp.ofNat y1 + Fp.ofNat y1 = 2 * Fp.ofNat y1 := by grobner
            rw [h1, h2]
          dsimp only [affToFp]
          congr 1
          · rw [Fp.ofNat_fpSub, Fp.ofNat_fpSqr, Fp.ofNat_fpAdd, hlam]; grobner
          · rw [Fp.ofNat_fpSub, Fp.ofNat_fpMul, Fp.ofNat_fpSub, Fp.ofNat_fpSub, Fp.ofNat_fpSqr,
              Fp.ofNat_fpAdd, hlam]; grobner
        · have hyf : ¬ (Fp.ofNat y1 = Fp.ofNat y2 ∧ Fp.ofNat y1 ≠ 0) := fun h =>
            hy ⟨hyEq.mp h.1, fun h0 => h.2 (hy0.mpr h0)⟩
          rw [ite_eq_right_iff.mpr (fun h => absurd h hy),
            ite_eq_right_iff.mpr (fun h => absurd h hyf)]
      · have hxf : Fp.ofNat x1 ≠ Fp.ofNat x2 := fun h => hx (hxEq.mp h)
        simp only [affToFp, hx, hxf, ↓reduceIte]
        have hlam : Fp.ofNat (fpMul (fpSub y2 y1) (fpInv (fpSub x2 x1))) =
            (Fp.ofNat y2 - Fp.ofNat y1) / (Fp.ofNat x2 - Fp.ofNat x1) := by
          simp only [Fp.ofNat_fpMul, Fp.ofNat_fpSub, Fp.ofNat_fpInv]; rfl
        congr 1
        · simp only [Fp.ofNat_fpSub, Fp.ofNat_fpSqr, hlam]; grobner
        · simp only [Fp.ofNat_fpSub, Fp.ofNat_fpMul, Fp.ofNat_fpSqr, hlam]; grobner

private theorem FpPt.onCurve_same_x {x y1 y2 : Fp}
    (h1 : (FpPt.pt x y1).onCurve) (h2 : (FpPt.pt x y2).onCurve) :
    y1 = y2 ∨ y1 = -y2 := by
  dsimp only [FpPt.onCurve] at h1 h2
  have h0 : (y1 - y2) * (y1 + y2) = 0 := by grobner
  rcases fp_mul_eq_zero_iff.mp h0 with h | h
  · left; grobner
  · right; grobner

private theorem FpPt.neg_neg (P : FpPt) : P.neg.neg = P := by
  cases P with
  | inf => rfl
  | pt x y => simp only [FpPt.neg]; congr 1; grobner

private theorem FpPt.neg_onCurve {P : FpPt} (hP : P.onCurve) : P.neg.onCurve := by
  cases P with
  | inf => trivial
  | pt x y => dsimp only [FpPt.neg, FpPt.onCurve] at hP ⊢; grobner

private theorem FpPt.add_onCurve {P Q : FpPt} (hP : P.onCurve) (hQ : Q.onCurve) :
    (P.add Q).onCurve := by
  cases P with
  | inf => exact hQ
  | pt x1 y1 =>
    cases Q with
    | inf => exact hP
    | pt x2 y2 =>
      dsimp only [FpPt.add, FpPt.onCurve] at hP hQ ⊢
      by_cases hx : x1 = x2
      · simp only [hx, ↓reduceIte]
        by_cases hy : y1 = y2 ∧ y1 ≠ 0
        · rw [ite_eq_left_iff.mpr (fun h => absurd hy h)]
          dsimp only [FpPt.onCurve]
          have h2y := fp_two_mul_ne_zero hy.2
          have hlam : 2 * y1 * ((3 * x1 ^ 2 - 3) / (2 * y1)) = 3 * x1 ^ 2 - 3 :=
            fp_mul_div_cancel h2y
          generalize (3 * x1 ^ 2 - 3) / (2 * y1) = lam at hlam ⊢
          grobner
        · rw [ite_eq_right_iff.mpr (fun h => absurd h hy)]; trivial
      · rw [ite_eq_right_iff.mpr (fun h => absurd h hx)]
        dsimp only [FpPt.onCurve]
        have hdx : x2 - x1 ≠ 0 := fun h => hx (by grobner)
        have hlam : (x2 - x1) * ((y2 - y1) / (x2 - x1)) = y2 - y1 := fp_mul_div_cancel hdx
        generalize (y2 - y1) / (x2 - x1) = lam at hlam ⊢
        exact fp_cancel_left hdx (by grobner)

private theorem FpPt.add_comm {P Q : FpPt} (hP : P.onCurve) (hQ : Q.onCurve) :
    P.add Q = Q.add P := by
  cases P with
  | inf => cases Q <;> rfl
  | pt x1 y1 =>
    cases Q with
    | inf => rfl
    | pt x2 y2 =>
      dsimp only [FpPt.add]
      by_cases hx : x1 = x2
      · subst hx; simp only [↓reduceIte]
        by_cases hy : y1 = y2
        · subst hy; rfl
        · have hy' : y2 ≠ y1 := Ne.symm hy; simp only [hy, hy', false_and, ↓reduceIte]
      · have hx' : x2 ≠ x1 := Ne.symm hx
        simp only [hx, hx', ↓reduceIte]
        have hdx : x2 - x1 ≠ 0 := fun h => hx (by grobner)
        have hdx' : x1 - x2 ≠ 0 := fun h => hx (by grobner)
        have hl1 : (x2 - x1) * ((y2 - y1) / (x2 - x1)) = y2 - y1 := fp_mul_div_cancel hdx
        have hl2 : (x1 - x2) * ((y1 - y2) / (x1 - x2)) = y1 - y2 := fp_mul_div_cancel hdx'
        generalize (y2 - y1) / (x2 - x1) = l1 at hl1 ⊢
        generalize (y1 - y2) / (x1 - x2) = l2 at hl2 ⊢
        have hleq : l1 = l2 := fp_cancel_left hdx (by grobner)
        congr 1 <;> grobner

private theorem FpPt.add_neg_self {P : FpPt} (hP : P.onCurve) : P.add P.neg = .inf := by
  cases P with
  | inf => rfl
  | pt x y =>
    simp only [FpPt.neg, FpPt.add, ↓reduceIte]
    by_cases hy : y = 0
    · simp only [hy, ne_eq, not_true_eq_false, and_false, ↓reduceIte]
    · have hne : y ≠ -y := fun h => fp_two_mul_ne_zero hy (by grobner)
      simp only [hne, false_and, ↓reduceIte]

private theorem FpPt.add_neg_cancel_left {P Q : FpPt} (hP : P.onCurve) (hQ : Q.onCurve) :
    P.neg.add (P.add Q) = Q := by
  cases P with
  | inf => rfl
  | pt x1 y1 =>
    cases Q with
    | inf =>
      rw [FpPt.add_comm (FpPt.neg_onCurve hP) (by simpa [FpPt.add] using hP)]
      exact FpPt.add_neg_self hP
    | pt x2 y2 =>
      dsimp only [FpPt.onCurve] at hP hQ
      by_cases hx : x1 = x2
      · subst hx
        rcases FpPt.onCurve_same_x hP hQ with rfl | rfl
        · by_cases hy0 : y1 = 0
          · subst hy0
            have h1 : (FpPt.pt x1 0).add (.pt x1 0) = .inf := by simp [FpPt.add]
            rw [h1]; simp only [FpPt.add, FpPt.neg]
            exact congrArg (FpPt.pt x1) (by grobner)
          · have h2y := fp_two_mul_ne_zero hy0
            have hlam : 2 * y1 * ((3 * x1 ^ 2 - 3) / (2 * y1)) = 3 * x1 ^ 2 - 3 :=
              fp_mul_div_cancel h2y
            let lam := (3 * x1 ^ 2 - 3) / (2 * y1)
            let x3 := lam ^ 2 - 2 * x1
            let y3 := lam * (x1 - x3) - y1
            have h1 : (FpPt.pt x1 y1).add (.pt x1 y1) = .pt x3 y3 := by
              simp [FpPt.add, hy0, lam, x3, y3]
            rw [h1]; simp only [FpPt.neg, FpPt.add]
            by_cases h13 : x1 = x3
            · have hy3 : y3 = -y1 := by dsimp only [y3]; grobner
              have hny : -y1 ≠ 0 := fun h => hy0 (by grobner)
              have h2ny := fp_two_mul_ne_zero hny
              rw [ite_eq_left_iff.mpr (fun h => absurd h13 h),
                ite_eq_left_iff.mpr (fun h => absurd ⟨hy3.symm, hny⟩ h)]
              have hlam2 : 2 * (-y1) * ((3 * x1 ^ 2 - 3) / (2 * (-y1))) = 3 * x1 ^ 2 - 3 :=
                fp_mul_div_cancel h2ny
              have hx1 : x1 = ((3 * x1 ^ 2 - 3) / (2 * y1)) ^ 2 - 2 * x1 := h13
              clear h1 x3 y3 lam h13 hy3
              generalize (3 * x1 ^ 2 - 3) / (2 * (-y1)) = lam2 at hlam2 ⊢
              generalize (3 * x1 ^ 2 - 3) / (2 * y1) = lam1 at hlam hx1
              have hlam2eq : lam2 = -lam1 := fp_cancel_left h2y (by grobner)
              congr 1 <;> grobner
            · simp only [h13, ↓reduceIte]
              have hdx : x3 - x1 ≠ 0 := fun h => h13 (by grobner)
              have hlam2 : (x3 - x1) * ((y3 - -y1) / (x3 - x1)) = y3 - -y1 :=
                fp_mul_div_cancel hdx
              generalize (y3 - -y1) / (x3 - x1) = lam2 at hlam2 ⊢
              have hx3def : x3 = lam ^ 2 - 2 * x1 := rfl
              have hy3def : y3 = lam * (x1 - x3) - y1 := rfl
              have hlam2eq : lam2 = -lam := fp_cancel_left hdx (by grobner)
              congr 1 <;> grobner
        · by_cases hy0 : y2 = 0
          · subst hy0
            have h0 : -(0 : Fp) = 0 := by grobner
            have h1 : (FpPt.pt x1 (-0)).add (.pt x1 0) = .inf := by simp [FpPt.add, h0]
            rw [h1]; simp only [FpPt.add, FpPt.neg]
            exact congrArg (FpPt.pt x1) (by grobner)
          · have hne : -y2 ≠ y2 := fun h => fp_two_mul_ne_zero hy0 (by grobner)
            have h1 : (FpPt.pt x1 (-y2)).add (.pt x1 y2) = .inf := by simp [FpPt.add, hne]
            rw [h1]; simp only [FpPt.add, FpPt.neg]; congr 1; grobner
      · have hdx : x2 - x1 ≠ 0 := fun h => hx (by grobner)
        have hlam : (x2 - x1) * ((y2 - y1) / (x2 - x1)) = y2 - y1 := fp_mul_div_cancel hdx
        let lam := (y2 - y1) / (x2 - x1)
        let x3 := lam ^ 2 - x1 - x2
        let y3 := lam * (x1 - x3) - y1
        have h1 : (FpPt.pt x1 y1).add (.pt x2 y2) = .pt x3 y3 := by
          simp [FpPt.add, hx, lam, x3, y3]
        rw [h1]; simp only [FpPt.neg, FpPt.add]
        have hx3def : x3 = lam ^ 2 - x1 - x2 := rfl
        have hy3def : y3 = lam * (x1 - x3) - y1 := rfl
        by_cases h13 : x1 = x3
        · have hy3 : y3 = -y1 := by grobner
          have hlam_tan : 2 * y1 * lam = 3 * x1 ^ 2 - 3 := fp_cancel_left hdx (by grobner)
          by_cases hy0 : y1 = 0
          · have hx1sq : x1 ^ 2 = 1 := fp_cancel_left fp_three_ne_zero (by grobner)
            have hb : (Fp.ofNat b256) ^ 2 = 4 := by grobner
            exact absurd hb (by decide)
          · have hny : -y1 ≠ 0 := fun h => hy0 (by grobner)
            have h2ny := fp_two_mul_ne_zero hny
            rw [ite_eq_left_iff.mpr (fun h => absurd h13 h),
              ite_eq_left_iff.mpr (fun h => absurd ⟨hy3.symm, hny⟩ h)]
            have hlam2 : 2 * (-y1) * ((3 * x1 ^ 2 - 3) / (2 * (-y1))) = 3 * x1 ^ 2 - 3 :=
              fp_mul_div_cancel h2ny
            generalize (3 * x1 ^ 2 - 3) / (2 * (-y1)) = lam2 at hlam2 ⊢
            have hlam2eq : lam2 = -lam := fp_cancel_left h2ny (by grobner)
            congr 1 <;> grobner
        · simp only [h13, ↓reduceIte]
          have hdx3 : x3 - x1 ≠ 0 := fun h => h13 (by grobner)
          have hlam2 : (x3 - x1) * ((y3 - -y1) / (x3 - x1)) = y3 - -y1 := fp_mul_div_cancel hdx3
          generalize (y3 - -y1) / (x3 - x1) = lam2 at hlam2 ⊢
          have hlam2eq : lam2 = -lam := fp_cancel_left hdx3 (by grobner)
          congr 1 <;> grobner

private theorem FpPt.add_eq_inf_iff {P Q : FpPt} (hP : P.onCurve) (hQ : Q.onCurve) :
    P.add Q = .inf ↔ Q = P.neg := by
  constructor
  · intro h
    have h1 := FpPt.add_neg_cancel_left hP hQ
    rw [h] at h1
    cases P with
    | inf => exact h1.symm
    | pt x y => exact h1.symm
  · rintro rfl; exact FpPt.add_neg_self hP

private theorem FpPt.add_neg_eq_iff_dir {P Q R : FpPt}
    (hP : P.onCurve) (hQ : Q.onCurve) (hR : R.onCurve)
    (h : P.add Q = R.neg) : Q.add R = P.neg := by
  cases P with
  | inf =>
    dsimp only [FpPt.add] at h
    rw [h, FpPt.add_comm (FpPt.neg_onCurve hR) hR, FpPt.add_neg_self hR]; rfl
  | pt x1 y1 =>
    cases Q with
    | inf =>
      dsimp only [FpPt.add] at h
      have h1 : R = (FpPt.pt x1 y1).neg := by rw [← FpPt.neg_neg R, ← h]
      simpa [FpPt.add] using h1
    | pt x2 y2 =>
      cases R with
      | inf =>
        dsimp only [FpPt.neg] at h
        have h1 := (FpPt.add_eq_inf_iff hP hQ).mp h
        simpa [FpPt.add] using h1
      | pt x3 y3 =>
        dsimp only [FpPt.onCurve] at hP hQ hR
        dsimp only [FpPt.add, FpPt.neg] at h ⊢
        by_cases hx12 : x1 = x2
        · subst hx12; simp only [↓reduceIte] at h
          by_cases hy12 : y1 = y2 ∧ y1 ≠ 0
          · rcases hy12 with ⟨rfl, hy0⟩
            rw [ite_eq_left_iff.mpr (fun h0 => absurd ⟨rfl, hy0⟩ h0)] at h
            simp only [FpPt.pt.injEq] at h
            rcases h with ⟨hx3, hy3⟩
            have h2y := fp_two_mul_ne_zero hy0
            have hlam : 2 * y1 * ((3 * x1 ^ 2 - 3) / (2 * y1)) = 3 * x1 ^ 2 - 3 :=
              fp_mul_div_cancel h2y
            generalize (3 * x1 ^ 2 - 3) / (2 * y1) = lam at hx3 hy3 hlam
            by_cases hx13 : x1 = x3
            · have hy13 : y1 = y3 := by grobner
              rw [ite_eq_left_iff.mpr (fun h0 => absurd hx13 h0),
                ite_eq_left_iff.mpr (fun h0 => absurd ⟨hy13, hy0⟩ h0)]
              have h2y3 := fp_two_mul_ne_zero (hy13 ▸ hy0)
              have hlam2 : 2 * y3 * ((3 * x3 ^ 2 - 3) / (2 * y3)) = 3 * x3 ^ 2 - 3 :=
                fp_mul_div_cancel h2y3
              rw [hx13, hy13]
              generalize (3 * x3 ^ 2 - 3) / (2 * y3) = lam2 at hlam2 ⊢
              have hleq : lam2 = lam := fp_cancel_left h2y3 (by grobner)
              congr 1 <;> grobner
            · rw [ite_eq_right_iff.mpr (fun h0 => absurd h0 hx13)]
              have hdx : x3 - x1 ≠ 0 := fun h0 => hx13 (by grobner)
              have hlam2 : (x3 - x1) * ((y3 - y1) / (x3 - x1)) = y3 - y1 := fp_mul_div_cancel hdx
              generalize (y3 - y1) / (x3 - x1) = lam2 at hlam2 ⊢
              have hleq : lam2 = lam := fp_cancel_left hdx (by grobner)
              congr 1 <;> grobner
          · simp [hy12] at h
        · simp only [hx12, ↓reduceIte, FpPt.pt.injEq] at h
          rcases h with ⟨hx3, hy3⟩
          have hdx12 : x2 - x1 ≠ 0 := fun h0 => hx12 (by grobner)
          have hlam : (x2 - x1) * ((y2 - y1) / (x2 - x1)) = y2 - y1 := fp_mul_div_cancel hdx12
          generalize (y2 - y1) / (x2 - x1) = lam at hx3 hy3 hlam
          by_cases hx23 : x2 = x3
          · have hy23 : y2 = y3 := by grobner
            have hlam_tan : 2 * y2 * lam = 3 * x2 ^ 2 - 3 := fp_cancel_left hdx12 (by grobner)
            by_cases hy20 : y2 = 0
            · have hx2sq : x2 ^ 2 = 1 := fp_cancel_left fp_three_ne_zero (by grobner)
              have hb : (Fp.ofNat b256) ^ 2 = 4 := by grobner
              exact absurd hb (by decide)
            · rw [ite_eq_left_iff.mpr (fun h0 => absurd hx23 h0),
                ite_eq_left_iff.mpr (fun h0 => absurd ⟨hy23, hy20⟩ h0)]
              have h2y3 := fp_two_mul_ne_zero (hy23 ▸ hy20)
              have hlam2 : 2 * y3 * ((3 * x3 ^ 2 - 3) / (2 * y3)) = 3 * x3 ^ 2 - 3 :=
                fp_mul_div_cancel h2y3
              rw [hx23, hy23]
              generalize (3 * x3 ^ 2 - 3) / (2 * y3) = lam2 at hlam2 ⊢
              have hleq : lam2 = lam := fp_cancel_left h2y3 (by grobner)
              congr 1 <;> grobner
          · rw [ite_eq_right_iff.mpr (fun h0 => absurd h0 hx23)]
            have hdx23 : x3 - x2 ≠ 0 := fun h0 => hx23 (by grobner)
            have hlam2 : (x3 - x2) * ((y3 - y2) / (x3 - x2)) = y3 - y2 := fp_mul_div_cancel hdx23
            generalize (y3 - y2) / (x3 - x2) = lam2 at hlam2 ⊢
            have hleq : lam2 = lam := fp_cancel_left hdx23 (by grobner)
            congr 1 <;> grobner

private theorem FpPt.add_neg_eq_iff {P Q R : FpPt}
    (hP : P.onCurve) (hQ : Q.onCurve) (hR : R.onCurve) :
    P.add Q = R.neg ↔ Q.add R = P.neg :=
  ⟨FpPt.add_neg_eq_iff_dir hP hQ hR, fun h => by
    have h1 := FpPt.add_neg_eq_iff_dir hR hQ hP (by rwa [FpPt.add_comm hR hQ])
    rwa [FpPt.add_comm hQ hP] at h1⟩

private theorem FpPt.slope_of_add {x1 y1 x2 y2 x3 y3 : Fp}
    (h1 : (FpPt.pt x1 y1).onCurve) (h2 : (FpPt.pt x2 y2).onCurve)
    (heq : (FpPt.pt x1 y1).add (.pt x2 y2) = .pt x3 y3) :
    ∃ lam : Fp,
      x3 = lam ^ 2 - x1 - x2 ∧
      y3 = lam * (x1 - x3) - y1 ∧
      y3 = lam * (x2 - x3) - y2 ∧
      (x2 - x1) * lam = y2 - y1 ∧
      2 * y2 * lam = lam ^ 2 * (x2 - x1) + x1 ^ 2 + x1 * x2 + x2 ^ 2 - 3 ∧
      (x1 = x2 → 2 * y1 * lam = 3 * x1 ^ 2 - 3 ∧ y1 = y2 ∧ y1 ≠ 0) := by
  dsimp only [FpPt.onCurve] at h1 h2
  dsimp only [FpPt.add] at heq
  by_cases hx : x1 = x2
  · subst hx
    simp only [↓reduceIte] at heq
    by_cases hy : y1 = y2 ∧ y1 ≠ 0
    · rcases hy with ⟨rfl, hy0⟩
      rw [ite_eq_left_iff.mpr (fun h0 => absurd ⟨rfl, hy0⟩ h0)] at heq
      simp only [FpPt.pt.injEq] at heq
      have h2y := fp_two_mul_ne_zero hy0
      have hlam : 2 * y1 * ((3 * x1 ^ 2 - 3) / (2 * y1)) = 3 * x1 ^ 2 - 3 :=
        fp_mul_div_cancel h2y
      refine ⟨(3 * x1 ^ 2 - 3) / (2 * y1), ?_, ?_, ?_, ?_, ?_, fun _ => ⟨hlam, rfl, hy0⟩⟩
      · generalize (3 * x1 ^ 2 - 3) / (2 * y1) = lam at heq ⊢; grobner
      · generalize (3 * x1 ^ 2 - 3) / (2 * y1) = lam at heq ⊢; grobner
      · generalize (3 * x1 ^ 2 - 3) / (2 * y1) = lam at heq ⊢; grobner
      · grobner
      · generalize (3 * x1 ^ 2 - 3) / (2 * y1) = lam at hlam ⊢; grobner
    · simp [hy] at heq
  · simp only [hx, ↓reduceIte, FpPt.pt.injEq] at heq
    have hdx : x2 - x1 ≠ 0 := fun h0 => hx (by grobner)
    have hlam : (x2 - x1) * ((y2 - y1) / (x2 - x1)) = y2 - y1 := fp_mul_div_cancel hdx
    refine ⟨(y2 - y1) / (x2 - x1), ?_, ?_, ?_, hlam, ?_, fun h => absurd h hx⟩
    · generalize (y2 - y1) / (x2 - x1) = lam at heq ⊢; grobner
    · generalize (y2 - y1) / (x2 - x1) = lam at heq ⊢; grobner
    · generalize (y2 - y1) / (x2 - x1) = lam at heq hlam ⊢; grobner
    · generalize (y2 - y1) / (x2 - x1) = lam at heq hlam ⊢
      exact fp_cancel_left hdx (by grobner)

/-- Unified chord+tangent associativity core using the exact factorization
`(m1 + l1)*(l2 - l1) = x3 - x1 = (m2 + l2)*(l2 - l1)`. -/
private theorem FpPt.assoc_core {x1 y1 x2 y2 x3 y3 xA yA xB yB xL yL xR yR : Fp}
    (h1 : (FpPt.pt x1 y1).onCurve) (h2 : (FpPt.pt x2 y2).onCurve)
    (h3 : (FpPt.pt x3 y3).onCurve)
    (hA : (FpPt.pt x1 y1).add (.pt x2 y2) = .pt xA yA)
    (hB : (FpPt.pt x2 y2).add (.pt x3 y3) = .pt xB yB)
    (hL : (FpPt.pt xA yA).add (.pt x3 y3) = .pt xL yL)
    (hR : (FpPt.pt x1 y1).add (.pt xB yB) = .pt xR yR)
    (hx13 : x1 ≠ x3) :
    xL = xR ∧ yL = yR := by
  have hAc : (FpPt.pt xA yA).onCurve := hA ▸ FpPt.add_onCurve h1 h2
  have hBc : (FpPt.pt xB yB).onCurve := hB ▸ FpPt.add_onCurve h2 h3
  obtain ⟨l1, hxA, hyA1, hyA2, hch1, hE1, _⟩ := FpPt.slope_of_add h1 h2 hA
  obtain ⟨l2, hxB, hyB2, hyB3, hch2, hE2, _⟩ :=
    FpPt.slope_of_add h3 h2 (by rwa [FpPt.add_comm h3 h2])
  obtain ⟨m1, hxL, hyLA, hyL3, hchL, _, htanL⟩ := FpPt.slope_of_add hAc h3 hL
  obtain ⟨m2, hxR, hyR1, hyRB, hchR, _, htanR⟩ := FpPt.slope_of_add h1 hBc hR
  have hDiffE : 2 * y2 * (l2 - l1) =
      l2 ^ 2 * (x2 - x3) - l1 ^ 2 * (x2 - x1) + (x3 - x1) * (x1 + x2 + x3) := by grobner
  have hM1 : (m1 + l1) * (l2 - l1) = x3 - x1 := by
    by_cases hDA : x3 - xA = 0
    · obtain ⟨ht, hyEq, hyNe⟩ := htanL (by grobner)
      have h2y3 : 2 * y3 ≠ 0 := fp_two_mul_ne_zero (by rw [← hyEq]; exact hyNe)
      exact fp_cancel_left h2y3 (by grobner)
    · exact fp_cancel_left hDA (by grobner)
  have hM2 : (m2 + l2) * (l2 - l1) = x3 - x1 := by
    by_cases hDB : xB - x1 = 0
    · obtain ⟨ht, hyEq, hyNe⟩ := htanR (by grobner)
      have h2y1 : 2 * y1 ≠ 0 := fp_two_mul_ne_zero hyNe
      exact fp_cancel_left h2y1 (by grobner)
    · exact fp_cancel_left hDB (by grobner)
  have hlne : l2 - l1 ≠ 0 := fun h0 => by
    rw [h0] at hM1; exact hx13 (by grobner)
  have hSum : m1 + l1 = m2 + l2 := fp_cancel_left hlne (by grobner)
  exact ⟨by grobner, by grobner⟩

private theorem FpPt.add_assoc {P Q R : FpPt}
    (hP : P.onCurve) (hQ : Q.onCurve) (hR : R.onCurve) :
    (P.add Q).add R = P.add (Q.add R) := by
  cases P with
  | inf => rfl
  | pt x1 y1 =>
    cases Q with
    | inf => cases R <;> rfl
    | pt x2 y2 =>
      cases R with
      | inf =>
        have hInfR : ∀ A : FpPt, A.add .inf = A := fun A => by cases A <;> rfl
        rw [hInfR, hInfR]
      | pt x3 y3 =>
        by_cases hx13 : x1 = x3
        · rcases FpPt.onCurve_same_x (hx13 ▸ hP) hR with rfl | rfl
          · subst hx13
            rw [FpPt.add_comm (FpPt.add_onCurve hP hQ) hP, FpPt.add_comm hP hQ]
          · subst hx13
            have hRneg : FpPt.pt x1 y3 = (FpPt.pt x1 (-y3)).neg := by
              simp only [FpPt.neg]; congr 1; grobner
            have hC3 := FpPt.add_neg_cancel_left (FpPt.neg_onCurve hP) hQ
            rw [FpPt.neg_neg] at hC3
            rw [hRneg, FpPt.add_comm (FpPt.add_onCurve hP hQ) (FpPt.neg_onCurve hP),
              FpPt.add_neg_cancel_left hP hQ, FpPt.add_comm hQ (FpPt.neg_onCurve hP), hC3]
        · cases hA : (FpPt.pt x1 y1).add (.pt x2 y2) with
          | inf =>
            have hQneg := (FpPt.add_eq_inf_iff hP hQ).mp hA
            rw [hQneg]
            have hC2 := FpPt.add_neg_cancel_left (FpPt.neg_onCurve hP) hR
            rw [FpPt.neg_neg] at hC2
            exact hC2.symm
          | pt xA yA =>
            cases hB : (FpPt.pt x2 y2).add (.pt x3 y3) with
            | inf =>
              have hRneg := (FpPt.add_eq_inf_iff hQ hR).mp hB
              rw [hRneg]
              change (FpPt.pt xA yA).add (FpPt.pt x2 y2).neg = FpPt.pt x1 y1
              rw [← hA, FpPt.add_comm (FpPt.add_onCurve hP hQ) (FpPt.neg_onCurve hQ),
                FpPt.add_comm hP hQ, FpPt.add_neg_cancel_left hQ hP]
            | pt xB yB =>
              have hAc : (FpPt.pt xA yA).onCurve := hA ▸ FpPt.add_onCurve hP hQ
              have hBc : (FpPt.pt xB yB).onCurve := hB ▸ FpPt.add_onCurve hQ hR
              cases hL : (FpPt.pt xA yA).add (.pt x3 y3) with
              | inf =>
                have hAneg := (FpPt.add_eq_inf_iff hAc hR).mp hL
                have hAR : (FpPt.pt x1 y1).add (.pt x2 y2) = (FpPt.pt x3 y3).neg := by
                  rw [hA, ← FpPt.neg_neg (.pt xA yA), ← hAneg]
                have hBP := (FpPt.add_neg_eq_iff hP hQ hR).mp hAR
                rw [hB] at hBP
                rw [hBP, FpPt.add_neg_self hP]
              | pt xL yL =>
                cases hR' : (FpPt.pt x1 y1).add (.pt xB yB) with
                | inf =>
                  have hBneg := (FpPt.add_eq_inf_iff hP hBc).mp hR'
                  have hBP : (FpPt.pt x2 y2).add (.pt x3 y3) = (FpPt.pt x1 y1).neg := by
                    rw [hB, hBneg]
                  have hAR := (FpPt.add_neg_eq_iff hP hQ hR).mpr hBP
                  rw [hA] at hAR
                  have hLinf : (FpPt.pt xA yA).add (.pt x3 y3) = .inf := by
                    rw [hAR, FpPt.add_comm (FpPt.neg_onCurve hR) hR, FpPt.add_neg_self hR]
                  rw [hL] at hLinf; cases hLinf
                | pt xR yR =>
                  obtain ⟨hx, hy⟩ := FpPt.assoc_core hP hQ hR hA hB hL hR' hx13
                  rw [hx, hy]

/-! ## 4. Public Abelian Group Laws on `AffPt` & Scalar-Multiplication Homomorphisms -/

@[expose] public section

theorem affNeg_onCurve {P : AffPt} (hP : P.onCurve) : (affNeg P).onCurve := by
  have h := FpPt.toAff_onCurve (FpPt.neg_onCurve (affToFp_onCurve hP))
  cases P with
  | inf => trivial
  | pt x y =>
    simpa [affNeg, affToFp, FpPt.neg, FpPt.toAff, Fp.val_neg, Fp.val_ofNat,
      Nat.mod_eq_of_lt hP.1, Nat.mod_eq_of_lt hP.2.1, fpOpp] using h

theorem affAdd_onCurve {P Q : AffPt} (hP : P.onCurve) (hQ : Q.onCurve) :
    (affAdd P Q).onCurve := by
  have h1 := affToFp_affAdd hP hQ
  have h2 := FpPt.add_onCurve (affToFp_onCurve hP) (affToFp_onCurve hQ)
  rw [← h1] at h2
  cases hA : affAdd P Q with
  | inf => trivial
  | pt x y =>
    have hlt : x < p256 ∧ y < p256 := by
      cases P with
      | inf => cases hA; exact ⟨hQ.1, hQ.2.1⟩
      | pt x1 y1 =>
        cases Q with
        | inf => cases hA; exact ⟨hP.1, hP.2.1⟩
        | pt x2 y2 =>
          simp only [affAdd] at hA
          split at hA
          · split at hA
            · cases hA; exact ⟨Nat.mod_lt _ p256_pos, Nat.mod_lt _ p256_pos⟩
            · cases hA
          · cases hA; exact ⟨Nat.mod_lt _ p256_pos, Nat.mod_lt _ p256_pos⟩
    rw [hA] at h2
    exact (fp_onCurve_iff hlt.1 hlt.2).mpr h2

theorem affAdd_comm {P Q : AffPt} (hP : P.onCurve) (hQ : Q.onCurve) :
    affAdd P Q = affAdd Q P := by
  rw [← toAff_affToFp (affAdd_onCurve hP hQ), ← toAff_affToFp (affAdd_onCurve hQ hP),
    affToFp_affAdd hP hQ, affToFp_affAdd hQ hP,
    FpPt.add_comm (affToFp_onCurve hP) (affToFp_onCurve hQ)]

theorem affAdd_assoc {P Q R : AffPt} (hP : P.onCurve) (hQ : Q.onCurve) (hR : R.onCurve) :
    affAdd (affAdd P Q) R = affAdd P (affAdd Q R) := by
  have hPQ := affAdd_onCurve hP hQ
  have hQR := affAdd_onCurve hQ hR
  rw [← toAff_affToFp (affAdd_onCurve hPQ hR), ← toAff_affToFp (affAdd_onCurve hP hQR),
    affToFp_affAdd hPQ hR, affToFp_affAdd hP hQR, affToFp_affAdd hP hQ, affToFp_affAdd hQ hR,
    FpPt.add_assoc (affToFp_onCurve hP) (affToFp_onCurve hQ) (affToFp_onCurve hR)]

theorem affAdd_neg_self {P : AffPt} (hP : P.onCurve) : affAdd P (affNeg P) = .inf := by
  have h1 := affToFp_affAdd hP (affNeg_onCurve hP)
  rw [affToFp_affNeg, FpPt.add_neg_self (affToFp_onCurve hP)] at h1
  have h2 := toAff_affToFp (affAdd_onCurve hP (affNeg_onCurve hP))
  rw [h1] at h2; exact h2.symm

theorem affNeg_neg {P : AffPt} (hP : P.onCurve) : affNeg (affNeg P) = P := by
  have h1 := toAff_affToFp (affNeg_onCurve (affNeg_onCurve hP))
  rw [affToFp_affNeg, affToFp_affNeg, FpPt.neg_neg, toAff_affToFp hP] at h1
  exact h1.symm

theorem affNeg_add {P Q : AffPt} (hP : P.onCurve) (hQ : Q.onCurve) :
    affNeg (affAdd P Q) = affAdd (affNeg P) (affNeg Q) := by
  have hInfR : ∀ R : AffPt, affAdd R .inf = R := fun R => by cases R <;> rfl
  have hNP := affNeg_onCurve hP; have hNQ := affNeg_onCurve hQ
  have hPQ := affAdd_onCurve hP hQ; have hNPQ := affAdd_onCurve hNP hNQ
  have hsum : affAdd (affAdd P Q) (affAdd (affNeg P) (affNeg Q)) = .inf := by
    rw [affAdd_assoc hP hQ hNPQ, ← affAdd_assoc hQ hNP hNQ, affAdd_comm hQ hNP,
      affAdd_assoc hNP hQ hNQ, affAdd_neg_self hQ, hInfR, affAdd_neg_self hP]
  have hcan : affAdd (affNeg (affAdd P Q)) (affAdd (affAdd P Q) (affAdd (affNeg P) (affNeg Q))) =
      affAdd (affNeg P) (affNeg Q) := by
    rw [← affAdd_assoc (affNeg_onCurve hPQ) hPQ hNPQ,
      affAdd_comm (affNeg_onCurve hPQ) hPQ, affAdd_neg_self hPQ]; rfl
  rw [hsum, hInfR] at hcan; exact hcan

theorem affMulNat_onCurve {P : AffPt} (hP : P.onCurve) (n : Nat) : (affMulNat n P).onCurve := by
  induction n with
  | zero => trivial
  | succ k ih => exact affAdd_onCurve ih hP

theorem affMulNat_add {P : AffPt} (hP : P.onCurve) (m n : Nat) :
    affMulNat (m + n) P = affAdd (affMulNat m P) (affMulNat n P) := by
  induction n with
  | zero => cases affMulNat m P <;> rfl
  | succ k ih =>
    rw [Nat.add_succ, affMulNat, ih, affAdd_assoc (affMulNat_onCurve hP m)
      (affMulNat_onCurve hP k) hP]; rfl

theorem affMulNat_mul {P : AffPt} (hP : P.onCurve) (m n : Nat) :
    affMulNat (m * n) P = affMulNat m (affMulNat n P) := by
  induction m with
  | zero => simp [affMulNat]
  | succ k ih => rw [Nat.succ_mul, affMulNat_add hP (k * n) n, ih]; rfl

theorem affMulInt_onCurve {P : AffPt} (hP : P.onCurve) (z : Int) : (affMulInt z P).onCurve := by
  cases z with
  | ofNat n => exact affMulNat_onCurve hP n
  | negSucc n => exact affNeg_onCurve (affMulNat_onCurve hP (n + 1))

theorem affMulInt_neg {P : AffPt} (hP : P.onCurve) (z : Int) :
    affMulInt (-z) P = affNeg (affMulInt z P) := by
  cases z with
  | ofNat n => cases n <;> rfl
  | negSucc n =>
    change affMulNat (n + 1) P = affNeg (affNeg (affMulNat (n + 1) P))
    exact (affNeg_neg (affMulNat_onCurve hP (n + 1))).symm

theorem affMulInt_add {P : AffPt} (hP : P.onCurve) (a b : Int) :
    affMulInt (a + b) P = affAdd (affMulInt a P) (affMulInt b P) := by
  have hInfR : ∀ Q : AffPt, affAdd Q .inf = Q := fun Q => by cases Q <;> rfl
  have hSub : ∀ m n : Nat,
      affMulInt ((m : Int) - (n : Int)) P = affAdd (affMulNat m P) (affNeg (affMulNat n P)) := by
    intro m n
    by_cases hle : n ≤ m
    · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hle
      have h1 : ((n + d : Nat) : Int) - (n : Int) = (d : Int) := by omega
      rw [h1]
      change affMulNat d P = affAdd (affMulNat (n + d) P) (affNeg (affMulNat n P))
      rw [affMulNat_add hP n d, affAdd_comm (affMulNat_onCurve hP n)
        (affMulNat_onCurve hP d), affAdd_assoc (affMulNat_onCurve hP d)
        (affMulNat_onCurve hP n) (affNeg_onCurve (affMulNat_onCurve hP n)),
        affAdd_neg_self (affMulNat_onCurve hP n), hInfR]
    · obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (by omega : m + 1 ≤ n)
      subst hd
      have h1 : (m : Int) - ((m + 1 + d : Nat) : Int) = Int.negSucc d := by omega
      rw [h1]
      change affNeg (affMulNat (d + 1) P) =
        affAdd (affMulNat m P) (affNeg (affMulNat (m + 1 + d) P))
      rw [show m + 1 + d = m + (d + 1) by omega,
        affMulNat_add hP m (d + 1), affNeg_add (affMulNat_onCurve hP m)
        (affMulNat_onCurve hP (d + 1)), ← affAdd_assoc (affMulNat_onCurve hP m)
        (affNeg_onCurve (affMulNat_onCurve hP m)) (affNeg_onCurve (affMulNat_onCurve hP (d + 1))),
        affAdd_neg_self (affMulNat_onCurve hP m)]
      rfl
  cases a with
  | ofNat m =>
    cases b with
    | ofNat n => exact affMulNat_add hP m n
    | negSucc n => simpa [Int.negSucc_eq, Int.add_neg_eq_sub, affMulInt] using hSub m (n + 1)
  | negSucc m =>
    cases b with
    | ofNat n =>
      rw [Int.add_comm, affAdd_comm (affMulInt_onCurve hP _) (affMulInt_onCurve hP _)]
      simpa [Int.negSucc_eq, Int.add_neg_eq_sub, affMulInt] using hSub n (m + 1)
    | negSucc n =>
      have h1 : Int.negSucc m + Int.negSucc n = Int.negSucc (m + n + 1) := by omega
      rw [h1]
      change affNeg (affMulNat (m + n + 1 + 1) P) =
        affAdd (affNeg (affMulNat (m + 1) P)) (affNeg (affMulNat (n + 1) P))
      rw [show m + n + 1 + 1 = (m + 1) + (n + 1) by omega,
        affMulNat_add hP (m + 1) (n + 1),
        affNeg_add (affMulNat_onCurve hP (m + 1)) (affMulNat_onCurve hP (n + 1))]

theorem affMulInt_mul_nat {P : AffPt} (hP : P.onCurve) (m : Nat) (z : Int) :
    affMulInt ((m : Int) * z) P = affMulNat m (affMulInt z P) := by
  induction m with
  | zero => simp [affMulInt, affMulNat]
  | succ k ih =>
    rw [show ((k + 1 : Nat) : Int) * z = (k : Int) * z + z by grobner,
      affMulInt_add hP ((k : Int) * z) z, ih]; rfl

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Ecdh4Bio
