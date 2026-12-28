/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Subr.MathBridge
import LeanQbe.T.FlatLemmas
meta import LeanQbe.T.FlatLemmas

/-!
# NIST P-256 Affine Weierstrass Abelian Group Law (`P256.Ecdh3Bio.WeierstrassGroup`)

Pure algebraic proof (`<= std3`, zero `sorry`, zero Kraken TCB types) of the NIST P-256 affine
Weierstrass elliptic curve abelian group law over `F_{p256}` (`y^2 = x^3 - 3x + b256`):
1. Abstract short-Weierstrass prime field `SwField F` (char ≠ 2, 3, non-singular `b ≠ ±2`)
   carrying all `grobner` proofs in char-0 speed, instantiated once to `Fp := Fin p256`.
2. Affine group operations `ecNeg`, `ecAdd`, `ecMul` on `EcPt F` with closure (`ecAdd_onCurve`),
   commutativity (`ecAdd_comm`), inverse cancellation (`ecAdd_neg_cancel`), and associativity
   (`ecAdd_assoc`).
3. Prime-order consequence (`prime_order_no_small_mult`): any on-curve point `P ≠ O` satisfying
   `ecMul n256 P = .inf` has exact prime order `n256` (`∀ 1 ≤ m < n256, ecMul m P ≠ .inf`),
   instantiated constructively for `G_aff` (`G_aff_primeOrder`).
4. Exact homomorphism from `FiatCrypto.P256Ecc.CurveMath`'s `jacDouble`, `jacAdd`, and
   `jacScalarMulLoop` to `ecAdd` and `ecMul` (`p256ScalarMul_eq_ecMul`).
-/

set_option autoImplicit false
set_option exponentiation.threshold 600

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Ecdh3Bio

open LeanQbe.T.Examples.FiatCrypto.P256Ecc
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.Boot0
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Subr

@[expose] public section

/-! ## 1. Abstract Short-Weierstrass Field (`y^2 = x^3 - 3x + b`) -/

/-- Short-Weierstrass field (`a = -3`, char ≠ 2, 3, non-singular `b ≠ ±2`). -/
class SwField (F : Type) extends Lean.Grind.CommRing F where
  decEq : DecidableEq F
  inv : F → F
  b : F
  mul_inv : ∀ {a : F}, a ≠ 0 → a * inv a = 1
  mul_eq_zero : ∀ {a b : F}, a * b = 0 → a = 0 ∨ b = 0
  two_ne_zero : (2 : F) ≠ 0
  three_ne_zero : (3 : F) ≠ 0
  b_ne_two : b ≠ 2
  b_ne_neg_two : b ≠ -2

instance {F : Type} [SwField F] : DecidableEq F := SwField.decEq

section AbstractGroup

variable {F : Type} [SwField F]

theorem sw_mul_ne_zero {a b : F} (ha : a ≠ 0) (hb : b ≠ 0) : a * b ≠ 0 :=
  fun h => (SwField.mul_eq_zero h).elim ha hb

theorem sw_pow2_ne_zero {a : F} (ha : a ≠ 0) : a ^ 2 ≠ 0 := by
  have h : a ^ 2 = a * a := by grobner
  rw [h]
  exact sw_mul_ne_zero ha ha

theorem sw_pow3_ne_zero {a : F} (ha : a ≠ 0) : a ^ 3 ≠ 0 := by
  have h : a ^ 3 = a * a * a := by grobner
  rw [h]
  exact sw_mul_ne_zero (sw_mul_ne_zero ha ha) ha

theorem sw_eq_of_sub_zero {a b : F} (h : a - b = 0) : a = b := by grobner

theorem sw_sub_eq_zero_of_eq {a b : F} (h : a = b) : a - b = 0 := by grobner

theorem sw_two_mul_of_add_self {a : F} (h : a + a = 0) : 2 * a = 0 := by grobner

theorem sw_add_self_of_two_mul {a : F} (h : 2 * a = 0) : a + a = 0 := by grobner

theorem sw_sub_sub (a b c : F) : a - b - c = a - (b + c) := by grobner

theorem sw_sub_ne_zero {a b : F} (h : a ≠ b) : a - b ≠ 0 :=
  fun h0 => h (sw_eq_of_sub_zero h0)

theorem sw_b_of_x1 {x y b : F} (hc : y ^ 2 = x ^ 3 - 3 * x + b) (hy : y = 0) (hx : x = 1) :
    b = 2 := by grobner

theorem sw_b_of_xm1 {x y b : F} (hc : y ^ 2 = x ^ 3 - 3 * x + b) (hy : y = 0) (hx : x = -1) :
    b = -2 := by grobner

theorem sw_sq_eq_of_sum {x1 x2 x3 l1 l2 : F}
    (h1 : l1 ^ 2 - x1 - x2 = x3) (h2 : l2 ^ 2 - x2 - x3 = x1) : l1 ^ 2 = l2 ^ 2 := by grobner

theorem sw_eq2_expand {x1 y1 x2 x3 l1 l2 : F}
    (h : l2 * (2 * (y1 + l1 * (x2 - x1)) + l2 * (x3 - x2)) = x3 ^ 2 + x2 * x3 + x2 ^ 2 - 3) :
    l2 * (2 * y1 + 2 * l1 * (x2 - x1) + l2 * (x3 - x2)) = x3 ^ 2 + x2 * x3 + x2 ^ 2 - 3 := by
  grobner
theorem sw_mul_cancel_left {c a b : F} (hc : c ≠ 0) (h : c * a = c * b) : a = b := by
  have h0 : c * (a - b) = 0 := by grobner
  have hsub := (SwField.mul_eq_zero h0).resolve_left hc
  grobner

theorem sw_inv_mul {a : F} (ha : a ≠ 0) : SwField.inv a * a = 1 := by
  have hi := SwField.mul_inv ha
  grobner

theorem sw_mul_inv_cancel {a b : F} (hb : b ≠ 0) : (a * SwField.inv b) * b = a := by
  have hi := sw_inv_mul hb
  have h : ∀ {R : Type} [Lean.Grind.CommRing R] {x y z : R}, z * y = 1 → (x * z) * y = x :=
    fun _ => by grobner
  exact h hi

theorem sw_sq_eq_sq {a b : F} (h : a ^ 2 = b ^ 2) : a = b ∨ a = -b := by
  have h0 : (a - b) * (a + b) = 0 := by grobner
  rcases SwField.mul_eq_zero h0 with h1 | h2
  · left; grobner
  · right; grobner

/-- Affine point on `y^2 = x^3 - 3x + b` over `F`. -/
inductive EcPt (F : Type) where
  | inf
  | pt (x y : F)
  deriving DecidableEq

/-- Curve membership `y^2 = x^3 - 3x + b`. -/
def EcPt.onCurve : EcPt F → Prop
  | .inf => True
  | .pt x y => y ^ 2 = x ^ 3 - 3 * x + SwField.b

/-- Affine negation. -/
def ecNeg : EcPt F → EcPt F
  | .inf => .inf
  | .pt x y => .pt x (-y)

/-- Affine chord-and-tangent addition. -/
def ecAdd : EcPt F → EcPt F → EcPt F
  | .inf, Q => Q
  | P, .inf => P
  | .pt x1 y1, .pt x2 y2 =>
    if x1 = x2 then
      if y1 + y2 = 0 then .inf
      else
        let lam := (3 * x1 ^ 2 - 3) * SwField.inv (2 * y1)
        let x3 := lam ^ 2 - 2 * x1
        let y3 := lam * (x1 - x3) - y1
        .pt x3 y3
    else
      let lam := (y2 - y1) * SwField.inv (x2 - x1)
      let x3 := lam ^ 2 - x1 - x2
      let y3 := lam * (x1 - x3) - y1
      .pt x3 y3

/-- Unified slope relation covering both chord (`x1 ≠ x2`) and tangent (`x1 = x2, y1 = y2`). -/
def SlopeRel (x1 y1 x2 y2 lam : F) : Prop :=
  y2 = y1 + lam * (x2 - x1) ∧
  lam * (2 * y1 + lam * (x2 - x1)) = x2 ^ 2 + x1 * x2 + x1 ^ 2 - 3

private theorem slopeRel_of_ecAdd {x1 y1 x2 y2 x3 y3 : F}
    (hc1 : EcPt.onCurve (.pt x1 y1)) (hc2 : EcPt.onCurve (.pt x2 y2))
    (hadd : ecAdd (.pt x1 y1) (.pt x2 y2) = .pt x3 y3) :
    ∃ lam : F, SlopeRel x1 y1 x2 y2 lam ∧
      x3 = lam ^ 2 - x1 - x2 ∧ y3 = lam * (x1 - x3) - y1 := by
  dsimp only [EcPt.onCurve] at hc1 hc2
  dsimp only [ecAdd] at hadd
  by_cases hx : x1 = x2
  · subst hx
    simp only [↓reduceIte] at hadd
    by_cases hy : y1 + y2 = 0
    · simp [hy] at hadd
    · simp only [hy, ↓reduceIte, EcPt.pt.injEq] at hadd
      have hyEq : y1 = y2 := by
        rcases sw_sq_eq_sq (hc1.trans hc2.symm) with h1 | h2
        · exact h1
        · exact absurd (by grobner : y1 + y2 = 0) hy
      subst hyEq
      have h2y : (2 : F) * y1 ≠ 0 := fun h0 => hy (by grobner)
      let lam := (3 * x1 ^ 2 - 3) * SwField.inv (2 * y1)
      have hlam : lam * (2 * y1) = 3 * x1 ^ 2 - 3 := by
        dsimp only [lam]; have hi := sw_inv_mul h2y; grobner
      refine ⟨lam, ⟨by grobner, by grobner⟩, ?_, ?_⟩
      · rw [← hadd.1]; grobner
      · rw [← hadd.2, ← hadd.1]
  · simp only [hx, ↓reduceIte, EcPt.pt.injEq] at hadd
    have hdx : x2 - x1 ≠ 0 := fun h0 => hx (by grobner)
    have hlam : ((y2 - y1) * SwField.inv (x2 - x1)) * (x2 - x1) = y2 - y1 := sw_mul_inv_cancel hdx
    generalize hL : (y2 - y1) * SwField.inv (x2 - x1) = lam at hlam hadd
    have hprod : (x2 - x1) * (lam * (2 * y1 + lam * (x2 - x1))) =
        (x2 - x1) * (x2 ^ 2 + x1 * x2 + x1 ^ 2 - 3) := by clear hL hadd; grobner
    rcases hadd with ⟨hx3, hy3⟩
    rw [hx3] at hy3
    exact ⟨lam, ⟨by clear hL hx3 hy3; grobner, sw_mul_cancel_left hdx hprod⟩, hx3.symm, hy3.symm⟩

private theorem ecAdd_of_slopeRel {x1 y1 x2 y2 lam : F}
    (hrel : SlopeRel x1 y1 x2 y2 lam) (hnotneg : x1 = x2 → y1 + y2 ≠ 0) :
    ecAdd (.pt x1 y1) (.pt x2 y2) =
      .pt (lam ^ 2 - x1 - x2) (lam * (x1 - (lam ^ 2 - x1 - x2)) - y1) := by
  rcases hrel with ⟨hy2, hquad⟩
  dsimp only [ecAdd]
  by_cases hx : x1 = x2
  · subst hx
    have hny := hnotneg rfl
    simp only [↓reduceIte, hny, EcPt.pt.injEq]
    have h2y : (2 : F) * y1 ≠ 0 := fun h0 => hny (by grobner)
    have hlamEq : lam = (3 * x1 ^ 2 - 3) * SwField.inv (2 * y1) := by
      apply sw_mul_cancel_left h2y
      have hi := SwField.mul_inv h2y
      grobner
    rw [hlamEq]
    constructor <;> grobner
  · simp only [hx, ↓reduceIte, EcPt.pt.injEq]
    have hdx : x2 - x1 ≠ 0 := fun h0 => hx (by grobner)
    have hlamEq : lam = (y2 - y1) * SwField.inv (x2 - x1) := by
      apply sw_mul_cancel_left hdx
      have hi := SwField.mul_inv hdx
      grobner
    rw [hlamEq]
    exact ⟨rfl, rfl⟩

theorem ecNeg_onCurve {P : EcPt F} (hP : P.onCurve) : (ecNeg P).onCurve := by
  cases P with
  | inf => trivial
  | pt x y => dsimp only [ecNeg, EcPt.onCurve] at hP ⊢; grobner

theorem ecAdd_onCurve {P Q : EcPt F} (hP : P.onCurve) (hQ : Q.onCurve) :
    (ecAdd P Q).onCurve := by
  cases P with
  | inf => exact hQ
  | pt x1 y1 =>
    cases Q with
    | inf => exact hP
    | pt x2 y2 =>
      cases h : ecAdd (.pt x1 y1) (.pt x2 y2) with
      | inf => trivial
      | pt x3 y3 =>
        obtain ⟨lam, ⟨_, hquad⟩, hx3, hy3⟩ := slopeRel_of_ecAdd hP hQ h
        dsimp only [EcPt.onCurve] at hP ⊢
        grobner

theorem ecAdd_inf_left (P : EcPt F) : ecAdd .inf P = P := rfl

theorem ecAdd_inf_right (P : EcPt F) : ecAdd P .inf = P := by
  cases P <;> rfl

theorem ecNeg_neg (P : EcPt F) : ecNeg (ecNeg P) = P := by
  cases P with
  | inf => rfl
  | pt x y => dsimp only [ecNeg]; congr 1; grobner

theorem ecAdd_neg_self (P : EcPt F) : ecAdd P (ecNeg P) = .inf := by
  cases P with
  | inf => rfl
  | pt x y =>
    dsimp only [ecNeg, ecAdd]
    have h0 : y + -y = 0 := by grobner
    simp [h0]

theorem ecAdd_comm {P Q : EcPt F} (hP : P.onCurve) (hQ : Q.onCurve) :
    ecAdd P Q = ecAdd Q P := by
  cases P with
  | inf => exact (ecAdd_inf_right Q).symm
  | pt x1 y1 =>
    cases Q with
    | inf => rfl
    | pt x2 y2 =>
      cases h : ecAdd (.pt x1 y1) (.pt x2 y2) with
      | inf =>
        dsimp only [ecAdd] at h ⊢
        by_cases hx : x1 = x2
        · subst hx
          simp only [↓reduceIte] at h ⊢
          by_cases hy : y1 + y2 = 0
          · have hy' : y2 + y1 = 0 := by grobner
            simp [hy']
          · simp [hy] at h
        · simp [hx] at h
      | pt x3 y3 =>
        obtain ⟨lam, ⟨hy2, hquad⟩, hx3, hy3⟩ := slopeRel_of_ecAdd hP hQ h
        have hrel' : SlopeRel x2 y2 x1 y1 lam := ⟨by grobner, by grobner⟩
        have hnn : x2 = x1 → y2 + y1 ≠ 0 := by
          intro hEq h0
          dsimp only [ecAdd] at h
          have h0' : y1 + y2 = 0 := by grobner
          simp [hEq.symm, h0'] at h
        rw [ecAdd_of_slopeRel hrel' hnn]
        congr 1 <;> grobner

theorem ecNeg_add {P Q : EcPt F} (hP : P.onCurve) (hQ : Q.onCurve) :
    ecNeg (ecAdd P Q) = ecAdd (ecNeg P) (ecNeg Q) := by
  cases P with
  | inf => rfl
  | pt x1 y1 =>
    cases Q with
    | inf => rfl
    | pt x2 y2 =>
      cases h : ecAdd (.pt x1 y1) (.pt x2 y2) with
      | inf =>
        dsimp only [ecAdd] at h
        by_cases hx : x1 = x2
        · subst hx
          simp only [↓reduceIte] at h
          by_cases hy : y1 + y2 = 0
          · dsimp only [ecNeg, ecAdd]
            have hy' : -y1 + -y2 = 0 := by grobner
            simp [hy']
          · simp [hy] at h
        · simp [hx] at h
      | pt x3 y3 =>
        obtain ⟨lam, ⟨hy2, hquad⟩, hx3, hy3⟩ := slopeRel_of_ecAdd hP hQ h
        have hrel' : SlopeRel x1 (-y1) x2 (-y2) (-lam) := ⟨by grobner, by grobner⟩
        have hnn : x1 = x2 → -y1 + -y2 ≠ 0 := by
          intro hEq h0
          dsimp only [ecAdd] at h
          have h0' : y1 + y2 = 0 := by grobner
          simp [hEq, h0'] at h
        dsimp only [ecNeg]
        rw [ecAdd_of_slopeRel hrel' hnn]
        congr 1 <;> grobner

theorem ecAdd_eq_inf_iff {P Q : EcPt F} (hP : P.onCurve) (hQ : Q.onCurve) :
    ecAdd P Q = .inf ↔ P = ecNeg Q := by
  constructor
  · intro h
    cases P with
    | inf => cases Q <;> simp_all [ecAdd, ecNeg]
    | pt x1 y1 =>
      cases Q with
      | inf => simp [ecAdd] at h
      | pt x2 y2 =>
        dsimp only [ecAdd] at h
        by_cases hx : x1 = x2
        · subst hx
          simp only [↓reduceIte] at h
          by_cases hy : y1 + y2 = 0
          · dsimp only [ecNeg]; congr 1; grobner
          · simp [hy] at h
        · simp [hx] at h
  · rintro rfl
    rw [ecAdd_comm (ecNeg_onCurve hQ) hQ]
    exact ecAdd_neg_self Q

theorem ecAdd_neg_cancel {P Q : EcPt F} (hP : P.onCurve) (hQ : Q.onCurve) :
    ecAdd (ecAdd P Q) (ecNeg Q) = P := by
  cases P with
  | inf => exact ecAdd_neg_self Q
  | pt x1 y1 =>
    cases Q with
    | inf => rfl
    | pt x2 y2 =>
      cases h : ecAdd (.pt x1 y1) (.pt x2 y2) with
      | inf => exact ((ecAdd_eq_inf_iff hP hQ).mp h).symm
      | pt x3 y3 =>
        obtain ⟨lam, ⟨hy2, hquad⟩, hx3, hy3⟩ := slopeRel_of_ecAdd hP hQ h
        have hrel' : SlopeRel x3 y3 x2 (-y2) (-lam) := ⟨by grobner, by grobner⟩
        have hnn : x3 = x2 → y3 + -y2 ≠ 0 := by
          intro hx32 hy32
          have h2y2 : (2 : F) * y2 = 0 := by grobner
          have hy20 : y2 = 0 := (SwField.mul_eq_zero h2y2).resolve_left SwField.two_ne_zero
          have h3x2 : (3 : F) * (x2 ^ 2 - 1) = 0 := by grobner
          have hx2sq : x2 ^ 2 = (1 : F) ^ 2 := by
            have h0 := (SwField.mul_eq_zero h3x2).resolve_left SwField.three_ne_zero
            grobner
          dsimp only [EcPt.onCurve] at hQ
          rcases sw_sq_eq_sq hx2sq with h1 | hm1
          · exact SwField.b_ne_two (sw_b_of_x1 hQ hy20 h1)
          · exact SwField.b_ne_neg_two (sw_b_of_xm1 hQ hy20 hm1)
        dsimp only [ecNeg]
        rw [ecAdd_of_slopeRel hrel' hnn]
        congr 1 <;> grobner

private theorem sw_clear_core {n3 d3 n4 d4 l3 l4 a3 a4 b3 b4 c3 c4 : F}
    (hd3 : d3 ≠ 0) (hd4 : d4 ≠ 0) (hl3 : l3 * d3 = n3) (hl4 : l4 * d4 = n4)
    (hpx : n3 ^ 2 * d4 ^ 2 - n4 ^ 2 * d3 ^ 2 + (a4 - a3) * d3 ^ 2 * d4 ^ 2 = 0)
    (hpy : n3 * d4 * (b3 * d3 ^ 2 - (n3 ^ 2 - a3 * d3 ^ 2)) -
      n4 * d3 * (b4 * d3 ^ 2 - (n3 ^ 2 - a3 * d3 ^ 2)) -
      (c3 - c4) * d3 ^ 3 * d4 = 0) :
    l3 ^ 2 - a3 = l4 ^ 2 - a4 ∧
    l3 * (b3 - (l3 ^ 2 - a3)) - c3 = l4 * (b4 - (l4 ^ 2 - a4)) - c4 := by
  have h1 : (d3 ^ 2 * d4 ^ 2) * (l3 ^ 2 - a3) = (d3 ^ 2 * d4 ^ 2) * (l4 ^ 2 - a4) := by grobner
  have hxEq : l3 ^ 2 - a3 = l4 ^ 2 - a4 :=
    sw_mul_cancel_left (sw_mul_ne_zero (sw_pow2_ne_zero hd3) (sw_pow2_ne_zero hd4)) h1
  refine ⟨hxEq, ?_⟩
  rw [← hxEq]
  apply sw_mul_cancel_left (sw_mul_ne_zero (sw_pow3_ne_zero hd3) hd4)
  grobner

private theorem sw_eq_pair_of_clear {n3 d3 n4 d4 a3 a4 b3 b4 c3 c4 : F}
    (hd3 : d3 ≠ 0) (hd4 : d4 ≠ 0)
    (hpx : n3 ^ 2 * d4 ^ 2 - n4 ^ 2 * d3 ^ 2 + (a4 - a3) * d3 ^ 2 * d4 ^ 2 = 0)
    (hpy : n3 * d4 * (b3 * d3 ^ 2 - (n3 ^ 2 - a3 * d3 ^ 2)) -
      n4 * d3 * (b4 * d3 ^ 2 - (n3 ^ 2 - a3 * d3 ^ 2)) -
      (c3 - c4) * d3 ^ 3 * d4 = 0) :
    let l3 := n3 * SwField.inv d3
    let l4 := n4 * SwField.inv d4
    l3 ^ 2 - a3 = l4 ^ 2 - a4 ∧
    l3 * (b3 - (l3 ^ 2 - a3)) - c3 = l4 * (b4 - (l4 ^ 2 - a4)) - c4 :=
  sw_clear_core hd3 hd4 (sw_mul_inv_cancel hd3) (sw_mul_inv_cancel hd4) hpx hpy

private theorem ecAdd_assoc_inf_iff {P Q R : EcPt F}
    (hP : P.onCurve) (hQ : Q.onCurve) (hR : R.onCurve) :
    ecAdd (ecAdd P Q) R = .inf → ecAdd P (ecAdd Q R) = .inf := by
  intro h
  have hS := (ecAdd_eq_inf_iff (ecAdd_onCurve hP hQ) hR).mp h
  have hQneg := ecAdd_neg_cancel hP hQ
  rw [hS, ecAdd_comm (ecNeg_onCurve hR) (ecNeg_onCurve hQ), ← ecNeg_add hQ hR] at hQneg
  rw [← hQneg, ecAdd_comm (ecNeg_onCurve (ecAdd_onCurve hQ hR)) (ecAdd_onCurve hQ hR)]
  exact ecAdd_neg_self (ecAdd Q R)

private theorem poly_tan_chord_x {R : Type} [Lean.Grind.CommRing R] {x1 y1 x2 x3 l1 l2 : R}
    (heq1 : l1 * (2 * y1 + l1 * (x2 - x1)) = x2 ^ 2 + x1 * x2 + x1 ^ 2 - 3)
    (heq2 : l2 * (2 * y1 + 2 * l1 * (x2 - x1) + l2 * (x3 - x2)) = x3 ^ 2 + x2 * x3 + x2 ^ 2 - 3)
    (hx43 : l1 ^ 2 - x1 - x2 = x3)
    (hy43 : l1 * (x1 - x3) - y1 = y1 + l1 * (x2 - x1) + l2 * (x3 - x2)) :
    let y3 := y1 + l1 * (x2 - x1) + l2 * (x3 - x2)
    let x5 := l2 ^ 2 - x2 - x3
    let y5 := l2 * (x2 - x5) - (y1 + l1 * (x2 - x1))
    (3 * x3 ^ 2 - 3) ^ 2 * (x5 - x1) ^ 2 - (y5 - y1) ^ 2 * (2 * y3) ^ 2 +
      (x1 + x5 - 2 * x3) * (2 * y3) ^ 2 * (x5 - x1) ^ 2 = 0 := by
  dsimp only; grobner

private theorem poly_tan_chord_y {R : Type} [Lean.Grind.CommRing R] {x1 y1 x2 x3 l1 l2 : R}
    (heq1 : l1 * (2 * y1 + l1 * (x2 - x1)) = x2 ^ 2 + x1 * x2 + x1 ^ 2 - 3)
    (heq2 : l2 * (2 * y1 + 2 * l1 * (x2 - x1) + l2 * (x3 - x2)) = x3 ^ 2 + x2 * x3 + x2 ^ 2 - 3)
    (hx43 : l1 ^ 2 - x1 - x2 = x3)
    (hy43 : l1 * (x1 - x3) - y1 = y1 + l1 * (x2 - x1) + l2 * (x3 - x2)) :
    let y3 := y1 + l1 * (x2 - x1) + l2 * (x3 - x2)
    let x5 := l2 ^ 2 - x2 - x3
    let y5 := l2 * (x2 - x5) - (y1 + l1 * (x2 - x1))
    (3 * x3 ^ 2 - 3) * (x5 - x1) *
        (x3 * (2 * y3) ^ 2 - ((3 * x3 ^ 2 - 3) ^ 2 - 2 * x3 * (2 * y3) ^ 2)) -
      (y5 - y1) * (2 * y3) *
        (x1 * (2 * y3) ^ 2 - ((3 * x3 ^ 2 - 3) ^ 2 - 2 * x3 * (2 * y3) ^ 2)) -
      (y3 - y1) * (2 * y3) ^ 3 * (x5 - x1) = 0 := by
  dsimp only
  grobner (ringSteps := 300000)

private theorem poly_chord_chord_x {R : Type} [Lean.Grind.CommRing R] {x1 y1 x2 x3 l1 l2 : R}
    (heq1 : l1 * (2 * y1 + l1 * (x2 - x1)) = x2 ^ 2 + x1 * x2 + x1 ^ 2 - 3)
    (heq2 : l2 * (2 * y1 + 2 * l1 * (x2 - x1) + l2 * (x3 - x2)) = x3 ^ 2 + x2 * x3 + x2 ^ 2 - 3) :
    let x4 := l1 ^ 2 - x1 - x2
    let y4 := l1 * (x1 - x4) - y1
    let y3 := y1 + l1 * (x2 - x1) + l2 * (x3 - x2)
    let x5 := l2 ^ 2 - x2 - x3
    let y5 := l2 * (x2 - x5) - (y1 + l1 * (x2 - x1))
    (y3 - y4) ^ 2 * (x5 - x1) ^ 2 - (y5 - y1) ^ 2 * (x3 - x4) ^ 2 +
      (x1 + x5 - (x4 + x3)) * (x3 - x4) ^ 2 * (x5 - x1) ^ 2 = 0 := by
  dsimp only; grobner

private theorem poly_chord_chord_y {R : Type} [Lean.Grind.CommRing R] {x1 y1 x2 x3 l1 l2 : R}
    (heq1 : l1 * (2 * y1 + l1 * (x2 - x1)) = x2 ^ 2 + x1 * x2 + x1 ^ 2 - 3)
    (heq2 : l2 * (2 * y1 + 2 * l1 * (x2 - x1) + l2 * (x3 - x2)) = x3 ^ 2 + x2 * x3 + x2 ^ 2 - 3) :
    let x4 := l1 ^ 2 - x1 - x2
    let y4 := l1 * (x1 - x4) - y1
    let y3 := y1 + l1 * (x2 - x1) + l2 * (x3 - x2)
    let x5 := l2 ^ 2 - x2 - x3
    let y5 := l2 * (x2 - x5) - (y1 + l1 * (x2 - x1))
    (y3 - y4) * (x5 - x1) *
        (x4 * (x3 - x4) ^ 2 - ((y3 - y4) ^ 2 - (x4 + x3) * (x3 - x4) ^ 2)) -
      (y5 - y1) * (x3 - x4) *
        (x1 * (x3 - x4) ^ 2 - ((y3 - y4) ^ 2 - (x4 + x3) * (x3 - x4) ^ 2)) -
      (y4 - y1) * (x3 - x4) ^ 3 * (x5 - x1) = 0 := by
  dsimp only; grobner

private theorem ecAdd_assoc_tan_chord {x1 y1 x2 y2 x3 y3 x4 y4 x5 y5 l1 l2 : F}
    (hrel1 : SlopeRel x1 y1 x2 y2 l1) (hrel2 : SlopeRel x2 y2 x3 y3 l2)
    (hx4 : x4 = l1 ^ 2 - x1 - x2) (hy4 : y4 = l1 * (x1 - x4) - y1)
    (hx5 : x5 = l2 ^ 2 - x2 - x3) (hy5 : y5 = l2 * (x2 - x5) - y2)
    (hSR : x4 = x3 ∧ y4 = y3) (h2y3 : 2 * y3 ≠ 0) (hx51 : x5 ≠ x1) :
    ecAdd (.pt x4 y4) (.pt x3 y3) = ecAdd (.pt x1 y1) (.pt x5 y5) := by
  rcases hrel1 with ⟨hy2, heq1⟩
  rcases hrel2 with ⟨hy3, heq2⟩
  subst hy2 hy3
  have heq2' := sw_eq2_expand heq2
  have hx4' : l1 ^ 2 - x1 - x2 = x3 := hx4.symm.trans hSR.1
  have hy4' : l1 * (x1 - x3) - y1 = y1 + l1 * (x2 - x1) + l2 * (x3 - x2) := by
    rw [← hSR.2, hy4, hSR.1]
  have hpx := poly_tan_chord_x heq1 heq2' hx4' hy4'
  have hpy := poly_tan_chord_y heq1 heq2' hx4' hy4'
  rw [hSR.1, hSR.2]
  dsimp only [ecAdd]
  have hy3sum : (y1 + l1 * (x2 - x1) + l2 * (x3 - x2)) +
      (y1 + l1 * (x2 - x1) + l2 * (x3 - x2)) ≠ 0 := fun h0 => h2y3 (sw_two_mul_of_add_self h0)
  simp only [↓reduceIte, hy3sum, Ne.symm hx51, EcPt.pt.injEq]
  have hd4 : x5 - x1 ≠ 0 := sw_sub_ne_zero hx51
  rw [sw_sub_sub]
  subst hx5 hy5
  exact sw_eq_pair_of_clear h2y3 hd4 hpx hpy

/-- **Associativity of Short-Weierstrass Addition (`ecAdd_assoc`).** -/
theorem ecAdd_assoc {P Q R : EcPt F} (hP : P.onCurve) (hQ : Q.onCurve) (hR : R.onCurve) :
    ecAdd (ecAdd P Q) R = ecAdd P (ecAdd Q R) := by
  cases P with
  | inf => rfl
  | pt x1 y1 =>
    cases Q with
    | inf => simp [ecAdd_inf_right, ecAdd_inf_left]
    | pt x2 y2 =>
      cases R with
      | inf => simp [ecAdd_inf_right]
      | pt x3 y3 =>
        cases hS : ecAdd (.pt x1 y1) (.pt x2 y2) with
        | inf =>
          have hPQ := (ecAdd_eq_inf_iff hP hQ).mp hS
          rw [ecAdd_inf_left, hPQ, ecAdd_comm (ecNeg_onCurve hQ) (ecAdd_onCurve hQ hR),
            ecAdd_comm hQ hR, ecAdd_neg_cancel hR hQ]
        | pt x4 y4 =>
          cases hT : ecAdd (.pt x2 y2) (.pt x3 y3) with
          | inf =>
            have hQR := (ecAdd_eq_inf_iff hQ hR).mp hT
            rw [ecAdd_inf_right, ← hS, hQR]
            have hcan := ecAdd_neg_cancel hP (ecNeg_onCurve hR)
            rwa [ecNeg_neg] at hcan
          | pt x5 y5 =>
            by_cases hLinf : ecAdd (.pt x4 y4) (.pt x3 y3) = .inf
            · rw [hLinf]
              have hInf := ecAdd_assoc_inf_iff hP hQ hR (by rw [hS]; exact hLinf)
              rw [hT] at hInf
              exact hInf.symm
            · have hRinf : ecAdd (.pt x1 y1) (.pt x5 y5) ≠ .inf := by
                intro h0; apply hLinf
                have hRev := ecAdd_assoc_inf_iff hR hQ hP (by
                  rw [ecAdd_comm hR hQ, hT, ecAdd_comm (hT ▸ ecAdd_onCurve hQ hR) hP, h0])
                rw [ecAdd_comm hQ hP, hS, ecAdd_comm hR (hS ▸ ecAdd_onCurve hP hQ)] at hRev
                exact hRev
              obtain ⟨l1, hrel1, hx4, hy4⟩ := slopeRel_of_ecAdd hP hQ hS
              obtain ⟨l2, hrel2, hx5, hy5⟩ := slopeRel_of_ecAdd hQ hR hT
              by_cases hx43 : x4 = x3
              · have hy43 : y4 = y3 := by
                  have hc4 : EcPt.onCurve (.pt x4 y4) := hS ▸ ecAdd_onCurve hP hQ
                  dsimp only [EcPt.onCurve] at hc4 hR
                  rcases sw_sq_eq_sq (a := y4) (b := y3) (by rw [hc4, hx43, ← hR]) with h1 | h2
                  · exact h1
                  · exfalso; apply hLinf; dsimp only [ecAdd]
                    have hsum : y4 + y3 = 0 := by
                      clear hS hT hrel1 hrel2 hx4 hy4 hx5 hy5 hc4 hR
                      grobner
                    simp [hx43, hsum]
                have h2y3 : 2 * y3 ≠ 0 := fun h0 => hLinf (by
                  dsimp only [ecAdd]
                  have hsum : y4 + y3 = 0 := by rw [hy43]; grobner
                  simp [hx43, hsum])
                by_cases hx51 : x5 = x1
                · have hy51 : y5 = y1 := by
                    have hc5 : EcPt.onCurve (.pt x5 y5) := hT ▸ ecAdd_onCurve hQ hR
                    dsimp only [EcPt.onCurve] at hc5 hP
                    rcases sw_sq_eq_sq (a := y5) (b := y1) (by rw [hc5, hx51, ← hP]) with h1 | h2
                    · exact h1
                    · exfalso; apply hRinf; dsimp only [ecAdd]
                      have hsum : y1 + y5 = 0 := by
                        clear hS hT hrel1 hrel2 hx4 hy4 hx5 hy5 hc5 hP
                        grobner
                      simp [hx51.symm, hsum]
                  have h2y1 : 2 * y1 ≠ 0 := fun h0 => hRinf (by
                    dsimp only [ecAdd]
                    have hsum : y1 + y5 = 0 := by rw [hy51]; grobner
                    simp [hx51.symm, hsum])
                  rcases hrel1 with ⟨hy2, heq1⟩
                  rcases hrel2 with ⟨hy3, _⟩
                  subst hy2 hy3
                  have hx43' : l1 ^ 2 - x1 - x2 = x3 := hx4.symm.trans hx43
                  have hx51' : l2 ^ 2 - x2 - x3 = x1 := hx5.symm.trans hx51
                  have hlSq : l1 ^ 2 = l2 ^ 2 := sw_sq_eq_of_sum hx43' hx51'
                  have hy43' : l1 * (x1 - x3) - y1 = y1 + l1 * (x2 - x1) + l2 * (x3 - x2) := by
                    rw [← hy43, hy4, hx43]
                  have hy51' : l2 * (x2 - x1) - (y1 + l1 * (x2 - x1)) = y1 := by
                    have h := hy5
                    rw [hy51, hx51] at h
                    exact h.symm
                  rcases sw_sq_eq_sq hlSq with hEq | hNeg
                  · have h20 : 2 * y1 = 0 := by
                      clear hx4 hy4 hx5 hy5 hx43 hy43 hx51 hy51 hx43' hx51' heq1 hS hT
                      grobner
                    exact absurd h20 h2y1
                  · have hpx : (3 * x3 ^ 2 - 3) ^ 2 * (2 * y1) ^ 2 -
                        (3 * x1 ^ 2 - 3) ^ 2 * (2 * (y1 + l1 * (x2 - x1) + l2 * (x3 - x2))) ^ 2 +
                        (2 * x1 - 2 * x3) * (2 * (y1 + l1 * (x2 - x1) + l2 * (x3 - x2))) ^ 2 *
                          (2 * y1) ^ 2 = 0 := by
                      clear hx4 hy4 hx5 hy5 hx43 hy43 hx51 hy51 hx51' hy51' hS hT; grobner
                    have hpy : (3 * x3 ^ 2 - 3) * (2 * y1) *
                          (x3 * (2 * (y1 + l1 * (x2 - x1) + l2 * (x3 - x2))) ^ 2 -
                            ((3 * x3 ^ 2 - 3) ^ 2 -
                              2 * x3 * (2 * (y1 + l1 * (x2 - x1) + l2 * (x3 - x2))) ^ 2)) -
                        (3 * x1 ^ 2 - 3) * (2 * (y1 + l1 * (x2 - x1) + l2 * (x3 - x2))) *
                          (x1 * (2 * (y1 + l1 * (x2 - x1) + l2 * (x3 - x2))) ^ 2 -
                            ((3 * x3 ^ 2 - 3) ^ 2 -
                              2 * x3 * (2 * (y1 + l1 * (x2 - x1) + l2 * (x3 - x2))) ^ 2)) -
                        (y1 + l1 * (x2 - x1) + l2 * (x3 - x2) - y1) *
                          (2 * (y1 + l1 * (x2 - x1) + l2 * (x3 - x2))) ^ 3 * (2 * y1) = 0 := by
                      clear hx4 hy4 hx5 hy5 hx43 hy43 hx51 hy51 hx51' hy51' hS hT; grobner
                    rw [hx43, hy43, hx51, hy51]
                    dsimp only [ecAdd]
                    have hs3 : (y1 + l1 * (x2 - x1) + l2 * (x3 - x2)) +
                        (y1 + l1 * (x2 - x1) + l2 * (x3 - x2)) ≠ 0 := fun h0 => h2y3 (by grobner)
                    have hs1 : y1 + y1 ≠ 0 := fun h0 => h2y1 (by grobner)
                    simp only [↓reduceIte, hs3, hs1, EcPt.pt.injEq]
                    exact sw_eq_pair_of_clear h2y3 h2y1 hpx hpy
                · exact ecAdd_assoc_tan_chord hrel1 hrel2 hx4 hy4 hx5 hy5 ⟨hx43, hy43⟩ h2y3 hx51
              · by_cases hx51 : x5 = x1
                · have hy51 : y5 = y1 := by
                    have hc5 : EcPt.onCurve (.pt x5 y5) := hT ▸ ecAdd_onCurve hQ hR
                    dsimp only [EcPt.onCurve] at hc5 hP
                    rcases sw_sq_eq_sq (a := y5) (b := y1) (by rw [hc5, hx51, ← hP]) with h1 | h2
                    · exact h1
                    · exfalso; apply hRinf; dsimp only [ecAdd]
                      have hsum : y1 + y5 = 0 := by
                        clear hS hT hrel1 hrel2 hx4 hy4 hx5 hy5 hc5 hP
                        grobner
                      simp [hx51.symm, hsum]
                  have h2y1 : 2 * y1 ≠ 0 := fun h0 => hRinf (by
                    dsimp only [ecAdd]
                    have hsum : y1 + y5 = 0 := by rw [hy51]; grobner
                    simp [hx51.symm, hsum])
                  have hrel2' : SlopeRel x3 y3 x2 y2 l2 :=
                    ⟨by rcases hrel2 with ⟨h, _⟩; grobner,
                     by rcases hrel2 with ⟨h1, h2⟩; grobner⟩
                  have hrel1' : SlopeRel x2 y2 x1 y1 l1 :=
                    ⟨by rcases hrel1 with ⟨h, _⟩; grobner,
                     by rcases hrel1 with ⟨h1, h2⟩; grobner⟩
                  have hx5' : x5 = l2 ^ 2 - x3 - x2 := by grobner
                  have hy5' : y5 = l2 * (x3 - x5) - y3 := by rcases hrel2 with ⟨h, _⟩; grobner
                  have hx4' : x4 = l1 ^ 2 - x2 - x1 := by grobner
                  have hy4' : y4 = l1 * (x2 - x4) - y2 := by
                    rcases hrel1 with ⟨h, _⟩; clear hrel2 hrel2' hrel1' hx5 hy5 hx5' hy5' hS hT
                    grobner
                  have hsym := ecAdd_assoc_tan_chord hrel2' hrel1' hx5' hy5' hx4' hy4'
                    ⟨hx51, hy51⟩ h2y1 hx43
                  rw [ecAdd_comm (hT ▸ ecAdd_onCurve hQ hR) hP,
                    ecAdd_comm hR (hS ▸ ecAdd_onCurve hP hQ)] at hsym
                  exact hsym.symm
                · rcases hrel1 with ⟨hy2, heq1⟩
                  rcases hrel2 with ⟨hy3, heq2⟩
                  subst hy2 hy3
                  have heq2' := sw_eq2_expand heq2
                  have hpx := poly_chord_chord_x heq1 heq2'
                  have hpy := poly_chord_chord_y heq1 heq2'
                  dsimp only [ecAdd]
                  simp only [hx43, Ne.symm hx51, ↓reduceIte, EcPt.pt.injEq]
                  have hd3 : x3 - x4 ≠ 0 := sw_sub_ne_zero (Ne.symm hx43)
                  have hd4 : x5 - x1 ≠ 0 := sw_sub_ne_zero hx51
                  rw [sw_sub_sub, sw_sub_sub]
                  subst hx4 hy4 hx5 hy5
                  exact sw_eq_pair_of_clear hd3 hd4 hpx hpy

/-- Natural scalar multiplication on `EcPt F`. -/
def ecMul : Nat → EcPt F → EcPt F
  | 0, _ => .inf
  | k + 1, P => ecAdd (ecMul k P) P

/-- Integer scalar multiplication on `EcPt F`. -/
def ecMulInt (k : Int) (P : EcPt F) : EcPt F :=
  if 0 ≤ k then ecMul k.toNat P else ecNeg (ecMul (-k).toNat P)

theorem ecMul_onCurve {P : EcPt F} (hP : P.onCurve) : ∀ k, (ecMul k P).onCurve
  | 0 => trivial
  | k + 1 => ecAdd_onCurve (ecMul_onCurve hP k) hP

theorem ecMul_add {P : EcPt F} (hP : P.onCurve) (a b : Nat) :
    ecMul (a + b) P = ecAdd (ecMul a P) (ecMul b P) := by
  induction b with
  | zero => exact (ecAdd_inf_right _).symm
  | succ k ih =>
    rw [Nat.add_succ, ecMul, ecMul, ih, ecAdd_assoc (ecMul_onCurve hP a) (ecMul_onCurve hP k) hP]

theorem ecMul_mul {P : EcPt F} (hP : P.onCurve) (a b : Nat) :
    ecMul (a * b) P = ecMul b (ecMul a P) := by
  induction b with
  | zero => rfl
  | succ k ih => rw [Nat.mul_succ, ecMul_add hP, ih, ecMul]

theorem ecMul_two (P : EcPt F) : ecMul 2 P = ecAdd P P := by
  simp [ecMul, ecAdd_inf_left]

theorem ecMul_sub {P : EcPt F} (hP : P.onCurve) {a b : Nat} (h : b ≤ a) :
    ecMul (a - b) P = ecAdd (ecMul a P) (ecNeg (ecMul b P)) := by
  have h1 := ecMul_add hP (a - b) b
  rw [Nat.sub_add_cancel h] at h1
  rw [h1, ecAdd_neg_cancel (ecMul_onCurve hP (a - b)) (ecMul_onCurve hP b)]

theorem ecMul_mod {P : EcPt F} (hP : P.onCurve) {m : Nat} (hm : ecMul m P = .inf) (a : Nat) :
    ecMul (a % m) P = ecMul a P := by
  have hdiv : a = m * (a / m) + a % m := (Nat.div_add_mod a m).symm
  have hz : ∀ n, ecMul n (.inf : EcPt F) = .inf := fun n => by
    induction n with
    | zero => rfl
    | succ k ih => simp [ecMul, ih, ecAdd_inf_left]
  calc ecMul (a % m) P
      = ecAdd (ecMul (a / m) (ecMul m P)) (ecMul (a % m) P) := by rw [hm, hz, ecAdd_inf_left]
    _ = ecAdd (ecMul (m * (a / m)) P) (ecMul (a % m) P) := by rw [ecMul_mul hP]
    _ = ecMul (m * (a / m) + a % m) P := (ecMul_add hP _ _).symm
    _ = ecMul a P := by rw [← hdiv]

theorem ecMul_gcd {P : EcPt F} (hP : P.onCurve) {a b : Nat}
    (ha : ecMul a P = .inf) (hb : ecMul b P = .inf) :
    ecMul (Nat.gcd a b) P = .inf := by
  induction a, b using Nat.gcd.induction with
  | H0 b => simpa [Nat.gcd_zero_left] using hb
  | H1 a b hapos ih =>
    rw [Nat.gcd_rec]
    exact ih (by rwa [ecMul_mod hP ha]) ha

theorem ecMul_dist_add {A B : EcPt F} (hA : A.onCurve) (hB : B.onCurve) (n : Nat) :
    ecMul n (ecAdd A B) = ecAdd (ecMul n A) (ecMul n B) := by
  induction n with
  | zero => rfl
  | succ m ih =>
    rw [ecMul, ih, ecMul, ecMul]
    have hAm := ecMul_onCurve hA m
    have hBm := ecMul_onCurve hB m
    rw [ecAdd_assoc hAm hBm (ecAdd_onCurve hA hB), ← ecAdd_assoc hBm hA hB, ecAdd_comm hBm hA,
      ecAdd_assoc hA hBm hB, ← ecAdd_assoc hAm hA (ecAdd_onCurve hBm hB)]

theorem prime_order_no_small_mult {P : EcPt F} (hP : P.onCurve) (hne : P ≠ .inf)
    (hord : ecMul n256 P = .inf) {m : Nat} (hm1 : 1 ≤ m) (hmn : m < n256) :
    ecMul m P ≠ .inf := by
  intro hm0
  have hgcd := ecMul_gcd hP hord hm0
  rcases n256_isPrime.2 (Nat.gcd n256 m) (Nat.gcd_dvd_left n256 m) with h1 | hn
  · rw [h1] at hgcd
    exact hne (by simpa [ecMul, ecAdd_inf_left] using hgcd)
  · have hd : n256 ∣ m := by
      have hg := Nat.gcd_dvd_right n256 m
      rwa [hn] at hg
    have hle := Nat.le_of_dvd (by omega) hd
    omega

end AbstractGroup

/-! ## 2. Concrete Instantiation `Fp := Fin p256` & `JacPt` Homomorphism -/

abbrev Fp := Fin p256

instance : NeZero p256 := ⟨by decide⟩

def fpInvF (a : Fp) : Fp := ⟨fpInv a.val, Nat.mod_lt _ p256_pos⟩
def natToFp (n : Nat) : Fp := ⟨n % p256, Nat.mod_lt _ p256_pos⟩

theorem fp_mul_eq_zero_inst {a b : Fp} (h : a * b = 0) : a = 0 ∨ b = 0 := by
  have hd : p256 ∣ a.val * b.val := Nat.dvd_of_mod_eq_zero (congrArg Fin.val h)
  rcases p256_isPrime.2 (Nat.gcd p256 a.val) (Nat.gcd_dvd_left p256 a.val) with h1 | h2
  · right
    have hdb : p256 ∣ b.val := (Nat.coprime_iff_gcd_eq_one.mpr h1).dvd_of_dvd_mul_left hd
    have hmod : b.val % p256 = 0 := Nat.mod_eq_zero_of_dvd hdb
    rw [Nat.mod_eq_of_lt b.isLt] at hmod
    exact Fin.ext hmod
  · left
    have hda : p256 ∣ a.val := by
      have hg := Nat.gcd_dvd_right p256 a.val
      rwa [h2] at hg
    have hmod : a.val % p256 = 0 := Nat.mod_eq_zero_of_dvd hda
    rw [Nat.mod_eq_of_lt a.isLt] at hmod
    exact Fin.ext hmod

theorem fp_mul_inv_inst {a : Fp} (ha : a ≠ 0) : a * fpInvF a = 1 := by
  have hne : a.val % p256 ≠ 0 := fun h0 =>
    ha (Fin.ext (by rwa [Nat.mod_eq_of_lt a.isLt] at h0))
  have hnd : ¬ p256 ∣ a.val := fun hd => hne (Nat.mod_eq_zero_of_dvd hd)
  have hflt := fermat_little p256_isPrime hnd
  have hp2 : (p256 - 2).succ = p256 - 1 := by decide
  apply Fin.ext
  change (a.val * (a.val ^ (p256 - 2) % p256)) % p256 = 1 % p256
  rw [Nat.mul_mod_mod, Nat.mul_comm, ← Nat.pow_succ, hp2, hflt, Nat.mod_eq_of_lt (by decide)]

instance : SwField Fp where
  decEq := inferInstance
  inv := fpInvF
  b := natToFp b256
  mul_inv := fp_mul_inv_inst
  mul_eq_zero := fp_mul_eq_zero_inst
  two_ne_zero := by decide
  three_ne_zero := by decide
  b_ne_two := by decide
  b_ne_neg_two := by decide

theorem natToFp_fpAdd (a b : Nat) : natToFp (fpAdd a b) = natToFp a + natToFp b := by
  apply Fin.ext
  change (a + b) % p256 % p256 = (a % p256 + b % p256) % p256
  rw [Nat.mod_mod, Nat.add_mod]

theorem natToFp_fpSub (a b : Nat) : natToFp (fpSub a b) = natToFp a - natToFp b := by
  apply Fin.ext
  have ha : a % p256 < p256 := Nat.mod_lt _ p256_pos
  have hb : b % p256 < p256 := Nat.mod_lt _ p256_pos
  change fpSub a b % p256 = ((p256 - b % p256) + a % p256) % p256
  unfold fpSub
  rw [Nat.mod_mod, Nat.add_comm]

theorem natToFp_fpMul (a b : Nat) : natToFp (fpMul a b) = natToFp a * natToFp b := by
  apply Fin.ext
  change (a * b) % p256 % p256 = (a % p256 * (b % p256)) % p256
  rw [Nat.mod_mod, Nat.mul_mod]

private theorem sq_eq_mul {R : Type} [Lean.Grind.CommRing R] (x : R) : x ^ 2 = x * x := by grobner

theorem natToFp_fpSqr (a : Nat) : natToFp (fpSqr a) = natToFp a ^ 2 := by
  rw [show fpSqr a = fpMul a a from rfl, natToFp_fpMul, sq_eq_mul]

theorem natToFp_fpInv (a : Nat) : natToFp (fpInv a) = SwField.inv (natToFp a) := by
  apply Fin.ext
  change fpInv a % p256 = fpInv (a % p256)
  unfold fpInv
  rw [Nat.mod_mod, Nat.pow_mod]

/-- Convert `AffPt` (`FiatCrypto.P256Ecc`) to `EcPt Fp`. -/
def affToEc : AffPt → EcPt Fp
  | .inf => .inf
  | .pt x y => .pt (natToFp x) (natToFp y)

/-- Convert `EcPt Fp` back to `AffPt`. -/
def ecToAff : EcPt Fp → AffPt
  | .inf => .inf
  | .pt x y => .pt x.val y.val

private theorem ring_curve_eq {R : Type} [Lean.Grind.CommRing R] (x b : R) :
    x ^ 2 * x + (-3 : R) * x + b = x ^ 3 - 3 * x + b := by grobner

theorem affToEc_onCurve {P : AffPt} (hP : P.onCurve) : (affToEc P).onCurve := by
  cases P with
  | inf => trivial
  | pt x y =>
    rcases hP with ⟨_, _, heq⟩
    dsimp only [affToEc, EcPt.onCurve]
    have h1 := congrArg natToFp heq
    rw [natToFp_fpSqr, natToFp_fpAdd, natToFp_fpAdd, natToFp_fpMul, natToFp_fpSqr,
      natToFp_fpMul] at h1
    have ha : natToFp a256 = (-3 : Fp) := by decide
    rw [ha] at h1
    exact h1.trans (ring_curve_eq (natToFp x) (SwField.b : Fp))

/-- Convert a standard-domain `JacPt` to `EcPt Fp`: `O` if `Z ≡ 0`, else `(X/Z², Y/Z³)`. -/
def jacToEc (J : JacPt) : EcPt Fp :=
  let z := natToFp J.Z
  if z = 0 then .inf
  else
    let zi := SwField.inv z
    let zi2 := zi ^ 2
    .pt (natToFp J.X * zi2) (natToFp J.Y * (zi2 * zi))

theorem jacToEc_toAffPair (J : JacPt) :
    jacToAffPair J = (ecToAff (jacToEc J)).toPair := by
  rw [jacToAffPair_eq_fpInv]
  unfold jacToEc ecToAff AffPt.toPair
  by_cases hz : natToFp J.Z = 0
  · simp only [hz, ↓reduceIte]
    have hzm : J.Z % p256 = 0 := congrArg Fin.val hz
    have hinv0 : fpInv J.Z = 0 := by
      unfold fpInv
      rw [Nat.pow_mod, hzm, Nat.zero_pow (by decide : 0 < p256 - 2), Nat.zero_mod]
    simp [hinv0, fpSqr, fpMul]
  · simp only [hz, ↓reduceIte]
    have hzi : SwField.inv (natToFp J.Z) = natToFp (fpInv J.Z) := (natToFp_fpInv J.Z).symm
    have h1 : (natToFp J.X * SwField.inv (natToFp J.Z) ^ 2).val =
        fpMul J.X (fpSqr (fpInv J.Z)) := by
      rw [hzi, ← natToFp_fpSqr, ← natToFp_fpMul]
      exact Nat.mod_eq_of_lt (Nat.mod_lt _ p256_pos)
    have h2 : (natToFp J.Y * (SwField.inv (natToFp J.Z) ^ 2 * SwField.inv (natToFp J.Z))).val =
        fpMul J.Y (fpMul (fpSqr (fpInv J.Z)) (fpInv J.Z)) := by
      rw [hzi, ← natToFp_fpSqr, ← natToFp_fpMul, ← natToFp_fpMul]
      exact Nat.mod_eq_of_lt (Nat.mod_lt _ p256_pos)
    have hlt1 : (natToFp J.X * SwField.inv (natToFp J.Z) ^ 2).val < p256 := Fin.isLt _
    have hlt2 : (natToFp J.Y * (SwField.inv (natToFp J.Z) ^ 2 * SwField.inv (natToFp J.Z))).val <
        p256 := Fin.isLt _
    exact Prod.ext (by rw [Nat.mod_eq_of_lt hlt1, h1]) (by rw [Nat.mod_eq_of_lt hlt2, h2])

private theorem ring_jac_cancel {R : Type} [Lean.Grind.CommRing R] {x y z zi : R}
    (hi : z * zi = 1) :
    (x * z ^ 2) * zi ^ 2 = x ∧ (y * z ^ 3) * (zi ^ 2 * zi) = y :=
  ⟨by grobner, by grobner⟩

theorem jacToEc_of_coords {J : JacPt} {x y : Fp} (hz : natToFp J.Z ≠ 0)
    (hx : natToFp J.X = x * natToFp J.Z ^ 2) (hy : natToFp J.Y = y * natToFp J.Z ^ 3) :
    jacToEc J = .pt x y := by
  unfold jacToEc
  simp only [hz, ↓reduceIte, EcPt.pt.injEq]
  rw [hx, hy]
  exact ring_jac_cancel (SwField.mul_inv hz)

private theorem abstract_jacDouble_eq {F : Type} [SwField F] {X Y Z : F}
    (hz : Z ≠ 0) :
    let zi := SwField.inv Z
    let x1 := X * zi ^ 2
    let y1 := Y * (zi ^ 2 * zi)
    let M := 3 * (X - Z ^ 2) * (X + Z ^ 2)
    let X3 := M ^ 2 - 8 * X * Y ^ 2
    let Z3 := 2 * Y * Z
    let Y3 := M * (4 * X * Y ^ 2 - X3) - 8 * Y ^ 4
    (if Z3 = 0 then EcPt.inf
     else EcPt.pt (X3 * SwField.inv Z3 ^ 2) (Y3 * (SwField.inv Z3 ^ 2 * SwField.inv Z3))) =
    ecAdd (EcPt.pt x1 y1) (EcPt.pt x1 y1) := by
  intro zi x1 y1 M X3 Z3 Y3
  have hi : Z * zi = 1 := SwField.mul_inv hz
  have hX : X = x1 * Z ^ 2 := by dsimp only [x1]; grobner
  have hY : Y = y1 * Z ^ 3 := by dsimp only [y1]; grobner
  by_cases hy0 : y1 = 0
  · have hZ0 : Z3 = 0 := by dsimp only [Z3]; rw [hY, hy0]; grobner
    have h0 : (0 : F) + 0 = 0 := by grobner
    simp [hZ0, ecAdd, hy0, h0]
  · have h2y1 : 2 * y1 ≠ 0 := sw_mul_ne_zero SwField.two_ne_zero hy0
    have hZne : Z3 ≠ 0 := by
      have hEq : Z3 = (2 * y1) * (Z ^ 2 * Z ^ 2) := by dsimp only [Z3]; rw [hY]; grobner
      rw [hEq]
      exact sw_mul_ne_zero h2y1 (sw_mul_ne_zero (sw_pow2_ne_zero hz) (sw_pow2_ne_zero hz))
    have hySum : y1 + y1 ≠ 0 := fun h0 => h2y1 (by grobner)
    simp only [hZne, ↓reduceIte, ecAdd, hySum, EcPt.pt.injEq]
    have hi3 := SwField.mul_inv hZne
    have hli := SwField.mul_inv h2y1
    have hXc : X3 = ((3 * x1 ^ 2 - 3) * SwField.inv (2 * y1) ^ 1) ^ 2 * Z3 ^ 2 -
        2 * x1 * Z3 ^ 2 := by
      dsimp only [X3, M, Z3]; rw [hX, hY]; grobner
    have hXcc : X3 = (((3 * x1 ^ 2 - 3) * SwField.inv (2 * y1)) ^ 2 - 2 * x1) * Z3 ^ 2 := by
      dsimp only [X3, M, Z3]; rw [hX, hY]; grobner
    have hYcc : Y3 = ((3 * x1 ^ 2 - 3) * SwField.inv (2 * y1) *
        (x1 - (((3 * x1 ^ 2 - 3) * SwField.inv (2 * y1)) ^ 2 - 2 * x1)) - y1) * Z3 ^ 3 := by
      dsimp only [Y3, X3, M, Z3]; rw [hX, hY]; grobner
    rw [hXcc, hYcc]
    exact ring_jac_cancel hi3

private theorem jacDouble_poly_match {R : Type} [Lean.Grind.CommRing R] (X Y Z : R) :
    let s0 := Z ^ 2; let s1 := Y ^ 2; let s2 := X * s1
    let s3 := X - s0; let s4 := X + s0; let s5 := s3 * s4
    let s3' := s5 + s5 + s5; let s4' := s2 + s2 + (s2 + s2); let s5' := s4' + s4'
    let X3 := s3' ^ 2 - s5'
    let Z3 := (Y + Z) ^ 2 - s1 - s0
    let s0' := s1 ^ 2 + s1 ^ 2 + (s1 ^ 2 + s1 ^ 2) + (s1 ^ 2 + s1 ^ 2 + (s1 ^ 2 + s1 ^ 2))
    let Y3 := s3' * (s4' - X3) - s0'
    X3 = (3 * (X - Z ^ 2) * (X + Z ^ 2)) ^ 2 - 8 * X * Y ^ 2 ∧
    Z3 = 2 * Y * Z ∧
    Y3 = 3 * (X - Z ^ 2) * (X + Z ^ 2) * (4 * X * Y ^ 2 - X3) - 8 * Y ^ 4 := by
  dsimp only; refine ⟨by grobner, by grobner, by grobner⟩

theorem jacToEc_double (J : JacPt) :
    jacToEc (jacDouble J) = ecAdd (jacToEc J) (jacToEc J) := by
  by_cases hz : natToFp J.Z = 0
  · have hzm : J.Z % p256 = 0 := congrArg Fin.val hz
    have hd := jacDouble_inf hzm
    have hzd : natToFp (jacDouble J).Z = 0 := by rw [hd]; exact Fin.ext (Nat.zero_mod p256)
    simp [jacToEc, hz, hzd, ecAdd]
  · obtain ⟨hX, hZ, hY⟩ := jacDouble_poly_match (natToFp J.X) (natToFp J.Y) (natToFp J.Z)
    have hJdX : natToFp (jacDouble J).X =
        (3 * (natToFp J.X - natToFp J.Z ^ 2) * (natToFp J.X + natToFp J.Z ^ 2)) ^ 2 -
          8 * natToFp J.X * natToFp J.Y ^ 2 := by
      unfold jacDouble; simp only [natToFp_fpSub, natToFp_fpSqr, natToFp_fpAdd, natToFp_fpMul]
      exact hX
    have hJdZ : natToFp (jacDouble J).Z = 2 * natToFp J.Y * natToFp J.Z := by
      unfold jacDouble; simp only [natToFp_fpSub, natToFp_fpSqr, natToFp_fpAdd]
      exact hZ
    have hJdY : natToFp (jacDouble J).Y =
        3 * (natToFp J.X - natToFp J.Z ^ 2) * (natToFp J.X + natToFp J.Z ^ 2) *
          (4 * natToFp J.X * natToFp J.Y ^ 2 -
            ((3 * (natToFp J.X - natToFp J.Z ^ 2) * (natToFp J.X + natToFp J.Z ^ 2)) ^ 2 -
              8 * natToFp J.X * natToFp J.Y ^ 2)) -
        8 * natToFp J.Y ^ 4 := by
      unfold jacDouble; simp only [natToFp_fpSub, natToFp_fpSqr, natToFp_fpAdd, natToFp_fpMul]
      rw [← hX]; exact hY
    have hEq := abstract_jacDouble_eq hz (X := natToFp J.X) (Y := natToFp J.Y)
    unfold jacToEc
    simp only [hz, ↓reduceIte]
    rw [hJdX, hJdZ, hJdY]
    exact hEq

private theorem abstract_jacAddCore_eq {F : Type} [SwField F] {X1 Y1 Z1 X2 Y2 Z2 : F}
    (hz1 : Z1 ≠ 0) (hz2 : Z2 ≠ 0) :
    let x1 := X1 * SwField.inv Z1 ^ 2; let y1 := Y1 * (SwField.inv Z1 ^ 2 * SwField.inv Z1)
    let x2 := X2 * SwField.inv Z2 ^ 2; let y2 := Y2 * (SwField.inv Z2 ^ 2 * SwField.inv Z2)
    let U1 := X1 * Z2 ^ 2; let U2 := X2 * Z1 ^ 2
    let S1 := Y1 * (Z2 ^ 2 * Z2); let S2 := Y2 * (Z1 ^ 2 * Z1)
    let H := U2 - U1; let Rr := S2 - S1
    let HH := H ^ 2; let HHH := H * HH; let V := U1 * HH
    let Xa := Rr ^ 2 - HHH - V - V
    let Ya := Rr * (V - Xa) - S1 * HHH
    let Za := Z1 * Z2 * H
    (H = 0 ↔ x1 = x2) ∧ (Rr = 0 ↔ y1 = y2) ∧
    (x1 ≠ x2 → Za ≠ 0 ∧
      EcPt.pt (Xa * SwField.inv Za ^ 2) (Ya * (SwField.inv Za ^ 2 * SwField.inv Za)) =
        ecAdd (EcPt.pt x1 y1) (EcPt.pt x2 y2)) := by
  intro x1 y1 x2 y2 U1 U2 S1 S2 H Rr HH HHH V Xa Ya Za
  have hi1 := SwField.mul_inv hz1
  have hi2 := SwField.mul_inv hz2
  have hX1 : X1 = x1 * Z1 ^ 2 := by dsimp only [x1]; grobner
  have hY1 : Y1 = y1 * Z1 ^ 3 := by dsimp only [y1]; grobner
  have hX2 : X2 = x2 * Z2 ^ 2 := by dsimp only [x2]; grobner
  have hY2 : Y2 = y2 * Z2 ^ 3 := by dsimp only [y2]; grobner
  have hH : H = (x2 - x1) * Z1 ^ 2 * Z2 ^ 2 := by dsimp only [H, U1, U2]; rw [hX1, hX2]; grobner
  have hR : Rr = (y2 - y1) * Z1 ^ 3 * Z2 ^ 3 := by dsimp only [Rr, S1, S2]; rw [hY1, hY2]; grobner
  refine ⟨⟨fun h0 => by
      rw [hH] at h0
      have hdx := (SwField.mul_eq_zero ((SwField.mul_eq_zero h0).resolve_right
        (sw_pow2_ne_zero hz2))).resolve_right (sw_pow2_ne_zero hz1)
      grobner,
    fun hx => by rw [hH, hx]; grobner⟩,
    ⟨fun h0 => by
      rw [hR] at h0
      have hdy := (SwField.mul_eq_zero ((SwField.mul_eq_zero h0).resolve_right
        (sw_pow3_ne_zero hz2))).resolve_right (sw_pow3_ne_zero hz1)
      grobner,
    fun hy => by rw [hR, hy]; grobner⟩,
    fun hx => ?_⟩
  have hdx : x2 - x1 ≠ 0 := fun h0 => hx (by grobner)
  have hZa : Za = Z1 * Z2 * ((x2 - x1) * Z1 ^ 2 * Z2 ^ 2) := by dsimp only [Za]; rw [hH]
  have hZne : Za ≠ 0 := by
    rw [hZa]
    exact sw_mul_ne_zero (sw_mul_ne_zero hz1 hz2)
      (sw_mul_ne_zero (sw_mul_ne_zero hdx (sw_pow2_ne_zero hz1)) (sw_pow2_ne_zero hz2))
  refine ⟨hZne, ?_⟩
  dsimp only [ecAdd]
  simp only [hx, ↓reduceIte, EcPt.pt.injEq]
  have hdi := SwField.mul_inv hdx
  have hzi := SwField.mul_inv hZne
  have hXc : Xa = (((y2 - y1) * SwField.inv (x2 - x1)) ^ 2 - x1 - x2) * Za ^ 2 := by
    dsimp only [Xa, Rr, HHH, HH, V, H, U1, U2, S1, S2, Za]; rw [hX1, hY1, hX2, hY2]; grobner
  have hYc : Ya = ((y2 - y1) * SwField.inv (x2 - x1) *
      (x1 - (((y2 - y1) * SwField.inv (x2 - x1)) ^ 2 - x1 - x2)) - y1) * Za ^ 3 := by
    dsimp only [Ya, Xa, Rr, HHH, HH, V, H, U1, U2, S1, S2, Za]; rw [hX1, hY1, hX2, hY2]; grobner
  rw [hXc, hYc]
  exact ring_jac_cancel hzi

theorem jacToEc_add {J1 J2 : JacPt} (h1 : (jacToEc J1).onCurve) (h2 : (jacToEc J2).onCurve) :
    jacToEc (jacAdd J1 J2) = ecAdd (jacToEc J1) (jacToEc J2) := by
  by_cases hz1 : natToFp J1.Z = 0
  · have hm1 : J1.Z % p256 = 0 := congrArg Fin.val hz1
    simp only [jacAdd, hm1, ↓reduceIte, jacToEc, hz1, ecAdd_inf_left]
    simp [natToFp]
  · by_cases hz2 : natToFp J2.Z = 0
    · have hm2 : J2.Z % p256 = 0 := congrArg Fin.val hz2
      have hm1 : J1.Z % p256 ≠ 0 := fun h0 => hz1 (Fin.ext h0)
      simp only [jacAdd, hm1, hm2, ↓reduceIte, jacToEc, hz2, ecAdd_inf_right]
      simp [natToFp]
    · have hm1 : J1.Z % p256 ≠ 0 := fun h0 => hz1 (Fin.ext h0)
      have hm2 : J2.Z % p256 ≠ 0 := fun h0 => hz2 (Fin.ext h0)
      have hCore := abstract_jacAddCore_eq hz1 hz2
        (X1 := natToFp J1.X) (Y1 := natToFp J1.Y) (X2 := natToFp J2.X) (Y2 := natToFp J2.Y)
      dsimp only at hCore
      have hHeq : natToFp (jacAddCore J1 J2).2.1 =
          natToFp J2.X * natToFp J1.Z ^ 2 - natToFp J1.X * natToFp J2.Z ^ 2 := by
        unfold jacAddCore; simp only [natToFp_fpSub, natToFp_fpMul, natToFp_fpSqr]
      have hReq : natToFp (jacAddCore J1 J2).2.2 =
          natToFp J2.Y * (natToFp J1.Z ^ 2 * natToFp J1.Z) -
          natToFp J1.Y * (natToFp J2.Z ^ 2 * natToFp J2.Z) := by
        unfold jacAddCore; simp only [natToFp_fpSub, natToFp_fpMul, natToFp_fpSqr]
      have hHlt : (jacAddCore J1 J2).2.1 < p256 := Nat.mod_lt _ p256_pos
      have hRlt : (jacAddCore J1 J2).2.2 < p256 := Nat.mod_lt _ p256_pos
      have hH0_iff : (jacAddCore J1 J2).2.1 = 0 ↔
          natToFp J1.X * SwField.inv (natToFp J1.Z) ^ 2 =
            natToFp J2.X * SwField.inv (natToFp J2.Z) ^ 2 := by
        rw [← hCore.1, ← hHeq]
        constructor
        · intro h; exact Fin.ext (by simp [natToFp, h])
        · intro h; have := congrArg Fin.val h; simpa [natToFp, Nat.mod_eq_of_lt hHlt] using this
      have hR0_iff : (jacAddCore J1 J2).2.2 = 0 ↔
          natToFp J1.Y * (SwField.inv (natToFp J1.Z) ^ 2 * SwField.inv (natToFp J1.Z)) =
            natToFp J2.Y * (SwField.inv (natToFp J2.Z) ^ 2 * SwField.inv (natToFp J2.Z)) := by
        rw [← hCore.2.1, ← hReq]
        constructor
        · intro h; exact Fin.ext (by simp [natToFp, h])
        · intro h; have := congrArg Fin.val h; simpa [natToFp, Nat.mod_eq_of_lt hRlt] using this
      unfold jacAdd
      simp only [hm1, hm2, ↓reduceIte]
      by_cases hx : natToFp J1.X * SwField.inv (natToFp J1.Z) ^ 2 =
          natToFp J2.X * SwField.inv (natToFp J2.Z) ^ 2
      · have hH0 : (jacAddCore J1 J2).2.1 = 0 := hH0_iff.mpr hx
        by_cases hy : natToFp J1.Y * (SwField.inv (natToFp J1.Z) ^ 2 * SwField.inv (natToFp J1.Z)) =
            natToFp J2.Y * (SwField.inv (natToFp J2.Z) ^ 2 * SwField.inv (natToFp J2.Z))
        · have hR0 : (jacAddCore J1 J2).2.2 = 0 := hR0_iff.mpr hy
          simp only [hH0, hR0, and_self, ↓reduceIte, jacToEc_double]
          have hEq : jacToEc J1 = jacToEc J2 := by simp [jacToEc, hz1, hz2, hx, hy]
          rw [hEq]
        · have hRne : (jacAddCore J1 J2).2.2 ≠ 0 := fun h => hy (hR0_iff.mp h)
          simp only [hH0, hRne, and_false, ↓reduceIte]
          have hZ0 : natToFp (jacAddCore J1 J2).1.Z = 0 := by
            change natToFp (fpMul (fpMul J1.Z J2.Z) (jacAddCore J1 J2).2.1) = 0
            rw [hH0]; apply Fin.ext; simp [natToFp, fpMul]
          simp only [jacToEc, hZ0, hz1, hz2, ↓reduceIte, ecAdd, hx]
          simp only [jacToEc, hz1, hz2, ↓reduceIte, EcPt.onCurve] at h1 h2
          have hsqEq :
              (natToFp J1.Y * (SwField.inv (natToFp J1.Z) ^ 2 * SwField.inv (natToFp J1.Z))) ^ 2 =
              (natToFp J2.Y * (SwField.inv (natToFp J2.Z) ^ 2 * SwField.inv (natToFp J2.Z))) ^ 2 :=
                by
            rw [h1, h2, hx]
          have hyNeg :
              natToFp J1.Y * (SwField.inv (natToFp J1.Z) ^ 2 * SwField.inv (natToFp J1.Z)) +
              natToFp J2.Y * (SwField.inv (natToFp J2.Z) ^ 2 * SwField.inv (natToFp J2.Z)) = 0 := by
            rcases sw_sq_eq_sq hsqEq with hEq | hNeg
            · exact absurd hEq hy
            · exact (fun {R : Type} [Lean.Grind.CommRing R] {a b : R}
                (h : a = -b) => by grobner) hNeg
          simp [hyNeg]
      · have hHne : (jacAddCore J1 J2).2.1 ≠ 0 := fun h => hx (hH0_iff.mp h)
        simp only [hHne, false_and, ↓reduceIte]
        obtain ⟨hZne, hPtEq⟩ := hCore.2.2 hx
        have hZa : natToFp (jacAddCore J1 J2).1.Z =
            natToFp J1.Z * natToFp J2.Z *
              (natToFp J2.X * natToFp J1.Z ^ 2 - natToFp J1.X * natToFp J2.Z ^ 2) := by
          unfold jacAddCore; simp only [natToFp_fpSub, natToFp_fpMul, natToFp_fpSqr]
        have hXa : natToFp (jacAddCore J1 J2).1.X =
            (natToFp J2.Y * (natToFp J1.Z ^ 2 * natToFp J1.Z) -
              natToFp J1.Y * (natToFp J2.Z ^ 2 * natToFp J2.Z)) ^ 2 -
            (natToFp J2.X * natToFp J1.Z ^ 2 - natToFp J1.X * natToFp J2.Z ^ 2) *
              (natToFp J2.X * natToFp J1.Z ^ 2 - natToFp J1.X * natToFp J2.Z ^ 2) ^ 2 -
            natToFp J1.X * natToFp J2.Z ^ 2 *
              (natToFp J2.X * natToFp J1.Z ^ 2 - natToFp J1.X * natToFp J2.Z ^ 2) ^ 2 -
            natToFp J1.X * natToFp J2.Z ^ 2 *
              (natToFp J2.X * natToFp J1.Z ^ 2 - natToFp J1.X * natToFp J2.Z ^ 2) ^ 2 := by
          unfold jacAddCore; simp only [natToFp_fpSub, natToFp_fpMul, natToFp_fpSqr]
        have hYa : natToFp (jacAddCore J1 J2).1.Y =
            (natToFp J2.Y * (natToFp J1.Z ^ 2 * natToFp J1.Z) -
              natToFp J1.Y * (natToFp J2.Z ^ 2 * natToFp J2.Z)) *
              (natToFp J1.X * natToFp J2.Z ^ 2 *
                (natToFp J2.X * natToFp J1.Z ^ 2 - natToFp J1.X * natToFp J2.Z ^ 2) ^ 2 -
                natToFp (jacAddCore J1 J2).1.X) -
            natToFp J1.Y * (natToFp J2.Z ^ 2 * natToFp J2.Z) *
              ((natToFp J2.X * natToFp J1.Z ^ 2 - natToFp J1.X * natToFp J2.Z ^ 2) *
                (natToFp J2.X * natToFp J1.Z ^ 2 - natToFp J1.X * natToFp J2.Z ^ 2) ^ 2) := by
          unfold jacAddCore; simp only [natToFp_fpSub, natToFp_fpMul, natToFp_fpSqr]
        unfold jacToEc
        simp only [hz1, hz2, ↓reduceIte]
        rw [hZa, hYa, hXa]
        simp only [hZne, ↓reduceIte]
        exact hPtEq

theorem jacToEc_scalarMulLoop {P : JacPt} (hP : (jacToEc P).onCurve) (k : Nat) :
    ∀ rem acc, (jacToEc acc).onCurve →
      jacToEc (jacScalarMulLoop k P rem acc) =
        ecAdd (ecMul (2 ^ rem) (jacToEc acc)) (ecMul (k % 2 ^ rem) (jacToEc P))
  | 0, acc, _ => by
    simp [jacScalarMulLoop, Nat.mod_one, ecMul, ecAdd_inf_left, ecAdd_inf_right]
  | rem + 1, acc, hacc => by
    rw [jacScalarMulLoop_succ]
    have hdbl : jacToEc (jacDouble acc) = ecMul 2 (jacToEc acc) := by
      rw [jacToEc_double, ecMul_two]
    have hstepOn : (jacToEc (jacScalarStep ((k / 2 ^ rem) % 2) P acc)).onCurve := by
      unfold jacScalarStep
      split
      · rw [jacToEc_double]; exact ecAdd_onCurve hacc hacc
      · rw [jacToEc_add (by rw [jacToEc_double]; exact ecAdd_onCurve hacc hacc) hP, jacToEc_double]
        exact ecAdd_onCurve (ecAdd_onCurve hacc hacc) hP
    rw [jacToEc_scalarMulLoop hP k rem _ hstepOn]
    have hstep : jacToEc (jacScalarStep ((k / 2 ^ rem) % 2) P acc) =
        ecAdd (ecMul 2 (jacToEc acc)) (ecMul ((k / 2 ^ rem) % 2) (jacToEc P)) := by
      unfold jacScalarStep
      by_cases hb : (k / 2 ^ rem) % 2 = 0
      · simp [hb, hdbl, ecMul, ecAdd_inf_right]
      · have hb1 : (k / 2 ^ rem) % 2 = 1 := by omega
        simp [hb1, jacToEc_add (by rw [hdbl]; exact ecMul_onCurve hacc 2) hP, hdbl, ecMul,
          ecAdd_inf_left]
    rw [hstep, ecMul_dist_add (ecMul_onCurve hacc 2) (ecMul_onCurve hP _),
      ← ecMul_mul hacc, ← ecMul_mul hP,
      ecAdd_assoc (ecMul_onCurve hacc _) (ecMul_onCurve hP _) (ecMul_onCurve hP _),
      ← ecMul_add hP]
    have hpow : 2 * 2 ^ rem = 2 ^ (rem + 1) := by rw [Nat.pow_succ, Nat.mul_comm]
    have hmod : (k / 2 ^ rem) % 2 * 2 ^ rem + k % 2 ^ rem = k % 2 ^ (rem + 1) := by
      rw [Nat.pow_succ, Nat.mod_mul, Nat.mul_comm (2 ^ rem)]
      omega
    rw [hpow, hmod]

/-- Exact equivalence between `FiatCrypto.P256Ecc.p256ScalarMul` and `ecMul k (affToEc (.pt x y))`
for any `k < 2^256` and any on-curve point `(x, y)`. -/
theorem p256ScalarMul_eq_ecMul {k x y : Nat} (hk : k < 2 ^ 256)
    (hOn : AffPt.onCurve (.pt x y)) :
    p256ScalarMul k x y = (ecToAff (ecMul k (affToEc (.pt x y)))).toPair := by
  have hnz : ¬ (x % p256 = 0 ∧ y % p256 = 0) := by
    rintro ⟨hx0, hy0⟩
    rcases hOn with ⟨hx, hy, heq⟩
    rw [Nat.mod_eq_of_lt hx] at hx0
    rw [Nat.mod_eq_of_lt hy] at hy0
    subst hx0 hy0
    exact absurd heq (by decide)
  unfold p256ScalarMul
  simp only [hnz, ↓reduceIte]
  rw [jacToEc_toAffPair]
  have hP : jacToEc ⟨x % p256, y % p256, 1⟩ = affToEc (.pt x y) := by
    apply jacToEc_of_coords (by decide : natToFp 1 ≠ 0)
    · have h1 : natToFp 1 = 1 := by decide
      have hx : natToFp (x % p256) = natToFp x := Fin.ext (Nat.mod_mod _ _)
      change natToFp (x % p256) = natToFp x * natToFp 1 ^ 2
      rw [h1, hx]
      exact (fun {R : Type} [Lean.Grind.CommRing R] (u : R) => by grobner) (natToFp x)
    · have h1 : natToFp 1 = 1 := by decide
      have hy : natToFp (y % p256) = natToFp y := Fin.ext (Nat.mod_mod _ _)
      change natToFp (y % p256) = natToFp y * natToFp 1 ^ 3
      rw [h1, hy]
      exact (fun {R : Type} [Lean.Grind.CommRing R] (u : R) => by grobner) (natToFp y)
  have hOnEc : (jacToEc ⟨x % p256, y % p256, 1⟩).onCurve := hP ▸ affToEc_onCurve hOn
  rw [jacToEc_scalarMulLoop hOnEc k 256 JacPt.inf trivial, hP, Nat.mod_eq_of_lt hk]
  have hinf : jacToEc JacPt.inf = .inf := by simp [jacToEc, JacPt.inf, natToFp]
  have hz : ∀ n, ecMul n (.inf : EcPt Fp) = .inf := fun n => by
    induction n with
    | zero => rfl
    | succ m ih => simp [ecMul, ih, ecAdd_inf_left]
  rw [hinf, hz, ecAdd_inf_left]

/-- Prime-order P-256 affine point predicate (zero Kraken TCB): `(x, y)` lies on NIST P-256 and
satisfies `n256 · (x, y) = O` (automatically implies exact prime order `n256`!). -/
def P256PrimeOrderPoint (x y : Nat) : Prop :=
  AffPt.onCurve (.pt x y) ∧ ecMul n256 (affToEc (.pt x y)) = .inf

theorem P256PrimeOrderPoint.no_small_mult {x y : Nat} (h : P256PrimeOrderPoint x y)
    {m : Nat} (hm1 : 1 ≤ m) (hmn : m < n256) :
    ecMul m (affToEc (.pt x y)) ≠ .inf :=
  prime_order_no_small_mult (affToEc_onCurve h.1) (by simp [affToEc]) h.2 hm1 hmn

/-- Constructive kernel proof that the NIST P-256 generator `G = (Gx, Gy)` has exact prime
order `n256`! -/
theorem G_aff_primeOrder : P256PrimeOrderPoint Gx Gy := by
  refine ⟨G_onCurve, ?_⟩
  have hZ : (jacScalarMulLoop n256 ⟨Gx, Gy, 1⟩ 256 JacPt.inf).Z % p256 = 0 := by t_kernel_rfl
  have hP : jacToEc ⟨Gx, Gy, 1⟩ = affToEc (.pt Gx Gy) := by
    apply jacToEc_of_coords (by decide : natToFp 1 ≠ 0)
    · have h1 : natToFp 1 = 1 := by decide
      rw [h1]
      exact (fun {R : Type} [Lean.Grind.CommRing R] (u : R) => by grobner) (natToFp Gx)
    · have h1 : natToFp 1 = 1 := by decide
      rw [h1]
      exact (fun {R : Type} [Lean.Grind.CommRing R] (u : R) => by grobner) (natToFp Gy)
  have hloop := jacToEc_scalarMulLoop (hP ▸ affToEc_onCurve G_onCurve) n256 256 JacPt.inf trivial
  have hinf : jacToEc JacPt.inf = .inf := by simp [jacToEc, JacPt.inf, natToFp]
  have hz : ∀ n, ecMul n (.inf : EcPt Fp) = .inf := fun n => by
    induction n with
    | zero => rfl
    | succ m ih => simp [ecMul, ih, ecAdd_inf_left]
  rw [hP, hinf, hz, ecAdd_inf_left, Nat.mod_eq_of_lt n256_lt_pow256] at hloop
  rw [← hloop]
  have hzf : natToFp (jacScalarMulLoop n256 ⟨Gx, Gy, 1⟩ 256 JacPt.inf).Z = 0 := Fin.ext hZ
  simp [jacToEc, hzf]

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Ecdh3Bio
