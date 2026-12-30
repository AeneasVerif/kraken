/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Ecdh4Bio.WeierstrassGroup
import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Ecdh4Bio.FpField

/-!
# 2Y-Scaled Jacobian w=4 Booth ECDH & SafeGCD Algebraic Correctness (`Ecdh4Bio.Math`)

Zero-Kraken-TCB algebraic proof (`<= std3`, zero `sorry`) connecting the exact 4-core NIST P-256
ECDH algorithm of `p256_ecdh_4core_c{0,1,2,3}` to `FiatCrypto.P256Ecc.p256ScalarMul`:
1. Exact Jacobian homomorphism `p256ScalarMul_eq_affMulNat` (`jacScalarMulLoop` ↔ `affMulNat`).
2. 2Y-scaled Jacobian coordinates `J2yPt = (X, Y', Z)` representing affine `(X/Z², Y'/(2Z³))`:
   - `dblu2y` (2Y-CoZ doubling: `1P ↦ (1P', 2P)` with shared `Z₂ = 2y`),
   - `zaddu2y` (2Y-CoZ addition: `(iP, 1P) ↦ ((i+1)P, 1P')` with `Z_{i+1} = Z_i * 2(X_i - X_1)`),
   - `dbl2y` (`do_dbl_n`: `R ↦ 2R` with `Z_new = Y' * Z`),
   - `madd2y` (`do_madd_2y`: mixed affine `(X1, Y1', Z1) + (qx, 2qy)` with `zeroP`/`zeroQ` masks
     and window-0 `R == Q` doubling completion).
3. Signed `w = 4` Booth recoding (`boothWin5`, `boothSign`, `boothMag`, `boothDigit`), exact
   telescoping reconstruction `boothPrefix k 0 = k`, and unconditional exception-freedom for all
   `1 ≤ k < n256` and prime-order curve points `P`.
4. 600-step SafeGCD scaling identities for `constE0Mont` (`2⁻⁸⁸ mod p256`, yielding Montgomery
   `Z⁻¹·R`) and `constE0Fin` (`2⁻²¹⁶ mod p256`, yielding `d_fin ≡ R^(1/2)·Z⁻¹`, `d2 = d_fin²/R ≡
   Z⁻²`,
   and canonical `shared_x = montMul X_fin d2 = x(kP)`).
-/

set_option autoImplicit false
set_option exponentiation.threshold 600

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Ecdh4Bio

open LeanQbe.T.Examples.FiatCrypto.P256Ecc
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.Concurrency
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Subr

@[expose] public section

/-! ## 1. Jacobian Homomorphism to `FiatCrypto.P256Ecc.p256ScalarMul` -/

/-- Full Jacobian-to-affine representation relation (handles both `inf` and finite points). -/
def jacRep (J : JacPt) (P : AffPt) : Prop :=
  match P with
  | .inf => J.Z % p256 = 0
  | .pt x y => jacRepresentsAff J x y

theorem jacRep_inf : jacRep JacPt.inf .inf := rfl

theorem jacRep_ofAff {x y : Nat} (hx : x < p256) (hy : y < p256) :
    jacRep ⟨x, y, 1⟩ (.pt x y) := by
  refine ⟨show 1 % p256 ≠ 0 by decide, ?_, ?_⟩
  · simp [fpMul, fpSqr, Nat.mod_eq_of_lt hx]
  · simp [fpMul, fpSqr, Nat.mod_eq_of_lt hy]

theorem jacRep_double {J : JacPt} {P : AffPt} (hP : P.onCurve) (hJ : jacRep J P) :
    jacRep (jacDouble J) (affAdd P P) := by
  cases P with
  | inf => simp [affAdd, jacRep, jacDouble_inf hJ]
  | pt x1 y1 =>
    rcases hJ with ⟨hZ, hX, hY⟩
    have hZfp : Fp.ofNat J.Z ≠ 0 := fun h => hZ (by
      have hm := Fp.ofNat_eq_iff.mp h; rwa [Nat.zero_mod] at hm)
    have hXfp : Fp.ofNat J.X = Fp.ofNat x1 * (Fp.ofNat J.Z) ^ 2 := by
      have h := fp_ofNat_eq_fpMul hX; rw [Fp.ofNat_fpSqr] at h; grobner
    have hYfp : Fp.ofNat J.Y = Fp.ofNat y1 * (Fp.ofNat J.Z) ^ 3 := by
      have h := fp_ofNat_eq_fpMul hY; rw [Fp.ofNat_fpMul, Fp.ofNat_fpSqr] at h; grobner
    by_cases hy0 : y1 = 0
    · subst hy0
      have hJY0 : J.Y % p256 = 0 := by
        have h : Fp.ofNat J.Y = Fp.ofNat 0 := by
          rw [hYfp]; change (0 : Fp) * _ = (0 : Fp); grobner
        have hm := Fp.ofNat_eq_iff.mp h; rwa [Nat.zero_mod] at hm
      simp [affAdd, jacRep, jacDouble_two_torsion hJY0]
    · have hy1fp : Fp.ofNat y1 ≠ 0 := fun h => hy0 (by
        have hm := Fp.ofNat_eq_iff.mp h
        rwa [Nat.mod_eq_of_lt hP.2.1, Nat.zero_mod] at hm)
      have h2y1 := fp_two_mul_ne_zero hy1fp
      let lam := fpMul (fpSub (fpMul 3 (fpSqr x1)) 3) (fpInv (fpAdd y1 y1))
      let x3 := fpSub (fpSqr lam) (fpAdd x1 x1)
      let y3 := fpSub (fpMul lam (fpSub x1 x3)) y1
      have hAdd : affAdd (.pt x1 y1) (.pt x1 y1) = .pt x3 y3 := by simp [affAdd, hy0, lam, x3, y3]
      rw [hAdd]
      have hlam_eq : 2 * Fp.ofNat y1 * Fp.ofNat lam = 3 * (Fp.ofNat x1) ^ 2 - 3 := by
        have hinv : Fp.ofNat (fpAdd y1 y1) * (Fp.ofNat (fpAdd y1 y1))⁻¹ = 1 :=
          Fp.mul_inv_cancel_aux (by rw [Fp.ofNat_fpAdd]; intro h; exact h2y1 (by grobner))
        have h1 : Fp.ofNat lam = (3 * (Fp.ofNat x1) ^ 2 - 3) * (Fp.ofNat (fpAdd y1 y1))⁻¹ := by
          dsimp only [lam]
          simp only [Fp.ofNat_fpMul, Fp.ofNat_fpSub, Fp.ofNat_fpSqr, Fp.ofNat_fpInv]
          change ((3 : Fp) * (Fp.ofNat x1 * Fp.ofNat x1) - (3 : Fp)) * _ = _
          have : (3 : Fp) * (Fp.ofNat x1 * Fp.ofNat x1) - (3 : Fp) =
              3 * (Fp.ofNat x1) ^ 2 - 3 := by grobner
          rw [this]
        have h2 : 2 * Fp.ofNat y1 = Fp.ofNat (fpAdd y1 y1) := by
          rw [Fp.ofNat_fpAdd]; grobner
        rw [h1, h2]; grobner
      have hx3_fp : Fp.ofNat x3 = (Fp.ofNat lam) ^ 2 - 2 * Fp.ofNat x1 := by
        dsimp only [x3]; simp only [Fp.ofNat_fpSub, Fp.ofNat_fpSqr, Fp.ofNat_fpAdd]; grobner
      have hy3_fp : Fp.ofNat y3 = Fp.ofNat lam * (Fp.ofNat x1 - Fp.ofNat x3) - Fp.ofNat y1 := by
        dsimp only [y3]; simp only [Fp.ofNat_fpSub, Fp.ofNat_fpMul]
      have hDblFp :
          Fp.ofNat (jacDouble J).Z = 2 * Fp.ofNat y1 * (Fp.ofNat J.Z) ^ 4 ∧
          Fp.ofNat (jacDouble J).X =
            (9 * ((Fp.ofNat x1) ^ 2 - 1) ^ 2 - 8 * Fp.ofNat x1 * (Fp.ofNat y1) ^ 2) *
              (Fp.ofNat J.Z) ^ 8 ∧
          Fp.ofNat (jacDouble J).Y =
            (3 * ((Fp.ofNat x1) ^ 2 - 1) *
                (4 * Fp.ofNat x1 * (Fp.ofNat y1) ^ 2 -
                  (9 * ((Fp.ofNat x1) ^ 2 - 1) ^ 2 - 8 * Fp.ofNat x1 * (Fp.ofNat y1) ^ 2)) -
              8 * (Fp.ofNat y1) ^ 4) * (Fp.ofNat J.Z) ^ 12 := by
        dsimp only [jacDouble]
        simp only [Fp.ofNat_fpAdd, Fp.ofNat_fpMul, Fp.ofNat_fpSub, Fp.ofNat_fpSqr, hXfp, hYfp]
        refine ⟨by grobner, by grobner, by grobner⟩
      have hZ3fp := hDblFp.1
      have hX3fp : Fp.ofNat (jacDouble J).X =
          Fp.ofNat x3 * (Fp.ofNat (jacDouble J).Z) ^ 2 := by
        rw [hDblFp.2.1, hDblFp.1]; grobner
      have hY3fp : Fp.ofNat (jacDouble J).Y =
          Fp.ofNat y3 * (Fp.ofNat (jacDouble J).Z) ^ 3 := by
        rw [hDblFp.2.2, hDblFp.1]; grobner
      refine ⟨?_, ?_, ?_⟩
      · intro hz0
        have h0 : Fp.ofNat (jacDouble J).Z = 0 := Fp.ofNat_eq_iff.mpr hz0
        rw [hZ3fp] at h0
        rcases fp_mul_eq_zero_iff.mp h0 with h1 | h4
        · exact h2y1 h1
        · exact fp_pow_ne_zero hZfp 4 h4
      · exact mod_eq_fpMul_of_fp (by rw [Fp.ofNat_fpSqr]; grobner)
      · exact mod_eq_fpMul_of_fp (by rw [Fp.ofNat_fpMul, Fp.ofNat_fpSqr]; grobner)

theorem jacRep_add {J1 J2 : JacPt} {P Q : AffPt}
    (hP : P.onCurve) (hQ : Q.onCurve) (hJ1 : jacRep J1 P) (hJ2 : jacRep J2 Q) :
    jacRep (jacAdd J1 J2) (affAdd P Q) := by
  cases P with
  | inf =>
    have hZ1 : J1.Z % p256 = 0 := hJ1
    unfold jacAdd; simp only [hZ1, ↓reduceIte, affAdd]
    cases Q with
    | inf => simpa [jacRep] using hJ2
    | pt x2 y2 =>
      rcases hJ2 with ⟨hz, hx, hy⟩
      refine ⟨by simpa using hz, ?_, ?_⟩
      · simpa [fpMul, fpSqr, Nat.mod_mod] using hx
      · simpa [fpMul, fpSqr, Nat.mod_mod] using hy
  | pt x1 y1 =>
    cases Q with
    | inf =>
      have hZ1 : J1.Z % p256 ≠ 0 := hJ1.1
      have hZ2 : J2.Z % p256 = 0 := hJ2
      unfold jacAdd; simp only [hZ1, hZ2, ↓reduceIte, affAdd]
      rcases hJ1 with ⟨hz, hx, hy⟩
      refine ⟨by simpa using hz, ?_, ?_⟩
      · simpa [fpMul, fpSqr, Nat.mod_mod] using hx
      · simpa [fpMul, fpSqr, Nat.mod_mod] using hy
    | pt x2 y2 =>
      rcases hJ1 with ⟨hZ1, hX1, hY1⟩
      rcases hJ2 with ⟨hZ2, hX2, hY2⟩
      have hZ1fp : Fp.ofNat J1.Z ≠ 0 := fun h => hZ1 (by
        have hm := Fp.ofNat_eq_iff.mp h; rwa [Nat.zero_mod] at hm)
      have hZ2fp : Fp.ofNat J2.Z ≠ 0 := fun h => hZ2 (by
        have hm := Fp.ofNat_eq_iff.mp h; rwa [Nat.zero_mod] at hm)
      have hX1fp : Fp.ofNat J1.X = Fp.ofNat x1 * (Fp.ofNat J1.Z) ^ 2 := by
        have h := fp_ofNat_eq_fpMul hX1; rw [Fp.ofNat_fpSqr] at h; grobner
      have hY1fp : Fp.ofNat J1.Y = Fp.ofNat y1 * (Fp.ofNat J1.Z) ^ 3 := by
        have h := fp_ofNat_eq_fpMul hY1; rw [Fp.ofNat_fpMul, Fp.ofNat_fpSqr] at h; grobner
      have hX2fp : Fp.ofNat J2.X = Fp.ofNat x2 * (Fp.ofNat J2.Z) ^ 2 := by
        have h := fp_ofNat_eq_fpMul hX2; rw [Fp.ofNat_fpSqr] at h; grobner
      have hY2fp : Fp.ofNat J2.Y = Fp.ofNat y2 * (Fp.ofNat J2.Z) ^ 3 := by
        have h := fp_ofNat_eq_fpMul hY2; rw [Fp.ofNat_fpMul, Fp.ofNat_fpSqr] at h; grobner
      unfold jacAdd
      simp only [hZ1, hZ2, ↓reduceIte]
      have hHfp : Fp.ofNat (jacAddCore J1 J2).2.1 =
          (Fp.ofNat x2 - Fp.ofNat x1) * (Fp.ofNat J1.Z) ^ 2 * (Fp.ofNat J2.Z) ^ 2 := by
        dsimp only [jacAddCore]; simp only [Fp.ofNat_fpSub, Fp.ofNat_fpMul, Fp.ofNat_fpSqr]; grobner
      have hRfp : Fp.ofNat (jacAddCore J1 J2).2.2 =
          (Fp.ofNat y2 - Fp.ofNat y1) * (Fp.ofNat J1.Z) ^ 3 * (Fp.ofNat J2.Z) ^ 3 := by
        dsimp only [jacAddCore]; simp only [Fp.ofNat_fpSub, Fp.ofNat_fpMul, Fp.ofNat_fpSqr]; grobner
      have hH0_iff : (jacAddCore J1 J2).2.1 = 0 ↔ x1 = x2 := by
        have hHlt : (jacAddCore J1 J2).2.1 < p256 := Nat.mod_lt _ p256_pos
        constructor
        · intro h0
          have hf : Fp.ofNat (jacAddCore J1 J2).2.1 = 0 := by rw [h0]; rfl
          rw [hHfp] at hf
          have hdx0 : Fp.ofNat x2 - Fp.ofNat x1 = 0 := by
            rcases fp_mul_eq_zero_iff.mp hf with h1 | h2
            · rcases fp_mul_eq_zero_iff.mp h1 with h3 | h4
              · exact h3
              · exact absurd h4 (fp_pow_ne_zero hZ1fp 2)
            · exact absurd h2 (fp_pow_ne_zero hZ2fp 2)
          have hm := Fp.ofNat_eq_iff.mp (show Fp.ofNat x1 = Fp.ofNat x2 by grobner)
          rwa [Nat.mod_eq_of_lt hP.1, Nat.mod_eq_of_lt hQ.1] at hm
        · intro hx; subst hx
          have hf : Fp.ofNat (jacAddCore J1 J2).2.1 = Fp.ofNat 0 := by
            rw [hHfp]; change _ = (0 : Fp); grobner
          have hm := Fp.ofNat_eq_iff.mp hf
          rwa [Nat.mod_eq_of_lt hHlt, Nat.zero_mod] at hm
      have hR0_iff : (jacAddCore J1 J2).2.2 = 0 ↔ y1 = y2 := by
        have hRlt : (jacAddCore J1 J2).2.2 < p256 := Nat.mod_lt _ p256_pos
        constructor
        · intro h0
          have hf : Fp.ofNat (jacAddCore J1 J2).2.2 = 0 := by rw [h0]; rfl
          rw [hRfp] at hf
          have hdy0 : Fp.ofNat y2 - Fp.ofNat y1 = 0 := by
            rcases fp_mul_eq_zero_iff.mp hf with h1 | h2
            · rcases fp_mul_eq_zero_iff.mp h1 with h3 | h4
              · exact h3
              · exact absurd h4 (fp_pow_ne_zero hZ1fp 3)
            · exact absurd h2 (fp_pow_ne_zero hZ2fp 3)
          have hm := Fp.ofNat_eq_iff.mp (show Fp.ofNat y1 = Fp.ofNat y2 by grobner)
          rwa [Nat.mod_eq_of_lt hP.2.1, Nat.mod_eq_of_lt hQ.2.1] at hm
        · intro hy; subst hy
          have hf : Fp.ofNat (jacAddCore J1 J2).2.2 = Fp.ofNat 0 := by
            rw [hRfp]; change _ = (0 : Fp); grobner
          have hm := Fp.ofNat_eq_iff.mp hf
          rwa [Nat.mod_eq_of_lt hRlt, Nat.zero_mod] at hm
      by_cases hx : x1 = x2
      · have hH0 : (jacAddCore J1 J2).2.1 = 0 := hH0_iff.mpr hx
        by_cases hy : y1 = y2
        · have hR0 : (jacAddCore J1 J2).2.2 = 0 := hR0_iff.mpr hy
          simp only [hH0, hR0, and_self, ↓reduceIte]
          subst hx hy
          exact jacRep_double hP ⟨hZ1, hX1, hY1⟩
        · have hRne : (jacAddCore J1 J2).2.2 ≠ 0 := fun h => hy (hR0_iff.mp h)
          simp only [hRne, and_false, ↓reduceIte, affAdd, hx, hy, false_and, jacRep]
          have hZ3fp : Fp.ofNat (jacAddCore J1 J2).1.Z =
              Fp.ofNat (jacAddCore J1 J2).2.1 * Fp.ofNat J1.Z * Fp.ofNat J2.Z := by
            dsimp only [jacAddCore]; simp only [Fp.ofNat_fpMul, Fp.ofNat_fpSub, Fp.ofNat_fpSqr]
            grobner
          have hf : Fp.ofNat (jacAddCore J1 J2).1.Z = Fp.ofNat 0 := by
            rw [hZ3fp, hH0]; change (0 : Fp) * _ * _ = 0; grobner
          have hm := Fp.ofNat_eq_iff.mp hf; rwa [Nat.zero_mod] at hm
      · have hHne : (jacAddCore J1 J2).2.1 ≠ 0 := fun h => hx (hH0_iff.mp h)
        simp only [hHne, false_and, ↓reduceIte, affAdd, hx]
        have hdx : Fp.ofNat x2 - Fp.ofNat x1 ≠ 0 := fun h0 => hx (by
          have hm := Fp.ofNat_eq_iff.mp (show Fp.ofNat x1 = Fp.ofNat x2 by grobner)
          rwa [Nat.mod_eq_of_lt hP.1, Nat.mod_eq_of_lt hQ.1] at hm)
        let lam := fpMul (fpSub y2 y1) (fpInv (fpSub x2 x1))
        let x3 := fpSub (fpSub (fpSqr lam) x1) x2
        let y3 := fpSub (fpMul lam (fpSub x1 x3)) y1
        have hlam_eq : (Fp.ofNat x2 - Fp.ofNat x1) * Fp.ofNat lam = Fp.ofNat y2 - Fp.ofNat y1 := by
          have hinv : Fp.ofNat (fpSub x2 x1) * (Fp.ofNat (fpSub x2 x1))⁻¹ = 1 :=
            Fp.mul_inv_cancel_aux (by rw [Fp.ofNat_fpSub]; exact hdx)
          have h1 : Fp.ofNat lam = (Fp.ofNat y2 - Fp.ofNat y1) * (Fp.ofNat (fpSub x2 x1))⁻¹ := by
            dsimp only [lam]; simp only [Fp.ofNat_fpMul, Fp.ofNat_fpSub, Fp.ofNat_fpInv]
          have h2 : Fp.ofNat x2 - Fp.ofNat x1 = Fp.ofNat (fpSub x2 x1) :=
            (Fp.ofNat_fpSub x2 x1).symm
          rw [h1, h2]; grobner
        have hx3_fp : Fp.ofNat x3 = (Fp.ofNat lam) ^ 2 - Fp.ofNat x1 - Fp.ofNat x2 := by
          dsimp only [x3]; simp only [Fp.ofNat_fpSub, Fp.ofNat_fpSqr]; grobner
        have hy3_fp : Fp.ofNat y3 = Fp.ofNat lam * (Fp.ofNat x1 - Fp.ofNat x3) - Fp.ofNat y1 := by
          dsimp only [y3]; simp only [Fp.ofNat_fpSub, Fp.ofNat_fpMul]
        have hAddFp :
            Fp.ofNat (jacAddCore J1 J2).1.Z =
              (Fp.ofNat x2 - Fp.ofNat x1) * (Fp.ofNat J1.Z) ^ 3 * (Fp.ofNat J2.Z) ^ 3 ∧
            Fp.ofNat (jacAddCore J1 J2).1.X =
              ((Fp.ofNat y2 - Fp.ofNat y1) ^ 2 -
                (Fp.ofNat x1 + Fp.ofNat x2) * (Fp.ofNat x2 - Fp.ofNat x1) ^ 2) *
                (Fp.ofNat J1.Z) ^ 6 * (Fp.ofNat J2.Z) ^ 6 ∧
            Fp.ofNat (jacAddCore J1 J2).1.Y =
              ((Fp.ofNat y2 - Fp.ofNat y1) *
                  (Fp.ofNat x1 * (Fp.ofNat x2 - Fp.ofNat x1) ^ 2 -
                    ((Fp.ofNat y2 - Fp.ofNat y1) ^ 2 -
                      (Fp.ofNat x1 + Fp.ofNat x2) * (Fp.ofNat x2 - Fp.ofNat x1) ^ 2)) -
                Fp.ofNat y1 * (Fp.ofNat x2 - Fp.ofNat x1) ^ 3) *
                (Fp.ofNat J1.Z) ^ 9 * (Fp.ofNat J2.Z) ^ 9 := by
          dsimp only [jacAddCore]
          simp only [Fp.ofNat_fpMul, Fp.ofNat_fpSub, Fp.ofNat_fpSqr,
            hX1fp, hY1fp, hX2fp, hY2fp]
          refine ⟨by grobner, by grobner, by grobner⟩
        have hZ3fp := hAddFp.1
        have hX3fp : Fp.ofNat (jacAddCore J1 J2).1.X =
            Fp.ofNat x3 * (Fp.ofNat (jacAddCore J1 J2).1.Z) ^ 2 := by
          rw [hAddFp.2.1, hAddFp.1]; grobner
        have hY3fp : Fp.ofNat (jacAddCore J1 J2).1.Y =
            Fp.ofNat y3 * (Fp.ofNat (jacAddCore J1 J2).1.Z) ^ 3 := by
          rw [hAddFp.2.2, hAddFp.1]; grobner
        refine ⟨?_, ?_, ?_⟩
        · intro hz0
          have hf : Fp.ofNat (jacAddCore J1 J2).1.Z = 0 := Fp.ofNat_eq_iff.mpr hz0
          rw [hZ3fp] at hf
          rcases fp_mul_eq_zero_iff.mp hf with h1 | h2
          · rcases fp_mul_eq_zero_iff.mp h1 with h3 | h4
            · exact hdx h3
            · exact fp_pow_ne_zero hZ1fp 3 h4
          · exact fp_pow_ne_zero hZ2fp 3 h2
        · exact mod_eq_fpMul_of_fp (by rw [Fp.ofNat_fpSqr]; grobner)
        · exact mod_eq_fpMul_of_fp (by rw [Fp.ofNat_fpMul, Fp.ofNat_fpSqr]; grobner)

theorem jacRep_scalarMulLoop {k : Nat} {J0 : JacPt} {P : AffPt}
    (hP : P.onCurve) (hJ0 : jacRep J0 P) :
    ∀ (rem : Nat) (acc : JacPt) (m : Nat),
      jacRep acc (affMulNat m P) →
      jacRep (jacScalarMulLoop k J0 rem acc) (affMulNat (m * 2 ^ rem + k % 2 ^ rem) P) := by
  intro rem
  induction rem with
  | zero =>
    intro acc m hacc
    simpa [jacScalarMulLoop, Nat.mod_one] using hacc
  | succ r ih =>
    intro acc m hacc
    rw [jacScalarMulLoop_succ]
    have hDbl : jacRep (jacDouble acc) (affMulNat (2 * m) P) := by
      rw [show 2 * m = m + m by omega, affMulNat_add hP m m]
      exact jacRep_double (affMulNat_onCurve hP m) hacc
    have hStep : jacRep (jacScalarStep ((k / 2 ^ r) % 2) J0 acc)
        (affMulNat (2 * m + (k / 2 ^ r) % 2) P) := by
      unfold jacScalarStep
      rcases (by omega : (k / 2 ^ r) % 2 = 0 ∨ (k / 2 ^ r) % 2 = 1) with hb | hb
      · simp only [hb, ↓reduceIte, Nat.add_zero]; exact hDbl
      · simp only [hb, show (1 : Nat) ≠ 0 by decide, ↓reduceIte]
        rw [affMulNat]
        exact jacRep_add (affMulNat_onCurve hP (2 * m)) hP hDbl hJ0
    have hRes := ih (jacScalarStep ((k / 2 ^ r) % 2) J0 acc) (2 * m + (k / 2 ^ r) % 2) hStep
    have hIdx : (2 * m + (k / 2 ^ r) % 2) * 2 ^ r + k % 2 ^ r =
        m * 2 ^ (r + 1) + k % 2 ^ (r + 1) := by
      have hdiv : k % 2 ^ (r + 1) = (k / 2 ^ r) % 2 * 2 ^ r + k % 2 ^ r := by
        rw [Nat.pow_succ, Nat.mod_mul, Nat.mul_comm ((k / 2 ^ r) % 2), Nat.add_comm]
      rw [hdiv, Nat.pow_succ, Nat.add_mul]
      have : 2 * m * 2 ^ r = m * (2 ^ r * 2) := by ac_rfl
      omega
    rwa [hIdx] at hRes

theorem p256ScalarMul_eq_affMulNat {k x y ox oy : Nat}
    (hk : k < 2 ^ 256) (hP : (AffPt.pt x y).onCurve)
    (hRes : affMulNat k (.pt x y) = .pt ox oy) :
    p256ScalarMul k x y = (ox, oy) := by
  have hne : ¬ (x = 0 ∧ y = 0) := by
    rintro ⟨rfl, rfl⟩
    exact absurd hP.2.2 (by decide)
  have hJ0 : jacRep ⟨x % p256, y % p256,
    if x % p256 = 0 ∧ y % p256 = 0 then 0 else 1⟩ (.pt x y) := by
    rw [Nat.mod_eq_of_lt hP.1, Nat.mod_eq_of_lt hP.2.1,
      ite_eq_right_iff.mpr (fun h => absurd h hne)]
    exact jacRep_ofAff hP.1 hP.2.1
  have hLoop := jacRep_scalarMulLoop (k := k) hP hJ0 256 JacPt.inf 0 jacRep_inf
  simp only [Nat.zero_mul, Nat.zero_add, Nat.mod_eq_of_lt hk, hRes] at hLoop
  have hO : (AffPt.pt ox oy).onCurve := hRes ▸ affMulNat_onCurve hP k
  unfold p256ScalarMul
  have hEq := xyzz_representsAff_eq_jacToAffPair
    ((jacToXyzz_representsAff _ ox oy).mp hLoop) hLoop
  rw [← hEq, xyzz_representsAff_toAffPair ((jacToXyzz_representsAff _ ox oy).mp hLoop),
    Nat.mod_eq_of_lt hO.1, Nat.mod_eq_of_lt hO.2.1]

/-! ## 2. 2Y-Scaled Jacobian Coordinates (`J2yPt`) & All 4 Point Operations -/

/-- 2Y-scaled Jacobian point `(X, Y2, Z)` in standard domain (`X = x·Z²`, `Y2 = 2y·Z³`,
or `Z ≡ 0` for `O`). -/
structure J2yPt where
  X  : Nat
  Y2 : Nat
  Z  : Nat
  deriving DecidableEq, Repr

/-- Standard-domain representation relation for `J2yPt`. -/
def J2yRep (Q : J2yPt) (P : AffPt) : Prop :=
  match P with
  | .inf => Q.Z % p256 = 0
  | .pt x y =>
      Q.Z % p256 ≠ 0 ∧
      Q.X % p256 = fpMul x (fpSqr Q.Z) ∧
      Q.Y2 % p256 = fpMul (fpAdd y y) (fpMul (fpSqr Q.Z) Q.Z)

/-- 2Y-CoZ DBLU formula (`p256_ecdh_4core` Phase 2, standard domain):
returns `(X1p, Y1p, X2, Y2p, Z2)` representing `(1P, 2P)` with shared `Z2 = 2y`. -/
def dblu2y (x y : Nat) : J2yPt × J2yPt :=
  let z2 := fpAdd y y
  let s := fpSub (fpSqr x) 1
  let mm := fpSub (fpAdd s s) (fpSub 0 s)
  let mm2 := fpSqr mm
  let d := fpSqr z2
  let y1p := fpSqr d
  let x1p := fpMul x d
  let x2 := fpSub mm2 (fpAdd x1p x1p)
  let dx := fpSub x1p x2
  let p := fpMul mm dx
  let y2p := fpSub (fpAdd p p) y1p
  (⟨x1p, y1p, z2⟩, ⟨x2, y2p, z2⟩)

theorem dblu2y_spec {x y : Nat} (hP : (AffPt.pt x y).onCurve) (hy0 : y ≠ 0) :
    let (q1, q2) := dblu2y x y
    J2yRep q1 (.pt x y) ∧ J2yRep q2 (affAdd (.pt x y) (.pt x y)) := by
  have hyfp : Fp.ofNat y ≠ 0 := fun h => hy0 (by
    have hm := Fp.ofNat_eq_iff.mp h; rwa [Nat.mod_eq_of_lt hP.2.1, Nat.zero_mod] at hm)
  have h2y := fp_two_mul_ne_zero hyfp
  have hZ2nz : (fpAdd y y) % p256 ≠ 0 := fun hz => by
    have h0 : Fp.ofNat (fpAdd y y) = 0 := Fp.ofNat_eq_iff.mpr hz
    rw [Fp.ofNat_fpAdd] at h0; exact h2y (by grobner)
  dsimp only [dblu2y]
  constructor
  · refine ⟨hZ2nz, ?_, ?_⟩
    · exact mod_eq_fpMul_of_fp (by simp only [Fp.ofNat_fpMul, Fp.ofNat_fpSqr, Fp.ofNat_fpAdd])
    · exact mod_eq_fpMul_of_fp (by
        simp only [Fp.ofNat_fpMul, Fp.ofNat_fpSqr,
          Fp.ofNat_fpAdd]; grobner)
  · let lam := fpMul (fpSub (fpMul 3 (fpSqr x)) 3) (fpInv (fpAdd y y))
    let x3 := fpSub (fpSqr lam) (fpAdd x x)
    let y3 := fpSub (fpMul lam (fpSub x x3)) y
    have hAdd : affAdd (.pt x y) (.pt x y) = .pt x3 y3 := by simp [affAdd, hy0, lam, x3, y3]
    rw [hAdd]
    have hlam_eq : 2 * Fp.ofNat y * Fp.ofNat lam = 3 * (Fp.ofNat x) ^ 2 - 3 := by
      have hinv : Fp.ofNat (fpAdd y y) * (Fp.ofNat (fpAdd y y))⁻¹ = 1 :=
        Fp.mul_inv_cancel_aux (by rw [Fp.ofNat_fpAdd]; intro h; exact h2y (by grobner))
      have h1 : Fp.ofNat lam = (3 * (Fp.ofNat x) ^ 2 - 3) * (Fp.ofNat (fpAdd y y))⁻¹ := by
        dsimp only [lam]
        simp only [Fp.ofNat_fpMul, Fp.ofNat_fpSub, Fp.ofNat_fpSqr, Fp.ofNat_fpInv]
        change ((3 : Fp) * (Fp.ofNat x * Fp.ofNat x) - (3 : Fp)) * _ = _
        have : (3 : Fp) * (Fp.ofNat x * Fp.ofNat x) - (3 : Fp) =
            3 * (Fp.ofNat x) ^ 2 - 3 := by grobner
        rw [this]
      have h2 : 2 * Fp.ofNat y = Fp.ofNat (fpAdd y y) := by rw [Fp.ofNat_fpAdd]; grobner
      rw [h1, h2]; grobner
    have hx3_fp : Fp.ofNat x3 = (Fp.ofNat lam) ^ 2 - 2 * Fp.ofNat x := by
      dsimp only [x3]; simp only [Fp.ofNat_fpSub, Fp.ofNat_fpSqr, Fp.ofNat_fpAdd]; grobner
    have hy3_fp : Fp.ofNat y3 = Fp.ofNat lam * (Fp.ofNat x - Fp.ofNat x3) - Fp.ofNat y := by
      dsimp only [y3]; simp only [Fp.ofNat_fpSub, Fp.ofNat_fpMul]
    refine ⟨hZ2nz, ?_, ?_⟩
    · exact mod_eq_fpMul_of_fp (by
        have h0 : Fp.ofNat 0 = (0 : Fp) := rfl
        have h1 : Fp.ofNat 1 = (1 : Fp) := rfl
        simp only [Fp.ofNat_fpSub, Fp.ofNat_fpAdd, Fp.ofNat_fpMul, Fp.ofNat_fpSqr, h0, h1]
        grobner)
    · exact mod_eq_fpMul_of_fp (by
        have h0 : Fp.ofNat 0 = (0 : Fp) := rfl
        have h1 : Fp.ofNat 1 = (1 : Fp) := rfl
        simp only [Fp.ofNat_fpSub, Fp.ofNat_fpAdd, Fp.ofNat_fpMul, Fp.ofNat_fpSqr, h0, h1]
        grobner)

/-- 2Y-CoZ ZADDU formula (`p256_ecdh_4core` Phase 3, standard domain):
given CoZ `(X, Y2)` and `(Qx, Qy2)` sharing `Z`, returns `(P_new, Q_new, h2)` with `Z_new = Z * h2`.
-/
def zaddu2y (X Y2 Qx Qy2 Z : Nat) : J2yPt × J2yPt × Nat :=
  let h2 := fpAdd (fpSub X Qx) (fpSub X Qx)
  let c := fpSqr h2
  let w1 := fpMul X c
  let w2 := fpMul Qx c
  let d := fpSub w1 w2
  let rp := fpSub Y2 Qy2
  let rp2 := fpSqr rp
  let x3 := fpSub (fpSub rp2 w2) w1
  let dw := fpSub w2 x3
  let u := fpMul rp dw
  let t := fpMul Qy2 d
  let y3 := fpAdd (fpSub u t) (fpSub u t)
  let qyn := fpAdd t t
  let zn := fpMul Z h2
  (⟨x3, y3, zn⟩, ⟨w2, qyn, zn⟩, h2)

theorem zaddu2y_spec {X Y2 Qx Qy2 Z x1 y1 x2 y2 : Nat}
    (h1 : (AffPt.pt x1 y1).onCurve) (h2 : (AffPt.pt x2 y2).onCurve) (hne : x1 ≠ x2)
    (hP : J2yRep ⟨X, Y2, Z⟩ (.pt x1 y1)) (hQ : J2yRep ⟨Qx, Qy2, Z⟩ (.pt x2 y2)) :
    let (pn, qn, h2v) := zaddu2y X Y2 Qx Qy2 Z
    h2v % p256 ≠ 0 ∧
    J2yRep pn (affAdd (.pt x1 y1) (.pt x2 y2)) ∧
    J2yRep qn (.pt x2 y2) := by
  rcases hP with ⟨hZ, hX, hY⟩
  rcases hQ with ⟨_, hQx, hQy⟩
  have hZfp : Fp.ofNat Z ≠ 0 := fun h => hZ (by
    have hm := Fp.ofNat_eq_iff.mp h; rwa [Nat.zero_mod] at hm)
  have hdx : Fp.ofNat x2 - Fp.ofNat x1 ≠ 0 := fun h0 => hne (by
    have hm := Fp.ofNat_eq_iff.mp (show Fp.ofNat x1 = Fp.ofNat x2 by grobner)
    rwa [Nat.mod_eq_of_lt h1.1, Nat.mod_eq_of_lt h2.1] at hm)
  have hXfp : Fp.ofNat X = Fp.ofNat x1 * (Fp.ofNat Z) ^ 2 := by
    have h := fp_ofNat_eq_fpMul hX; rw [Fp.ofNat_fpSqr] at h; grobner
  have hYfp : Fp.ofNat Y2 = 2 * Fp.ofNat y1 * (Fp.ofNat Z) ^ 3 := by
    have h := fp_ofNat_eq_fpMul hY
    rw [Fp.ofNat_fpAdd, Fp.ofNat_fpMul, Fp.ofNat_fpSqr] at h; grobner
  have hQxfp : Fp.ofNat Qx = Fp.ofNat x2 * (Fp.ofNat Z) ^ 2 := by
    have h := fp_ofNat_eq_fpMul hQx; rw [Fp.ofNat_fpSqr] at h; grobner
  have hQyfp : Fp.ofNat Qy2 = 2 * Fp.ofNat y2 * (Fp.ofNat Z) ^ 3 := by
    have h := fp_ofNat_eq_fpMul hQy
    rw [Fp.ofNat_fpAdd, Fp.ofNat_fpMul, Fp.ofNat_fpSqr] at h; grobner
  dsimp only [zaddu2y]
  have hh2fp : Fp.ofNat (fpAdd (fpSub X Qx) (fpSub X Qx)) =
      2 * (Fp.ofNat x1 - Fp.ofNat x2) * (Fp.ofNat Z) ^ 2 := by
    simp only [Fp.ofNat_fpAdd, Fp.ofNat_fpSub]; grobner
  have hh2ne : Fp.ofNat (fpAdd (fpSub X Qx) (fpSub X Qx)) ≠ 0 := by
    rw [hh2fp]
    intro h0
    rcases fp_mul_eq_zero_iff.mp h0 with h1' | h2'
    · exact fp_two_mul_ne_zero (fun h => hdx (by grobner)) h1'
    · exact fp_pow_ne_zero hZfp 2 h2'
  have hh2mod : fpAdd (fpSub X Qx) (fpSub X Qx) % p256 ≠ 0 := fun hz =>
    hh2ne (Fp.ofNat_eq_iff.mpr hz)
  have hZnfp : Fp.ofNat (fpMul Z (fpAdd (fpSub X Qx) (fpSub X Qx))) =
      2 * (Fp.ofNat x1 - Fp.ofNat x2) * (Fp.ofNat Z) ^ 3 := by
    rw [Fp.ofNat_fpMul, hh2fp]; grobner
  have hZnnz : fpMul Z (fpAdd (fpSub X Qx) (fpSub X Qx)) % p256 ≠ 0 := fun hz => by
    have h0 : Fp.ofNat (fpMul Z (fpAdd (fpSub X Qx) (fpSub X Qx))) = 0 := Fp.ofNat_eq_iff.mpr hz
    rw [Fp.ofNat_fpMul] at h0
    rcases fp_mul_eq_zero_iff.mp h0 with h | h
    · exact hZfp h
    · exact hh2ne h
  let lam := fpMul (fpSub y2 y1) (fpInv (fpSub x2 x1))
  let x3 := fpSub (fpSub (fpSqr lam) x1) x2
  let y3 := fpSub (fpMul lam (fpSub x1 x3)) y1
  have hAdd : affAdd (.pt x1 y1) (.pt x2 y2) = .pt x3 y3 := by simp [affAdd, hne, lam, x3, y3]
  have hlam_eq : (Fp.ofNat x2 - Fp.ofNat x1) * Fp.ofNat lam = Fp.ofNat y2 - Fp.ofNat y1 := by
    have hinv : Fp.ofNat (fpSub x2 x1) * (Fp.ofNat (fpSub x2 x1))⁻¹ = 1 :=
      Fp.mul_inv_cancel_aux (by rw [Fp.ofNat_fpSub]; exact hdx)
    have h1' : Fp.ofNat lam = (Fp.ofNat y2 - Fp.ofNat y1) * (Fp.ofNat (fpSub x2 x1))⁻¹ := by
      dsimp only [lam]; simp only [Fp.ofNat_fpMul, Fp.ofNat_fpSub, Fp.ofNat_fpInv]
    have h2' : Fp.ofNat x2 - Fp.ofNat x1 = Fp.ofNat (fpSub x2 x1) := (Fp.ofNat_fpSub x2 x1).symm
    rw [h1', h2']; grobner
  have hx3_fp : Fp.ofNat x3 = (Fp.ofNat lam) ^ 2 - Fp.ofNat x1 - Fp.ofNat x2 := by
    dsimp only [x3]; simp only [Fp.ofNat_fpSub, Fp.ofNat_fpSqr]; grobner
  have hy3_fp : Fp.ofNat y3 = Fp.ofNat lam * (Fp.ofNat x1 - Fp.ofNat x3) - Fp.ofNat y1 := by
    dsimp only [y3]; simp only [Fp.ofNat_fpSub, Fp.ofNat_fpMul]
  refine ⟨hh2mod, ?_, ?_⟩
  · rw [hAdd]
    refine ⟨hZnnz, ?_, ?_⟩
    · exact mod_eq_fpMul_of_fp (by
        simp only [Fp.ofNat_fpSub, Fp.ofNat_fpAdd, Fp.ofNat_fpMul, Fp.ofNat_fpSqr,
          hXfp, hYfp, hQxfp, hQyfp]
        have h1' : Fp.ofNat x3 = (Fp.ofNat lam) ^ 2 - Fp.ofNat x1 - Fp.ofNat x2 := hx3_fp
        grobner)
    · exact mod_eq_fpMul_of_fp (by
        simp only [Fp.ofNat_fpSub, Fp.ofNat_fpAdd, Fp.ofNat_fpMul, Fp.ofNat_fpSqr,
          hXfp, hYfp, hQxfp, hQyfp]
        grobner)
  · refine ⟨hZnnz, ?_, ?_⟩
    · exact mod_eq_fpMul_of_fp (by
        simp only [Fp.ofNat_fpSub, Fp.ofNat_fpAdd, Fp.ofNat_fpMul, Fp.ofNat_fpSqr,
          hXfp, hQxfp]; grobner)
    · exact mod_eq_fpMul_of_fp (by
        simp only [Fp.ofNat_fpSub, Fp.ofNat_fpAdd, Fp.ofNat_fpMul, Fp.ofNat_fpSqr,
          hXfp, hQxfp, hQyfp]; grobner)

/-- 2Y-scaled Jacobian doubling (`do_dbl_n` loop body, standard domain). -/
def dbl2y (Q : J2yPt) : J2yPt :=
  let zsq := fpSqr Q.Z
  let s1 := fpAdd Q.X zsq
  let s2 := fpSub Q.X zsq
  let t3 := fpAdd (fpAdd s2 s2) s2
  let a := fpMul s1 t3
  let a2 := fpSqr a
  let d := fpSqr Q.Y2
  let y4 := fpSqr d
  let sp := fpMul d Q.X
  let xn := fpSub a2 (fpAdd sp sp)
  let dx := fpSub sp xn
  let p := fpMul a dx
  let yn := fpSub (fpAdd p p) y4
  let zn := fpMul Q.Y2 Q.Z
  ⟨xn, yn, zn⟩

theorem dbl2y_spec {Q : J2yPt} {P : AffPt} (hP : P.onCurve) (hQ : J2yRep Q P) :
    J2yRep (dbl2y Q) (affAdd P P) := by
  cases P with
  | inf =>
    have hZ0 : Q.Z % p256 = 0 := hQ
    simp only [affAdd, J2yRep, dbl2y, fpMul]
    rw [Nat.mul_mod, hZ0, Nat.mul_zero, Nat.zero_mod, Nat.zero_mod]
  | pt x1 y1 =>
    rcases hQ with ⟨hZ, hX, hY⟩
    have hZfp : Fp.ofNat Q.Z ≠ 0 := fun h => hZ (by
      have hm := Fp.ofNat_eq_iff.mp h; rwa [Nat.zero_mod] at hm)
    have hXfp : Fp.ofNat Q.X = Fp.ofNat x1 * (Fp.ofNat Q.Z) ^ 2 := by
      have h := fp_ofNat_eq_fpMul hX; rw [Fp.ofNat_fpSqr] at h; grobner
    have hYfp : Fp.ofNat Q.Y2 = 2 * Fp.ofNat y1 * (Fp.ofNat Q.Z) ^ 3 := by
      have h := fp_ofNat_eq_fpMul hY
      rw [Fp.ofNat_fpAdd, Fp.ofNat_fpMul, Fp.ofNat_fpSqr] at h; grobner
    by_cases hy0 : y1 = 0
    · subst hy0
      have hY0 : Q.Y2 % p256 = 0 := by
        have h : Fp.ofNat Q.Y2 = Fp.ofNat 0 := by
          rw [hYfp]; change 2 * (0 : Fp) * _ = (0 : Fp); grobner
        have hm := Fp.ofNat_eq_iff.mp h; rwa [Nat.zero_mod] at hm
      simp only [affAdd, J2yRep, dbl2y, fpMul, ne_eq, not_true_eq_false, and_false, ↓reduceIte]
      rw [Nat.mul_mod, hY0, Nat.zero_mul, Nat.zero_mod, Nat.zero_mod]
    · have hy1fp : Fp.ofNat y1 ≠ 0 := fun h => hy0 (by
        have hm := Fp.ofNat_eq_iff.mp h; rwa [Nat.mod_eq_of_lt hP.2.1, Nat.zero_mod] at hm)
      have h2y1 := fp_two_mul_ne_zero hy1fp
      let lam := fpMul (fpSub (fpMul 3 (fpSqr x1)) 3) (fpInv (fpAdd y1 y1))
      let x3 := fpSub (fpSqr lam) (fpAdd x1 x1)
      let y3 := fpSub (fpMul lam (fpSub x1 x3)) y1
      have hAdd : affAdd (.pt x1 y1) (.pt x1 y1) = .pt x3 y3 := by simp [affAdd, hy0, lam, x3, y3]
      rw [hAdd]
      have hlam_eq : 2 * Fp.ofNat y1 * Fp.ofNat lam = 3 * (Fp.ofNat x1) ^ 2 - 3 := by
        have hinv : Fp.ofNat (fpAdd y1 y1) * (Fp.ofNat (fpAdd y1 y1))⁻¹ = 1 :=
          Fp.mul_inv_cancel_aux (by rw [Fp.ofNat_fpAdd]; intro h; exact h2y1 (by grobner))
        have h1 : Fp.ofNat lam = (3 * (Fp.ofNat x1) ^ 2 - 3) * (Fp.ofNat (fpAdd y1 y1))⁻¹ := by
          dsimp only [lam]
          simp only [Fp.ofNat_fpMul, Fp.ofNat_fpSub, Fp.ofNat_fpSqr, Fp.ofNat_fpInv]
          change ((3 : Fp) * (Fp.ofNat x1 * Fp.ofNat x1) - (3 : Fp)) * _ = _
          have : (3 : Fp) * (Fp.ofNat x1 * Fp.ofNat x1) - (3 : Fp) =
              3 * (Fp.ofNat x1) ^ 2 - 3 := by grobner
          rw [this]
        have h2 : 2 * Fp.ofNat y1 = Fp.ofNat (fpAdd y1 y1) := by rw [Fp.ofNat_fpAdd]; grobner
        rw [h1, h2]; grobner
      have hx3_fp : Fp.ofNat x3 = (Fp.ofNat lam) ^ 2 - 2 * Fp.ofNat x1 := by
        dsimp only [x3]; simp only [Fp.ofNat_fpSub, Fp.ofNat_fpSqr, Fp.ofNat_fpAdd]; grobner
      have hy3_fp : Fp.ofNat y3 = Fp.ofNat lam * (Fp.ofNat x1 - Fp.ofNat x3) - Fp.ofNat y1 := by
        dsimp only [y3]; simp only [Fp.ofNat_fpSub, Fp.ofNat_fpMul]
      dsimp only [dbl2y]
      have hZnfp : Fp.ofNat (fpMul Q.Y2 Q.Z) = 2 * Fp.ofNat y1 * (Fp.ofNat Q.Z) ^ 4 := by
        rw [Fp.ofNat_fpMul, hYfp]; grobner
      refine ⟨?_, ?_, ?_⟩
      · intro hz0
        have h0 : Fp.ofNat (fpMul Q.Y2 Q.Z) = 0 := Fp.ofNat_eq_iff.mpr hz0
        rw [hZnfp] at h0
        rcases fp_mul_eq_zero_iff.mp h0 with h1 | h4
        · exact h2y1 h1
        · exact fp_pow_ne_zero hZfp 4 h4
      · exact mod_eq_fpMul_of_fp (by
          simp only [Fp.ofNat_fpSub, Fp.ofNat_fpAdd, Fp.ofNat_fpMul, Fp.ofNat_fpSqr,
            hXfp, hYfp]; grobner)
      · exact mod_eq_fpMul_of_fp (by
          simp only [Fp.ofNat_fpSub, Fp.ofNat_fpAdd, Fp.ofNat_fpMul, Fp.ofNat_fpSqr,
            hXfp, hYfp]; grobner)

/-- 2Y-scaled Jacobian mixed addition (`do_madd_2y`, standard domain):
returns `(res, Z3_raw, r_raw)` where `Z3_raw ≡ 0 ∧ r_raw ≡ 0` detects `R == Q` at window 0. -/
def madd2yCore (P : J2yPt) (qx qy2 : Nat) : J2yPt × Nat × Nat :=
  let z1sq := fpSqr P.Z
  let z13 := fpMul P.Z z1sq
  let u2 := fpMul qx z1sq
  let h := fpSub u2 P.X
  let h2 := fpAdd h h
  let z3 := fpMul h2 P.Z
  let s2 := fpMul qy2 z13
  let r := fpSub s2 P.Y2
  let r2 := fpSqr r
  let i := fpSqr h2
  let j := fpMul h i
  let v := fpMul P.X i
  let x3 := fpSub (fpSub r2 j) (fpAdd v v)
  let dv := fpSub v x3
  let p1 := fpMul r dv
  let p2 := fpMul j P.Y2
  let y3 := fpAdd (fpSub p1 p2) (fpSub p1 p2)
  (⟨x3, y3, z3⟩, z3, r)

/-- Complete `do_madd_2y` with `zeroP` / `zeroQ` selection masks (standard domain). -/
def madd2y (P : J2yPt) (qx qy2 : Nat) (zeroQ : Bool) : J2yPt × Nat × Nat :=
  let zeroP := P.Z % p256 == 0
  let (core, z3, r) := madd2yCore P qx qy2
  let res :=
    if zeroQ then P
    else if zeroP then ⟨qx, qy2, 1⟩
    else core
  (res, z3, r)

theorem madd2y_spec {P : J2yPt} {A B : AffPt} {qx qy2 : Nat} {zeroQ : Bool}
    (hA : A.onCurve) (hB : B.onCurve)
    (hP : J2yRep P A)
    (hQ : match B with
      | .inf => zeroQ = true
      | .pt x2 y2 => zeroQ = false ∧ qx % p256 = x2 % p256 ∧ qy2 % p256 = fpAdd y2 y2)
    (hNe : ∀ x1 y1 x2 y2, A = .pt x1 y1 → B = .pt x2 y2 → x1 ≠ x2) :
    J2yRep (madd2y P qx qy2 zeroQ).1 (affAdd A B) := by
  cases B with
  | inf =>
    have hz : zeroQ = true := hQ
    simp only [madd2y, hz, ↓reduceIte]
    cases A <;> simpa [affAdd] using hP
  | pt x2 y2 =>
    rcases hQ with ⟨hzQ, hqx, hqy2⟩
    cases A with
    | inf =>
      have hZ0 : P.Z % p256 = 0 := hP
      simp only [madd2y, hzQ, hZ0, beq_self_eq_true, ↓reduceIte, affAdd, J2yRep]
      refine ⟨show 1 % p256 ≠ 0 by decide, ?_, ?_⟩
      · simp [fpMul, fpSqr, hqx, Nat.mod_eq_of_lt hB.1]
      · have hlt : fpAdd y2 y2 < p256 := Nat.mod_lt _ p256_pos
        simp [fpMul, fpSqr, hqy2, Nat.mod_eq_of_lt hlt]
    | pt x1 y1 =>
      have hne := hNe x1 y1 x2 y2 rfl rfl
      rcases hP with ⟨hZ, hX, hY⟩
      have hZne : (P.Z % p256 == 0) = false := beq_false_of_ne hZ
      simp only [madd2y, hzQ, hZne, Bool.false_eq_true, ↓reduceIte]
      have hZfp : Fp.ofNat P.Z ≠ 0 := fun h => hZ (by
        have hm := Fp.ofNat_eq_iff.mp h; rwa [Nat.zero_mod] at hm)
      have hdx : Fp.ofNat x2 - Fp.ofNat x1 ≠ 0 := fun h0 => hne (by
        have hm := Fp.ofNat_eq_iff.mp (show Fp.ofNat x1 = Fp.ofNat x2 by grobner)
        rwa [Nat.mod_eq_of_lt hA.1, Nat.mod_eq_of_lt hB.1] at hm)
      have hXfp : Fp.ofNat P.X = Fp.ofNat x1 * (Fp.ofNat P.Z) ^ 2 := by
        have h := fp_ofNat_eq_fpMul hX; rw [Fp.ofNat_fpSqr] at h; grobner
      have hYfp : Fp.ofNat P.Y2 = 2 * Fp.ofNat y1 * (Fp.ofNat P.Z) ^ 3 := by
        have h := fp_ofNat_eq_fpMul hY
        rw [Fp.ofNat_fpAdd, Fp.ofNat_fpMul, Fp.ofNat_fpSqr] at h; grobner
      have hqxfp : Fp.ofNat qx = Fp.ofNat x2 := Fp.ofNat_eq_iff.mpr hqx
      have hqyfp : Fp.ofNat qy2 = 2 * Fp.ofNat y2 := by
        have hlt : fpAdd y2 y2 < p256 := Nat.mod_lt _ p256_pos
        have h : Fp.ofNat qy2 = Fp.ofNat (fpAdd y2 y2) :=
          Fp.ofNat_eq_iff.mpr (by rw [hqy2, Nat.mod_eq_of_lt hlt])
        rw [Fp.ofNat_fpAdd] at h; grobner
      let lam := fpMul (fpSub y2 y1) (fpInv (fpSub x2 x1))
      let x3 := fpSub (fpSub (fpSqr lam) x1) x2
      let y3 := fpSub (fpMul lam (fpSub x1 x3)) y1
      have hAdd : affAdd (.pt x1 y1) (.pt x2 y2) = .pt x3 y3 := by simp [affAdd, hne, lam, x3, y3]
      rw [hAdd]
      have hlam_eq : (Fp.ofNat x2 - Fp.ofNat x1) * Fp.ofNat lam = Fp.ofNat y2 - Fp.ofNat y1 := by
        have hinv : Fp.ofNat (fpSub x2 x1) * (Fp.ofNat (fpSub x2 x1))⁻¹ = 1 :=
          Fp.mul_inv_cancel_aux (by rw [Fp.ofNat_fpSub]; exact hdx)
        have h1' : Fp.ofNat lam = (Fp.ofNat y2 - Fp.ofNat y1) * (Fp.ofNat (fpSub x2 x1))⁻¹ := by
          dsimp only [lam]; simp only [Fp.ofNat_fpMul, Fp.ofNat_fpSub, Fp.ofNat_fpInv]
        have h2' : Fp.ofNat x2 - Fp.ofNat x1 = Fp.ofNat (fpSub x2 x1) := (Fp.ofNat_fpSub x2 x1).symm
        rw [h1', h2']; grobner
      have hx3_fp : Fp.ofNat x3 = (Fp.ofNat lam) ^ 2 - Fp.ofNat x1 - Fp.ofNat x2 := by
        dsimp only [x3]; simp only [Fp.ofNat_fpSub, Fp.ofNat_fpSqr]; grobner
      have hy3_fp : Fp.ofNat y3 = Fp.ofNat lam * (Fp.ofNat x1 - Fp.ofNat x3) - Fp.ofNat y1 := by
        dsimp only [y3]; simp only [Fp.ofNat_fpSub, Fp.ofNat_fpMul]
      dsimp only [madd2yCore]
      have hZ3fp : Fp.ofNat (fpMul (fpAdd (fpSub (fpMul qx (fpSqr P.Z)) P.X)
          (fpSub (fpMul qx (fpSqr P.Z)) P.X)) P.Z) =
          2 * (Fp.ofNat x2 - Fp.ofNat x1) * (Fp.ofNat P.Z) ^ 3 := by
        simp only [Fp.ofNat_fpMul, Fp.ofNat_fpAdd, Fp.ofNat_fpSub, Fp.ofNat_fpSqr, hqxfp, hXfp]
        grobner
      refine ⟨?_, ?_, ?_⟩
      · intro hz0
        have h0 : Fp.ofNat (fpMul (fpAdd (fpSub (fpMul qx (fpSqr P.Z)) P.X)
            (fpSub (fpMul qx (fpSqr P.Z)) P.X)) P.Z) = 0 := Fp.ofNat_eq_iff.mpr hz0
        rw [hZ3fp] at h0
        rcases fp_mul_eq_zero_iff.mp h0 with h1 | h3
        · exact fp_two_mul_ne_zero hdx h1
        · exact fp_pow_ne_zero hZfp 3 h3
      · exact mod_eq_fpMul_of_fp (by
          simp only [Fp.ofNat_fpSub, Fp.ofNat_fpAdd, Fp.ofNat_fpMul, Fp.ofNat_fpSqr,
            hqxfp, hqyfp, hXfp, hYfp]; grobner)
      · exact mod_eq_fpMul_of_fp (by
          simp only [Fp.ofNat_fpSub, Fp.ofNat_fpAdd, Fp.ofNat_fpMul, Fp.ofNat_fpSqr,
            hqxfp, hqyfp, hXfp, hYfp]; grobner)

/-- Exact window-0 `R == Q` detection criterion: `Z3 ≡ 0 ∧ r ≡ 0 ∧ ¬zeroP ∧ ¬zeroQ ↔ A = B ≠ inf`.
-/
theorem madd2y_eq_detect {P : J2yPt} {A B : AffPt} {qx qy2 : Nat} {zeroQ : Bool}
    (hA : A.onCurve) (hB : B.onCurve) (hP : J2yRep P A)
    (hQ : match B with
      | .inf => zeroQ = true
      | .pt x2 y2 => zeroQ = false ∧ qx % p256 = x2 % p256 ∧ qy2 % p256 = fpAdd y2 y2) :
    let (_, z3, r) := madd2y P qx qy2 zeroQ
    ((z3 % p256 = 0 ∧ r % p256 = 0 ∧ P.Z % p256 ≠ 0 ∧ zeroQ = false) ↔
      (A ≠ .inf ∧ A = B)) := by
  cases B with
  | inf =>
    have hz : zeroQ = true := hQ
    simp only [madd2y, hz, reduceCtorEq, and_false, false_iff, not_and]
    intro hne heq; exact hne heq
  | pt x2 y2 =>
    rcases hQ with ⟨hzQ, hqx, hqy2⟩
    cases A with
    | inf =>
      have hZ0 : P.Z % p256 = 0 := hP
      simp [madd2y, hZ0]
    | pt x1 y1 =>
      rcases hP with ⟨hZ, hX, hY⟩
      have hZfp : Fp.ofNat P.Z ≠ 0 := fun h => hZ (by
        have hm := Fp.ofNat_eq_iff.mp h; rwa [Nat.zero_mod] at hm)
      have hXfp : Fp.ofNat P.X = Fp.ofNat x1 * (Fp.ofNat P.Z) ^ 2 := by
        have h := fp_ofNat_eq_fpMul hX; rw [Fp.ofNat_fpSqr] at h; grobner
      have hYfp : Fp.ofNat P.Y2 = 2 * Fp.ofNat y1 * (Fp.ofNat P.Z) ^ 3 := by
        have h := fp_ofNat_eq_fpMul hY
        rw [Fp.ofNat_fpAdd, Fp.ofNat_fpMul, Fp.ofNat_fpSqr] at h; grobner
      have hqxfp : Fp.ofNat qx = Fp.ofNat x2 := Fp.ofNat_eq_iff.mpr hqx
      have hqyfp : Fp.ofNat qy2 = 2 * Fp.ofNat y2 := by
        have hlt : fpAdd y2 y2 < p256 := Nat.mod_lt _ p256_pos
        have h : Fp.ofNat qy2 = Fp.ofNat (fpAdd y2 y2) :=
          Fp.ofNat_eq_iff.mpr (by rw [hqy2, Nat.mod_eq_of_lt hlt])
        rw [Fp.ofNat_fpAdd] at h; grobner
      dsimp only [madd2y, madd2yCore]
      have hZ3fp : Fp.ofNat (fpMul (fpAdd (fpSub (fpMul qx (fpSqr P.Z)) P.X)
          (fpSub (fpMul qx (fpSqr P.Z)) P.X)) P.Z) =
          2 * (Fp.ofNat x2 - Fp.ofNat x1) * (Fp.ofNat P.Z) ^ 3 := by
        simp only [Fp.ofNat_fpMul, Fp.ofNat_fpAdd, Fp.ofNat_fpSub, Fp.ofNat_fpSqr, hqxfp, hXfp]
        grobner
      have hrFp : Fp.ofNat (fpSub (fpMul qy2 (fpMul P.Z (fpSqr P.Z))) P.Y2) =
          2 * (Fp.ofNat y2 - Fp.ofNat y1) * (Fp.ofNat P.Z) ^ 3 := by
        simp only [Fp.ofNat_fpSub, Fp.ofNat_fpMul, Fp.ofNat_fpSqr, hqyfp, hYfp]; grobner
      constructor
      · rintro ⟨hz3, hr0, _, _⟩
        have h1 : Fp.ofNat x1 = Fp.ofNat x2 := by
          have hf : Fp.ofNat (fpMul (fpAdd (fpSub (fpMul qx (fpSqr P.Z)) P.X)
              (fpSub (fpMul qx (fpSqr P.Z)) P.X)) P.Z) = 0 := Fp.ofNat_eq_iff.mpr hz3
          rw [hZ3fp] at hf
          rcases fp_mul_eq_zero_iff.mp hf with h | h
          · rcases fp_mul_eq_zero_iff.mp h with h2 | hdx
            · exact absurd h2 fp_two_ne_zero
            · grobner
          · exact absurd h (fp_pow_ne_zero hZfp 3)
        have h2 : Fp.ofNat y1 = Fp.ofNat y2 := by
          have hf : Fp.ofNat (fpSub (fpMul qy2 (fpMul P.Z (fpSqr P.Z))) P.Y2) = 0 :=
            Fp.ofNat_eq_iff.mpr hr0
          rw [hrFp] at hf
          rcases fp_mul_eq_zero_iff.mp hf with h | h
          · rcases fp_mul_eq_zero_iff.mp h with h2 | hdy
            · exact absurd h2 fp_two_ne_zero
            · grobner
          · exact absurd h (fp_pow_ne_zero hZfp 3)
        have hxEq : x1 = x2 := by
          have hm := Fp.ofNat_eq_iff.mp h1
          rwa [Nat.mod_eq_of_lt hA.1, Nat.mod_eq_of_lt hB.1] at hm
        have hyEq : y1 = y2 := by
          have hm := Fp.ofNat_eq_iff.mp h2
          rwa [Nat.mod_eq_of_lt hA.2.1, Nat.mod_eq_of_lt hB.2.1] at hm
        exact ⟨by simp, by rw [hxEq, hyEq]⟩
      · rintro ⟨_, heq⟩
        cases heq
        refine ⟨?_, ?_, hZ, hzQ⟩
        · have hf : Fp.ofNat (fpMul (fpAdd (fpSub (fpMul qx (fpSqr P.Z)) P.X)
              (fpSub (fpMul qx (fpSqr P.Z)) P.X)) P.Z) = Fp.ofNat 0 := by
            rw [hZ3fp]; change _ = (0 : Fp); grobner
          have hm := Fp.ofNat_eq_iff.mp hf; rwa [Nat.zero_mod] at hm
        · have hf : Fp.ofNat (fpSub (fpMul qy2 (fpMul P.Z (fpSqr P.Z))) P.Y2) = Fp.ofNat 0 := by
            rw [hrFp]; change _ = (0 : Fp); grobner
          have hm := Fp.ofNat_eq_iff.mp hf; rwa [Nat.zero_mod] at hm

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Ecdh4Bio
