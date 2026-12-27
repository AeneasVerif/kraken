/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Verify1Bio.VerifyMath
import LeanQbe.T.Logic.LimbGrind

/-!
# Shamir Joye-Yen NAF, Jacobian↔Affine, `.Lmont_red8_lazy`, & `ecdsaP256VerifyFixed` Bridge
(`P256.Verify1Bio.VerifySpecMath`)

Pure mathematical bridge (`<= std3`, zero Kraken imports):
1. `affNMul` / `affZMul` Abelian group homomorphism lemmas on NIST P-256.
2. `jacToAff` homomorphism for `jacDouble`, `jacAdd`, `ecdsaJacScalarMul`, and Montgomery
   firmware Jacobian operations (`prog_dbl`, `prog_add_p1`/`prog_add_p2`, `prog_cmpx`).
3. Joye-Yen bitwise NAF identity `∑_{i=0}^{256} nafBit(u,i)·2^i = u` and 257-step Shamir's
   trick exact equivalence to `u₁·G + u₂·Q`.
4. Exact 8-limb Montgomery reduction theorem for `FE_MUL_COMPACT` (`.Lmont_red8_lazy`).
5. Bit-for-bit equivalence between 40-word LE `(s, r, z, Qx, Qy)` verification and
   `BoringSsl.Ref.ecdsaP256VerifyFixed`.
-/

set_option autoImplicit false
set_option exponentiation.threshold 600
set_option maxRecDepth 4096

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Verify1Bio

open LeanQbe.T.Examples.FiatCrypto.P256.P256AddSubMath
open LeanQbe.T.Examples.FiatCrypto.P256Ecc
open LeanQbe.T.Examples.BoringSsl.Ref
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256
open LeanQbe.T.LimbGrind

@[expose] public section

/-! ## 1. `affNMul` & `affZMul` Scalar Multiplication Laws on NIST P-256 -/

/-- Natural-number scalar multiplication `n · P` on affine NIST P-256. -/
def affNMul : Nat → AffPt → AffPt
  | 0, _ => .inf
  | n + 1, P => affAdd (affNMul n P) P

/-- Integer scalar multiplication `z · P` on affine NIST P-256. -/
def affZMul (z : Int) (P : AffPt) : AffPt :=
  match z with
  | .ofNat n => affNMul n P
  | .negSucc n => affNeg (affNMul (n + 1) P)

theorem affAdd_inf_left (P : AffPt) : affAdd .inf P = P := rfl
theorem affAdd_inf_r (P : AffPt) : affAdd P .inf = P := by cases P <;> rfl

theorem affNMul_onCurve {P : AffPt} (hP : P.onCurve) : ∀ n, (affNMul n P).onCurve
  | 0 => trivial
  | n + 1 => affAdd_onCurve (affNMul_onCurve hP n) hP

theorem affZMul_onCurve {P : AffPt} (hP : P.onCurve) (z : Int) : (affZMul z P).onCurve := by
  cases z with
  | ofNat n => exact affNMul_onCurve hP n
  | negSucc n => exact affNeg_onCurve (affNMul_onCurve hP (n + 1))

theorem affNMul_add {P : AffPt} (hP : P.onCurve) (m n : Nat) :
    affNMul (m + n) P = affAdd (affNMul m P) (affNMul n P) := by
  induction n with
  | zero => simp [affNMul, affAdd_inf_r]
  | succ k ih =>
    rw [Nat.add_succ, affNMul, ih, affNMul,
      affAdd_assoc (affNMul_onCurve hP m) (affNMul_onCurve hP k) hP]

theorem affNMul_two_mul {P : AffPt} (hP : P.onCurve) (n : Nat) :
    affNMul (2 * n) P = affAdd (affNMul n P) (affNMul n P) := by
  rw [Nat.two_mul, affNMul_add hP n n]

theorem affZMul_neg {P : AffPt} (hP : P.onCurve) (z : Int) :
    affZMul (-z) P = affNeg (affZMul z P) := by
  cases z with
  | ofNat n => cases n <;> rfl
  | negSucc n =>
    change affNMul (n + 1) P = affNeg (affNeg (affNMul (n + 1) P))
    exact (affNeg_affNeg (affNMul_onCurve hP (n + 1))).symm

theorem affZMul_add_one {P : AffPt} (hP : P.onCurve) (z : Int) :
    affZMul (z + 1) P = affAdd (affZMul z P) P := by
  cases z with
  | ofNat n => rfl
  | negSucc n =>
    cases n with
    | zero =>
      change AffPt.inf = affAdd (affNeg (affAdd .inf P)) P
      rw [affAdd_inf_left, affAdd_comm (affNeg_onCurve hP) hP, affAdd_neg_right hP]
    | succ k =>
      have hEq : (Int.negSucc (k + 1) + 1 : Int) = Int.negSucc k := by omega
      rw [hEq]
      change affNeg (affNMul (k + 1) P) = affAdd (affNeg (affAdd (affNMul (k + 1) P) P)) P
      rw [affNeg_add (affNMul_onCurve hP (k + 1)) hP]
      have hPP : P = affNeg (affNeg P) := (affNeg_affNeg hP).symm
      conv => rhs; arg 2; rw [hPP]
      exact (affAdd_cancel_right (affNeg_onCurve (affNMul_onCurve hP (k +
        1))) (affNeg_onCurve hP)).symm

theorem affZMul_sub_one {P : AffPt} (hP : P.onCurve) (z : Int) :
    affZMul (z - 1) P = affAdd (affZMul z P) (affNeg P) := by
  have h1 := affZMul_add_one hP (z - 1)
  rw [show z - 1 + 1 = z by omega] at h1
  have h2 := congrArg (fun X => affAdd X (affNeg P)) h1
  rw [affAdd_cancel_right (affZMul_onCurve hP (z - 1)) hP] at h2
  exact h2.symm

theorem affZMul_add {P : AffPt} (hP : P.onCurve) (a b : Int) :
    affZMul (a + b) P = affAdd (affZMul a P) (affZMul b P) := by
  cases b with
  | ofNat n =>
    induction n with
    | zero => simp [affZMul, affNMul, affAdd_inf_r]
    | succ k ih =>
      have hk1 : Int.ofNat (k + 1) = Int.ofNat k + 1 := rfl
      rw [hk1, ← Int.add_assoc, affZMul_add_one hP, ih, affZMul_add_one hP,
        affAdd_assoc (affZMul_onCurve hP a) (affZMul_onCurve hP (Int.ofNat k)) hP]
  | negSucc n =>
    induction n with
    | zero =>
      change affZMul (a + (-1)) P = affAdd (affZMul a P) (affNeg (affAdd .inf P))
      rw [affAdd_inf_left, show a + (-1) = a - 1 by omega]
      exact affZMul_sub_one hP a
    | succ k ih =>
      rw [show a + Int.negSucc (k + 1) = (a + Int.negSucc k) - 1 by omega, affZMul_sub_one hP, ih,
        show Int.negSucc (k + 1) = Int.negSucc k - 1 by omega, affZMul_sub_one hP,
        affAdd_assoc (affZMul_onCurve hP a) (affZMul_onCurve hP (Int.negSucc k)) (affNeg_onCurve
          hP)]

theorem affZMul_two_mul {P : AffPt} (hP : P.onCurve) (z : Int) :
    affZMul (2 * z) P = affAdd (affZMul z P) (affZMul z P) := by
  rw [show 2 * z = z + z by omega, affZMul_add hP z z]

/-! ## 2. Jacobian ↔ Affine Homomorphism (`jacToAff`, `jacDouble`, `jacAdd`, `ecdsaJacScalarMul`) -/

/-- Canonical affine projection of a standard-domain Jacobian point `P = (X, Y, Z)`. -/
def jacToAff (P : JacPt) : AffPt :=
  if P.Z % p256 = 0 then .inf else .pt (jacToAffPair P).1 (jacToAffPair P).2

theorem fpInv_one_eq : fpInv 1 = 1 :=
  (fpInvChain_eq_fpInv 1).symm.trans (by decide : fpInvChain 1 = 1)

theorem toFp_eq_zero_iff {a : Nat} : toFp a = 0 ↔ a % p256 = 0 :=
  ⟨fun h => congrArg Fin.val h, fun h => Fin.ext h⟩

theorem jacToAff_eq_pair {P : JacPt} (hZ : P.Z % p256 ≠ 0) :
    jacToAff P = .pt (fpMul P.X (fpSqr (fpInv P.Z)))
      (fpMul P.Y (fpMul (fpSqr (fpInv P.Z)) (fpInv P.Z))) := by
  unfold jacToAff
  simp only [hZ, ↓reduceIte, jacToAffPair_eq_fpInv]

theorem jacToAff_ofAff {x y : Nat} (hx : x < p256) (hy : y < p256)
    (hcur : (AffPt.pt x y).onCurve) :
    jacToAff (ecdsaJacOfAff x y) = .pt x y := by
  have hy0 : y % p256 ≠ 0 := onCurve_y_ne_zero hcur
  have h1ne : (1 : Nat) % p256 ≠ 0 := by decide
  have hnot00 : ¬(x % p256 = 0 ∧ y % p256 = 0) := fun ⟨_, h⟩ => hy0 h
  have heq : ecdsaJacOfAff x y = ⟨x, y, 1⟩ := by
    unfold ecdsaJacOfAff
    simp only [Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy]
    rw [ite_eq_right (fun ⟨_, h⟩ => hy0 (by rw [h]; rfl))]
  rw [heq, jacToAff_eq_pair h1ne, fpInv_one_eq]
  simp only [fpSqr, fpMul, Nat.mul_one, show (1 : Nat) % p256 = 1 by decide,
    Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy]

private theorem jac_onCurve_fin (X Y Z zi b : Fin p256)
    (hzi : zi * Z = 1) (hcur : Y ^ 2 = X ^ 3 - 3 * X * Z ^ 4 + b * Z ^ 6) :
    (Y * zi ^ 3) ^ 2 = (X * zi ^ 2) ^ 3 - 3 * (X * zi ^ 2) + b := by
  grobner

theorem jacToAff_onCurve {P : JacPt} (hP : P.onCurve) : (jacToAff P).onCurve := by
  unfold jacToAff
  by_cases hZ : P.Z % p256 = 0
  · simp [hZ, AffPt.onCurve]
  · simp only [hZ, ↓reduceIte]
    have hZ0 : P.Z ≠ 0 := fun h => hZ (by simp [h])
    have hEq := hP.2.resolve_left hZ0
    rw [jacToAffPair_eq_fpInv]
    refine ⟨fpMul_lt _ _, fpMul_lt _ _, ?_⟩
    let zi := fpInv P.Z
    have hziF : toFp zi * toFp P.Z = 1 := by
      have h1 : toFp (fpMul zi P.Z) = toFp 1 := congrArg toFp (fpInv_mul_eq_one hZ)
      rwa [toFp_mul] at h1
    have haF : toFp a256 = -3 := by apply Fin.ext; unfold a256 toFp; decide
    have hcurF : toFp P.Y ^ 2 = toFp P.X ^ 3 - 3 * toFp P.X * toFp P.Z ^ 4 +
        toFp b256 * toFp P.Z ^ 6 := by
      have h1 := congrArg toFp hEq
      simp only [toFp_sqr, toFp_add, toFp_mul, haF] at h1
      have hR : ∀ X Y Z b : Fin p256,
          Y ^ 2 = X ^ 2 * X + -3 * (X * (Z ^ 2) ^ 2) + b * ((Z ^ 2) ^ 2 * Z ^ 2) →
          Y ^ 2 = X ^ 3 - 3 * X * Z ^ 4 + b * Z ^ 6 := fun _ _ _ _ hh => by grobner
      exact hR _ _ _ _ h1
    have haffF := jac_onCurve_fin (toFp P.X) (toFp P.Y) (toFp P.Z) (toFp zi) (toFp b256)
      hziF hcurF
    have hFin : toFp (fpSqr (fpMul P.Y (fpMul (fpSqr zi) zi))) =
        toFp (fpAdd (fpAdd (fpMul (fpSqr (fpMul P.X (fpSqr zi))) (fpMul P.X (fpSqr zi)))
          (fpMul a256 (fpMul P.X (fpSqr zi)))) b256) := by
      simp only [toFp_sqr, toFp_add, toFp_mul, haF]
      have hS : ∀ X Y zi b : Fin p256,
          (Y * zi ^ 3) ^ 2 = (X * zi ^ 2) ^ 3 - 3 * (X * zi ^ 2) + b →
          (Y * (zi ^ 2 * zi)) ^ 2 =
            (X * zi ^ 2) ^ 2 * (X * zi ^ 2) + -3 * (X * zi ^ 2) + b := fun _ _ _ _ hh => by grobner
      exact hS _ _ _ _ haffF
    have hv := congrArg Fin.val hFin
    rwa [toFp_val_of_lt (fpSqr_lt _), toFp_val_of_lt (fpAdd_lt _ _)] at hv

private theorem jacDbl_alg_fin (X Y Z zi lam : Fin p256)
    (hzi : zi * Z = 1) (hlam : 2 * (Y * zi ^ 3) * lam = 3 * (X * zi ^ 2) ^ 2 - 3) :
    let x1 := X * zi ^ 2; let y1 := Y * zi ^ 3
    let x3 := lam ^ 2 - 2 * x1; let y3 := lam * (x1 - x3) - y1
    let S := 4 * X * Y ^ 2; let M := 3 * (X - Z ^ 2) * (X + Z ^ 2)
    let X3 := M ^ 2 - 2 * S; let Y3 := M * (S - X3) - 8 * Y ^ 4; let Z3 := 2 * Y * Z
    Z3 = 2 * y1 * Z ^ 4 ∧ X3 = x3 * Z3 ^ 2 ∧ Y3 = y3 * Z3 ^ 3 := by
  dsimp only
  refine ⟨by grobner, by grobner, by grobner⟩

theorem jacDouble_toAff {P : JacPt} (hP : P.onCurve) :
    jacToAff (jacDouble P) = affAdd (jacToAff P) (jacToAff P) := by
  by_cases hZ : P.Z % p256 = 0
  · have hZ' : (jacDouble P).Z = 0 := jacDouble_inf hZ
    simp [jacToAff, hZ, hZ', affAdd]
  · have hAffC := jacToAff_onCurve hP
    rw [jacToAff_eq_pair hZ] at hAffC ⊢
    let x1 := fpMul P.X (fpSqr (fpInv P.Z))
    let y1 := fpMul P.Y (fpMul (fpSqr (fpInv P.Z)) (fpInv P.Z))
    let lam := affSlope x1 y1 x1 y1
    have hlam := (affSlope_fin hAffC hAffC (fun _ => rfl)).2
    have hlam' : 2 * toFp y1 * toFp lam = 3 * toFp x1 ^ 2 - 3 := by
      have hs : ∀ x y l : Fin p256,
          l * (2 * y + (x - x) * l) = x ^ 2 + x * x + x ^ 2 - 3 → 2 * y * l = 3 * x ^ 2 - 3 :=
        fun _ _ _ hh => by grobner
      exact hs _ _ _ hlam
    let zi := fpInv P.Z
    have hziF : toFp zi * toFp P.Z = 1 := by
      have h1 : toFp (fpMul zi P.Z) = toFp 1 := congrArg toFp (fpInv_mul_eq_one hZ)
      rwa [toFp_mul] at h1
    have hx1F : toFp x1 = toFp P.X * toFp zi ^ 2 := by simp [x1, zi, toFp_mul, toFp_sqr]
    have hy1F : toFp y1 = toFp P.Y * toFp zi ^ 3 := by
      simp only [y1, zi, toFp_mul, toFp_sqr]
      have hs : ∀ a b : Fin p256, a * (b ^ 2 * b) = a * b ^ 3 := fun _ _ => by grobner
      exact hs _ _
    rw [hx1F, hy1F] at hlam'
    obtain ⟨hZ3A, hX3A, hY3A⟩ :=
      jacDbl_alg_fin (toFp P.X) (toFp P.Y) (toFp P.Z) (toFp zi) (toFp lam)
      hziF hlam'
    have hDblF : toFp (jacDouble P).Z = 2 * toFp P.Y * toFp P.Z ∧
        toFp (jacDouble P).X = (3 * (toFp P.X - toFp P.Z ^ 2) * (toFp P.X + toFp P.Z ^ 2)) ^ 2 -
          2 * (4 * toFp P.X * toFp P.Y ^ 2) ∧
        toFp (jacDouble P).Y = (3 * (toFp P.X - toFp P.Z ^ 2) * (toFp P.X + toFp P.Z ^ 2)) *
          (4 * toFp P.X * toFp P.Y ^ 2 - toFp (jacDouble P).X) - 8 * toFp P.Y ^ 4 := by
      unfold jacDouble
      simp only [toFp_add, toFp_sub, toFp_mul, toFp_sqr]
      refine ⟨by grobner, by grobner, by grobner⟩
    have hZ3_ne : (jacDouble P).Z % p256 ≠ 0 := by
      intro h0
      have hF0 : toFp (jacDouble P).Z = 0 := toFp_eq_zero_iff.mpr h0
      rw [hDblF.1, hZ3A, ← hy1F] at hF0
      have hmul : (2 * toFp y1) * toFp P.Z ^ 4 = 0 := by
        have : 2 * toFp y1 * toFp P.Z ^ 4 = (2 * toFp y1) * toFp P.Z ^ 4 := by grobner
        rw [← this]; exact hF0
      have hPz_ne : toFp P.Z ≠ 0 := fun hz => hZ (toFp_eq_zero_iff.mp hz)
      have h2y_ne : 2 * toFp y1 ≠ 0 := fun h2y => by
        have hv := congrArg Fin.val h2y
        have h2y' : (2 * y1) % p256 = 0 := by
          have : (2 * toFp y1 : Fin p256).val = (2 * y1) % p256 := by
            change ((2 % p256) * (y1 % p256)) % p256 = (2 * y1) % p256; rw [← Nat.mul_mod]
          rwa [← this]
        rcases p256_mul_eq_zero_iff.mp h2y' with h20 | hy0
        · exact absurd h20 (by decide)
        · exact onCurve_y_ne_zero hAffC hy0
      have hZ4 : toFp P.Z ^ 4 = 0 := fp_mul_cancel h2y_ne (by rw [hmul]; grobner)
      have h1 : (toFp zi ^ 4) * (toFp P.Z ^ 4) = 1 := by
        have hs : ∀ a b : Fin p256, a * b = 1 → a ^ 4 * b ^ 4 = 1 := fun _ _ hh => by grobner
        exact hs _ _ hziF
      rw [hZ4] at h1
      have : (0 : Fin p256) = 1 := by
        have h0' : (toFp zi ^ 4 : Fin p256) * 0 = 0 := by grobner
        exact h0'.symm.trans h1
      exact absurd (congrArg Fin.val this) (by decide)
    rw [jacToAff_eq_pair hZ3_ne]
    simp only [affAdd, ne_eq, not_true_eq_false, and_false, ↓reduceIte, AffPt.pt.injEq]
    let z3i := fpInv (jacDouble P).Z
    have hz3iF : toFp z3i * toFp (jacDouble P).Z = 1 := by
      have h1 : toFp (fpMul z3i (jacDouble P).Z) = toFp 1 := congrArg toFp (fpInv_mul_eq_one hZ3_ne)
      rwa [toFp_mul] at h1
    have hX3E : toFp (jacDouble P).X = (toFp lam ^ 2 - 2 * toFp x1) * toFp (jacDouble P).Z ^ 2 := by
      rw [← hDblF.1, ← hDblF.2.1, ← hx1F] at hX3A; exact hX3A
    have hY3E : toFp (jacDouble P).Y =
        (toFp lam * (toFp x1 - (toFp lam ^ 2 - 2 * toFp x1)) - toFp y1) *
          toFp (jacDouble P).Z ^ 3 := by
      rw [← hDblF.1, ← hDblF.2.1, ← hDblF.2.2, ← hx1F, ← hy1F] at hY3A; exact hY3A
    constructor
    · have hXFin : toFp (fpMul (jacDouble P).X (fpSqr z3i)) =
          toFp (fpSub (fpSqr lam) (fpAdd x1 x1)) := by
        simp only [toFp_mul, toFp_sqr, toFp_sub, toFp_add]
        have hs : ∀ X Z zi l x : Fin p256, zi * Z = 1 → X = (l ^ 2 - 2 * x) * Z ^ 2 →
            X * zi ^ 2 = l ^ 2 - (x + x) := fun _ _ _ _ _ h1 h2 => by grobner
        exact hs _ _ _ _ _ hz3iF hX3E
      have hv := congrArg Fin.val hXFin
      rwa [toFp_val_of_lt (fpMul_lt _ _), toFp_val_of_lt (fpSub_lt _ _)] at hv
    · have hYFin : toFp (fpMul (jacDouble P).Y (fpMul (fpSqr z3i) z3i)) =
          toFp (fpSub (fpMul lam (fpSub x1 (fpSub (fpSqr lam) (fpAdd x1 x1)))) y1) := by
        simp only [toFp_mul, toFp_sqr, toFp_sub, toFp_add]
        have hs : ∀ Y Z zi l x y : Fin p256, zi * Z = 1 →
            Y = (l * (x - (l ^ 2 - 2 * x)) - y) * Z ^ 3 →
            Y * (zi ^ 2 * zi) = l * (x - (l ^ 2 - (x + x))) - y :=
          fun _ _ _ _ _ _ h1 h2 => by grobner
        exact hs _ _ _ _ _ _ hz3iF hY3E
      have hv := congrArg Fin.val hYFin
      rwa [toFp_val_of_lt (fpMul_lt _ _), toFp_val_of_lt (fpSub_lt _ _)] at hv

private theorem jacAddCore_alg_fin (X1 Y1 Z1 z1i X2 Y2 Z2 z2i lam : Fin p256)
    (hz1 : z1i * Z1 = 1) (hz2 : z2i * Z2 = 1)
    (hlam : (X2 * z2i ^ 2 - X1 * z1i ^ 2) * lam = Y2 * z2i ^ 3 - Y1 * z1i ^ 3) :
    let x1 := X1 * z1i ^ 2; let y1 := Y1 * z1i ^ 3
    let x2 := X2 * z2i ^ 2; let y2 := Y2 * z2i ^ 3
    let U1 := X1 * Z2 ^ 2; let U2 := X2 * Z1 ^ 2
    let S1 := Y1 * Z2 ^ 3; let S2 := Y2 * Z1 ^ 3
    let H := U2 - U1; let R := S2 - S1
    let X3 := R ^ 2 - H ^ 3 - 2 * U1 * H ^ 2
    let Y3 := R * (U1 * H ^ 2 - X3) - S1 * H ^ 3
    let Z3 := Z1 * Z2 * H
    let x3 := lam ^ 2 - x1 - x2; let y3 := lam * (x1 - x3) - y1
    H = (x2 - x1) * Z1 ^ 2 * Z2 ^ 2 ∧
    R = (y2 - y1) * Z1 ^ 3 * Z2 ^ 3 ∧
    Z3 = (x2 - x1) * Z1 ^ 3 * Z2 ^ 3 ∧
    X3 = x3 * Z3 ^ 2 ∧ Y3 = y3 * Z3 ^ 3 := by
  dsimp only
  refine ⟨by grobner, by grobner, by grobner, by grobner, by grobner⟩

private theorem fp_cube_inv_prod (a b c d : Fin p256) (h1 : a * b = 1) (h2 : c * d = 1) :
    (a ^ 3 * c ^ 3) * (b ^ 3 * d ^ 3) = 1 := by grobner
private theorem fp_cancel_inv_eq (dx M Mi : Fin p256) (h1 : dx * M = 0) (h2 : Mi * M = 1) :
    dx = 0 := by grobner
private theorem fp_cancel_inv_eq2 (dx A B Mi : Fin p256) (h1 : dx * A * B = 0)
    (h2 : Mi * (A * B) = 1) : dx = 0 := by grobner
private theorem fp_eq_of_sub0 (a b : Fin p256) (h : b - a = 0) : a = b := by grobner
private theorem fp_lin_sub_s (y1 y2 d l : Fin p256) (h : y2 = y1 + d * l) :
    d * l = y2 - y1 := by grobner
private theorem fp_x_unscale (X Z zi l a b : Fin p256) (h1 : zi * Z = 1)
    (h2 : X = (l ^ 2 - a - b) * Z ^ 2) : X * zi ^ 2 = l ^ 2 - (a + b) := by grobner
private theorem fp_y_unscale (Y Z zi l a b y : Fin p256) (h1 : zi * Z = 1)
    (h2 : Y = (l * (a - (l ^ 2 - a - b)) - y) * Z ^ 3) :
    Y * (zi ^ 2 * zi) = l * (a - (l ^ 2 - (a + b))) - y := by grobner
private theorem fp_mul_zero_eq (a b : Fin p256) (h : a = 0) : b * a = 0 := by rw [h]; grobner
private theorem fp_mul_assoc_zero (a b c : Fin p256) (h : a * b * c = 0) :
    a * (b * c) = 0 := by grobner

theorem jacAdd_toAff {P Q : JacPt} (hP : P.onCurve) (hQ : Q.onCurve) :
    jacToAff (jacAdd P Q) = affAdd (jacToAff P) (jacToAff Q) := by
  by_cases hPZ : P.Z % p256 = 0
  · have h1 : jacAdd P Q = ⟨Q.X % p256, Q.Y % p256, Q.Z % p256⟩ := by unfold jacAdd; simp [hPZ]
    rw [h1]
    simp only [jacToAff, hPZ, ↓reduceIte, affAdd_inf_left, Nat.mod_mod]
    by_cases hQZ : Q.Z % p256 = 0
    · simp [hQZ]
    · simp only [hQZ, ↓reduceIte, jacToAffPair_eq_fpInv, AffPt.pt.injEq]
      have hmi : fpInv (Q.Z % p256) = fpInv Q.Z := (Nat.pow_mod Q.Z (p256 - 2) p256).symm
      rw [hmi]
      simp [fpMul]
  · by_cases hQZ : Q.Z % p256 = 0
    · have h1 : jacAdd P Q = ⟨P.X % p256, P.Y % p256, P.Z % p256⟩ := by
        unfold jacAdd; simp [hPZ, hQZ]
      rw [h1]
      simp only [jacToAff, hPZ, hQZ, ↓reduceIte, affAdd_inf_r, Nat.mod_mod]
      simp only [jacToAffPair_eq_fpInv, AffPt.pt.injEq]
      have hmi : fpInv (P.Z % p256) = fpInv P.Z := (Nat.pow_mod P.Z (p256 - 2) p256).symm
      rw [hmi]
      simp [fpMul]
    · have hPc := jacToAff_onCurve hP
      have hQc := jacToAff_onCurve hQ
      rw [jacToAff_eq_pair hPZ] at hPc
      rw [jacToAff_eq_pair hQZ] at hQc
      let z1i := fpInv P.Z
      let z2i := fpInv Q.Z
      let x1 := fpMul P.X (fpSqr z1i)
      let y1 := fpMul P.Y (fpMul (fpSqr z1i) z1i)
      let x2 := fpMul Q.X (fpSqr z2i)
      let y2 := fpMul Q.Y (fpMul (fpSqr z2i) z2i)
      have hz1F : toFp z1i * toFp P.Z = 1 := by
        have h := congrArg toFp (fpInv_mul_eq_one hPZ); rwa [toFp_mul] at h
      have hz2F : toFp z2i * toFp Q.Z = 1 := by
        have h := congrArg toFp (fpInv_mul_eq_one hQZ); rwa [toFp_mul] at h
      have hx1F : toFp x1 = toFp P.X * toFp z1i ^ 2 := by simp [x1, toFp_mul, toFp_sqr]
      have hy1F : toFp y1 = toFp P.Y * toFp z1i ^ 3 := by
        simp only [y1, toFp_mul, toFp_sqr]
        have hs : ∀ a b : Fin p256, a * (b ^ 2 * b) = a * b ^ 3 := fun _ _ => by grobner
        exact hs _ _
      have hx2F : toFp x2 = toFp Q.X * toFp z2i ^ 2 := by simp [x2, toFp_mul, toFp_sqr]
      have hy2F : toFp y2 = toFp Q.Y * toFp z2i ^ 3 := by
        simp only [y2, toFp_mul, toFp_sqr]
        have hs : ∀ a b : Fin p256, a * (b ^ 2 * b) = a * b ^ 3 := fun _ _ => by grobner
        exact hs _ _
      have hCoreF :
          let U1 := toFp P.X * toFp Q.Z ^ 2; let U2 := toFp Q.X * toFp P.Z ^ 2
          let S1 := toFp P.Y * toFp Q.Z ^ 3; let S2 := toFp Q.Y * toFp P.Z ^ 3
          let H := U2 - U1; let R := S2 - S1
          toFp (jacAddCore P Q).2.1 = H ∧
          toFp (jacAddCore P Q).2.2 = R ∧
          toFp (jacAddCore P Q).1.Z = toFp P.Z * toFp Q.Z * H ∧
          toFp (jacAddCore P Q).1.X = R ^ 2 - H ^ 3 - 2 * U1 * H ^ 2 ∧
          toFp (jacAddCore P Q).1.Y = R * (U1 * H ^ 2 - toFp (jacAddCore P Q).1.X) - S1 * H ^ 3 :=
            by
        unfold jacAddCore
        simp only [toFp_sub, toFp_mul, toFp_sqr]
        refine ⟨by grobner, by grobner, by grobner, by grobner, by grobner⟩
      have hH0_iff : (jacAddCore P Q).2.1 = 0 ↔ x1 = x2 := by
        have hF : toFp (jacAddCore P Q).2.1 = (toFp x2 - toFp x1) * toFp P.Z ^ 2 * toFp Q.Z ^ 2 :=
          by
          rw [hCoreF.1, hx1F, hx2F]
          have hs : ∀ X1 Z1 z1i X2 Z2 z2i : Fin p256, z1i * Z1 = 1 → z2i * Z2 = 1 →
              X2 * Z1 ^ 2 - X1 * Z2 ^ 2 = (X2 * z2i ^ 2 - X1 * z1i ^ 2) * Z1 ^ 2 * Z2 ^ 2 :=
            fun _ _ _ _ _ _ h1 h2 => by grobner
          exact hs _ _ _ _ _ _ hz1F hz2F
        have hHlt : (jacAddCore P Q).2.1 < p256 := fpSub_lt _ _
        constructor
        · intro hH0
          have h0 : (toFp x2 - toFp x1) * (toFp P.Z ^ 2 * toFp Q.Z ^ 2) = 0 := by
            have h1 : toFp (jacAddCore P Q).2.1 = 0 := by rw [hH0]; rfl
            rw [hF] at h1
            have hs : ∀ a b c : Fin p256, a * b * c = 0 → a * (b * c) = 0 := fun _ _ _ hh =>
              by grobner
            exact hs _ _ _ h1
          have hinv : (toFp z1i ^ 2 * toFp z2i ^ 2) * (toFp P.Z ^ 2 * toFp Q.Z ^ 2) = 1 := by
            have hs : ∀ a b c d : Fin p256, a * b = 1 → c * d = 1 →
                (a ^ 2 * c ^ 2) * (b ^ 2 * d ^ 2) = 1 := fun _ _ _ _ h1 h2 => by grobner
            exact hs _ _ _ _ hz1F hz2F
          have hdx : toFp x2 - toFp x1 = 0 := by
            have hs : ∀ dx M Mi : Fin p256, dx * M = 0 → Mi * M = 1 → dx = 0 :=
              fun _ _ _ h1 h2 => by grobner
            exact hs _ _ _ h0 hinv
          have hv := congrArg Fin.val (by
            have hs : ∀ a b : Fin p256, b - a = 0 → a = b := fun _ _ hh => by grobner
            exact hs _ _ hdx)
          rwa [toFp_val_of_lt (fpMul_lt _ _), toFp_val_of_lt (fpMul_lt _ _)] at hv
        · intro hxEq
          have h0 : toFp (jacAddCore P Q).2.1 = 0 := by
            rw [hF, hxEq]; grobner
          have hv := congrArg Fin.val h0
          rwa [toFp_val_of_lt hHlt] at hv
      have hR0_iff : (jacAddCore P Q).2.2 = 0 ↔ y1 = y2 := by
        have hF : toFp (jacAddCore P Q).2.2 = (toFp y2 - toFp y1) * toFp P.Z ^ 3 * toFp Q.Z ^ 3 :=
          by
          rw [hCoreF.2.1, hy1F, hy2F]
          have hs : ∀ Y1 Z1 z1i Y2 Z2 z2i : Fin p256, z1i * Z1 = 1 → z2i * Z2 = 1 →
              Y2 * Z1 ^ 3 - Y1 * Z2 ^ 3 = (Y2 * z2i ^ 3 - Y1 * z1i ^ 3) * Z1 ^ 3 * Z2 ^ 3 :=
            fun _ _ _ _ _ _ h1 h2 => by grobner
          exact hs _ _ _ _ _ _ hz1F hz2F
        have hRlt : (jacAddCore P Q).2.2 < p256 := fpSub_lt _ _
        constructor
        · intro hR0
          have h0 : (toFp y2 - toFp y1) * (toFp P.Z ^ 3 * toFp Q.Z ^ 3) = 0 := by
            have h1 : toFp (jacAddCore P Q).2.2 = 0 := by rw [hR0]; rfl
            rw [hF] at h1
            exact fp_mul_assoc_zero _ _ _ h1
          have hinv := fp_cube_inv_prod (toFp z1i) (toFp P.Z) (toFp z2i) (toFp Q.Z) hz1F hz2F
          have hdy := fp_cancel_inv_eq _ _ _ h0 hinv
          have hv := congrArg Fin.val (fp_eq_of_sub0 _ _ hdy)
          rwa [toFp_val_of_lt (fpMul_lt _ _), toFp_val_of_lt (fpMul_lt _ _)] at hv
        · intro hyEq
          have h0 : toFp (jacAddCore P Q).2.2 = 0 := by
            rw [hF, hyEq]
            have hz : ∀ a b c : Fin p256, (a - a) * b * c = 0 := fun _ _ _ => by grobner
            exact hz _ _ _
          have hv := congrArg Fin.val h0
          rwa [toFp_val_of_lt hRlt] at hv
      have hAddDef : jacAdd P Q =
          if (jacAddCore P Q).2.1 = 0 ∧ (jacAddCore P Q).2.2 = 0 then jacDouble P
          else (jacAddCore P Q).1 := by unfold jacAdd; simp [hPZ, hQZ]
      rw [hAddDef]
      by_cases hx : x1 = x2
      · by_cases hy : y1 = y2
        · have hc : (jacAddCore P Q).2.1 = 0 ∧ (jacAddCore P Q).2.2 = 0 :=
            ⟨hH0_iff.mpr hx, hR0_iff.mpr hy⟩
          simp only [hc, and_self, ↓reduceIte]
          rw [jacDouble_toAff hP, jacToAff_eq_pair hPZ, jacToAff_eq_pair hQZ]
          change affAdd (.pt x1 y1) (.pt x1 y1) = affAdd (.pt x1 y1) (.pt x2 y2)
          rw [hx, hy]
        · have hH0 : (jacAddCore P Q).2.1 = 0 := hH0_iff.mpr hx
          have hRne : (jacAddCore P Q).2.2 ≠ 0 := fun h => hy (hR0_iff.mp h)
          simp only [hRne, and_false, ↓reduceIte]
          have hZ0 : (jacAddCore P Q).1.Z % p256 = 0 := by
            have h1 : toFp (jacAddCore P Q).1.Z = 0 := by
              rw [hCoreF.2.2.1]
              exact fp_mul_zero_eq _ _ (by rw [← hCoreF.1, hH0]; rfl)
            exact toFp_eq_zero_iff.mp h1
          rw [jacToAff_eq_pair hPZ, jacToAff_eq_pair hQZ]
          change jacToAff (jacAddCore P Q).1 = affAdd (.pt x1 y1) (.pt x2 y2)
          simp [jacToAff, hZ0, affAdd, hx, hy]
      · have hHne : (jacAddCore P Q).2.1 ≠ 0 := fun h => hx (hH0_iff.mp h)
        simp only [hHne, false_and, ↓reduceIte]
        let lam := affSlope x1 y1 x2 y2
        have hlam1 := (affSlope_fin hPc hQc (fun h => absurd h hx)).1
        have hlam' : (toFp x2 - toFp x1) * toFp lam = toFp y2 - toFp y1 :=
          fp_lin_sub_s _ _ _ _ hlam1
        rw [hx1F, hy1F, hx2F, hy2F] at hlam'
        obtain ⟨_, _, hZ3A, hX3A, hY3A⟩ := jacAddCore_alg_fin (toFp P.X) (toFp P.Y) (toFp P.Z)
          (toFp z1i) (toFp Q.X) (toFp Q.Y) (toFp Q.Z) (toFp z2i) (toFp lam) hz1F hz2F hlam'
        have hZ3_ne : (jacAddCore P Q).1.Z % p256 ≠ 0 := by
          intro h0
          have hF0 : toFp (jacAddCore P Q).1.Z = 0 := toFp_eq_zero_iff.mpr h0
          rw [hCoreF.2.2.1, hZ3A, ← hx1F, ← hx2F] at hF0
          have hinv := fp_cube_inv_prod (toFp z1i) (toFp P.Z) (toFp z2i) (toFp Q.Z) hz1F hz2F
          have hdx := fp_cancel_inv_eq2 _ _ _ _ hF0 hinv
          have hv := congrArg Fin.val (fp_eq_of_sub0 _ _ hdx)
          rw [toFp_val_of_lt (fpMul_lt _ _), toFp_val_of_lt (fpMul_lt _ _)] at hv
          exact hx hv
        rw [jacToAff_eq_pair hZ3_ne, jacToAff_eq_pair hPZ, jacToAff_eq_pair hQZ]
        change AffPt.pt _ _ = affAdd (.pt x1 y1) (.pt x2 y2)
        simp only [affAdd, hx, false_and, ↓reduceIte, AffPt.pt.injEq]
        let z3i := fpInv (jacAddCore P Q).1.Z
        have hz3iF : toFp z3i * toFp (jacAddCore P Q).1.Z = 1 := by
          have h := congrArg toFp (fpInv_mul_eq_one hZ3_ne); rwa [toFp_mul] at h
        have hX3E : toFp (jacAddCore P Q).1.X =
            (toFp lam ^ 2 - toFp x1 - toFp x2) * toFp (jacAddCore P Q).1.Z ^ 2 := by
          rw [← hCoreF.2.2.1, ← hCoreF.2.2.2.1, ← hx1F, ← hx2F] at hX3A; exact hX3A
        have hY3E : toFp (jacAddCore P Q).1.Y =
            (toFp lam * (toFp x1 - (toFp lam ^ 2 - toFp x1 - toFp x2)) - toFp y1) *
              toFp (jacAddCore P Q).1.Z ^ 3 := by
          rw [← hCoreF.2.2.1, ← hCoreF.2.2.2.1, ← hCoreF.2.2.2.2, ← hx1F, ← hy1F, ← hx2F] at hY3A
          exact hY3A
        constructor
        · have hXFin : toFp (fpMul (jacAddCore P Q).1.X (fpSqr z3i)) =
              toFp (fpSub (fpSqr lam) (fpAdd x1 x2)) := by
            simp only [toFp_mul, toFp_sqr, toFp_sub, toFp_add]
            exact fp_x_unscale _ _ _ _ _ _ hz3iF hX3E
          have hv := congrArg Fin.val hXFin
          rwa [toFp_val_of_lt (fpMul_lt _ _), toFp_val_of_lt (fpSub_lt _ _)] at hv
        · have hYFin : toFp (fpMul (jacAddCore P Q).1.Y (fpMul (fpSqr z3i) z3i)) =
              toFp (fpSub (fpMul lam (fpSub x1 (fpSub (fpSqr lam) (fpAdd x1 x2)))) y1) := by
            simp only [toFp_mul, toFp_sqr, toFp_sub, toFp_add]
            exact fp_y_unscale _ _ _ _ _ _ _ hz3iF hY3E
          have hv := congrArg Fin.val hYFin
          rwa [toFp_val_of_lt (fpMul_lt _ _), toFp_val_of_lt (fpSub_lt _ _)] at hv

theorem jacScalarMulLoop_onCurve (k : Nat) {P : JacPt} (hP : P.onCurve) :
    ∀ bits acc, acc.onCurve → (jacScalarMulLoop k P bits acc).onCurve
  | 0, _, hAcc => hAcc
  | bits + 1, acc, hAcc => by
    unfold jacScalarMulLoop jacScalarStep
    have hD := jacDouble_onCurve hAcc
    have hA := jacAdd_onCurve hD hP
    by_cases hb : (k / 2 ^ bits) % 2 = 0
    · simp only [hb, ↓reduceIte]; exact jacScalarMulLoop_onCurve k hP bits _ hD
    · simp only [hb, ↓reduceIte]; exact jacScalarMulLoop_onCurve k hP bits _ hA

theorem jacScalarMulLoop_toAff (k : Nat) {P : JacPt} (hP : P.onCurve) :
    ∀ bits acc, acc.onCurve →
      jacToAff (jacScalarMulLoop k P bits acc) =
        affAdd (affNMul (2 ^ bits) (jacToAff acc)) (affNMul (k % 2 ^ bits) (jacToAff P))
  | 0, acc, _ => by
    simp [jacScalarMulLoop, Nat.mod_one, affNMul, affAdd_inf_left, affAdd_inf_r]
  | bits + 1, acc, hAcc => by
    have hPc := jacToAff_onCurve hP
    have hAc := jacToAff_onCurve hAcc
    have hD := jacDouble_onCurve hAcc
    have hmodSplit : k % 2 ^ (bits + 1) = (k / 2 ^ bits % 2) * 2 ^ bits + k % 2 ^ bits := by
      have h1 := Nat.mod_mul (x := k) (a := 2 ^ bits) (b := 2)
      rw [Nat.pow_succ, h1, Nat.mul_comm (2 ^ bits), Nat.add_comm]
    have h2pow : ∀ (Q : AffPt), Q.onCurve → ∀ m,
        affNMul (2 ^ (m + 1)) Q = affNMul (2 ^ m) (affAdd Q Q) := by
      intro Q hQ m
      induction m with
      | zero => simp [affNMul, affAdd_inf_left]
      | succ j ih =>
        rw [show 2 ^ (j + 2) = 2 * 2 ^ (j + 1) by rw [Nat.pow_succ, Nat.mul_comm],
          affNMul_two_mul hQ, ih, ← affNMul_two_mul (affAdd_onCurve hQ hQ),
          show 2 * 2 ^ j = 2 ^ (j + 1) by rw [Nat.pow_succ, Nat.mul_comm]]
    have hAddDist : ∀ (A B : AffPt), A.onCurve → B.onCurve → ∀ n,
        affNMul n (affAdd A B) = affAdd (affNMul n A) (affNMul n B) := by
      intro A B hA hB n
      induction n with
      | zero => rfl
      | succ j ih =>
        rw [affNMul, ih, affNMul, affNMul,
          affAdd_assoc (affNMul_onCurve hA j) (affNMul_onCurve hB j) (affAdd_onCurve hA hB),
          ← affAdd_assoc (affNMul_onCurve hB j) hA hB, affAdd_comm (affNMul_onCurve hB j) hA,
          affAdd_assoc hA (affNMul_onCurve hB j) hB,
          ← affAdd_assoc (affNMul_onCurve hA j) hA (affAdd_onCurve (affNMul_onCurve hB j) hB)]
    unfold jacScalarMulLoop jacScalarStep
    by_cases hb : (k / 2 ^ bits) % 2 = 0
    · simp only [hb, ↓reduceIte]
      rw [jacScalarMulLoop_toAff k hP bits _ hD, jacDouble_toAff hAcc, ← h2pow _ hAc bits,
        hmodSplit, hb, Nat.zero_mul, Nat.zero_add]
    · have hb1 : (k / 2 ^ bits) % 2 = 1 := by omega
      simp only [hb, ↓reduceIte]
      rw [jacScalarMulLoop_toAff k hP bits _ (jacAdd_onCurve hD hP),
        jacAdd_toAff hD hP, jacDouble_toAff hAcc,
        hAddDist _ _ (affAdd_onCurve hAc hAc) hPc (2 ^ bits), ← h2pow _ hAc bits,
        affAdd_assoc (affNMul_onCurve hAc _) (affNMul_onCurve hPc _) (affNMul_onCurve hPc _),
        ← affNMul_add hPc, hmodSplit, hb1, Nat.one_mul]

theorem ecdsaJacScalarMul_toAff {k : Nat} (hk : k < 2 ^ 256) {P : JacPt} (hP : P.onCurve) :
    jacToAff (ecdsaJacScalarMul k P) = affNMul k (jacToAff P) := by
  have hInfC : JacPt.inf.onCurve := ⟨⟨by decide, by decide, by decide⟩, Or.inl rfl⟩
  unfold ecdsaJacScalarMul
  rw [jacScalarMulLoop_toAff k hP 256 JacPt.inf hInfC]
  have hZ : jacToAff JacPt.inf = .inf := by simp [jacToAff, JacPt.inf]
  have hN0 : ∀ n, affNMul n .inf = .inf := fun n => by
    induction n with
    | zero => rfl
    | succ k ih => simp [affNMul, ih, affAdd]
  rw [hZ, hN0, affAdd_inf_left, Nat.mod_eq_of_lt hk]

/-! ## 3. Joye-Yen Bitwise NAF & Shamir's Trick Exact Equivalence -/

/-- Joye-Yen bitwise NAF digit at bit position `i` (`0 ≤ i ≤ 256`) matching `make_x3` +
`get_naf_bit` in `p256_verify_1core.S`: `bit(u + u/2, i) - bit(u/2, i) ∈ {-1, 0, +1}`. -/
def joyeYenNafBit (u i : Nat) : Int :=
  (((u + u / 2) / 2 ^ i) % 2 : Nat) - (if i + 1 < 256 then ((u / 2 ^ (i + 1)) % 2 : Nat) else 0)

/-- Signed partial sum `∑_{j=0}^{k-1} joyeYenNafBit(u, j) * 2^j`. -/
def joyeYenNafSum (u : Nat) : Nat → Int
  | 0 => 0
  | k + 1 => joyeYenNafSum u k + joyeYenNafBit u k * (2 ^ k : Nat)

private def binSum (m : Nat) : Nat → Nat
  | 0 => 0
  | k + 1 => binSum m k + ((m / 2 ^ k) % 2) * 2 ^ k

private theorem binSum_eq_mod (m : Nat) : ∀ k, binSum m k = m % 2 ^ k
  | 0 => by simp [binSum, Nat.mod_one]
  | k + 1 => by
    rw [binSum, binSum_eq_mod m k, Nat.pow_succ, Nat.mod_mul, Nat.mul_comm (2 ^ k)]

/-- **Joye-Yen Bitwise NAF Reconstruction (`joyeYenNafSum_257`):**
For every 256-bit scalar `u < 2^256`, `∑_{i=0}^{256} joyeYenNafBit(u, i) * 2^i = u`. -/
theorem joyeYenNafSum_257 {u : Nat} (hu : u < 2 ^ 256) :
    joyeYenNafSum u 257 = (u : Int) := by
  have haux : ∀ k, k ≤ 257 → joyeYenNafSum u k = (binSum (u + u / 2) k : Int) - (binSum (u /
    2) k : Int) := by
    intro k hk
    induction k with
    | zero => rfl
    | succ j ih =>
      rw [joyeYenNafSum, ih (by omega), binSum, binSum]
      have hbit : joyeYenNafBit u j =
          (((u + u / 2) / 2 ^ j) % 2 : Nat) - (((u / 2) / 2 ^ j) % 2 : Nat) := by
        unfold joyeYenNafBit
        have hdiv : (u / 2) / 2 ^ j = u / 2 ^ (j + 1) := by
          rw [Nat.div_div_eq_div_mul, Nat.pow_succ, Nat.mul_comm]
        rw [hdiv]
        by_cases hj : j + 1 < 256
        · simp [hj]
        · simp only [hj, ↓reduceIte]
          have hpow : 2 ^ 256 ≤ 2 ^ (j + 1) := Nat.pow_le_pow_right (by decide) (by omega)
          rw [Nat.div_eq_of_lt (Nat.lt_of_lt_of_le hu hpow)]
      rw [hbit]
      push_cast
      grobner
  rw [haux 257 (Nat.le_refl _), binSum_eq_mod, binSum_eq_mod]
  have h1 : u + u / 2 < 2 ^ 257 := by omega
  have h2 : u / 2 < 2 ^ 257 := by omega
  rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2]
  omega

/-- Pure affine step corresponding to one Shamir's trick iteration (`i` down to `0`). -/
def shamirAffStep (G Q acc : AffPt) (d1 d2 : Int) : AffPt :=
  let acc1 := affAdd acc acc
  let acc2 := if d1 = 0 then acc1 else affAdd acc1 (if d1 < 0 then affNeg G else G)
  if d2 = 0 then acc2 else affAdd acc2 (if d2 < 0 then affNeg Q else Q)

/-- MSB-first 257-iteration Shamir's trick affine loop (`n = 257` processes `i = 256..0`). -/
def shamirAffLoop (u1 u2 : Nat) (G Q : AffPt) : Nat → AffPt → AffPt
  | 0, acc => acc
  | k + 1, acc =>
    shamirAffLoop u1 u2 G Q k
      (shamirAffStep G Q acc (joyeYenNafBit u1 k) (joyeYenNafBit u2 k))

private theorem affAdd_signed_digit (P R : AffPt)
    {d : Int} (hd : d = -1 ∨ d = 0 ∨ d = 1) :
    (if d = 0 then R else affAdd R (if d < 0 then affNeg P else P)) =
      affAdd R (affZMul d P) := by
  rcases hd with rfl | rfl | rfl
  · change affAdd R (affNeg P) = affAdd R (affNeg (affAdd .inf P)); rw [affAdd_inf_left]
  · simp [affZMul, affNMul, affAdd_inf_r]
  · simp [affZMul, affNMul, affAdd_inf_left]

private theorem joyeYenNafBit_mem (u i : Nat) :
    joyeYenNafBit u i = -1 ∨ joyeYenNafBit u i = 0 ∨ joyeYenNafBit u i = 1 := by
  unfold joyeYenNafBit
  have h1 : (u + u / 2) / 2 ^ i % 2 < 2 := Nat.mod_lt _ (by decide)
  have h2 : u / 2 ^ (i + 1) % 2 < 2 := Nat.mod_lt _ (by decide)
  split <;> omega

/-- **Shamir's Trick + Joye-Yen NAF Exactness (`shamirAffLoop_eq`):**
For ANY `u1, u2 < 2^256` and on-curve `G, Q`, the 257-step Shamir NAF loop starting from
`AffPt.inf` computes `affAdd (affNMul u1 G) (affNMul u2 Q)` exactly! -/
theorem shamirAffLoop_eq {u1 u2 : Nat} (hu1 : u1 < 2 ^ 256) (hu2 : u2 < 2 ^ 256)
    {G Q : AffPt} (hG : G.onCurve) (hQ : Q.onCurve) :
    shamirAffLoop u1 u2 G Q 257 .inf = affAdd (affNMul u1 G) (affNMul u2 Q) := by
  have hinv : ∀ k (a1 a2 : Int),
      shamirAffLoop u1 u2 G Q k (affAdd (affZMul a1 G) (affZMul a2 Q)) =
        affAdd (affZMul (a1 * (2 ^ k : Nat) + joyeYenNafSum u1 k) G)
               (affZMul (a2 * (2 ^ k : Nat) + joyeYenNafSum u2 k) Q) := by
    intro k
    induction k with
    | zero => intro a1 a2; simp [shamirAffLoop, joyeYenNafSum]
    | succ j ih =>
      intro a1 a2
      unfold shamirAffLoop shamirAffStep
      have h1 := affZMul_onCurve hG a1
      have h2 := affZMul_onCurve hQ a2
      have hStep :
          (let acc := affAdd (affZMul a1 G) (affZMul a2 Q)
           let acc1 := affAdd acc acc
           let acc2 := if joyeYenNafBit u1 j = 0 then acc1
             else affAdd acc1 (if joyeYenNafBit u1 j < 0 then affNeg G else G)
           if joyeYenNafBit u2 j = 0 then acc2
           else affAdd acc2 (if joyeYenNafBit u2 j < 0 then affNeg Q else Q)) =
          affAdd (affZMul (2 * a1 + joyeYenNafBit u1 j) G)
                 (affZMul (2 * a2 + joyeYenNafBit u2 j) Q) := by
        dsimp only
        have hDbl : affAdd (affAdd (affZMul a1 G) (affZMul a2 Q))
            (affAdd (affZMul a1 G) (affZMul a2 Q)) =
            affAdd (affZMul (2 * a1) G) (affZMul (2 * a2) Q) := by
          rw [affZMul_two_mul hG, affZMul_two_mul hQ,
            affAdd_assoc h1 h2 (affAdd_onCurve h1 h2),
            ← affAdd_assoc h2 h1 h2, affAdd_comm h2 h1, affAdd_assoc h1 h2 h2,
            ← affAdd_assoc h1 h1 (affAdd_onCurve h2 h2)]
        rw [hDbl, affAdd_signed_digit G _ (joyeYenNafBit_mem u1 j)]
        have hA1 : affAdd (affAdd (affZMul (2 * a1) G) (affZMul (2 * a2) Q))
            (affZMul (joyeYenNafBit u1 j) G) =
            affAdd (affZMul (2 * a1 + joyeYenNafBit u1 j) G) (affZMul (2 * a2) Q) := by
          rw [affZMul_add hG,
            affAdd_assoc (affZMul_onCurve hG _) (affZMul_onCurve hQ _) (affZMul_onCurve hG _),
            affAdd_comm (affZMul_onCurve hQ _) (affZMul_onCurve hG _),
            ← affAdd_assoc (affZMul_onCurve hG _) (affZMul_onCurve hG _) (affZMul_onCurve hQ _)]
        rw [hA1, affAdd_signed_digit Q _ (joyeYenNafBit_mem u2 j),
          affAdd_assoc (affZMul_onCurve hG _) (affZMul_onCurve hQ _) (affZMul_onCurve hQ _),
          ← affZMul_add hQ]
      rw [hStep, ih]
      have hE1 : (2 * a1 + joyeYenNafBit u1 j) * (2 ^ j : Nat) + joyeYenNafSum u1 j =
          a1 * (2 ^ (j + 1) : Nat) + joyeYenNafSum u1 (j + 1) := by
        rw [joyeYenNafSum, Nat.pow_succ]; push_cast; grobner
      have hE2 : (2 * a2 + joyeYenNafBit u2 j) * (2 ^ j : Nat) + joyeYenNafSum u2 j =
          a2 * (2 ^ (j + 1) : Nat) + joyeYenNafSum u2 (j + 1) := by
        rw [joyeYenNafSum, Nat.pow_succ]; push_cast; grobner
      rw [hE1, hE2]
  have h0 := hinv 257 0 0
  simp only [affZMul, affNMul, affAdd_inf_left, Int.zero_mul, Int.zero_add] at h0
  rw [h0, joyeYenNafSum_257 hu1, joyeYenNafSum_257 hu2]

/-! ## 4. Exact 8-Limb Montgomery Reduction `.Lmont_red8_lazy` & Reference Bridge -/

/-- **Exact `.Lmont_red8_lazy` Post-Fold Correctness (`montRed8Lazy_fold_spec`):**
Given `A, B < 2^256`, `Q < 2^256`, `U < 2^256`, and `c8 : Nat` satisfying the exact column
equation `A * B + Q * p256 = (U + c8 * 2^256) * 2^256`, we have `c8 ≤ 1`,
`U + c8 * p256Delta < 2^256` (no double wrap!), and `(U + c8 * p256Delta) % p256 = montMul A B`. -/
theorem montRed8Lazy_fold_spec {A B Q U c8 : Nat}
    (hA : A < 2 ^ 256) (hB : B < 2 ^ 256) (hQ : Q < 2 ^ 256) (hU : U < 2 ^ 256)
    (heq : A * B + Q * p256 = (U + c8 * 2 ^ 256) * 2 ^ 256) :
    c8 ≤ 1 ∧
    U + c8 * p256Delta < 2 ^ 256 ∧
    (U + c8 * p256Delta) % p256 = montMul A B := by
  have hAB : A * B < 2 ^ 256 * 2 ^ 256 := Nat.mul_lt_mul_of_lt_of_lt hA hB
  have hQp : Q * p256 < 2 ^ 256 * p256 := Nat.mul_lt_mul_of_pos_right hQ (by decide)
  have hlt : U + c8 * 2 ^ 256 < 2 ^ 256 + p256 := by
    have h1 : (U + c8 * 2 ^ 256) * 2 ^ 256 < (2 ^ 256 + p256) * 2 ^ 256 := by
      rw [← heq, Nat.add_mul, Nat.mul_comm p256 (2 ^ 256)]
      exact Nat.add_lt_add hAB hQp
    exact Nat.lt_of_mul_lt_mul_right h1
  have hp256 : p256 < 2 ^ 256 := p256_lt_pow256
  have hc8 : c8 ≤ 1 := by omega
  have hdelta : p256 + p256Delta = 2 ^ 256 := p256_add_delta
  have houtLt : U + c8 * p256Delta < 2 ^ 256 := by
    rcases (by omega : c8 = 0 ∨ c8 = 1) with rfl | rfl <;> omega
  have hcong : (2 ^ 256 * ((U + c8 * p256Delta) % p256)) % p256 = (A * B) % p256 := by
    have hUeq : (U + c8 * p256Delta) % p256 = (U + c8 * 2 ^ 256) % p256 := by
      have : U + c8 * 2 ^ 256 = (U + c8 * p256Delta) + c8 * p256 := by
        rw [← hdelta, Nat.mul_add]; omega
      rw [this, Nat.add_mul_mod_self_right]
    rw [hUeq, Nat.mul_mod_mod, Nat.mul_comm (2 ^ 256), ← heq, Nat.add_mul_mod_self_right]
  refine ⟨hc8, houtLt, ?_⟩
  have hRinv : (2 ^ 256 * p256RInv) % p256 = 1 := p256R_mul_RInv
  have hcan := mont_cancel_mod hcong hRinv (Nat.mod_lt _ (by decide : 0 < p256))
  exact hcan

/-- **Reference Equivalence Theorem (`verify1Bio_eq_ecdsaP256VerifyFixed`):**
For ANY 256-bit unsigned integers `s, r, z, qx, qy < 2^256`:
the firmware verification decision (validate `1 ≤ r, s < n256`, `qx, qy < p256`, `Q` on curve,
`u1 = (z % n256) * s⁻¹ mod n256`, `u2 = r * s⁻¹ mod n256`, `R = shamir(u1, G, u2, Q)`,
`R ≠ ∞`, `R.x % n256 = r`) equals `BoringSsl.Ref.ecdsaP256VerifyFixed` bit-for-bit! -/
theorem verify1Bio_eq_ecdsaP256VerifyFixed {s r z qx qy : Nat}
    (hs : s < 2 ^ 256) (hr : r < 2 ^ 256) (hz : z < 2 ^ 256)
    (hqx : qx < 2 ^ 256) (hqy : qy < 2 ^ 256) :
    let okInputs := decide (1 ≤ r ∧ r < n256 ∧ 1 ≤ s ∧ s < n256) && ecdsaP256OnCurveB qx qy
    let sInv := ordInvChain s
    let u1 := ordMul (z % n256) sInv
    let u2 := ordMul r sInv
    let R := shamirAffLoop u1 u2 G_aff (.pt qx qy) 257 .inf
    let fwRes :=
      if okInputs then
        match R with
        | .inf => false
        | .pt rx _ => decide (rx % n256 = r)
      else false
    fwRes = ecdsaP256VerifyFixed (ecdsaP256EncodePubSec1 qx qy) (ecdsaNatToBe32 z)
      (ecdsaNatToBe32 r ++ ecdsaNatToBe32 s) := by
  have hbeLen : ∀ x : Nat, (ecdsaNatToBe32 x).length = 32 := fun x => by
    have haux : ∀ k n acc, (ecdsaNatToBeAux k n acc).length = k + acc.length := fun k => by
      induction k with
      | zero => intro _ _; simp [ecdsaNatToBeAux]
      | succ j ih => intro n acc; simp only [ecdsaNatToBeAux, ih, List.length_cons]; omega
    exact haux 32 x []
  have hbeVal : ∀ x : Nat, x < 2 ^ 256 → ecdsaBeToNat (ecdsaNatToBe32 x) = x := fun x hx => by
    have hfold : ∀ (bs : List UInt8) (init : Nat),
        bs.foldl (fun acc b => acc * 256 + b.toNat) init =
          init * 256 ^ bs.length + ecdsaBeToNat bs := fun bs => by
      induction bs with
      | nil => intro _; simp [ecdsaBeToNat]
      | cons b tl ih =>
        intro init
        simp only [ecdsaBeToNat, List.foldl_cons, List.length_cons, Nat.zero_mul, Nat.zero_add]
        rw [ih, ih b.toNat, Nat.pow_succ', ← Nat.mul_assoc, Nat.add_mul, Nat.add_assoc]
    have haux : ∀ k n acc,
        ecdsaBeToNat (ecdsaNatToBeAux k n acc) =
          (n % 256 ^ k) * 256 ^ acc.length + ecdsaBeToNat acc := fun k => by
      induction k with
      | zero => intro _ _; simp [ecdsaNatToBeAux, Nat.mod_one]
      | succ j ih =>
        intro n acc
        simp only [ecdsaNatToBeAux]
        rw [ih, List.length_cons]
        have hcons : ecdsaBeToNat (UInt8.ofNat (n % 256) :: acc) =
            (n % 256) * 256 ^ acc.length + ecdsaBeToNat acc := by
          unfold ecdsaBeToNat
          simp only [List.foldl_cons, Nat.zero_mul, Nat.zero_add]
          rw [hfold, show (UInt8.ofNat (n % 256)).toNat = n % 256 by
            change (BitVec.ofNat 8 (n % 256)).toNat = n % 256
            simp only [BitVec.toNat_ofNat]
            exact Nat.mod_eq_of_lt (Nat.mod_lt n (by decide))]
          rfl
        rw [hcons, Nat.pow_succ', ← Nat.mul_assoc, ← Nat.add_assoc, ← Nat.add_mul]
        congr 2
        rw [Nat.pow_succ, Nat.mul_comm (256 ^ j) 256, Nat.mod_mul, Nat.mul_comm 256, Nat.add_comm]
    rw [ecdsaNatToBe32, haux]
    simp only [List.length_nil, Nat.pow_zero, Nat.mul_one, ecdsaBeToNat, List.foldl_nil,
      Nat.add_zero, show (256 : Nat) ^ 32 = 2 ^ 256 by decide, Nat.mod_eq_of_lt hx]
  have hpubDec : ecdsaP256DecodePubSec1 (ecdsaP256EncodePubSec1 qx qy) =
      if ecdsaP256OnCurveB qx qy then some (qx, qy) else none := by
    unfold ecdsaP256DecodePubSec1 ecdsaP256EncodePubSec1
    have hlen : (0x04 :: (ecdsaNatToBe32 qx ++ ecdsaNatToBe32 qy)).length = 65 := by
      simp [hbeLen]
    have htake : ((0x04 :: (ecdsaNatToBe32 qx ++ ecdsaNatToBe32 qy)).drop 1).take 32 =
        ecdsaNatToBe32 qx := by
      have := hbeLen qx; simp only [List.drop_succ_cons, List.drop_zero]; rw [← this,
        List.take_left]
    have hdrop : (0x04 :: (ecdsaNatToBe32 qx ++ ecdsaNatToBe32 qy)).drop 33 =
        ecdsaNatToBe32 qy := by
      have := hbeLen qx
      rw [show (33 : Nat) = 1 + 32 by decide, ← List.drop_drop, List.drop_succ_cons,
        List.drop_zero, ← this, List.drop_left]
    simp only [List.cons_append]
    rw [hlen, htake, hdrop, hbeVal qx hqx, hbeVal qy hqy]
    rfl
  have hdig : digestToScalarP256 (ecdsaNatToBe32 z) = z % n256 := by
    unfold digestToScalarP256
    rw [List.take_of_length_le (by rw [hbeLen z]; exact Nat.le_refl _), hbeVal z hz]
  have hrsLen : (ecdsaNatToBe32 r ++ ecdsaNatToBe32 s).length = 64 := by simp [hbeLen]
  have hrtake : (ecdsaNatToBe32 r ++ ecdsaNatToBe32 s).take 32 = ecdsaNatToBe32 r := by
    have := hbeLen r; rw [← this, List.take_left]
  have hrdrop : (ecdsaNatToBe32 r ++ ecdsaNatToBe32 s).drop 32 = ecdsaNatToBe32 s := by
    have := hbeLen r; rw [← this, List.drop_left]
  dsimp only
  unfold ecdsaP256VerifyFixed
  simp only [hbeLen z, hrsLen, bne_self_eq_false, Bool.or_self, Bool.false_eq_true, ↓reduceIte,
    hpubDec, hrtake, hrdrop, hbeVal r hr, hbeVal s hs, hdig]
  by_cases hQcur : ecdsaP256OnCurveB qx qy = true
  · simp only [hQcur, ↓reduceIte, Bool.and_true]
    by_cases hrsOk : 1 ≤ r ∧ r < n256 ∧ 1 ≤ s ∧ s < n256
    · have hrv : ordScalarValid r = true := by unfold ordScalarValid; simp [hrsOk.1, hrsOk.2.1]
      have hsv : ordScalarValid s = true := by unfold ordScalarValid; simp [hrsOk.2.2.1,
        hrsOk.2.2.2]
      simp only [decide_eq_true hrsOk, hrv, hsv, Bool.not_true, Bool.or_self, Bool.false_eq_true,
        ↓reduceIte]
      have hQon : (AffPt.pt qx qy).onCurve := by
        unfold ecdsaP256OnCurveB at hQcur
        unfold AffPt.onCurve
        exact decide_eq_true_eq.mp hQcur
      have hGon : G_aff.onCurve := by unfold G_aff AffPt.onCurve; decide
      have hGjac : (ecdsaJacOfAff Gx Gy).onCurve := by
        unfold ecdsaJacOfAff JacPt.onCurve JacPt.canonical; decide
      have hQjac : (ecdsaJacOfAff qx qy).onCurve := by
        have h1 : ecdsaJacOfAff qx qy = ⟨qx, qy, 1⟩ := by
          unfold ecdsaJacOfAff
          simp only [Nat.mod_eq_of_lt hQon.1, Nat.mod_eq_of_lt hQon.2.1]
          rw [ite_eq_right (fun ⟨_, h⟩ => onCurve_y_ne_zero hQon (by rw [h]; rfl))]
        rw [h1]
        have h1lt : 1 < p256 := by decide
        have hblt : b256 < p256 := by decide
        refine ⟨⟨hQon.1, hQon.2.1, h1lt⟩, Or.inr ?_⟩
        simpa [fpSqr, fpMul, Nat.mul_one, show (1 : Nat) % p256 = 1 by decide,
          Nat.mod_eq_of_lt hQon.1, Nat.mod_eq_of_lt hblt] using hQon.2.2
      have hu1Lt : ordMul (z % n256) (ordInvChain s) < 2 ^ 256 :=
        Nat.lt_trans (Nat.mod_lt _ n256_pos) n256_lt_pow256
      have hu2Lt : ordMul r (ordInvChain s) < 2 ^ 256 :=
        Nat.lt_trans (Nat.mod_lt _ n256_pos) n256_lt_pow256
      let p1 := ecdsaJacScalarMul (ordMul (z % n256) (ordInvChain s)) (ecdsaJacOfAff Gx Gy)
      let p2 := ecdsaJacScalarMul (ordMul r (ordInvChain s)) (ecdsaJacOfAff qx qy)
      have hp1c : p1.onCurve := jacScalarMulLoop_onCurve _ hGjac 256 _
        ⟨⟨by decide, by decide, by decide⟩, Or.inl rfl⟩
      have hp2c : p2.onCurve := jacScalarMulLoop_onCurve _ hQjac 256 _
        ⟨⟨by decide, by decide, by decide⟩, Or.inl rfl⟩
      have hSumEq : shamirAffLoop (ordMul (z % n256) (ordInvChain s)) (ordMul r (ordInvChain s))
          G_aff (.pt qx qy) 257 .inf = jacToAff (jacAdd p1 p2) := by
        rw [shamirAffLoop_eq hu1Lt hu2Lt hGon hQon, jacAdd_toAff hp1c hp2c,
          ecdsaJacScalarMul_toAff hu1Lt hGjac, ecdsaJacScalarMul_toAff hu2Lt hQjac,
          jacToAff_ofAff (by decide) (by decide) hGon, jacToAff_ofAff hQon.1 hQon.2.1 hQon]
        rfl
      rw [hSumEq]
      unfold jacToAff
      change (match if (jacAdd p1 p2).Z % p256 = 0 then AffPt.inf
          else AffPt.pt (jacToAffPair (jacAdd p1 p2)).1 (jacToAffPair (jacAdd p1 p2)).2 with
          | .inf => false | .pt rx _ => decide (rx % n256 = r)) =
        (if ((jacAdd p1 p2).Z % p256 == 0) = true then false
          else ((jacToAffPair (jacAdd p1 p2)).1 % n256 == r))
      by_cases hZ0 : (jacAdd p1 p2).Z % p256 = 0
      · simp [hZ0]
      · by_cases hrx : (jacToAffPair (jacAdd p1 p2)).1 % n256 = r <;> simp [hZ0, hrx]
    · have hrsF : (!ordScalarValid r || !ordScalarValid s) = true := by
        unfold ordScalarValid; grind
      simp [hrsOk, hrsF]
  · simp [hQcur]

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Verify1Bio
