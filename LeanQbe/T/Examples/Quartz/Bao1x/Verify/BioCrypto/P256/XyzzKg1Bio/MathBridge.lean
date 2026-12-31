/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.XyzzKg1Bio.GroupLaw
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.ImageDataP256
public import LeanQbe.T.Examples.BoringSsl.Ref.EcdsaP256
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.VexPerspective.BioCryptoContract
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.SwarDivstepMath

/-!
# Pure Mathematical Bridge for `p256_1core_xyzz_kg` (`P256.XyzzKg1Bio.MathBridge`)

Zero-Kraken-TCB, zero-hypothesis (`<= std3`) bridge connecting `p256_1core_xyzz_kg` to
`FiatCrypto.P256Ecc.CurveMath.p256ScalarMul` and `BoringSsl.Ref.ecdsaJacScalarMul`:
1. `p256AffNMul` / `p256AffZMul` group homomorphisms & `jacToAff` bridge to `jacDouble`,
   `jacAdd`, `jacScalarMulLoop`, and `p256ScalarMul`.
2. Order-`n256` generator law (`p256AffZMul n256 G_aff = .inf`, prime-order injectivity,
   and `oddAdjustN256` x-coordinate invariance).
3. Exact `.rodata` certification of `p256_1core_xyzz_kg` (`const_N`, `tbl_2x4_lo[0..7]`,
   `tbl_2x4_hi[0..7]`), `get_col` comb tooth decoding, and XYZZ-Montgomery comb + 600-step
   SafeGCD end-to-end math theorem.
-/

set_option autoImplicit false
set_option exponentiation.threshold 600

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.XyzzKg1Bio

open LeanQbe.T.Examples.FiatCrypto.P256Ecc
open LeanQbe.T.Examples.BoringSsl.Ref
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.VexPerspective
open LeanQbe.T.LimbGrind

@[expose] public section

/-! ## 1. Scalar-Multiplication Homomorphisms (`p256AffNMul`, `p256AffZMul`) -/

theorem p256AffNMul_onCurve {P : AffPt} (hP : P.onCurve) :
    ∀ n : Nat, (p256AffNMul n P).onCurve
  | 0 => trivial
  | n + 1 => p256AffAdd_onCurve (p256AffNMul_onCurve hP n) hP

theorem p256AffZMul_onCurve {P : AffPt} (hP : P.onCurve) (z : Int) :
    (p256AffZMul z P).onCurve := by
  unfold p256AffZMul
  split
  · exact p256AffNMul_onCurve hP _
  · exact p256AffNeg_onCurve (p256AffNMul_onCurve hP _)

theorem p256AffNMul_add {P : AffPt} (hP : P.onCurve) (m n : Nat) :
    p256AffNMul (m + n) P = p256AffAdd (p256AffNMul m P) (p256AffNMul n P) := by
  induction n with
  | zero => simp [p256AffNMul, p256AffAdd_inf_right]
  | succ k ih =>
    rw [show m + (k + 1) = (m + k) + 1 by omega, p256AffNMul, ih, p256AffNMul,
      p256AffAdd_assoc (p256AffNMul_onCurve hP m) (p256AffNMul_onCurve hP k) hP]

theorem p256AffNMul_two {P : AffPt} (hP : P.onCurve) (n : Nat) :
    p256AffNMul (2 * n) P = p256AffAdd (p256AffNMul n P) (p256AffNMul n P) := by
  rw [Nat.two_mul]
  exact p256AffNMul_add hP n n

theorem p256AffNeg_add {P Q : AffPt} (hP : P.onCurve) (hQ : Q.onCurve) :
    p256AffNeg (p256AffAdd P Q) = p256AffAdd (p256AffNeg P) (p256AffNeg Q) := by
  have hPQ := p256AffAdd_onCurve hP hQ
  have hnP := p256AffNeg_onCurve hP
  have hnQ := p256AffNeg_onCurve hQ
  have h0 : p256AffAdd (p256AffAdd P Q) (p256AffAdd (p256AffNeg P) (p256AffNeg Q)) = .inf := by
    rw [p256AffAdd_assoc hP hQ (p256AffAdd_onCurve hnP hnQ),
      p256AffAdd_comm hnP hnQ,
      ← p256AffAdd_assoc hQ hnQ hnP, p256AffAdd_neg_right hQ, p256AffAdd_inf_left,
      p256AffAdd_neg_right hP]
  have h1 := congrArg (p256AffAdd · (p256AffNeg (p256AffAdd P Q))) h0
  rw [p256AffAdd_inf_left, p256AffAdd_comm hPQ (p256AffAdd_onCurve hnP hnQ),
    p256AffAdd_assoc (p256AffAdd_onCurve hnP hnQ) hPQ (p256AffNeg_onCurve hPQ),
    p256AffAdd_neg_right hPQ, p256AffAdd_inf_right] at h1
  exact h1.symm

theorem p256AffZMul_neg {P : AffPt} (hP : P.onCurve) (z : Int) :
    p256AffZMul (-z) P = p256AffNeg (p256AffZMul z P) := by
  unfold p256AffZMul
  by_cases hz : z = 0
  · subst hz
    rfl
  · by_cases hp : 0 ≤ z
    · have hnp : ¬ (0 ≤ -z) := by omega
      simp only [hp, hnp, ↓reduceIte, Int.neg_neg]
    · have hnp : 0 ≤ -z := by omega
      simp only [hp, hnp, ↓reduceIte, p256AffNeg_neg (p256AffNMul_onCurve hP _)]

private theorem p256AffNMul_sub_add {P : AffPt} (hP : P.onCurve) (m n : Nat) :
    p256AffAdd (p256AffNMul m P) (p256AffNeg (p256AffNMul n P)) =
      p256AffZMul ((m : Int) - (n : Int)) P := by
  by_cases hle : n ≤ m
  · have hpos : 0 ≤ (m : Int) - (n : Int) := by omega
    have htn : ((m : Int) - (n : Int)).toNat = m - n := by omega
    unfold p256AffZMul
    simp only [hpos, ↓reduceIte, htn]
    have hsplit : m = (m - n) + n := by omega
    conv =>
      lhs
      rw [hsplit, p256AffNMul_add hP (m - n) n]
    exact p256AffAdd_neg_cancel (p256AffNMul_onCurve hP (m - n)) (p256AffNMul_onCurve hP n)
  · have hneg : ¬ (0 ≤ (m : Int) - (n : Int)) := by omega
    have htn : (-((m : Int) - (n : Int))).toNat = n - m := by omega
    unfold p256AffZMul
    simp only [hneg, ↓reduceIte, htn]
    have hsplit : n = (n - m) + m := by omega
    conv =>
      lhs
      rw [hsplit, p256AffNMul_add hP (n - m) m,
        p256AffNeg_add (p256AffNMul_onCurve hP (n - m)) (p256AffNMul_onCurve hP m)]
    rw [p256AffAdd_comm (p256AffNeg_onCurve (p256AffNMul_onCurve hP (n - m)))
        (p256AffNeg_onCurve (p256AffNMul_onCurve hP m)),
      ← p256AffAdd_assoc (p256AffNMul_onCurve hP m)
        (p256AffNeg_onCurve (p256AffNMul_onCurve hP m))
        (p256AffNeg_onCurve (p256AffNMul_onCurve hP (n - m))),
      p256AffAdd_neg_right (p256AffNMul_onCurve hP m), p256AffAdd_inf_left]

theorem p256AffZMul_add {P : AffPt} (hP : P.onCurve) (a b : Int) :
    p256AffZMul (a + b) P = p256AffAdd (p256AffZMul a P) (p256AffZMul b P) := by
  by_cases ha : 0 ≤ a <;> by_cases hb : 0 ≤ b
  · have hab : 0 ≤ a + b := by omega
    have htn : (a + b).toNat = a.toNat + b.toNat := by omega
    simp only [p256AffZMul, ha, hb, hab, ↓reduceIte, htn, p256AffNMul_add hP]
  · have hsub : a + b = (a.toNat : Int) - ((-b).toNat : Int) := by omega
    rw [hsub, ← p256AffNMul_sub_add hP a.toNat (-b).toNat]
    simp only [p256AffZMul, ha, hb, ↓reduceIte]
  · have hsub : a + b = (b.toNat : Int) - ((-a).toNat : Int) := by omega
    rw [hsub, ← p256AffNMul_sub_add hP b.toNat (-a).toNat,
      p256AffAdd_comm (p256AffNMul_onCurve hP b.toNat)
        (p256AffNeg_onCurve (p256AffNMul_onCurve hP (-a).toNat))]
    simp only [p256AffZMul, ha, hb, ↓reduceIte]
  · have hab : ¬ (0 ≤ a + b) := by omega
    have htn : (-(a + b)).toNat = (-a).toNat + (-b).toNat := by omega
    simp only [p256AffZMul, ha, hb, hab, ↓reduceIte, htn, p256AffNMul_add hP,
      p256AffNeg_add (p256AffNMul_onCurve hP _) (p256AffNMul_onCurve hP _)]

theorem p256AffZMul_two_mul {P : AffPt} (hP : P.onCurve) (a : Int) :
    p256AffZMul (2 * a) P = p256AffAdd (p256AffZMul a P) (p256AffZMul a P) := by
  rw [show 2 * a = a + a by omega]
  exact p256AffZMul_add hP a a

theorem p256AffZMul_mul {P : AffPt} (hP : P.onCurve) (a b : Int) :
    p256AffZMul (a * b) P = p256AffZMul a (p256AffZMul b P) := by
  have hNat : ∀ m : Nat, p256AffZMul ((m : Int) * b) P = p256AffNMul m (p256AffZMul b P) := by
    intro m
    induction m with
    | zero => simp [p256AffZMul, p256AffNMul]
    | succ k ih =>
      rw [show ((k + 1 : Nat) : Int) * b = (k : Int) * b + b by push_cast; grobner,
        p256AffZMul_add hP, ih, p256AffNMul]
  by_cases ha : 0 ≤ a
  · have ha' : a = (a.toNat : Int) := by omega
    conv =>
      lhs
      rw [ha']
    rw [hNat a.toNat]
    simp [p256AffZMul, ha]
  · have ha' : a = -((-a).toNat : Int) := by omega
    conv =>
      lhs
      rw [ha', Int.neg_mul, p256AffZMul_neg hP]
    rw [hNat (-a).toNat]
    simp [p256AffZMul, ha]

end

/-! ## 2. Homomorphism `jacToAff` → `p256AffAdd` & Order-`n256` Generator Law -/

private local instance : NeZero p256 := ⟨p256_ne_zero⟩
private abbrev Fp := Fin p256
private noncomputable def toFp' (n : Nat) : Fp := Fin.ofNat p256 n

private theorem toFp'_eq_iff {a b : Nat} : toFp' a = toFp' b ↔ a % p256 = b % p256 :=
  ⟨fun h => by simpa [toFp'] using congrArg Fin.val h,
   fun h => Fin.ext (by simpa [toFp'] using h)⟩

private theorem toFp'_add (a b : Nat) : toFp' (fpAdd a b) = toFp' a + toFp' b :=
  Fin.ext (by simp [toFp', fpAdd, Fin.val_add])

private theorem toFp'_sub (a b : Nat) : toFp' (fpSub a b) = toFp' a - toFp' b :=
  Fin.ext (by simp only [toFp', fpSub, Fin.val_ofNat, Fin.val_sub]; rw [Nat.mod_mod, Nat.add_comm])

private theorem toFp'_mul (a b : Nat) : toFp' (fpMul a b) = toFp' a * toFp' b :=
  Fin.ext (by simp [toFp', fpMul, Fin.val_mul])

private theorem toFp'_sqr (a : Nat) : toFp' (fpSqr a) = toFp' a * toFp' a := toFp'_mul a a

private theorem nat_dvd_mul_of_prime {p a b : Nat} (hp : ∀ d, d ∣ p → d = 1 ∨ d = p)
    (h0 : (a * b) % p = 0) : p ∣ a ∨ p ∣ b := by
  rcases hp (Nat.gcd p a) (Nat.gcd_dvd_left p a) with h1 | h2
  · exact Or.inr
      ((Nat.coprime_iff_gcd_eq_one.mpr h1).dvd_of_dvd_mul_left (Nat.dvd_of_mod_eq_zero h0))
  · exact Or.inl (h2 ▸ Nat.gcd_dvd_right p a)

private theorem fp_mul_zero' {a b : Fp} (h : a * b = 0) : a = 0 ∨ b = 0 := by
  rcases nat_dvd_mul_of_prime p256_isPrime.2 (congrArg Fin.val h) with ha | hb
  · exact Or.inl (Fin.ext (by rw [← Nat.mod_eq_of_lt a.isLt]; exact Nat.mod_eq_zero_of_dvd ha))
  · exact Or.inr (Fin.ext (by rw [← Nat.mod_eq_of_lt b.isLt]; exact Nat.mod_eq_zero_of_dvd hb))

private theorem fp_cancel_l' {c a b : Fp} (hc : c ≠ 0) (h : c * a = c * b) : a = b := by
  rcases fp_mul_zero' (show c * (a - b) = 0 by grobner) with h0 | hab
  · exact absurd h0 hc
  · grobner

private theorem toFp'_fpInv_mul {a : Nat} (ha : a % p256 ≠ 0) : toFp' (fpInv a) * toFp' a = 1 := by
  have hnd : ¬ p256 ∣ a := fun hd => ha (Nat.mod_eq_zero_of_dvd hd)
  have hflt := Boot0.fermat_little p256_isPrime hnd
  apply Fin.ext
  simp only [toFp', fpInv, Fin.val_mul, Fin.val_ofNat]
  rw [Nat.mod_mod]
  calc (a ^ (p256 - 2) % p256 * (a % p256)) % p256
      = (a ^ (p256 - 2) * a) % p256 := (Nat.mul_mod ..).symm
    _ = a ^ (p256 - 1) % p256 := by rw [← Nat.pow_succ, show (p256 - 2).succ = p256 - 1 by decide]
    _ = 1 := hflt
    _ = (1 : Fp).val := by decide

private theorem toFp'_int_mod {a : Nat} {z : Int}
    (h : (a : Int) % (p256 : Int) = z % (p256 : Int)) :
    toFp' a = Fin.ofNat p256 (z.emod (p256 : Int)).toNat := by
  apply Fin.ext
  simp only [toFp', Fin.val_ofNat]
  have hz0 : 0 ≤ z.emod (p256 : Int) := Int.emod_nonneg z (by decide)
  have hzlt : z.emod (p256 : Int) < (p256 : Int) := Int.emod_lt_of_pos z (by decide)
  have ha : ((a % p256 : Nat) : Int) = z.emod (p256 : Int) := by
    rw [Int.natCast_emod]
    exact h
  have htn : (z.emod (p256 : Int)).toNat = a % p256 := by omega
  rw [htn, Nat.mod_mod]

private theorem jacToAff_eq_of_rep {P : JacPt} {x y : Nat}
    (hZ : P.Z % p256 ≠ 0) (hx : x < p256) (hy : y < p256)
    (hX : toFp' P.X = toFp' x * (toFp' P.Z * toFp' P.Z))
    (hY : toFp' P.Y = toFp' y * (toFp' P.Z * toFp' P.Z * toFp' P.Z)) :
    jacToAff P = .pt x y := by
  unfold jacToAff
  simp only [hZ, ↓reduceIte, jacToAffPair_eq_fpInv]
  have hinv := toFp'_fpInv_mul hZ
  have hpx : fpMul P.X (fpSqr (fpInv P.Z)) = x := by
    have h := toFp'_eq_iff.mp (by rw [toFp'_mul, toFp'_sqr, hX]; grobner :
      toFp' (fpMul P.X (fpSqr (fpInv P.Z))) = toFp' x)
    rwa [Nat.mod_eq_of_lt (fpMul_lt _ _), Nat.mod_eq_of_lt hx] at h
  have hpy : fpMul P.Y (fpMul (fpSqr (fpInv P.Z)) (fpInv P.Z)) = y := by
    have h := toFp'_eq_iff.mp (by rw [toFp'_mul, toFp'_mul, toFp'_sqr, hY]; grobner :
      toFp' (fpMul P.Y (fpMul (fpSqr (fpInv P.Z)) (fpInv P.Z))) = toFp' y)
    rwa [Nat.mod_eq_of_lt (fpMul_lt _ _), Nat.mod_eq_of_lt hy] at h
  rw [hpx, hpy]

private theorem jacToAff_rep {P : JacPt} (hZ : P.Z % p256 ≠ 0) :
    let x := (jacToAffPair P).1
    let y := (jacToAffPair P).2
    x < p256 ∧ y < p256 ∧
    toFp' P.X = toFp' x * (toFp' P.Z * toFp' P.Z) ∧
    toFp' P.Y = toFp' y * (toFp' P.Z * toFp' P.Z * toFp' P.Z) ∧
    (P.X : Int) % (p256 : Int) = ((x : Int) * P.Z * P.Z) % (p256 : Int) ∧
    (P.Y : Int) % (p256 : Int) = ((y : Int) * P.Z * P.Z * P.Z) % (p256 : Int) := by
  have hinv := toFp'_fpInv_mul hZ
  have h1 : (jacToAffPair P).1 = fpMul P.X (fpSqr (fpInv P.Z)) := by
    rw [jacToAffPair_eq_fpInv]
  have h2 : (jacToAffPair P).2 = fpMul P.Y (fpMul (fpSqr (fpInv P.Z)) (fpInv P.Z)) := by
    rw [jacToAffPair_eq_fpInv]
  have hX : toFp' P.X = toFp' (jacToAffPair P).1 * (toFp' P.Z * toFp' P.Z) := by
    rw [h1, toFp'_mul, toFp'_sqr]
    grobner
  have hY : toFp' P.Y = toFp' (jacToAffPair P).2 * (toFp' P.Z * toFp' P.Z * toFp' P.Z) := by
    rw [h2, toFp'_mul, toFp'_mul, toFp'_sqr]
    grobner
  refine ⟨h1 ▸ fpMul_lt _ _, h2 ▸ fpMul_lt _ _, hX, hY, ?_, ?_⟩
  · have hm : P.X % p256 = ((jacToAffPair P).1 * P.Z * P.Z) % p256 := by
      have := toFp'_eq_iff.mp (show toFp' P.X = toFp' ((jacToAffPair P).1 * P.Z * P.Z) by
        rw [hX]; apply Fin.ext; simp [toFp', Fin.val_mul]; rw [Nat.mul_assoc])
      exact this
    have hI := congrArg (fun n : Nat => (n : Int)) hm
    simpa [Int.natCast_emod, Int.natCast_mul] using hI
  · have hm : P.Y % p256 = ((jacToAffPair P).2 * P.Z * P.Z * P.Z) % p256 := by
      have := toFp'_eq_iff.mp (show toFp' P.Y = toFp' ((jacToAffPair P).2 * P.Z * P.Z * P.Z) by
        rw [hY]; apply Fin.ext; simp [toFp', Fin.val_mul]; ac_rfl)
      exact this
    have hI := congrArg (fun n : Nat => (n : Int)) hm
    simpa [Int.natCast_emod, Int.natCast_mul] using hI

public section

private theorem int_mod_mul_l {a a' b : Int} (h : a % (p256 : Int) = a' % (p256 : Int)) :
    (a * b) % (p256 : Int) = (a' * b) % (p256 : Int) := by
  rw [Int.mul_emod, h, ← Int.mul_emod]

private theorem int_mod_mul_r {a b b' : Int} (h : b % (p256 : Int) = b' % (p256 : Int)) :
    (a * b) % (p256 : Int) = (a * b') % (p256 : Int) := by
  rw [Int.mul_emod, h, ← Int.mul_emod]

private theorem int_mod_sub_l {a a' b : Int} (h : a % (p256 : Int) = a' % (p256 : Int)) :
    (a - b) % (p256 : Int) = (a' - b) % (p256 : Int) := by
  rw [Int.sub_emod, h, ← Int.sub_emod]

private theorem int_mod_sub_r {a b b' : Int} (h : b % (p256 : Int) = b' % (p256 : Int)) :
    (a - b) % (p256 : Int) = (a - b') % (p256 : Int) := by
  rw [Int.sub_emod, h, ← Int.sub_emod]

private theorem toFp'_eq_of_int_mul2 {A x Z : Nat} {e : Int}
    (hA : (A : Int) % (p256 : Int) = (e * Z * Z) % (p256 : Int))
    (hx : (x : Int) % (p256 : Int) = e % (p256 : Int)) :
    toFp' A = toFp' x * (toFp' Z * toFp' Z) := by
  have h1 : (A : Int) % (p256 : Int) = ((x * Z * Z : Nat) : Int) % (p256 : Int) := by
    rw [hA, show ((x * Z * Z : Nat) : Int) = (x : Int) * Z * Z by push_cast; rfl]
    exact int_mod_mul_l (int_mod_mul_l hx.symm)
  rw [← Int.natCast_emod, ← Int.natCast_emod] at h1
  have h3 := toFp'_eq_iff.mpr (Int.ofNat.inj h1)
  rw [h3]
  apply Fin.ext
  simp [toFp', Fin.val_mul, Nat.mul_assoc]

private theorem toFp'_eq_of_int_mul3 {A y Z : Nat} {e : Int}
    (hA : (A : Int) % (p256 : Int) = (e * Z * Z * Z) % (p256 : Int))
    (hy : (y : Int) % (p256 : Int) = e % (p256 : Int)) :
    toFp' A = toFp' y * (toFp' Z * toFp' Z * toFp' Z) := by
  have h1 : (A : Int) % (p256 : Int) = ((y * Z * Z * Z : Nat) : Int) % (p256 : Int) := by
    rw [hA, show ((y * Z * Z * Z : Nat) : Int) = (y : Int) * Z * Z * Z by push_cast; rfl]
    exact int_mod_mul_l (int_mod_mul_l (int_mod_mul_l hy.symm))
  rw [← Int.natCast_emod, ← Int.natCast_emod] at h1
  have h3 := toFp'_eq_iff.mpr (Int.ofNat.inj h1)
  rw [h3]
  apply Fin.ext
  simp [toFp', Fin.val_mul, Nat.mul_assoc]

private theorem toFp'_zero : toFp' 0 = (0 : Fp) := by decide

private theorem toFp'_ne0_of_mod {a : Nat} (h : a % p256 ≠ 0) : toFp' a ≠ 0 :=
  fun h0 => h (toFp'_eq_iff.mp (h0.trans toFp'_zero.symm))

theorem jacToAff_onCurve {P : JacPt} (hP : P.onCurve) : (jacToAff P).onCurve := by
  unfold jacToAff
  by_cases hZ : P.Z % p256 = 0
  · simp [hZ, AffPt.onCurve]
  · simp only [hZ, ↓reduceIte]
    have hZ0 : P.Z ≠ 0 := fun h => hZ (by simp [h])
    have heq := hP.2.resolve_left hZ0
    obtain ⟨hxlt, hylt, hX, hY, _, _⟩ := jacToAff_rep hZ
    refine ⟨hxlt, hylt, ?_⟩
    have hZne : toFp' P.Z ≠ 0 := toFp'_ne0_of_mod hZ
    have hZ6ne : toFp' P.Z * toFp' P.Z * toFp' P.Z * (toFp' P.Z * toFp' P.Z * toFp' P.Z) ≠ 0 := by
      intro h
      rcases fp_mul_zero' h with h1 | h1 <;>
        (rcases fp_mul_zero' h1 with h2 | h2
         · rcases fp_mul_zero' h2 with h3 | h3 <;> exact hZne h3
         · exact hZne h2)
    have hCur : toFp' P.Y * toFp' P.Y =
        toFp' P.X * toFp' P.X * toFp' P.X +
          toFp' a256 * (toFp' P.X * (toFp' P.Z * toFp' P.Z * (toFp' P.Z * toFp' P.Z))) +
        toFp' b256 * (toFp' P.Z * toFp' P.Z * (toFp' P.Z * toFp' P.Z) * (toFp' P.Z * toFp' P.Z)) :=
          by
      have := congrArg toFp' heq
      simp only [toFp'_sqr, toFp'_add, toFp'_mul] at this
      exact this
    have hAffFp : toFp' (fpSqr (jacToAffPair P).2) =
        toFp' (fpAdd (fpAdd (fpMul (fpSqr (jacToAffPair P).1) (jacToAffPair P).1)
          (fpMul a256 (jacToAffPair P).1)) b256) := by
      simp only [toFp'_sqr, toFp'_add, toFp'_mul]
      exact fp_cancel_l' hZ6ne (by rw [hX, hY] at hCur; grobner)
    have hm := toFp'_eq_iff.mp hAffFp
    rwa [Nat.mod_eq_of_lt (fpSqr_lt _), Nat.mod_eq_of_lt (fpAdd_lt _ _)] at hm

theorem jacToAff_double {P : JacPt} (_hP : P.onCurve) :
    jacToAff (jacDouble P) = p256AffAdd (jacToAff P) (jacToAff P) := by
  by_cases hZ : P.Z % p256 = 0
  · simp [jacToAff, hZ, jacDouble_inf hZ, p256AffAdd_inf_left]
  · obtain ⟨hxlt, hylt, hX, hY, hXi, hYi⟩ := jacToAff_rep hZ
    have hPaff : jacToAff P = .pt (jacToAffPair P).1 (jacToAffPair P).2 := by
      simp [jacToAff, hZ]
    rw [hPaff]
    let x1 := (jacToAffPair P).1
    let y1 := (jacToAffPair P).2
    by_cases hy0 : (y1 + y1) % p256 = 0
    · have hY0 : P.Y % p256 = 0 := by
        have h2y : (2 : Fp) * toFp' y1 = 0 := by
          have : toFp' (fpAdd y1 y1) = 0 := toFp'_eq_iff.mpr (by simpa [fpAdd] using hy0)
          rw [toFp'_add] at this
          grobner
        have hy10 : toFp' y1 = 0 := fp_cancel_l' (by decide : (2 : Fp) ≠ 0) (h2y.trans (by grobner))
        have hP0 : toFp' P.Y = toFp' 0 := by
          rw [hY, hy10, toFp'_zero]
          grobner
        exact toFp'_eq_iff.mp hP0
      simp [jacToAff, jacDouble_two_torsion hY0, p256AffAdd, hy0, y1]
    · let lam := fpMul (fpSub (fpMul 3 (fpSqr x1)) 3) (fpInv (fpAdd y1 y1))
      let x3 := fpSub (fpSqr lam) (fpAdd x1 x1)
      let y3 := fpSub (fpMul lam (fpSub x1 x3)) y1
      have h2yne : fpAdd y1 y1 % p256 ≠ 0 := by rwa [fpAdd, Nat.mod_mod]
      have hinv := toFp'_fpInv_mul h2yne
      have hlamFp : 2 * toFp' y1 * toFp' lam = 3 * toFp' x1 * toFp' x1 - 3 := by
        have h2y : toFp' (fpAdd y1 y1) = 2 * toFp' y1 := by
          rw [toFp'_add]
          grobner
        have h3 : toFp' 3 = (3 : Fp) := by decide
        have hl : toFp' lam = (3 * toFp' x1 * toFp' x1 - 3) * toFp' (fpInv (fpAdd y1 y1)) := by
          dsimp only [lam]
          rw [toFp'_mul, toFp'_sub, toFp'_mul, toFp'_sqr, h3]
          grobner
        rw [h2y] at hinv
        grobner
      have hlamI : (2 * (y1 : Int) * lam) % (p256 : Int) =
        (3 * (x1 : Int) * x1 - 3) % (p256 : Int) := by
        have hm :=
          toFp'_eq_iff.mp (show toFp' (2 * y1 * lam) = toFp' (fpSub (fpMul 3 (fpSqr x1)) 3) by
          have h3 : toFp' 3 = (3 : Fp) := by decide
          rw [toFp'_sub, toFp'_mul, toFp'_sqr, h3]
          have : toFp' (2 * y1 * lam) = 2 * toFp' y1 * toFp' lam := by
            apply Fin.ext; simp [toFp', Fin.val_mul]; ac_rfl
          rw [this, hlamFp]; grobner)
        have hsub : ((fpSub (fpMul 3 (fpSqr x1)) 3 : Nat) : Int) % (p256 : Int) =
            (3 * (x1 : Int) * x1 - 3) % (p256 : Int) := by
          rw [fpSub_int_cast, Int.sub_emod, fpMul_int_cast, Int.mul_emod, fpSqr_int_cast,
            ← Int.mul_emod, ← Int.sub_emod]
          congr 1
          grobner
        have hL : (2 * (y1 : Int) * lam) % (p256 : Int) = ((2 * y1 * lam % p256 : Nat) : Int) := by
          rw [Int.natCast_emod]
          push_cast
          rfl
        have hR : ((fpSub (fpMul 3 (fpSqr x1)) 3 % p256 : Nat) : Int) =
            (3 * (x1 : Int) * x1 - 3) % (p256 : Int) := by
          rw [Int.natCast_emod]
          exact hsub
        rw [hL, hm, hR]
      obtain ⟨hZd, hXd, hYd⟩ := jacDouble_affine P x1 y1 lam hXi hYi hlamI
      have hZne : toFp' P.Z ≠ 0 := toFp'_ne0_of_mod hZ
      have hZ3ne : (jacDouble P).Z % p256 ≠ 0 := by
        intro h0
        have h2y0 : toFp' (2 * y1 * P.Z * P.Z * P.Z * P.Z) = 0 := by
          have hcast : ((2 * y1 * P.Z * P.Z * P.Z * P.Z : Nat) : Int) =
              2 * (y1 : Int) * P.Z * P.Z * P.Z * P.Z := by
                push_cast
                rfl
          have hm : (2 * y1 * P.Z * P.Z * P.Z * P.Z) % p256 = 0 := by
            have hI : ((2 * y1 * P.Z * P.Z * P.Z * P.Z : Nat) : Int) % (p256 : Int) = 0 := by
              rw [hcast, ← hZd, ← Int.natCast_emod, h0]
              rfl
            rw [← Int.natCast_emod] at hI
            exact Int.ofNat.inj hI
          exact (toFp'_eq_iff.mpr hm).trans toFp'_zero
        have hf : (2 : Fp) * toFp' y1 * toFp' P.Z * toFp' P.Z * toFp' P.Z * toFp' P.Z = 0 := by
          have h2 : toFp' 2 = (2 : Fp) := by decide
          rw [← h2y0, ← h2]
          simp only [← toFp'_mul]
          apply Fin.ext
          simp [toFp', fpMul]
        have hyne' : (2 : Fp) * toFp' y1 ≠ 0 := fun h => h2yne (by
          have : toFp' (fpAdd y1 y1) = toFp' 0 := by rw [toFp'_add, toFp'_zero]; grobner
          simpa [fpAdd] using toFp'_eq_iff.mp this)
        rcases fp_mul_zero' hf with h | h
        · rcases fp_mul_zero' h with h | h
          · rcases fp_mul_zero' h with h | h
            · rcases fp_mul_zero' h with h | h
              · exact hyne' h
              · exact hZne h
            · exact hZne h
          · exact hZne h
        · exact hZne h
      have hx3I : (x3 : Int) % (p256 : Int) = ((lam : Int) * lam - 2 * x1) % (p256 : Int) := by
        dsimp only [x3]
        exact (fpSub_int_cast _ _).trans ((int_mod_sub_l (fpSqr_int_cast lam)).trans
          ((int_mod_sub_r (fpAdd_int_cast x1 x1)).trans (by congr 1; omega)))
      have hy3I : (y3 : Int) % (p256 : Int) =
          ((lam : Int) * (x1 - ((lam : Int) * lam - 2 * x1)) - y1) % (p256 : Int) := by
        dsimp only [y3]
        exact (fpSub_int_cast _ _).trans (int_mod_sub_l
          ((fpMul_int_cast _ _).trans (int_mod_mul_r
            ((fpSub_int_cast _ _).trans (int_mod_sub_r hx3I)))))
      have hXfp := toFp'_eq_of_int_mul2 hXd hx3I
      have hYfp := toFp'_eq_of_int_mul3 hYd hy3I
      rw [jacToAff_eq_of_rep hZ3ne (fpSub_lt _ _) (fpSub_lt _ _) hXfp hYfp]
      simp [p256AffAdd, hy0, lam, x3, x1, y1]

theorem jacToAff_add {P Q : JacPt} (hP : P.onCurve) (hQ : Q.onCurve) :
    jacToAff (jacAdd P Q) = p256AffAdd (jacToAff P) (jacToAff Q) := by
  by_cases hPZ : P.Z % p256 = 0
  · rw [jacAdd_left_inf hPZ hQ.1]
    simp [jacToAff, hPZ, p256AffAdd_inf_left]
  · by_cases hQZ : Q.Z % p256 = 0
    · rw [jacAdd_right_inf hPZ hP.1 hQZ]
      simp [jacToAff, hQZ, p256AffAdd_inf_right]
    · obtain ⟨hx1, hy1, hX1, hY1, hX1i, hY1i⟩ := jacToAff_rep hPZ
      obtain ⟨hx2, hy2, hX2, hY2, hX2i, hY2i⟩ := jacToAff_rep hQZ
      have hPa : jacToAff P = .pt (jacToAffPair P).1 (jacToAffPair P).2 := by simp [jacToAff, hPZ]
      have hQa : jacToAff Q = .pt (jacToAffPair Q).1 (jacToAffPair Q).2 := by simp [jacToAff, hQZ]
      rw [hPa, hQa]
      let x1 := (jacToAffPair P).1
      let y1 := (jacToAffPair P).2
      let x2 := (jacToAffPair Q).1
      let y2 := (jacToAffPair Q).2
      have hPzne := toFp'_ne0_of_mod hPZ
      have hQzne := toFp'_ne0_of_mod hQZ
      have hH_fp : toFp' (jacAddCore P Q).2.1 =
          (toFp' x2 - toFp' x1) * (toFp' P.Z * toFp' P.Z * (toFp' Q.Z * toFp' Q.Z)) := by
        dsimp only [jacAddCore]
        rw [toFp'_sub, toFp'_mul, toFp'_sqr, toFp'_mul, toFp'_sqr, hX1,
          hX2]
        grobner
      have hR_fp : toFp' (jacAddCore P Q).2.2 =
          (toFp' y2 - toFp' y1) * (toFp' P.Z * toFp' P.Z * toFp' P.Z *
            (toFp' Q.Z * toFp' Q.Z * toFp' Q.Z)) := by
        dsimp only [jacAddCore]
        rw [toFp'_sub, toFp'_mul, toFp'_mul, toFp'_sqr, toFp'_mul, toFp'_mul, toFp'_sqr, hY1, hY2]
        grobner
      have hZ2ne : toFp' P.Z * toFp' P.Z * (toFp' Q.Z * toFp' Q.Z) ≠ 0 := by
        intro h
        rcases fp_mul_zero' h with h1 | h1 <;>
          (rcases fp_mul_zero' h1 with h2 | h2 <;> first | exact hPzne h2 | exact hQzne h2)
      have hZ3ne : toFp' P.Z * toFp' P.Z * toFp' P.Z * (toFp' Q.Z * toFp' Q.Z * toFp' Q.Z) ≠ 0 := by
        intro h
        rcases fp_mul_zero' h with h1 | h1 <;>
          (rcases fp_mul_zero' h1 with h2 | h2
           · rcases fp_mul_zero' h2 with h3 | h3 <;> first | exact hPzne h3 | exact hQzne h3
           · first | exact hPzne h2 | exact hQzne h2)
      have hH0_iff : (jacAddCore P Q).2.1 = 0 ↔ x1 = x2 := by
        have hlt : (jacAddCore P Q).2.1 < p256 := fpSub_lt _ _
        constructor
        · intro h0
          have hfp : toFp' (jacAddCore P Q).2.1 = 0 := by
            rw [h0]
            exact toFp'_zero
          rw [hH_fp] at hfp
          rcases fp_mul_zero' hfp with hdx | hz
          · have hm := toFp'_eq_iff.mp (show toFp' x1 = toFp' x2 by grobner)
            rwa [Nat.mod_eq_of_lt hx1, Nat.mod_eq_of_lt hx2] at hm
          · exact absurd hz hZ2ne
        · intro hxEq
          have hfp : toFp' (jacAddCore P Q).2.1 = toFp' 0 := by
            rw [hH_fp, hxEq, toFp'_zero]
            grobner
          have hm := toFp'_eq_iff.mp hfp
          rwa [Nat.mod_eq_of_lt hlt, Nat.zero_mod] at hm
      have hR0_iff : (jacAddCore P Q).2.2 = 0 ↔ y1 = y2 := by
        have hlt : (jacAddCore P Q).2.2 < p256 := fpSub_lt _ _
        constructor
        · intro h0
          have hfp : toFp' (jacAddCore P Q).2.2 = 0 := by
            rw [h0]
            exact toFp'_zero
          rw [hR_fp] at hfp
          rcases fp_mul_zero' hfp with hdy | hz
          · have hm := toFp'_eq_iff.mp (show toFp' y1 = toFp' y2 by grobner)
            rwa [Nat.mod_eq_of_lt hy1, Nat.mod_eq_of_lt hy2] at hm
          · exact absurd hz hZ3ne
        · intro hyEq
          have hfp : toFp' (jacAddCore P Q).2.2 = toFp' 0 := by
            rw [hR_fp, hyEq, toFp'_zero]
            grobner
          have hm := toFp'_eq_iff.mp hfp
          rwa [Nat.mod_eq_of_lt hlt, Nat.zero_mod] at hm
      unfold jacAdd
      simp only [hPZ, hQZ, ↓reduceIte]
      by_cases hxEq : x1 = x2
      · have hH0 : (jacAddCore P Q).2.1 = 0 := hH0_iff.mpr hxEq
        by_cases hyEq : y1 = y2
        · have hR0 : (jacAddCore P Q).2.2 = 0 := hR0_iff.mpr hyEq
          simp only [hH0, hR0, and_self, ↓reduceIte]
          rw [jacToAff_double hP, hPa]
          change p256AffAdd (.pt x1 y1) (.pt x1 y1) = p256AffAdd (.pt x1 y1) (.pt x2 y2)
          rw [hxEq, hyEq]
        · have hRne : (jacAddCore P Q).2.2 ≠ 0 := fun h => hyEq (hR0_iff.mp h)
          simp only [hRne, and_false, ↓reduceIte]
          have hZ0 : (jacAddCore P Q).1.Z % p256 = 0 := by
            change fpMul (fpMul P.Z Q.Z) (jacAddCore P Q).2.1 % p256 = 0
            rw [hH0]
            simp [fpMul]
          have hPcur := jacToAff_onCurve hP
          rw [hPa] at hPcur
          have hQcur := jacToAff_onCurve hQ
          rw [hQa] at hQcur
          have hySum0 : (y1 + y2) % p256 = 0 := by
            have h1 := congrArg toFp' hPcur.2.2
            have h2 := congrArg toFp' hQcur.2.2
            rw [toFp'_sqr] at h1 h2
            have hR12 : toFp' (fpAdd (fpAdd (fpMul (fpSqr x1) x1) (fpMul a256 x1)) b256) =
                toFp' (fpAdd (fpAdd (fpMul (fpSqr x2) x2) (fpMul a256 x2)) b256) := by
              rw [hxEq]
            have hsqEq : toFp' y1 * toFp' y1 = toFp' y2 * toFp' y2 :=
              h1.trans (hR12.trans h2.symm)
            rcases fp_mul_zero' (show (toFp' y1 - toFp' y2) * (toFp' y1 + toFp' y2) = 0 by
              grobner) with hsub | hadd
            · exfalso
              apply hyEq
              have hm := toFp'_eq_iff.mp (show toFp' y1 = toFp' y2 by grobner)
              rwa [Nat.mod_eq_of_lt hy1, Nat.mod_eq_of_lt hy2] at hm
            · have hfp : toFp' (fpAdd y1 y2) = toFp' 0 := by
                rw [toFp'_add, toFp'_zero]
                exact hadd
              simpa [fpAdd] using toFp'_eq_iff.mp hfp
          simp [jacToAff, hZ0, p256AffAdd, hxEq, hySum0, x1, y1, x2, y2]
      · have hHne : (jacAddCore P Q).2.1 ≠ 0 := fun h => hxEq (hH0_iff.mp h)
        simp only [hHne, false_and, ↓reduceIte]
        have hxModNe : x1 % p256 ≠ x2 % p256 := by
          rwa [Nat.mod_eq_of_lt hx1, Nat.mod_eq_of_lt hx2]
        have hdxNe : fpSub x2 x1 % p256 ≠ 0 := by
          intro h0
          have hfp : toFp' x2 - toFp' x1 = 0 := by
            rw [← toFp'_sub]
            exact (toFp'_eq_iff.mpr h0).trans toFp'_zero
          exact hxModNe (toFp'_eq_iff.mp (by grobner))
        let lam := fpMul (fpSub y2 y1) (fpInv (fpSub x2 x1))
        let x3 := fpSub (fpSub (fpSqr lam) x1) x2
        let y3 := fpSub (fpMul lam (fpSub x1 x3)) y1
        have hinv := toFp'_fpInv_mul hdxNe
        have hlamFp : (toFp' x2 - toFp' x1) * toFp' lam = toFp' y2 - toFp' y1 := by
          have hl : toFp' lam = (toFp' y2 - toFp' y1) * toFp' (fpInv (fpSub x2 x1)) := by
            dsimp only [lam]
            rw [toFp'_mul, toFp'_sub]
          rw [toFp'_sub] at hinv
          grobner
        have hlamI : (((x2 : Int) - x1) * lam) % (p256 : Int) = ((y2 : Int) - y1) % (p256 : Int) :=
          by
          have h1 : toFp' (fpMul (fpSub x2 x1) lam) = toFp' (fpSub y2 y1) := by
            rw [toFp'_mul, toFp'_sub, toFp'_sub, hlamFp]
          have hm := toFp'_eq_iff.mp h1
          have hL : (((x2 : Int) - x1) * lam) % (p256 : Int) =
              ((fpMul (fpSub x2 x1) lam % p256 : Nat) : Int) := by
            rw [Int.natCast_emod]
            exact (int_mod_mul_l (fpSub_int_cast x2 x1).symm).trans (fpMul_int_cast _ _).symm
          have hR : ((fpSub y2 y1 % p256 : Nat) : Int) = ((y2 : Int) - y1) % (p256 : Int) := by
            rw [Int.natCast_emod]
            exact fpSub_int_cast y2 y1
          rw [hL, hm, hR]
        obtain ⟨hZa, hXa, hYa⟩ := jacAddCore_affine P Q x1 y1 x2 y2 lam hX1i hY1i hX2i hY2i hlamI
        have hZaNe : (jacAddCore P Q).1.Z % p256 ≠ 0 := by
          intro h0
          have hfp : toFp' (jacAddCore P Q).1.Z = 0 := (toFp'_eq_iff.mpr h0).trans toFp'_zero
          have hzdef : toFp' (jacAddCore P Q).1.Z =
              toFp' P.Z * toFp' Q.Z * toFp' (jacAddCore P Q).2.1 := by
            dsimp only [jacAddCore]
            rw [toFp'_mul, toFp'_mul]
          rw [hzdef] at hfp
          rcases fp_mul_zero' hfp with h1 | h2
          · rcases fp_mul_zero' h1 with h1 | h1
            · exact hPzne h1
            · exact hQzne h1
          · exact hHne (by
              have hm := toFp'_eq_iff.mp (h2.trans toFp'_zero.symm)
              have hlt : (jacAddCore P Q).2.1 < p256 := fpSub_lt _ _
              rwa [Nat.mod_eq_of_lt hlt, Nat.zero_mod] at hm)
        have hx3I : (x3 : Int) % (p256 : Int) = ((lam : Int) * lam - x1 - x2) % (p256 : Int) := by
          dsimp only [x3]
          exact (fpSub_int_cast _ _).trans (int_mod_sub_l
            ((fpSub_int_cast _ _).trans (int_mod_sub_l (fpSqr_int_cast lam))))
        have hy3I : (y3 : Int) % (p256 : Int) =
            ((lam : Int) * (x1 - ((lam : Int) * lam - x1 - x2)) - y1) % (p256 : Int) := by
          dsimp only [y3]
          exact (fpSub_int_cast _ _).trans (int_mod_sub_l
            ((fpMul_int_cast _ _).trans (int_mod_mul_r
              ((fpSub_int_cast _ _).trans (int_mod_sub_r hx3I)))))
        have hXfp := toFp'_eq_of_int_mul2 hXa hx3I
        have hYfp := toFp'_eq_of_int_mul3 hYa hy3I
        rw [jacToAff_eq_of_rep hZaNe (fpSub_lt _ _) (fpSub_lt _ _) hXfp hYfp]
        simp [p256AffAdd, hxModNe, lam, x3, x1, y1, x2, y2]

theorem jacScalarMulLoop_onCurve (k : Nat) {P : JacPt} (hP : P.onCurve) :
    ∀ rem acc, acc.onCurve → (jacScalarMulLoop k P rem acc).onCurve
  | 0, _, ha => ha
  | rem + 1, acc, ha => by
    rw [jacScalarMulLoop_succ]
    refine jacScalarMulLoop_onCurve k hP rem _ ?_
    unfold jacScalarStep
    split
    · exact jacDouble_onCurve ha
    · exact jacAdd_onCurve (jacDouble_onCurve ha) hP

theorem jacToAff_scalarMulLoop (k : Nat) {P : JacPt} (hP : P.onCurve) :
    ∀ rem acc, acc.onCurve →
      jacToAff (jacScalarMulLoop k P rem acc) =
        p256AffAdd (p256AffNMul (2 ^ rem) (jacToAff acc))
          (p256AffNMul (k % 2 ^ rem) (jacToAff P))
  | 0, acc, _ => by
    simp [jacScalarMulLoop, Nat.mod_one, p256AffNMul, p256AffAdd_inf_left, p256AffAdd_inf_right]
  | rem + 1, acc, hacc => by
    rw [jacScalarMulLoop_succ]
    have hA := jacToAff_onCurve hacc
    have hPa := jacToAff_onCurve hP
    have hstepOn : (jacScalarStep ((k / 2 ^ rem) % 2) P acc).onCurve := by
      unfold jacScalarStep
      split
      · exact jacDouble_onCurve hacc
      · exact jacAdd_onCurve (jacDouble_onCurve hacc) hP
    rw [jacToAff_scalarMulLoop k hP rem _ hstepOn]
    have hbit : k % 2 ^ (rem + 1) = 2 ^ rem * ((k / 2 ^ rem) % 2) + k % 2 ^ rem := by
      have h2 : 2 ^ (rem + 1) = 2 ^ rem * 2 := by rw [Nat.pow_succ]
      rw [h2, Nat.mod_mul, Nat.add_comm]
    have h2m : ∀ (m : Nat) (Q : AffPt), Q.onCurve →
        p256AffNMul m (p256AffAdd Q Q) = p256AffNMul (2 * m) Q := fun m Q hQ => by
      induction m with
      | zero => rfl
      | succ m ih =>
        rw [p256AffNMul, ih, show 2 * (m + 1) = 2 * m + 2 by omega, p256AffNMul_add hQ,
          show p256AffNMul 2 Q = p256AffAdd Q Q by simp [p256AffNMul, p256AffAdd_inf_left]]
    unfold jacScalarStep
    by_cases hb : (k / 2 ^ rem) % 2 = 0
    · simp only [hb, ↓reduceIte, Nat.mul_zero, Nat.zero_add] at hbit ⊢
      rw [jacToAff_double hacc, hbit, h2m (2 ^ rem) _ hA,
        show 2 * 2 ^ rem = 2 ^ (rem + 1) by rw [Nat.pow_succ]; omega]
    · have hb1 : (k / 2 ^ rem) % 2 = 1 := by omega
      rw [hb1] at hbit ⊢
      simp only [Nat.mul_one, show (1 : Nat) ≠ 0 by decide, ↓reduceIte] at hbit ⊢
      rw [jacToAff_add (jacDouble_onCurve hacc) hP, jacToAff_double hacc, hbit,
        p256AffNMul_add hPa (2 ^ rem) (k % 2 ^ rem)]
      have hdist : ∀ (m : Nat) (X Y : AffPt), X.onCurve → Y.onCurve →
          p256AffNMul m (p256AffAdd X Y) = p256AffAdd (p256AffNMul m X) (p256AffNMul m Y) := by
        intro m X Y hX hY
        induction m with
        | zero => rfl
        | succ m ih =>
          have h1 := p256AffNMul_onCurve hX m
          have h2 := p256AffNMul_onCurve hY m
          rw [p256AffNMul, ih, p256AffNMul, p256AffNMul,
            p256AffAdd_assoc h1 h2 (p256AffAdd_onCurve hX hY),
            ← p256AffAdd_assoc h2 hX hY, p256AffAdd_comm h2 hX,
            p256AffAdd_assoc hX h2 hY, ← p256AffAdd_assoc h1 hX (p256AffAdd_onCurve h2 hY)]
      rw [hdist (2 ^ rem) _ _ (p256AffAdd_onCurve hA hA) hPa, h2m (2 ^ rem) _ hA,
        show 2 * 2 ^ rem = 2 ^ (rem + 1) by rw [Nat.pow_succ]; omega,
        p256AffAdd_assoc (p256AffNMul_onCurve hA _) (p256AffNMul_onCurve hPa _)
          (p256AffNMul_onCurve hPa _)]

theorem G_jac_onCurve : (⟨Gx, Gy, 1⟩ : JacPt).onCurve := by
  refine ⟨⟨by decide, by decide, by decide⟩, Or.inr ?_⟩
  decide

theorem jacToAff_G_jac : jacToAff ⟨Gx, Gy, 1⟩ = G_aff := by
  have h1 : toFp' 1 = (1 : Fp) := by decide
  exact jacToAff_eq_of_rep (show 1 % p256 ≠ 0 by decide)
    (by decide : Gx < p256) (by decide : Gy < p256)
    (by dsimp only; rw [h1]; grobner) (by dsimp only; rw [h1]; grobner)

/-- Exact link between `p256AffNMul k G_aff` and `FiatCrypto.P256Ecc.CurveMath.jacScalarMulLoop`
(for all `k < 2^256`). -/
theorem jacToAff_scalarMul_G {k : Nat} (hk : k < 2 ^ 256) :
    jacToAff (jacScalarMulLoop k ⟨Gx, Gy, 1⟩ 256 JacPt.inf) = p256AffNMul k G_aff := by
  have hinf : JacPt.inf.onCurve := ⟨⟨p256_pos, p256_pos, p256_pos⟩, Or.inl rfl⟩
  have hinfAff : jacToAff JacPt.inf = .inf := by simp [jacToAff, JacPt.inf]
  have hinfN : p256AffNMul (2 ^ 256) .inf = .inf := by
    have h0 : ∀ n, p256AffNMul n .inf = .inf := fun n => by
      induction n with | zero => rfl | succ m ih => simp [p256AffNMul, ih, p256AffAdd_inf_left]
    exact h0 _
  rw [jacToAff_scalarMulLoop k G_jac_onCurve 256 JacPt.inf hinf, hinfAff, hinfN,
    p256AffAdd_inf_left, jacToAff_G_jac, Nat.mod_eq_of_lt hk]

/-- Kernel certificate: `[n256]G = O` on NIST P-256 (`jacScalarMulLoop n256 G`). -/
theorem jacScalarMul_n256_G_inf :
    (jacScalarMulLoop n256 ⟨Gx, Gy, 1⟩ 256 JacPt.inf).Z % p256 = 0 := by
  decide +kernel

theorem p256AffZMul_n256_G : p256AffZMul (n256 : Int) G_aff = .inf := by
  have h1 := jacToAff_scalarMul_G n256_lt_pow256
  have h2 : jacToAff (jacScalarMulLoop n256 ⟨Gx, Gy, 1⟩ 256 JacPt.inf) = .inf := by
    simp [jacToAff, jacScalarMul_n256_G_inf]
  rw [h2] at h1
  simpa [p256AffZMul] using h1.symm

private theorem p256AffNMul_gcd_inf {P : AffPt} (hP : P.onCurve) :
    ∀ s a b : Nat, a + b = s → p256AffNMul a P = .inf → p256AffNMul b P = .inf →
      p256AffNMul (Nat.gcd a b) P = .inf := by
  intro s
  induction s using Nat.strongRecOn with
  | ind s ih =>
    intro a b hsum ha hb
    have hsub : ∀ x y : Nat, y ≤ x → p256AffNMul x P = .inf → p256AffNMul y P = .inf →
        p256AffNMul (x - y) P = .inf := fun x y hle hx hy => by
      have h1 : p256AffNMul x P = p256AffAdd (p256AffNMul (x - y) P) (p256AffNMul y P) := by
        rw [← p256AffNMul_add hP, Nat.sub_add_cancel hle]
      rw [hx, hy, p256AffAdd_inf_right] at h1
      exact h1.symm
    cases b with
    | zero => simpa using ha
    | succ b' =>
      by_cases hle : b' + 1 ≤ a
      · have hG : Nat.gcd a (b' + 1) = Nat.gcd (a - (b' + 1)) (b' + 1) := by
          conv =>
            lhs
            rw [show a = (a - (b' + 1)) + (b' + 1) by omega, Nat.gcd_add_self_left]
        rw [hG]
        exact ih _ (by omega) _ _ rfl (hsub _ _ hle ha hb) hb
      · cases a with
        | zero => simpa using hb
        | succ a' =>
          rw [Nat.gcd_comm]
          have hG : Nat.gcd (b' + 1) (a' + 1) = Nat.gcd (b' + 1 - (a' + 1)) (a' + 1) := by
            conv =>
              lhs
              rw [show b' + 1 = (b' + 1 - (a' + 1)) + (a' + 1) by omega,
                Nat.gcd_add_self_left]
          rw [hG]
          exact ih _ (by omega) _ _ rfl (hsub _ _ (by omega) hb ha) ha

/-- Prime-order exact subgroup characterization: `[z]G = O ↔ n256 ∣ z`. -/
theorem p256AffZMul_G_eq_inf_iff (z : Int) :
    p256AffZMul z G_aff = .inf ↔ (n256 : Int) ∣ z := by
  constructor
  · intro hz
    have hzNat : p256AffNMul z.natAbs G_aff = .inf := by
      unfold p256AffZMul at hz
      by_cases hp : 0 ≤ z
      · simp only [hp, ↓reduceIte] at hz
        rwa [show z.natAbs = z.toNat by omega]
      · simp only [hp, ↓reduceIte] at hz
        have h1 := congrArg p256AffNeg hz
        rw [p256AffNeg_neg (p256AffNMul_onCurve G_onCurve _)] at h1
        rwa [show z.natAbs = (-z).toNat by omega]
    have hnNat : p256AffNMul n256 G_aff = .inf := by
      simpa [p256AffZMul] using p256AffZMul_n256_G
    have hPrimeDvd : ∀ {p a : Nat}, (∀ d, d ∣ p → d = 1 ∨ d = p) → p256AffNMul a G_aff = .inf →
        p256AffNMul p G_aff = .inf → p ∣ a := fun {p a} hp haInf hpInf => by
      have hg := p256AffNMul_gcd_inf G_onCurve (a + p) a p rfl haInf hpInf
      rcases hp (Nat.gcd a p) (Nat.gcd_dvd_right a p) with h1 | hpeq
      · rw [h1] at hg
        simp [p256AffNMul, p256AffAdd_inf_left, G_aff] at hg
      · exact hpeq ▸ Nat.gcd_dvd_left a p
    exact Int.dvd_natAbs.mp (Int.ofNat_dvd.mpr (hPrimeDvd n256_isPrime.2 hzNat hnNat))
  · rintro ⟨q, rfl⟩
    rw [Int.mul_comm, p256AffZMul_mul G_onCurve q (n256 : Int), p256AffZMul_n256_G]
    have hN : ∀ m, p256AffNMul m .inf = .inf := fun m => by
      induction m with | zero => rfl | succ k ih => simp [p256AffNMul, ih, p256AffAdd_inf_left]
    unfold p256AffZMul
    split <;> simp [hN, p256AffNeg]

theorem p256AffZMul_G_x_ne {a b : Int} {x1 y1 x2 y2 : Nat}
    (ha : p256AffZMul a G_aff = .pt x1 y1) (hb : p256AffZMul b G_aff = .pt x2 y2)
    (hadd : (a + b) % (n256 : Int) ≠ 0) (hsub : (a - b) % (n256 : Int) ≠ 0) :
    x1 % p256 ≠ x2 % p256 := by
  intro hxEq
  have h1 := ha ▸ p256AffZMul_onCurve G_onCurve a
  have h2 := hb ▸ p256AffZMul_onCurve G_onCurve b
  have hxe : x1 = x2 := by rwa [Nat.mod_eq_of_lt h1.1, Nat.mod_eq_of_lt h2.1] at hxEq
  have hc1 := congrArg toFp' h1.2.2
  have hc2 := congrArg toFp' h2.2.2
  rw [toFp'_sqr] at hc1 hc2
  rw [hxe] at hc1
  rcases fp_mul_zero' (show (toFp' y1 - toFp' y2) * (toFp' y1 + toFp' y2) = 0 by
    rw [← hc2] at hc1; grobner) with hysub | hyadd
  · have hye : y1 = y2 := by
      have hm := toFp'_eq_iff.mp (show toFp' y1 = toFp' y2 by grobner)
      rwa [Nat.mod_eq_of_lt h1.2.1, Nat.mod_eq_of_lt h2.2.1] at hm
    have hpt : p256AffZMul a G_aff = p256AffZMul b G_aff := by rw [ha, hb, hxe, hye]
    have h0 : p256AffZMul (a - b) G_aff = .inf := by
      rw [Int.sub_eq_add_neg, p256AffZMul_add G_onCurve, p256AffZMul_neg G_onCurve, hpt,
        p256AffAdd_neg_right (p256AffZMul_onCurve G_onCurve b)]
    exact hsub (Int.emod_eq_zero_of_dvd ((p256AffZMul_G_eq_inf_iff _).mp h0))
  · have hsum0 : (y1 + y2) % p256 = 0 := by
      have hfp : toFp' (fpAdd y1 y2) = toFp' 0 := by
        rw [toFp'_add, toFp'_zero]
        exact hyadd
      simpa [fpAdd] using toFp'_eq_iff.mp hfp
    have h0 : p256AffZMul (a + b) G_aff = .inf := by
      rw [p256AffZMul_add G_onCurve, ha, hb]
      simp [p256AffAdd, hxEq, hsum0]
    exact hadd (Int.emod_eq_zero_of_dvd ((p256AffZMul_G_eq_inf_iff _).mp h0))

/-- For every valid scalar `1 ≤ k < n256`, `[oddAdjustN256 k]G` is a finite point `.pt x y`
whose canonical x-coordinate `x` equals BOTH `(p256ScalarMul k Gx Gy).1` AND
`(jacToAffPair (BoringSsl.Ref.ecdsaJacScalarMul k (ecdsaJacOfAff Gx Gy))).1`! -/
theorem p256AffZMul_oddAdjust_x {k : Nat} (hk1 : 1 ≤ k) (hk_lt : k < n256) :
    ∃ x y,
      p256AffZMul (oddAdjustN256 k : Int) G_aff = .pt x y ∧
      x < p256 ∧ y < p256 ∧
      x = (p256ScalarMul k Gx Gy).1 ∧
      x = (jacToAffPair (ecdsaJacScalarMul k (ecdsaJacOfAff Gx Gy))).1 := by
  have hk_nz : ¬ (n256 : Int) ∣ (k : Int) := by
    intro hd
    have hle := Nat.le_of_dvd (by omega) (Int.ofNat_dvd.mp hd)
    omega
  have hk_lt256 : k < 2 ^ 256 := Nat.lt_trans hk_lt n256_lt_pow256
  have hneInf : p256AffZMul (k : Int) G_aff ≠ .inf := fun h =>
    hk_nz ((p256AffZMul_G_eq_inf_iff _).mp h)
  have hjac := jacToAff_scalarMul_G hk_lt256
  have hZne : (jacScalarMulLoop k ⟨Gx, Gy, 1⟩ 256 JacPt.inf).Z % p256 ≠ 0 := by
    intro h0
    apply hneInf
    have : jacToAff (jacScalarMulLoop k ⟨Gx, Gy, 1⟩ 256 JacPt.inf) = .inf := by
      simp [jacToAff, h0]
    rw [hjac] at this
    simpa [p256AffZMul] using this
  have hPtK : p256AffZMul (k : Int) G_aff =
      .pt (jacToAffPair (jacScalarMulLoop k ⟨Gx, Gy, 1⟩ 256 JacPt.inf)).1
          (jacToAffPair (jacScalarMulLoop k ⟨Gx, Gy, 1⟩ 256 JacPt.inf)).2 := by
    have : jacToAff (jacScalarMulLoop k ⟨Gx, Gy, 1⟩ 256 JacPt.inf) =
        .pt (jacToAffPair (jacScalarMulLoop k ⟨Gx, Gy, 1⟩ 256 JacPt.inf)).1
            (jacToAffPair (jacScalarMulLoop k ⟨Gx, Gy, 1⟩ 256 JacPt.inf)).2 := by
      simp [jacToAff, hZne]
    rw [hjac] at this
    simpa [p256AffZMul] using this
  have hOnK := hPtK ▸ p256AffZMul_onCurve G_onCurve (k : Int)
  have hEqBssl : p256ScalarMul k Gx Gy =
      jacToAffPair (ecdsaJacScalarMul k (ecdsaJacOfAff Gx Gy)) := by
    unfold p256ScalarMul ecdsaJacScalarMul ecdsaJacOfAff
    simp only [Nat.mod_eq_of_lt (by decide : Gx < p256), Nat.mod_eq_of_lt (by decide : Gy < p256),
      show ¬ (Gx = 0 ∧ Gy = 0) by decide, ↓reduceIte]
  have hEqMain : (p256ScalarMul k Gx Gy).1 =
      (jacToAffPair (jacScalarMulLoop k ⟨Gx, Gy, 1⟩ 256 JacPt.inf)).1 := by
    unfold p256ScalarMul
    simp only [Nat.mod_eq_of_lt (by decide : Gx < p256), Nat.mod_eq_of_lt (by decide : Gy < p256),
      show ¬ (Gx = 0 ∧ Gy = 0) by decide, ↓reduceIte]
  unfold oddAdjustN256
  by_cases hodd : k % 2 = 1
  · simp only [hodd, ↓reduceIte]
    exact ⟨_, _, hPtK, hOnK.1, hOnK.2.1, hEqMain.symm, (hEqBssl ▸ hEqMain).symm⟩
  · simp only [hodd, ↓reduceIte]
    have hneg : p256AffZMul ((n256 - k : Nat) : Int) G_aff =
        p256AffNeg (p256AffZMul (k : Int) G_aff) := by
      rw [Int.natCast_sub (Nat.le_of_lt hk_lt), Int.sub_eq_add_neg,
        p256AffZMul_add G_onCurve, p256AffZMul_n256_G, p256AffAdd_inf_left,
        p256AffZMul_neg G_onCurve]
    rw [hneg, hPtK, p256AffNeg, Nat.mod_eq_of_lt hOnK.1]
    exact ⟨_, _, rfl, hOnK.1, fpOpp_lt _, hEqMain.symm, (hEqBssl ▸ hEqMain).symm⟩

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.XyzzKg1Bio
