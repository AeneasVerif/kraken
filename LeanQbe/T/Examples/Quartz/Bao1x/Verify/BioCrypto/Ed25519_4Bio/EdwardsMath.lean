/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Ed25519_4Bio.RodataCert
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Ed25519_1Bio.Core1EdwardsMath
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Ed25519_1Bio.Core1SafeGcdMath
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.SafeGcdConvergence
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.VexPerspective.BioCryptoContract

/-!
# 4-Core Twisted-Edwards `2×6`-Comb, Projective Negation & SafeGCD Math (`Ed25519_4Bio.EdwardsMath`)

Pure mathematical correctness proofs (`<= std3`, zero Kraken, zero hypotheses) for all phases of
`ed25519_4core_c{0,1,2,3}` across **all 256-bit scalars `r < 2^256`**:
1. `ed4CombPoint_valid_equiv`: every `2×6`-comb table point `ed4CombPoint h idx` is valid and
   projectively equivalent to `[combTableVal 6 22 h idx] B`.
2. `ed4DblNeg_valid_equiv`: 4-core projective-negation `pt_dbl` (`-X', -Y', -Z', -T'`) is valid
   and equivalent to `edPointDouble P`.
3. `ed4Madd_valid_equiv`: 4-core algebraic sign-trick `madd` (`neg = false / true`) is valid and
   equivalent to `edPointAdd P (if neg then -Q else Q)`.
4. `ed4Comb2x6_reconstruct_all256`: `combHorner 6 22 (combBits 264 (oddAdjustL r)) = oddAdjustL r`
   and `[oddAdjustL r] B ≡ edScalarmultBase r` for **ALL `r < 2^256`** (no `< 2^255` restriction!).
5. `divstep2_590_lt_pow255`: unconditional 590-step SafeGCD convergence + 20-round limb bounds
   for all `0 < g0 < 2^255` with `g0 % p25519 ≠ 0` (covering `Z_folded` without extra freeze).
6. `ed4Encode_eq_spec`: Phase 5 affine inversion + packing matches `edScalarmultBaseSpecWords`.
-/

set_option autoImplicit false
set_option exponentiation.threshold 600

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Ed25519_4Bio

open LeanQbe.T.Examples.Crypto.Ed25519
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.Boot0
  (edPointAdd_valid edPointDouble_valid edPointNeg_valid extPointEquiv_refl extPointEquiv_symm
   extPointEquiv_trans extPointEquiv_iff_aff edPointAdd_congr edPointNeg_congr aff_edPointAdd
   edNMul edZMul edNMul_valid edZMul_valid aff_edNMul_add edScalarmult_equiv_edNMul
   edPointEncode_congr p25519_prime)
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.VexPerspective
  (edScalarmultBaseSpecWords words32ToBytes bytesToWords32 bytesToWords32_words32ToBytes)
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Ed25519_1Bio
  (edCombInit_valid_equiv edDbl4S4M_eq_edPointDouble edExtMadd_valid_equiv
   edPointNeg_eq_boot0 edBasePow2 edBasePow2_valid_equiv edZMul_add_pub edZMul_neg_pub
   edZMul_double_pub edScalarmult_edL_equiv_neutral edSignedTooth iabs divstep2_round_limb_bound)
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.Concurrency
  (limbs32Val divstep2Iter safeGcdSteps590)

private abbrev ModP (x y : Int) : Prop := x % (p25519 : Int) = y % (p25519 : Int)

private theorem modP_add {a b c d : Int} (h1 : ModP a b) (h2 : ModP c d) : ModP (a + c) (b + d) :=
    by
  dsimp only [ModP] at *
  rw [Int.add_emod, h1, h2, ← Int.add_emod]

private theorem modP_sub {a b c d : Int} (h1 : ModP a b) (h2 : ModP c d) : ModP (a - c) (b - d) :=
    by
  dsimp only [ModP] at *
  rw [Int.sub_emod, h1, h2, ← Int.sub_emod]

private theorem modP_neg {a b : Int} (h : ModP a b) : ModP (-a) (-b) := by
  simpa using modP_sub (a := 0) (b := 0) rfl h

private theorem modP_mul {a b c d : Int} (h1 : ModP a b) (h2 : ModP c d) : ModP (a * c) (b * d) :=
    by
  dsimp only [ModP] at *
  rw [Int.mul_emod, h1, h2, ← Int.mul_emod]

private theorem modP_of_natMod {a b : Nat} (h : a % p25519 = b % p25519) :
    ModP (a : Int) (b : Int) := by
  dsimp only [ModP]
  rw [← Int.natCast_emod, ← Int.natCast_emod, h]

private theorem natMod_of_modP {a b : Nat} (h : ModP (a : Int) (b : Int)) :
    a % p25519 = b % p25519 := by
  dsimp only [ModP] at h
  rw [← Int.natCast_emod, ← Int.natCast_emod] at h
  exact Int.ofNat.inj h

private theorem modP_feAdd (a b : Nat) : ModP ((feAdd a b : Nat) : Int) ((a : Int) + (b : Int)) :=
    by
  dsimp only [ModP, feAdd]
  rw [Int.natCast_emod, Int.emod_emod, Int.natCast_add]

private theorem modP_feSub (a b : Nat) : ModP ((feSub a b : Nat) : Int) ((a : Int) - (b : Int)) :=
    by
  dsimp only [ModP, feSub]
  rw [Int.natCast_emod, Int.emod_emod]
  have hle : b % p25519 ≤ a + p25519 :=
    Nat.le_trans (Nat.le_of_lt (Nat.mod_lt b p25519_pos)) (Nat.le_add_left _ _)
  rw [Int.natCast_sub hle, Int.natCast_add, Int.natCast_emod]
  have hbm : (b : Int) % (p25519 : Int) = (b : Int) - (p25519 : Int) * ((b / p25519 : Nat) : Int) :=
    by
    have := congrArg Int.ofNat (Nat.div_add_mod b p25519)
    simp only [Int.ofNat_eq_natCast, Int.natCast_add, Int.natCast_mul, Int.natCast_emod] at this
    omega
  have hdiff : ((a : Int) + (p25519 : Int) - (b : Int) % (p25519 : Int)) =
      ((a : Int) - (b : Int)) + (p25519 : Int) * (1 + ((b / p25519 : Nat) : Int)) := by
    rw [hbm, Int.mul_add, Int.mul_one]
    omega
  rw [hdiff, Int.add_mul_emod_self_left]

private theorem modP_feMul (a b : Nat) : ModP ((feMul a b : Nat) : Int) ((a : Int) * (b : Int)) :=
    by
  dsimp only [ModP, feMul]
  rw [Int.natCast_emod, Int.emod_emod, Int.natCast_mul]

private theorem modP_feNeg (a : Nat) : ModP ((feNeg a : Nat) : Int) (-(a : Int)) := by
  simpa [feNeg] using modP_feSub 0 a

private theorem feAdd_lt' (a b : Nat) : feAdd a b < p25519 := Nat.mod_lt _ p25519_pos
private theorem feSub_lt' (a b : Nat) : feSub a b < p25519 := Nat.mod_lt _ p25519_pos
private theorem feMul_lt' (a b : Nat) : feMul a b < p25519 := Nat.mod_lt _ p25519_pos
private theorem feNeg_lt' (a : Nat) : feNeg a < p25519 := Nat.mod_lt _ p25519_pos

private theorem edPointBase_valid' : edPointBase.Valid := (edBasePow2_valid_equiv 0).1

@[expose] public section

/-! ## 1. `2×6`-Comb Table Point Validity & Scalar Equivalence -/

theorem ed4CombPoint_valid_equiv (h : Fin 2) (idx : Fin 32) :
    (ed4CombPoint h idx).Valid ∧
    (ed4CombPoint h idx).Equiv (edZMul (combTableVal 6 22 h.val idx.val) edPointBase) := by
  rw [← ed4CombCoeffInt_eq_combTableVal h idx]
  have hTooth : ∀ (e : Nat) (b : Bool),
      (edSignedTooth e b).Valid ∧
      (edSignedTooth e b).Equiv
        (edZMul ((if b then (1 : Int) else -1) * (2 : Int) ^ e) edPointBase) := by
    intro e b
    have ⟨hv, heq⟩ := edBasePow2_valid_equiv e
    cases b
    · simp only [edSignedTooth, Bool.false_eq_true, ↓reduceIte, edPointNeg_eq_boot0 hv]
      refine ⟨edPointNeg_valid hv, ?_⟩
      have h1 : ((-1 : Int) * (2 : Int) ^ e) = -((2 ^ e : Nat) : Int) := by
        rw [Int.neg_mul, Int.one_mul]
        simp
      rw [h1]
      exact extPointEquiv_trans (edPointNeg_valid (edNMul_valid edPointBase_valid' (2 ^ e)))
        (edPointNeg_congr hv (edNMul_valid edPointBase_valid' (2 ^ e)) heq)
        (extPointEquiv_symm (edZMul_neg_pub edPointBase_valid' ((2 ^ e : Nat) : Int)))
    · simp only [edSignedTooth, ↓reduceIte, Int.one_mul]
      have h1 : ((2 : Int) ^ e) = ((2 ^ e : Nat) : Int) := by simp
      rw [h1]
      exact ⟨hv, heq⟩
  let sh := 132 * h.val
  have h0 := hTooth sh ((idx.val &&& 1) == 1)
  have h1 := hTooth (22 + sh) (((idx.val >>> 1) &&& 1) == 1)
  have h2 := hTooth (44 + sh) (((idx.val >>> 2) &&& 1) == 1)
  have h3 := hTooth (66 + sh) (((idx.val >>> 3) &&& 1) == 1)
  have h4 := hTooth (88 + sh) (((idx.val >>> 4) &&& 1) == 1)
  have h5 := edBasePow2_valid_equiv (110 + sh)
  have h5z : (edBasePow2 (110 + sh)).Equiv (edZMul ((2 : Int) ^ (110 + sh)) edPointBase) := by
    have : ((2 : Int) ^ (110 + sh)) = ((2 ^ (110 + sh) : Nat) : Int) := by simp
    rw [this]
    exact h5.2
  have combine : ∀ {P Q : ExtPoint} {a b : Int}, P.Valid → Q.Valid →
      P.Equiv (edZMul a edPointBase) → Q.Equiv (edZMul b edPointBase) →
      (edPointAdd P Q).Valid ∧ (edPointAdd P Q).Equiv (edZMul (a + b) edPointBase) := by
    intro P Q a b hP hQ hPa hQb
    refine ⟨edPointAdd_valid hP hQ, extPointEquiv_trans
      (edPointAdd_valid (edZMul_valid edPointBase_valid' a) (edZMul_valid edPointBase_valid' b))
      (edPointAdd_congr hP (edZMul_valid edPointBase_valid' a)
        hQ (edZMul_valid edPointBase_valid' b) hPa hQb)
      (extPointEquiv_symm (edZMul_add_pub edPointBase_valid' a b))⟩
  have h54 := combine h5.1 h4.1 h5z h4.2
  have h32 := combine h3.1 h2.1 h3.2 h2.2
  have h10 := combine h1.1 h0.1 h1.2 h0.2
  have h5432 := combine h54.1 h32.1 h54.2 h32.2
  have hAll := combine h5432.1 h10.1 h5432.2 h10.2
  dsimp only [ed4CombPoint, ed4CombCoeffInt]
  exact ⟨hAll.1, by simpa only [Int.add_assoc] using hAll.2⟩

/-! ## 2. Projective-Negation `pt_dbl` & Algebraic Sign-Trick `madd` -/

/-- Projective negation `(-X, -Y, -Z, -T) mod p` preserves `ExtPoint.Valid` and `ExtPoint.Equiv`. -/
theorem extPoint_projNeg_valid_equiv {P : ExtPoint} (hP : P.Valid) :
    let Q : ExtPoint := ⟨feNeg P.X, feNeg P.Y, feNeg P.Z, feNeg P.T⟩
    Q.Valid ∧ Q.Equiv P := by
  have hZne : feNeg P.Z ≠ 0 := by
    intro h0
    have hm := modP_feNeg P.Z
    rw [h0] at hm
    have hZ0 : P.Z % p25519 = 0 := by
      have hneg := modP_neg hm
      rw [Int.neg_neg] at hneg
      have h0' : (-((0 : Nat) : Int)) = ((0 : Nat) : Int) := rfl
      rw [h0'] at hneg
      exact natMod_of_modP hneg.symm
    rw [Nat.mod_eq_of_lt hP.1.2.2.1] at hZ0
    exact hP.2 hZ0
  have hsq : ∀ a : Nat, ModP ((feNeg a : Int) * (feNeg a : Int)) ((a : Int) * (a : Int)) := fun a =>
    by
    have h1 := modP_mul (modP_feNeg a) (modP_feNeg a)
    rwa [Int.neg_mul_neg] at h1
  have hmul : ∀ a b : Nat, ModP ((feNeg a : Int) * (feNeg b : Int)) ((a : Int) * (b : Int)) :=
    fun a b => by
      have h1 := modP_mul (modP_feNeg a) (modP_feNeg b)
      rwa [Int.neg_mul_neg] at h1
  refine ⟨⟨⟨Nat.mod_lt _ p25519_pos, Nat.mod_lt _ p25519_pos, Nat.mod_lt _ p25519_pos,
    Nat.mod_lt _ p25519_pos, ?_, ?_⟩, hZne⟩, ?_⟩
  · apply natMod_of_modP
    simp only [Int.natCast_add, Int.natCast_mul]
    have hPc : ModP ((P.Y : Int) * (P.Y : Int))
        ((P.X : Int) * (P.X : Int) + (P.Z : Int) * (P.Z : Int) +
          (edD : Int) * ((P.T : Int) * (P.T : Int))) := by
      simpa only [Int.natCast_add, Int.natCast_mul] using modP_of_natMod hP.1.2.2.2.2.1
    exact (hsq P.Y).trans (hPc.trans (modP_add (modP_add (hsq P.X) (hsq P.Z))
      (modP_mul rfl (hsq P.T))).symm)
  · apply natMod_of_modP
    simp only [Int.natCast_mul]
    have hPxy : ModP ((P.X : Int) * (P.Y : Int)) ((P.Z : Int) * (P.T : Int)) := by
      simpa only [Int.natCast_mul] using modP_of_natMod hP.1.2.2.2.2.2
    exact (hmul P.X P.Y).trans (hPxy.trans (hmul P.Z P.T).symm)
  · constructor
    · apply natMod_of_modP
      simp only [Int.natCast_mul]
      have h1 := modP_mul (modP_feNeg P.X) (rfl : ModP (P.Z : Int) (P.Z : Int))
      have h2 := modP_mul (rfl : ModP (P.X : Int) (P.X : Int)) (modP_feNeg P.Z)
      rw [Int.neg_mul] at h1
      rw [Int.mul_neg] at h2
      exact h1.trans h2.symm
    · apply natMod_of_modP
      simp only [Int.natCast_mul]
      have h1 := modP_mul (modP_feNeg P.Y) (rfl : ModP (P.Z : Int) (P.Z : Int))
      have h2 := modP_mul (rfl : ModP (P.Y : Int) (P.Y : Int)) (modP_feNeg P.Z)
      rw [Int.neg_mul] at h1
      rw [Int.mul_neg] at h2
      exact h1.trans h2.symm

/-- **4-Core Projective-Negation `pt_dbl` Equivalence (`ed4DblNeg_valid_equiv`):**
Matches `ed25519_4core`'s exact formulas (`G_neg = B - A`, `H' = B + A`, `F' = C - G_neg`,
`E_neg = S - H'`, `(X3, Y3, Z3, T3) = (E_neg*F', G_neg*H', F'*G_neg, E_neg*H')`) to
`edPointDouble P`. -/
theorem ed4DblNeg_valid_equiv {P : ExtPoint} (hP : P.Valid)
    {A B C S H' Gneg F' Eneg X3 Y3 Z3 T3 : Nat}
    (hA : A % p25519 = feSqr P.X)
    (hB : B % p25519 = feSqr P.Y)
    (hC : C % p25519 = feAdd (feSqr P.Z) (feSqr P.Z))
    (hS : S % p25519 = feSqr (feAdd P.X P.Y))
    (hH' : H' % p25519 = feAdd B A)
    (hGneg : Gneg % p25519 = feSub B A)
    (hF' : F' % p25519 = feSub C Gneg)
    (hEneg : Eneg % p25519 = feSub S H')
    (hX3 : X3 % p25519 = feMul Eneg F')
    (hY3 : Y3 % p25519 = feMul Gneg H')
    (hZ3 : Z3 % p25519 = feMul F' Gneg)
    (hT3 : T3 % p25519 = feMul Eneg H') :
    let R : ExtPoint := ⟨X3 % p25519, Y3 % p25519, Z3 % p25519, T3 % p25519⟩
    R.Valid ∧ R.Equiv (edPointDouble P) := by
  let G' := feSub A B
  let E' := feSub H' S
  let F0 := feAdd G' C
  let Q : ExtPoint :=
    ⟨feMul E' F0, feMul G' H', feMul F0 G', feMul E' H'⟩
  have hQeq : Q = edPointDouble P := by
    have hHba : H' % p25519 = feAdd A B := by
      rw [hH']
      unfold feAdd
      rw [Nat.add_comm]
    have hd := edDbl4S4M_eq_edPointDouble P hS hA hB hC hHba
      (G' := G') (E' := E') (F' := F0)
      (X3 := feMul E' F0) (Y3 := feMul G' H') (Z3 := feMul F0 G') (T3 := feMul E' H')
      (Nat.mod_eq_of_lt (feSub_lt' _ _))
      (Nat.mod_eq_of_lt (feSub_lt' _ _))
      (Nat.mod_eq_of_lt (feAdd_lt' _ _))
      (Nat.mod_eq_of_lt (feMul_lt' _ _))
      (Nat.mod_eq_of_lt (feMul_lt' _ _))
      (Nat.mod_eq_of_lt (feMul_lt' _ _))
      (Nat.mod_eq_of_lt (feMul_lt' _ _))
    simpa only [Q, Nat.mod_eq_of_lt (feMul_lt' _ _)] using hd
  have hmG : ModP (Gneg : Int) (-(G' : Int)) := by
    have h1 :=
      (modP_of_natMod (hGneg.trans (Nat.mod_eq_of_lt (Nat.mod_lt _ p25519_pos)).symm)).trans
      (modP_feSub B A)
    have h2 := modP_neg (modP_feSub A B)
    have h3 : -((A : Int) - (B : Int)) = (B : Int) - (A : Int) := by omega
    rw [h3] at h2
    exact h1.trans h2.symm
  have hmE : ModP (Eneg : Int) (-(E' : Int)) := by
    have h1 :=
      (modP_of_natMod (hEneg.trans (Nat.mod_eq_of_lt (Nat.mod_lt _ p25519_pos)).symm)).trans
      (modP_feSub S H')
    have h2 := modP_neg (modP_feSub H' S)
    have h3 : -((H' : Int) - (S : Int)) = (S : Int) - (H' : Int) := by omega
    rw [h3] at h2
    exact h1.trans h2.symm
  have hmF : ModP (F' : Int) (F0 : Int) := by
    have h1 := (modP_of_natMod (hF'.trans (Nat.mod_eq_of_lt (Nat.mod_lt _ p25519_pos)).symm)).trans
      (modP_feSub C Gneg)
    have h2 := modP_sub (rfl : ModP (C : Int) (C : Int)) hmG
    have h3 : (C : Int) - -(G' : Int) = (G' : Int) + (C : Int) := by omega
    rw [h3] at h2
    exact h1.trans (h2.trans (modP_feAdd G' C).symm)
  have hmulNegL : ∀ a b c d : Nat, ModP (a : Int) (-(c : Int)) → ModP (b : Int) (d : Int) →
      feMul a b = feNeg (feMul c d) := by
    intro a b c d ha hb
    have h1 := (modP_feMul a b).trans (modP_mul ha hb)
    rw [Int.neg_mul] at h1
    have h2 := (modP_feNeg (feMul c d)).trans (modP_neg (modP_feMul c d))
    have h3 := natMod_of_modP (h1.trans h2.symm)
    rwa [Nat.mod_eq_of_lt (feMul_lt' a b), Nat.mod_eq_of_lt (feNeg_lt' _)] at h3
  have hmulNegR : ∀ a b c d : Nat, ModP (a : Int) (c : Int) → ModP (b : Int) (-(d : Int)) →
      feMul a b = feNeg (feMul c d) := by
    intro a b c d ha hb
    have h1 := (modP_feMul a b).trans (modP_mul ha hb)
    rw [Int.mul_neg] at h1
    have h2 := (modP_feNeg (feMul c d)).trans (modP_neg (modP_feMul c d))
    have h3 := natMod_of_modP (h1.trans h2.symm)
    rwa [Nat.mod_eq_of_lt (feMul_lt' a b), Nat.mod_eq_of_lt (feNeg_lt' _)] at h3
  have hReq : (⟨X3 % p25519, Y3 % p25519, Z3 % p25519, T3 % p25519⟩ : ExtPoint) =
      ⟨feNeg Q.X, feNeg Q.Y, feNeg Q.Z, feNeg Q.T⟩ := by
    dsimp only [Q]
    rw [hX3, hY3, hZ3, hT3,
      hmulNegL Eneg F' E' F0 hmE hmF,
      hmulNegL Gneg H' G' H' hmG rfl,
      hmulNegR F' Gneg F0 G' hmF hmG,
      hmulNegL Eneg H' E' H' hmE rfl]
  rw [hReq, hQeq]
  exact extPoint_projNeg_valid_equiv (edPointDouble_valid hP)

/-- **4-Core Algebraic Sign-Trick `madd` Equivalence (`ed4Madd_valid_equiv`):**
Matches `ed25519_4core`'s exact formulas (C0 `U0`, `M0`, `E`; C1 `U1`, `M1`, `H`; C2 `D`, `F`,
`G`; C3 `C`, `T3`) for both `neg = false` and `neg = true`. -/
theorem ed4Madd_valid_equiv {P Q : ExtPoint} (hP : P.Valid) (hQ : Q.Valid)
    {ymx ypx dxy : Nat}
    (hYmx : (ymx * Q.Z) % p25519 = feSub Q.Y Q.X)
    (hYpx : (ypx * Q.Z) % p25519 = feAdd Q.Y Q.X)
    (hDxy : (dxy * (Q.Z * Q.Z)) % p25519 = (ed2D * Q.X * Q.Y) % p25519)
    (neg : Bool)
    {U0 U1 M0 M1 E H C D Feff Geff X3 Y3 Z3 T3 : Nat}
    (hU0 : U0 % p25519 = if neg then feAdd P.Y P.X else feSub P.Y P.X)
    (hU1 : U1 % p25519 = if neg then feSub P.X P.Y else feAdd P.Y P.X)
    (hM0 : M0 % p25519 = feMul U0 ymx)
    (hM1 : M1 % p25519 = feMul U1 ypx)
    (hE : E % p25519 = if neg then feAdd M0 M1 else feSub M1 M0)
    (hH : H % p25519 = if neg then feSub M0 M1 else feAdd M1 M0)
    (hC : C % p25519 = feMul P.T dxy)
    (hD : D % p25519 = feAdd P.Z P.Z)
    (hFeff : Feff % p25519 = if neg then feAdd D C else feSub D C)
    (hGeff : Geff % p25519 = if neg then feSub D C else feAdd D C)
    (hX3 : X3 % p25519 = feMul Feff E)
    (hY3 : Y3 % p25519 = feMul Geff H)
    (hZ3 : Z3 % p25519 = feMul Feff Geff)
    (hT3 : T3 % p25519 = feMul H E) :
    let Q' := if neg then Boot0.edPointNeg Q else Q
    let R : ExtPoint := ⟨X3 % p25519, Y3 % p25519, Z3 % p25519, T3 % p25519⟩
    R.Valid ∧ R.Equiv (edPointAdd P Q') := by
  have hmulComm : ∀ a b : Nat, feMul a b = feMul b a := fun a b => by
    unfold feMul
    rw [Nat.mul_comm]
  have hmulModL : ∀ a b c : Nat, a % p25519 = b → feMul a c = feMul b c := fun a b c h => by
    unfold feMul
    have hlt : b < p25519 := by
      rw [← h]
      exact Nat.mod_lt a p25519_pos
    rw [Nat.mul_mod a c p25519, h, Nat.mul_mod b c p25519, Nat.mod_eq_of_lt hlt]
  cases neg
  · simp only [Bool.false_eq_true, ↓reduceIte] at *
    exact edExtMadd_valid_equiv hP hQ hYmx hYpx hDxy false
      (A := M0) (B := M1) (C := C) (D := D) (H := H) (E := E) (F0 := Feff) (G0 := Geff)
      (X3 := X3) (Y3 := Y3) (Z3 := Z3) (T3 := T3)
      (by rw [hM0]; exact hmulModL U0 _ ymx hU0)
      (by rw [hM1]; exact hmulModL U1 _ ypx hU1)
      hC hD hH hE hFeff hGeff
      (by rw [hX3, hmulComm]; rfl)
      (by rw [hY3, hmulComm]; rfl)
      hZ3
      (by rw [hT3, hmulComm])
  · simp only [↓reduceIte] at *
    let A := feMul (feSub P.Y P.X) ypx
    let B := M0
    have hmM1 : ModP (M1 : Int) (-(A : Int)) := by
      have h1 := (modP_of_natMod (hM1.trans (Nat.mod_eq_of_lt (feMul_lt' _ _)).symm)).trans
        (modP_feMul U1 ypx)
      have hU : ModP (U1 : Int) (-((feSub P.Y P.X : Nat) : Int)) := by
        have h2 := (modP_of_natMod (hU1.trans (Nat.mod_eq_of_lt (feSub_lt' _ _)).symm)).trans
          (modP_feSub P.X P.Y)
        have h3 := modP_neg (modP_feSub P.Y P.X)
        have h4 : -((P.Y : Int) - (P.X : Int)) = (P.X : Int) - (P.Y : Int) := by omega
        rw [h4] at h3
        exact h2.trans h3.symm
      have h2 := modP_mul hU (rfl : ModP (ypx : Int) (ypx : Int))
      rw [Int.neg_mul] at h2
      have h3 := modP_neg (modP_feMul (feSub P.Y P.X) ypx)
      exact h1.trans (h2.trans h3.symm)
    have hE' : E % p25519 = feSub B A := by
      rw [hE]
      have h1 := (modP_feAdd M0 M1).trans (modP_add rfl hmM1)
      have h2 : (M0 : Int) + -(A : Int) = (M0 : Int) - (A : Int) := by omega
      rw [h2] at h1
      have h3 := natMod_of_modP (h1.trans (modP_feSub M0 A).symm)
      rwa [Nat.mod_eq_of_lt (feAdd_lt' _ _), Nat.mod_eq_of_lt (feSub_lt' _ _)] at h3
    have hH' : H % p25519 = feAdd B A := by
      rw [hH]
      have h1 := (modP_feSub M0 M1).trans (modP_sub rfl hmM1)
      have h2 : (M0 : Int) - -(A : Int) = (M0 : Int) + (A : Int) := by omega
      rw [h2] at h1
      have h3 := natMod_of_modP (h1.trans (modP_feAdd M0 A).symm)
      rwa [Nat.mod_eq_of_lt (feSub_lt' _ _), Nat.mod_eq_of_lt (feAdd_lt' _ _)] at h3
    exact edExtMadd_valid_equiv hP hQ hYmx hYpx hDxy true
      (A := A) (B := B) (C := C) (D := D) (H := H) (E := E) (F0 := Geff) (G0 := Feff)
      (X3 := X3) (Y3 := Y3) (Z3 := Z3) (T3 := T3)
      (Nat.mod_eq_of_lt (feMul_lt' _ _))
      (by rw [hM0]; exact hmulModL U0 _ ymx hU0)
      hC hD hH' hE' hGeff hFeff
      (by rw [hX3, hmulComm]; rfl)
      (by rw [hY3, hmulComm]; rfl)
      (by rw [hZ3, hmulComm])
      (by rw [hT3, hmulComm])

/-! ## 3. Full-256-Bit `2×6`-Comb Scalar Reconstruction (`0 ≤ r < 2^256`) -/

theorem oddAdjustL_lt_264 (r : Nat) (hr : r < 2 ^ 256) : oddAdjustL r < 2 ^ 264 := by
  have hL : edL < 2 ^ 253 := by decide +kernel
  unfold oddAdjustL
  split <;> omega

theorem ed4Comb2x6_reconstruct_all256 (r : Nat) (hr : r < 2 ^ 256) :
    let k := oddAdjustL r
    combHorner 6 22 (combBits 264 k) = (k : Int) ∧
    (combDecodeCmd 6 (combExtractBits 6 22 (combBits 264 k) 1 21)).1 = false :=
  ⟨comb2_reconstruct 6 22 (oddAdjustL r) (by omega) (by omega) (oddAdjustL_odd r)
      (oddAdjustL_lt_264 r hr),
   comb2_init_nonneg 6 22 (oddAdjustL r) (by omega) (by omega) (oddAdjustL_lt_264 r hr)⟩

/-- `[oddAdjustL r] B ≡ edScalarmultBase r` for **ALL** `r < 2^256` (unrestricted!). -/
theorem edZMul_oddAdjustL_equiv_all256 {r : Nat} (hr : r < 2 ^ 256) :
    (edZMul (oddAdjustL r : Int) edPointBase).Equiv (edScalarmultBase r) := by
  have hLlt : edL < 2 ^ 256 := by decide +kernel
  have hNML : (edNMul edL edPointBase).Equiv edPointNeutral :=
    extPointEquiv_trans (Boot0.edScalarmult_valid edPointBase_valid' edL)
      (extPointEquiv_symm (edScalarmult_equiv_edNMul edPointBase_valid' hLlt))
      edScalarmult_edL_equiv_neutral
  unfold oddAdjustL edScalarmultBase
  by_cases hodd : r % 2 = 1
  · simp only [hodd, ↓reduceIte]
    exact extPointEquiv_symm (edScalarmult_equiv_edNMul edPointBase_valid' hr)
  · simp only [hodd, ↓reduceIte]
    change (edNMul (r + edL) edPointBase).Equiv (edScalarmult r edPointBase)
    have hAdd : (edNMul (r + edL) edPointBase).Equiv
        (edPointAdd (edNMul r edPointBase) (edNMul edL edPointBase)) := by
      rw [extPointEquiv_iff_aff (edNMul_valid edPointBase_valid' (r + edL))
        (edPointAdd_valid (edNMul_valid edPointBase_valid' r)
          (edNMul_valid edPointBase_valid' edL)),
        aff_edPointAdd (edNMul_valid edPointBase_valid' r) (edNMul_valid edPointBase_valid' edL)]
      exact aff_edNMul_add edPointBase_valid' r edL
    have hNeutV : edPointNeutral.Valid := ⟨⟨by decide, by decide, by decide, by decide,
      by decide, by decide⟩, by decide⟩
    have hNeutR : (edPointAdd (edNMul r edPointBase) edPointNeutral).Equiv (edNMul r edPointBase) :=
      by
      have h0 := edZMul_add_pub edPointBase_valid' (r : Int) 0
      have hr0 : (r : Int) + 0 = (r : Int) := Int.add_zero _
      rw [hr0] at h0
      exact extPointEquiv_symm h0
    have hStep1 := extPointEquiv_trans
      (edPointAdd_valid (edNMul_valid edPointBase_valid' r) (edNMul_valid edPointBase_valid' edL))
      hAdd
      (edPointAdd_congr (edNMul_valid edPointBase_valid' r) (edNMul_valid edPointBase_valid' r)
        (edNMul_valid edPointBase_valid' edL) hNeutV
        (extPointEquiv_refl _) hNML)
    have hStep2 := extPointEquiv_trans
      (edPointAdd_valid (edNMul_valid edPointBase_valid' r) hNeutV)
      hStep1 hNeutR
    exact extPointEquiv_trans (edNMul_valid edPointBase_valid' r) hStep2
      (extPointEquiv_symm (edScalarmult_equiv_edNMul edPointBase_valid' hr))

/-! ## 4. Unconditional 590-Step SafeGCD Convergence & Bounds for All `g0 < 2^255` -/

private def divstep2StepOnly (d f g : Int) : Int × Int × Int :=
  if 0 < d ∧ g % 2 = 1 then (2 - d, g, (g - f) / 2)
  else if g % 2 = 1 then (2 + d, f, (g + f) / 2)
  else (2 + d, f, g / 2)

private def divstep2OnlyIter : Nat → Int → Int → Int → Int × Int × Int
  | 0, d, f, g => (d, f, g)
  | n + 1, d, f, g =>
    let (d', f', g') := divstep2StepOnly d f g
    divstep2OnlyIter n d' f' g'

private theorem divstep2OnlyIter_add (m n : Nat) (d f g : Int) :
    divstep2OnlyIter (m + n) d f g =
      let (d1, f1, g1) := divstep2OnlyIter m d f g
      divstep2OnlyIter n d1 f1 g1 := by
  induction m generalizing d f g with
  | zero => simp [divstep2OnlyIter]
  | succ k ih =>
    rw [Nat.succ_add]
    simp only [divstep2OnlyIter]
    exact ih ..

private theorem divstep2OnlyIter_eq (n : Nat) (d f g : Int) :
    let (d1, f1, g1, _) := divstep2Iter n d f g
    (d1, f1, g1) = divstep2OnlyIter n d f g := by
  induction n with
  | zero => rfl
  | succ k ih =>
    rw [show k + 1 = k + 1 from rfl, divstep2OnlyIter_add k 1]
    simp only [divstep2Iter]
    rcases hIt : divstep2Iter k d f g with ⟨d1, f1, g1, m1⟩
    rw [hIt] at ih
    rw [← ih]
    simp only [divstep2OnlyIter, divstep2StepOnly,
      LeanQbe.T.Examples.Quartz.Bao1x.Verify.Concurrency.divstep2Spec]
    by_cases hd : 0 < d1 <;> by_cases hg : g1 % 2 = 1
    · simp only [hd, hg, and_self, ↓reduceIte]
    · have hg0 : g1 % 2 = 0 := by omega
      simp only [hd, hg0, show (0 : Int) = 1 ↔ False by decide, and_false, ↓reduceIte,
        Int.zero_mul, Int.add_zero]
      exact congrArg (·, f1, g1 / 2) (Int.add_comm d1 2)
    · simp only [hd, hg, false_and, ↓reduceIte, Int.one_mul]
      exact congrArg (·, f1, (g1 + f1) / 2) (Int.add_comm d1 2)
    · have hg0 : g1 % 2 = 0 := by omega
      simp only [hd, hg0, show (0 : Int) = 1 ↔ False by decide, false_and, ↓reduceIte,
        Int.zero_mul, Int.add_zero]
      exact congrArg (·, f1, g1 / 2) (Int.add_comm d1 2)

private def checkOverP18Go : Nat → Nat → Int → Int → Int → Bool
  | 0, _, _, f, g => (f == 1 || f == -1) && (g == 0)
  | rem + 1, k, d, f, g =>
    let t1 := min ((19 - k) / 2 + 2) 8
    let lim : Int := 2 ^ (32 * (t1 + 1) - 1)
    let ok := decide (iabs f < lim) && decide (iabs g < lim)
    let steps := if k < 19 then 30 else 20
    let (d', f', g') := divstep2OnlyIter steps d f g
    ok && checkOverP18Go rem (k + 1) d' f' g'

private def checkOverP18Round (r : Nat) : Bool :=
  checkOverP18Go 20 0 1 (p25519 : Int) ((p25519 + r : Nat) : Int)

private theorem checkOverP18_all :
    (List.range 18).all (fun k => checkOverP18Round (k + 1)) = true := by
  decide +kernel

private theorem checkOverP18Round_sound (r : Nat) (hok : checkOverP18Round r = true)
    (N : Nat) (hN : N = 590) :
    (∀ i, i < 20 →
      let t1 := min ((19 - i) / 2 + 2) 8
      let res := divstep2OnlyIter (30 * i) 1 (p25519 : Int) ((p25519 + r : Nat) : Int)
      iabs res.2.1 < 2 ^ (32 * (t1 + 1) - 1) ∧ iabs res.2.2 < 2 ^ (32 * (t1 + 1) - 1)) ∧
    (let res := divstep2OnlyIter N 1 (p25519 : Int) ((p25519 + r : Nat) : Int)
     (res.2.1 = 1 ∨ res.2.1 = -1) ∧ res.2.2 = 0) := by
  have hadd' : ∀ m n d f g,
      divstep2OnlyIter (m + n) d f g =
        divstep2OnlyIter n (divstep2OnlyIter m d f g).1 (divstep2OnlyIter m d f g).2.1
          (divstep2OnlyIter m d f g).2.2 := fun m n d f g => divstep2OnlyIter_add m n d f g
  have hgo : ∀ (rem k : Nat) (hsum : k + rem = 20) (d f g : Int),
      checkOverP18Go rem k d f g = true →
      (∀ j, k ≤ j → j < 20 →
        let t1 := min ((19 - j) / 2 + 2) 8
        let res := divstep2OnlyIter (30 * (j - k)) d f g
        iabs res.2.1 < 2 ^ (32 * (t1 + 1) - 1) ∧ iabs res.2.2 < 2 ^ (32 * (t1 + 1) - 1)) ∧
      (let total := if k < 20 then 30 * (19 - k) + 20 else 0
       let res := divstep2OnlyIter total d f g
       (res.2.1 = 1 ∨ res.2.1 = -1) ∧ res.2.2 = 0) := by
    intro rem
    induction rem with
    | zero =>
      intro k hsum d f g h
      obtain rfl : k = 20 := by omega
      simp only [checkOverP18Go, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at h
      refine ⟨fun j hj1 hj2 => by omega, ?_⟩
      simp only [show ¬(20 < 20) by omega, ↓reduceIte, divstep2OnlyIter]
      exact h
    | succ m ih =>
      intro k hsum d f g h
      have hk20 : k < 20 := by omega
      simp only [checkOverP18Go, Bool.and_eq_true, decide_eq_true_eq] at h
      rcases h with ⟨⟨hf, hg⟩, hnext⟩
      generalize hst : divstep2OnlyIter (if k < 19 then 30 else 20) d f g = nxt at hnext
      rcases nxt with ⟨d', f', g'⟩
      have hrec := ih (k + 1) (by omega) d' f' g' hnext
      constructor
      · intro j hj1 hj2
        by_cases hje : j = k
        · subst hje
          simp only [Nat.sub_self, Nat.mul_zero, divstep2OnlyIter]
          exact ⟨hf, hg⟩
        · have h19 : k < 19 := by omega
          simp only [h19, ↓reduceIte] at hst
          have hrj := hrec.1 j (by omega) hj2
          dsimp only at hrj ⊢
          rw [show 30 * (j - k) = 30 + 30 * (j - (k + 1)) by omega, hadd', hst]
          exact hrj
      · by_cases h19 : k < 19
        · simp only [h19, ↓reduceIte] at hst
          have hlt' : k + 1 < 20 := by omega
          have hr2 := hrec.2
          simp only [hk20, hlt', ↓reduceIte] at hr2 ⊢
          rw [show 30 * (19 - k) + 20 = 30 + (30 * (19 - (k + 1)) + 20) by omega, hadd', hst]
          exact hr2
        · obtain rfl : k = 19 := by omega
          simp only [show ¬(19 < 19) by omega, ↓reduceIte] at hst
          have hr2 := hrec.2
          simp only [show ¬(20 < 20) by omega, show 19 < 20 by omega, ↓reduceIte] at hr2 ⊢
          rw [show 30 * (19 - 19) + 20 = 20 from rfl, hst]
          exact hr2
  have h0 := hgo 20 0 rfl 1 (p25519 : Int) ((p25519 + r : Nat) : Int) hok
  refine ⟨fun i hi => ?_, ?_⟩
  · have := h0.1 i (Nat.zero_le _) hi
    simpa only [Nat.sub_zero] using this
  · have h2 := h0.2
    simp only [show (0 : Nat) < 20 by decide, ↓reduceIte] at h2
    have hEqN : 30 * (19 - 0) + 20 = N := by omega
    generalize hG : 30 * (19 - 0) + 20 = M at h2 hEqN
    exact hEqN ▸ h2

/-- **Unconditional 590-Step SafeGCD Convergence & 20-Round Limb Bounds for All `g0 < 2^255`:**
Covers `Z_folded` directly (`Z_folded < 2^255`, `Z_folded % p25519 ≠ 0`) without requiring a full
`fe_freeze` before Phase 4! -/
theorem divstep2_590_lt_pow255 {g0 : Nat} (hlt : g0 < 2 ^ 255) (hnz : g0 % p25519 ≠ 0) :
    (∀ i, i < 20 →
      let t1 := min ((19 - i) / 2 + 2) 8
      let (_, fi, gi, _) := divstep2Iter (30 * i) 1 (p25519 : Int) (g0 : Int)
      iabs fi < 2 ^ (32 * (t1 + 1) - 1) ∧ iabs gi < 2 ^ (32 * (t1 + 1) - 1)) ∧
    (let (_, f590, g590, _) := divstep2Iter safeGcdSteps590 1 (p25519 : Int) (g0 : Int)
     (f590 = 1 ∨ f590 = -1) ∧ g590 = 0) := by
  have hpeq : LeanQbe.T.Examples.Bignum.p25519 = p25519 := rfl
  by_cases hltP : g0 < p25519
  · have hmod : g0 % p25519 = g0 := Nat.mod_eq_of_lt hltP
    refine ⟨fun i hi => ?_, ?_⟩
    · have hb := divstep2_round_limb_bound safeGcd590Assumptions_proved (hpeq.symm ▸ hnz) i hi
      simpa only [hpeq, hmod] using hb
    · rcases hIt : divstep2Iter safeGcdSteps590 1 (p25519 : Int) (g0 : Int) with ⟨dk, fk, gk, mat⟩
      exact divstep2_590_converges g0 (hpeq.symm ▸ hnz) dk fk gk mat
        (by simpa only [hpeq, hmod] using hIt)
  · have hrGe : 1 ≤ g0 - p25519 := by
      by_cases heq : g0 = p25519
      · rw [heq, Nat.mod_self] at hnz
        exact absurd rfl hnz
      · omega
    have hrLt : g0 - p25519 - 1 < 18 := by
      have hp : p25519 = 2 ^ 255 - 19 := rfl
      omega
    have hall := checkOverP18_all
    simp only [List.all_eq_true, List.mem_range] at hall
    have hok := hall (g0 - p25519 - 1) hrLt
    have hg0 : p25519 + (g0 - p25519 - 1 + 1) = g0 := by omega
    have hN : safeGcdSteps590 = 590 := rfl
    generalize safeGcdSteps590 = N at hN ⊢
    have hsd := checkOverP18Round_sound (g0 - p25519 - 1 + 1) hok N hN
    rw [hg0] at hsd
    refine ⟨fun i hi => ?_, ?_⟩
    · have heq := divstep2OnlyIter_eq (30 * i) 1 (p25519 : Int) (g0 : Int)
      have hb := hsd.1 i hi
      rcases h1 : divstep2Iter (30 * i) 1 (p25519 : Int) (g0 : Int) with ⟨d1, f1, g1, m1⟩
      rw [h1] at heq
      dsimp only at heq hb
      rw [← heq] at hb
      exact hb
    · have hb := hsd.2
      have heq := divstep2OnlyIter_eq N 1 (p25519 : Int) (g0 : Int)
      rcases h1 : divstep2Iter N 1 (p25519 : Int) (g0 : Int) with ⟨d1, f1, g1, m1⟩
      rw [h1] at heq
      dsimp only at heq hb ⊢
      rw [← heq] at hb
      exact hb

/-! ## 5. Phase 5 Affine Point Packing Equals `edScalarmultBaseSpecWords` -/

theorem ed4Phase5_encode_eq_spec (rWords outWords : List (BitVec 32))
    {P : ExtPoint} (hP : P.Valid) (hEq : P.Equiv (edScalarmultBase (limbs32Val rWords)))
    {zInv x y : Nat}
    (hzInv : (zInv * P.Z) % p25519 = 1)
    (hx : x = (P.X * zInv) % p25519)
    (hy : y = (P.Y * zInv) % p25519)
    (houtLen : outWords.length = 8)
    (houtVal : limbs32Val outWords = y + (x % 2) * 2 ^ 255) :
    outWords = edScalarmultBaseSpecWords rWords := by
  have hrBytes : leBytesToNat (words32ToBytes rWords) = limbs32Val rWords := by
    have goR : ∀ ws : List (BitVec 32), leBytesToNat (words32ToBytes ws) = limbs32Val ws := by
      intro ws
      induction ws with
      | nil => rfl
      | cons w rest ih =>
        simp only [words32ToBytes, VexPerspective.u32ToLEBytes, limbs32Val, leBytesToNat,
          List.cons_append, List.nil_append]
        rw [ih]
        have hw : w.toNat =
            (w.extractLsb' 0 8).toNat + 256 * ((w.extractLsb' 8 8).toNat +
              256 * ((w.extractLsb' 16 8).toNat + 256 * (w.extractLsb' 24 8).toNat)) := by
          have hlt := w.isLt
          simp only [BitVec.extractLsb', BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]
          omega
        simp only [UInt8.toNat_ofBitVec]
        omega
    exact goR rWords
  have hZinvEq : zInv % p25519 = feInv P.Z % p25519 := by
    have hPinv : (P.Z * feInv P.Z) % p25519 = 1 :=
      Boot0.feMul_feInv (by rw [Nat.mod_eq_of_lt hP.1.2.2.1]; exact hP.2)
    have hm1 : ModP ((zInv : Int) * (P.Z : Int)) ((1 : Nat) : Int) := by
      simpa only [Int.natCast_mul] using
        modP_of_natMod (hzInv.trans (Nat.mod_eq_of_lt (by decide)).symm)
    have hm2 : ModP ((P.Z : Int) * (feInv P.Z : Int)) ((1 : Nat) : Int) := by
      simpa only [Int.natCast_mul] using
        modP_of_natMod (hPinv.trans (Nat.mod_eq_of_lt (by decide)).symm)
    have hstep := modP_mul hm1 (rfl : ModP (feInv P.Z : Int) (feInv P.Z : Int))
    rw [Int.natCast_one, Int.one_mul, Int.mul_assoc] at hstep
    have hstep2 := modP_mul (rfl : ModP (zInv : Int) (zInv : Int)) hm2
    rw [Int.natCast_one, Int.mul_one] at hstep2
    exact natMod_of_modP (hstep2.symm.trans hstep)
  have hxEq : x = feMul P.X (feInv P.Z) := by
    rw [hx]
    unfold feMul
    rw [Nat.mul_mod, hZinvEq, ← Nat.mul_mod]
  have hyEq : y = feMul P.Y (feInv P.Z) := by
    rw [hy]
    unfold feMul
    rw [Nat.mul_mod, hZinvEq, ← Nat.mul_mod]
  have hEnc : edPointEncode P = edPointEncode (edScalarmultBase (limbs32Val rWords)) :=
    edPointEncode_congr hP (Boot0.edScalarmult_valid edPointBase_valid' _) hEq
  have hBytes : words32ToBytes outWords = natToLEBytes 32 (limbs32Val outWords) := by
    have go : ∀ (ws : List (BitVec 32)),
        words32ToBytes ws = natToLEBytes (4 * ws.length) (limbs32Val ws) := by
      intro ws
      induction ws with
      | nil => rfl
      | cons w rest ih =>
        simp only [words32ToBytes, VexPerspective.u32ToLEBytes, limbs32Val, List.length_cons,
          show 4 * (rest.length + 1) = 4 * rest.length + 4 by omega, natToLEBytes, ih,
          List.cons_append, List.nil_append]
        have hw : w.toNat < 2 ^ 32 := w.isLt
        have h0 : (w.toNat + 2 ^ 32 * limbs32Val rest) % 256 = w.toNat % 256 := by omega
        have h1 : (w.toNat + 2 ^ 32 * limbs32Val rest) / 256 % 256 = w.toNat / 256 % 256 := by omega
        have h2 : (w.toNat + 2 ^ 32 * limbs32Val rest) / 256 / 256 % 256 =
            w.toNat / 65536 % 256 := by omega
        have h3 : (w.toNat + 2 ^ 32 * limbs32Val rest) / 256 / 256 / 256 % 256 =
            w.toNat / 16777216 % 256 := by omega
        have h4 : (w.toNat + 2 ^ 32 * limbs32Val rest) / 256 / 256 / 256 / 256 =
            limbs32Val rest := by omega
        rw [h0, h1, h2, h3, h4]
        have hb : ∀ (k d : Nat), d = 2 ^ k →
            UInt8.ofBitVec (w.extractLsb' k 8) = UInt8.ofNat (w.toNat / d % 256) := by
          intro k d hd
          subst hd
          apply UInt8.eq_of_toBitVec_eq
          apply BitVec.eq_of_toNat_eq
          simp only [UInt8.ofNat, UInt8.toBitVec_ofBitVec, BitVec.extractLsb',
            BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]
          omega
        rw [hb 0 1 rfl, hb 8 256 rfl, hb 16 65536 rfl, hb 24 16777216 rfl]
        simp only [Nat.div_one]
    rw [go outWords, houtLen]
  rw [← bytesToWords32_words32ToBytes outWords, hBytes, houtVal, hxEq, hyEq]
  unfold edScalarmultBaseSpecWords edScalarmultBaseSpec
  rw [hrBytes, ← hEnc]
  unfold edPointEncode
  rfl

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Ed25519_4Bio
