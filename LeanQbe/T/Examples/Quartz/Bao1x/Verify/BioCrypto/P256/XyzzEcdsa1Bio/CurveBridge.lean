/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.XyzzEcdsa1Bio.PointGetCol

/-!
# Curve-Step Bridges for 1-BIO P-256 XYZZ ECDSA (`P256.XyzzEcdsa1Bio.CurveBridge`)

Connects the XYZZ doubling / mixed-addition formulas (`P256CurveMath`) directly to canonical
affine scalar multiples `affZMul _ p256GAff` (`Verify1Bio.VerifySpecMath` / `RodataCert`):
1. `affZMul_G_x_ne`: two distinct non-inverse multiples of `G` have distinct `x`-coordinates.
2. `affZMul_oddAdjust_x`: `oddAdjustN256 k · G` has the exact same `x`-coordinate as `k · G`.
3. `xyzzDbl_aff_step` & `xyzzMadd_aff_step`: lift `xyzzDbl` / `xyzzMadd` to `affZMul (2*a) G`
   and `affZMul (a + b) G` under the `comb1Core_exception_free` guards.
4. `getCol_aff_point`: connects `get_col` (`roTbl2x4_{X,Y}Words` + `fe_cneg_p`) directly to
   `affZMul (combSlice{Hi,Lo} bVal 0 32 j) p256GAff`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.XyzzEcdsa1Bio

open LeanQbe.T.Examples.BoringSsl.Ref
open LeanQbe.T.Examples.FiatCrypto.P256Ecc
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Verify1Bio

@[expose] public section

private theorem toFp_int_dvd {a b : Int} (h : a % (p256 : Int) = b % (p256 : Int)) :
    (p256 : Int) ∣ a - b :=
  Int.dvd_of_emod_eq_zero (by rw [Int.sub_emod, h, Int.sub_self, Int.zero_emod])

private theorem fpSub_int_emod (u v : Nat) :
    ((fpSub u v : Nat) : Int) % (p256 : Int) = ((u : Int) - (v : Int)) % (p256 : Int) := by
  unfold fpSub
  have hvlt := Nat.mod_lt v p256_pos
  have huDiv : (u : Int) = (u / p256 : Nat) * (p256 : Int) + (u % p256 : Nat) := by
    exact_mod_cast (Nat.div_add_mod u p256).symm.trans (by rw [Nat.mul_comm])
  have hvDiv : (v : Int) = (v / p256 : Nat) * (p256 : Int) + (v % p256 : Nat) := by
    exact_mod_cast (Nat.div_add_mod v p256).symm.trans (by rw [Nat.mul_comm])
  have h1 : (((u % p256 + (p256 - v % p256)) % p256 : Nat) : Int) % (p256 : Int) =
      ((u % p256 + (p256 - v % p256) : Nat) : Int) % (p256 : Int) := by
    exact_mod_cast Nat.mod_mod _ p256
  rw [h1]
  have hcast : ((u % p256 + (p256 - v % p256) : Nat) : Int) =
      ((u : Int) - (v : Int)) +
        (1 + ((v / p256 : Nat) : Int) - ((u / p256 : Nat) : Int)) * (p256 : Int) := by
    rw [Int.natCast_add, Int.ofNat_sub (Nat.le_of_lt hvlt), huDiv, hvDiv]
    grind
  rw [hcast, Int.add_mul_emod_self_right]

private theorem fpAdd_int_emod (u v : Nat) :
    ((fpAdd u v : Nat) : Int) % (p256 : Int) = ((u : Int) + (v : Int)) % (p256 : Int) := by
  unfold fpAdd; exact_mod_cast Nat.mod_mod (u + v) p256

private theorem fpMul_int_emod (u v : Nat) :
    ((fpMul u v : Nat) : Int) % (p256 : Int) = ((u : Int) * (v : Int)) % (p256 : Int) := by
  unfold fpMul; exact_mod_cast Nat.mod_mod (u * v) p256

private theorem fpSqr_int_emod (u : Nat) :
    ((fpSqr u : Nat) : Int) % (p256 : Int) = ((u : Int) ^ 2) % (p256 : Int) := by
  unfold fpSqr
  rw [show (u : Int) ^ 2 = (u : Int) * (u : Int) by rw [Int.pow_succ, Int.pow_one]]
  exact_mod_cast Nat.mod_mod (u * u) p256

theorem affZMul_G_x_ne {a b : Int} {x1 y1 x2 y2 : Nat}
    (h1 : affZMul a p256GAff = .pt x1 y1) (h2 : affZMul b p256GAff = .pt x2 y2)
    (hadd : (a + b) % (n256 : Int) ≠ 0) (hsub : (a - b) % (n256 : Int) ≠ 0) :
    x1 % p256 ≠ x2 % p256 := by
  have hOn1 : (AffPt.pt x1 y1).onCurve := h1 ▸ affZMul_onCurve p256GAff_onCurve a
  have hOn2 : (AffPt.pt x2 y2).onCurve := h2 ▸ affZMul_onCurve p256GAff_onCurve b
  intro hxeq
  have hxEq : x1 = x2 := by
    rw [Nat.mod_eq_of_lt hOn1.1, Nat.mod_eq_of_lt hOn2.1] at hxeq; exact hxeq
  rcases affPt_eq_or_neg_of_x_eq hOn1 hOn2 hxEq with hyEq | hyOpp
  · have hEqPt : affZMul a p256GAff = affZMul b p256GAff := by rw [h1, h2, hxEq, hyEq]
    have hinf : affZMul (a - b) p256GAff = .inf := by
      rw [show a - b = a + (-b) by omega, affZMul_add p256GAff_onCurve,
        affZMul_neg p256GAff_onCurve, hEqPt]
      exact affAdd_neg_right (affZMul_onCurve p256GAff_onCurve b)
    exact hsub ((affZMul_G_eq_inf_iff _).mp hinf)
  · have hNegPt : affZMul b p256GAff = affNeg (affZMul a p256GAff) := by
      rw [h1, h2, hxEq, hyOpp]; simp [affNeg, fpOpp_fpOpp hOn2.2.1]
    have hinf : affZMul (a + b) p256GAff = .inf := by
      rw [affZMul_add p256GAff_onCurve, hNegPt]
      exact affAdd_neg_right (affZMul_onCurve p256GAff_onCurve a)
    exact hadd ((affZMul_G_eq_inf_iff _).mp hinf)

theorem affZMul_oddAdjust_x {k : Nat} (hk1 : 1 ≤ k) (hk_lt : k < n256) :
    ∃ x y, x < p256 ∧ y < p256 ∧
      affZMul (oddAdjustN256 k : Int) p256GAff = .pt x y ∧
      x = (jacToAffPair (ecdsaJacScalarMul k (ecdsaJacOfAff Gx Gy))).1 := by
  have hk256 : k < 2 ^ 256 := Nat.lt_trans hk_lt n256_lt_pow256
  have hjac := ecdsaJacScalarMul_toAff hk256 p256GJac_onCurve
  have hkne : affZMul (k : Int) p256GAff ≠ .inf := by
    intro h0
    have hm := (affZMul_G_eq_inf_iff (k : Int)).mp h0
    change (k : Int) % (n256 : Int) = 0 at hm
    have hmod : (k : Int) % (n256 : Int) = (k : Int) :=
      Int.emod_eq_of_lt (Int.natCast_nonneg k) (by exact_mod_cast hk_lt)
    rw [hmod] at hm; omega
  have hOnK := affZMul_onCurve p256GAff_onCurve (k : Int)
  cases hpt : affZMul (k : Int) p256GAff with
  | inf => exact absurd hpt hkne
  | pt kx ky =>
    rw [hpt] at hOnK
    have hJacZ : (ecdsaJacScalarMul k (ecdsaJacOfAff Gx Gy)).Z % p256 ≠ 0 := by
      intro hz
      have hinf : jacToAff (ecdsaJacScalarMul k (ecdsaJacOfAff Gx Gy)) = .inf := by
        unfold jacToAff; simp [hz]
      rw [hjac] at hinf
      exact hkne hinf
    have hkxEq : kx = (jacToAffPair (ecdsaJacScalarMul k (ecdsaJacOfAff Gx Gy))).1 := by
      have h1 : jacToAff (ecdsaJacScalarMul k (ecdsaJacOfAff Gx Gy)) =
          .pt (jacToAffPair (ecdsaJacScalarMul k (ecdsaJacOfAff Gx Gy))).1
              (jacToAffPair (ecdsaJacScalarMul k (ecdsaJacOfAff Gx Gy))).2 := by
        unfold jacToAff; simp [hJacZ]
      rw [hjac] at h1
      change affZMul (k : Int) p256GAff = _ at h1
      rw [hpt] at h1
      exact (AffPt.pt.inj h1).1
    unfold oddAdjustN256
    by_cases hodd : k % 2 = 1
    · simp only [hodd, ↓reduceIte]
      exact ⟨kx, ky, hOnK.1, hOnK.2.1, hpt, hkxEq⟩
    · simp only [hodd, ↓reduceIte]
      have hsub : ((n256 - k : Nat) : Int) = (n256 : Int) + -(k : Int) := by
        rw [Int.ofNat_sub (Nat.le_of_lt hk_lt)]; omega
      rw [hsub, affZMul_add p256GAff_onCurve, affZMul_n256_G, affAdd_inf_left,
        affZMul_neg p256GAff_onCurve, hpt]
      exact ⟨kx, fpOpp ky, hOnK.1, Verify1Bio.fpOpp_lt ky, rfl, hkxEq⟩

theorem xyzzDbl_aff_step {P : XyzzPt} {a : Int} {x1 y1 : Nat}
    (hrep : P.representsAff x1 y1) (hpt : affZMul a p256GAff = .pt x1 y1)
    (h2a : (2 * a) % (n256 : Int) ≠ 0) :
    ∃ x3 y3, x3 < p256 ∧ y3 < p256 ∧
      affZMul (2 * a) p256GAff = .pt x3 y3 ∧ (xyzzDbl P).representsAff x3 y3 := by
  have hOn : (AffPt.pt x1 y1).onCurve := hpt ▸ affZMul_onCurve p256GAff_onCurve a
  have h2Eq : affZMul (2 * a) p256GAff = affAdd (.pt x1 y1) (.pt x1 y1) := by
    rw [affZMul_two_mul p256GAff_onCurve, hpt]
  have hneInf : affZMul (2 * a) p256GAff ≠ .inf := fun h0 =>
    h2a ((affZMul_G_eq_inf_iff _).mp h0)
  have hy1Nz : y1 % p256 ≠ 0 := by
    intro hy0
    have hyZ : y1 = 0 := by rw [Nat.mod_eq_of_lt hOn.2.1] at hy0; exact hy0
    have hNeg : affNeg (.pt x1 y1) = .pt x1 y1 := by simp [affNeg, hyZ, fpOpp]
    apply hneInf
    rw [h2Eq]
    conv => lhs; arg 2; rw [← hNeg]
    exact affAdd_neg_right hOn
  have hy2Nz : fpAdd y1 y1 % p256 ≠ 0 := by
    intro h0
    have h2 : toFp (fpAdd y1 y1) = 0 := toFp_eq_zero_iff.mpr h0
    rw [toFp_add] at h2
    have h2' : toFp 2 * toFp y1 = 0 := by
      have htw : toFp 2 * toFp y1 = toFp y1 + toFp y1 := by
        apply Fin.ext
        have h2v : (toFp 2).val = 2 := by decide
        simp only [Fin.val_mul, Fin.val_add, h2v]
        rw [Nat.two_mul]
      rw [htw, h2]
    have hinv2 : toFp ((p256 + 1) / 2) * toFp 2 = 1 := by decide
    have hy0 : toFp y1 = 0 := by
      calc toFp y1 = 1 * toFp y1 := (Fin.one_mul _).symm
        _ = toFp ((p256 + 1) / 2) * toFp 2 * toFp y1 := by rw [hinv2]
        _ = toFp ((p256 + 1) / 2) * (toFp 2 * toFp y1) := Fin.mul_assoc _ _ _
        _ = 0 := by rw [h2', Fin.mul_zero]
    exact hy1Nz (toFp_eq_zero_iff.mp hy0)
  let lam := affSlope x1 y1 x1 y1
  let x3 := fpSub (fpSqr lam) (fpAdd x1 x1)
  let y3 := fpSub (fpMul lam (fpSub x1 x3)) y1
  have h2Eq' : affZMul (2 * a) p256GAff = .pt x3 y3 := by
    rw [h2Eq]; unfold affAdd; simp [lam, x3, y3]
  have hx3Lt : x3 < p256 := Nat.mod_lt _ p256_pos
  have hy3Lt : y3 < p256 := Nat.mod_lt _ p256_pos
  have hlamFp : toFp lam * toFp (fpAdd y1 y1) = toFp (fpSub (fpMul 3 (fpSqr x1)) 3) := by
    dsimp only [lam, affSlope]; simp only [↓reduceIte]
    have h := fpDiv_mul_cancel (a := fpSub (fpMul 3 (fpSqr x1)) 3) hy2Nz
    rw [← toFp_mul, h]
    exact Fin.ext (by simp [toFp])
  have hlam : (2 * y1 * lam) % p256 = (3 * (x1 * x1) + p256 - 3 % p256) % p256 := by
    have h1 : toFp (2 * y1 * lam) = toFp (fpSub (fpMul 3 (fpSqr x1)) 3) := by
      have hm1 : toFp (2 * y1 * lam) = toFp (fpAdd y1 y1) * toFp lam := by
        apply Fin.ext
        simp only [toFp, fpAdd, Fin.val_mul]
        rw [Nat.two_mul, Nat.mul_mod (y1 + y1), Nat.mod_mod]
      rw [hm1, Fin.mul_comm, hlamFp]
    have h2 : (2 * y1 * lam) % p256 = fpSub (fpMul 3 (fpSqr x1)) 3 % p256 := by
      have := congrArg Fin.val h1; simpa [toFp] using this
    rw [h2]
    unfold fpSub fpMul fpSqr
    rw [Nat.mod_mod]
    have h3lt : 3 % p256 ≤ p256 := Nat.le_of_lt (Nat.mod_lt _ p256_pos)
    rw [Nat.add_sub_assoc h3lt, Nat.mul_mod_mod, Nat.mod_mod, Nat.add_mod (3 * (x1 * x1) % p256),
      Nat.mod_mod, ← Nat.add_mod]
  exact ⟨x3, y3, hx3Lt, hy3Lt, h2Eq', xyzzDbl_representsAff hrep hy1Nz hlam
    (Nat.mod_eq_of_lt hx3Lt) (Nat.mod_eq_of_lt hy3Lt)⟩

theorem xyzzMadd_aff_step {P : XyzzPt} {a b : Int} {x1 y1 x2 y2 : Nat}
    (hrep : P.representsAff x1 y1)
    (h1 : affZMul a p256GAff = .pt x1 y1) (h2 : affZMul b p256GAff = .pt x2 y2)
    (hadd : (a + b) % (n256 : Int) ≠ 0) (hsub : (a - b) % (n256 : Int) ≠ 0) :
    ∃ x3 y3, x3 < p256 ∧ y3 < p256 ∧
      affZMul (a + b) p256GAff = .pt x3 y3 ∧ (xyzzMadd P x2 y2).representsAff x3 y3 := by
  have hxModNe : x1 % p256 ≠ x2 % p256 := affZMul_G_x_ne h1 h2 hadd hsub
  have hxNe : x1 ≠ x2 := fun h => hxModNe (by rw [h])
  let lam := affSlope x1 y1 x2 y2
  let x3 := fpSub (fpSqr lam) (fpAdd x1 x2)
  let y3 := fpSub (fpMul lam (fpSub x1 x3)) y1
  have hEq : affZMul (a + b) p256GAff = .pt x3 y3 := by
    rw [affZMul_add p256GAff_onCurve, h1, h2]
    unfold affAdd; simp [hxNe, lam, x3, y3]
  have hdxNz : fpSub x2 x1 % p256 ≠ 0 := by
    intro h0
    have hEqF : toFp (fpSub x2 x1) = 0 := toFp_eq_zero_iff.mpr h0
    rw [toFp_sub] at hEqF
    have hEqX : toFp x2 = toFp x1 := by grobner
    exact hxModNe (by have := congrArg Fin.val hEqX; simpa [toFp] using this.symm)
  have hlamFp : toFp lam * toFp (fpSub x2 x1) = toFp (fpSub y2 y1) := by
    dsimp only [lam, affSlope]; simp only [hxNe, ↓reduceIte]
    have h := fpDiv_mul_cancel (a := fpSub y2 y1) hdxNz
    rw [← toFp_mul, h]
    exact Fin.ext (by simp [toFp])
  have hlamDvd : (p256 : Int) ∣ ((x2 : Int) - (x1 : Int)) * (lam : Int) -
      ((y2 : Int) - (y1 : Int)) := by
    apply toFp_int_dvd
    have hmulEq : (fpSub x2 x1 * lam) % p256 = fpSub y2 y1 % p256 := by
      have h1' : toFp (fpSub x2 x1 * lam) = toFp (fpSub y2 y1) := by
        have hm : toFp (fpSub x2 x1 * lam) = toFp (fpSub x2 x1) * toFp lam :=
          Fin.ext (by simp [toFp, Fin.val_mul])
        rw [hm, Fin.mul_comm, hlamFp]
      have := congrArg Fin.val h1'; simpa [toFp] using this
    have hI : (((fpSub x2 x1 : Nat) : Int) * (lam : Int)) % (p256 : Int) =
        ((fpSub y2 y1 : Nat) : Int) % (p256 : Int) := by exact_mod_cast hmulEq
    rw [Int.mul_emod, ← fpSub_int_emod x2 x1, ← Int.mul_emod, hI, fpSub_int_emod y2 y1]
  have hx3Dvd : (p256 : Int) ∣ (x3 : Int) - ((lam : Int) ^ 2 - (x1 : Int) - (x2 : Int)) := by
    apply toFp_int_dvd
    dsimp only [x3]
    rw [fpSub_int_emod, Int.sub_emod, fpSqr_int_emod, fpAdd_int_emod, ← Int.sub_emod,
      show (lam : Int) ^ 2 - ((x1 : Int) + (x2 : Int)) = (lam : Int) ^ 2 - (x1 : Int) - (x2 : Int)
        by omega]
  have hy3Dvd : (p256 : Int) ∣ (y3 : Int) - ((lam : Int) * ((x1 : Int) - (x3 : Int)) -
      (y1 : Int)) := by
    apply toFp_int_dvd
    dsimp only [y3]
    rw [fpSub_int_emod, Int.sub_emod, fpMul_int_emod, Int.mul_emod, fpSub_int_emod,
      ← Int.mul_emod, ← Int.sub_emod]
  exact ⟨x3, y3, Nat.mod_lt _ p256_pos, Nat.mod_lt _ p256_pos, hEq,
    xyzzMadd_representsAff hrep hxModNe hlamDvd hx3Dvd hy3Dvd⟩

/-- Exact signed comb-table affine point lookup: for `(bVal, isHi, j)`, the `tbl_2x4` entry
selected by `get_col` with conditional negation `neg = getColNeg bVal isHi j` represents
`affZMul (if isHi then combSliceHi bVal 0 32 j else combSliceLo bVal 0 32 j) p256GAff`. -/
theorem getCol_aff_point (bVal : Nat) (isHi : Bool) (j : Nat) :
    let neg := getColNeg bVal isHi j
    let idx := getColIdx bVal isHi j
    ∃ rx ry : Nat,
      (roTbl2x4XWords isHi idx).length = 8 ∧
      (roTbl2x4YWords isHi idx).length = 8 ∧
      xyzzWordsVal (roTbl2x4XWords isHi idx) = toMont rx ∧
      xyzzWordsVal (roTbl2x4YWords isHi idx) = toMont ry ∧
      rx < p256 ∧ ry < p256 ∧
      (if neg then p256 - toMont ry else toMont ry) % p256 =
        toMont (if neg then fpOpp ry else ry) ∧
      affZMul (if isHi then combSliceHi bVal 0 32 j else combSliceLo bVal 0 32 j) p256GAff =
        .pt rx (if neg then fpOpp ry else ry) := by
  intro neg idx
  obtain ⟨rx, ry, hxl, hyl, hxM, hyM, hrx, hry, hpt⟩ :=
    roTbl2x4_cert isHi idx (getColIdx_lt bVal isHi j)
  refine ⟨rx, ry, hxl, hyl, hxM, hyM, hrx, hry, ?_, ?_⟩
  · cases hneg : neg
    · simp only [Bool.false_eq_true, ↓reduceIte]
      exact Nat.mod_eq_of_lt (toMont_lt ry)
    · simp only [↓reduceIte]
      have hmlt : toMont ry < p256 := toMont_lt ry
      have h1 : toFp (p256 - toMont ry) = -toFp (toMont ry) := by
        have h := toFp_opp (toMont ry)
        unfold fpOpp at h
        rw [Nat.mod_eq_of_lt hmlt] at h
        have hmod : toFp ((p256 - toMont ry) % p256) = toFp (p256 - toMont ry) :=
          Fin.ext (by simp [toFp])
        exact hmod.symm.trans h
      have h2 : toFp (toMont (fpOpp ry)) = -toFp (toMont ry) := by
        have htm : ∀ u, toFp (toMont u) = toFp u * toFp p256R := fun u => by
          apply Fin.ext; simp [toFp, toMont, Fin.val_mul]
        rw [htm, htm, toFp_opp]
        grobner
      have hEq := h1.trans h2.symm
      have hval := congrArg Fin.val hEq
      simpa [toFp, Nat.mod_eq_of_lt (toMont_lt (fpOpp ry))] using hval
  · have hsc := getCol_signed_scalar bVal isHi j
    dsimp only at hsc
    rw [← hsc]
    change affZMul (if neg then -comb2x4EntrySignedScalar isHi idx
      else comb2x4EntrySignedScalar isHi idx) p256GAff = _
    cases hneg : neg
    · simp only [Bool.false_eq_true, ↓reduceIte]; exact hpt
    · simp only [↓reduceIte]
      rw [affZMul_neg p256GAff_onCurve, hpt]; rfl

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.XyzzEcdsa1Bio
