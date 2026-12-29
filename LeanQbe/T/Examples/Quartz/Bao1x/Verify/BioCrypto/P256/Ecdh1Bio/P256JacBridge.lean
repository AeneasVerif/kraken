/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Ecdh1Bio.P256GroupAssoc

/-!
# Exact NIST P-256 Jacobian ↔ Affine Homomorphism (`P256.Ecdh1Bio.P256JacBridge`)

Zero-Kraken-TCB proof linking `FiatCrypto.P256Ecc.CurveMath` (`jacDouble`, `jacAdd`,
`jacScalarMulLoop`, `p256ScalarMul`, `p256ScalarMulMont`) directly to the verified affine
group law `affAdd` / `affScalarMul`:
- `jacToAffPt_onCurve`, `jacToAffPt_double`, `jacToAffPt_add`, `jacToAffPt_scalarMulLoop`
- `p256ScalarMul_eq_affScalarMul` (for ALL `k < 2^256` and ALL on-curve `(x, y)`)
- `affScalarMul_n256_G : affScalarMul n256 G_aff = .inf` (kernel-verified subgroup order).
-/

set_option autoImplicit false
set_option exponentiation.threshold 600

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Ecdh1Bio

open LeanQbe.T.Examples.FiatCrypto.P256Ecc
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Subr

private theorem jacRepresentsAff_toAffPt {J : JacPt} {x y : Nat}
    (hx : x < p256) (hy : y < p256) (hrep : jacRepresentsAff J x y) :
    jacToAffPt J = .pt x y := by
  have hpair : jacToAffPair J = (x % p256, y % p256) := by
    have hxy := xyzz_representsAff_eq_jacToAffPair ((jacToXyzz_representsAff J x y).mp hrep) hrep
    rw [← hxy, xyzz_representsAff_toAffPair ((jacToXyzz_representsAff J x y).mp hrep)]
  unfold jacToAffPt
  simp only [hrep.1, ↓reduceIte, hpair, Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy]

private theorem jacToAffPt_representsAff {J : JacPt} (hZ : J.Z % p256 ≠ 0) :
    jacRepresentsAff J (jacToAffPair J).1 (jacToAffPair J).2 := by
  rw [jacToAffPair_eq_fpInv]
  have hi := fpInv_mul_cong hZ
  have hX : J.X % p256 = fpMul (fpMul J.X (fpSqr (fpInv J.Z))) (fpSqr J.Z) := by
    refine fpCong_nat_eq (Nat.mod_lt _ p256_pos) (fpMul_lt _ _) ?_
    have h1 : FpCong ((fpMul (fpMul J.X (fpSqr (fpInv J.Z))) (fpSqr J.Z) : Nat) : Int)
        ((J.X : Int) * (((J.Z : Int) * (fpInv J.Z : Int)) * ((J.Z : Int) * (fpInv J.Z : Int)))) :=
          by
      have hm := fpCong_trans (fpMul_int_cast (fpMul J.X (fpSqr (fpInv J.Z))) (fpSqr J.Z))
        (fpCong_mul (fpCong_trans (fpMul_int_cast J.X (fpSqr (fpInv J.Z)))
          (fpCong_mul (fpCong_refl (J.X : Int)) (fpSqr_int_cast (fpInv J.Z))))
          (fpSqr_int_cast J.Z))
      have heq : (J.X : Int) * ((fpInv J.Z : Int) * (fpInv J.Z : Int)) * ((J.Z : Int) *
        (J.Z : Int)) =
          (J.X : Int) * (((J.Z : Int) * (fpInv J.Z : Int)) * ((J.Z : Int) * (fpInv J.Z : Int))) :=
            by
        grind
      rwa [heq] at hm
    have h2 := fpCong_mul (fpCong_refl (J.X : Int)) (fpCong_mul hi hi)
    simp only [Int.mul_one] at h2
    exact fpCong_trans (by simp [FpCong]) (fpCong_symm (fpCong_trans h1 h2))
  have hY : J.Y % p256 = fpMul (fpMul J.Y (fpMul (fpSqr (fpInv J.Z)) (fpInv J.Z)))
      (fpMul (fpSqr J.Z) J.Z) := by
    refine fpCong_nat_eq (Nat.mod_lt _ p256_pos) (fpMul_lt _ _) ?_
    have h1 : FpCong ((fpMul (fpMul J.Y (fpMul (fpSqr (fpInv J.Z)) (fpInv J.Z)))
          (fpMul (fpSqr J.Z) J.Z) : Nat) : Int)
        ((J.Y : Int) * (((J.Z : Int) * (fpInv J.Z : Int)) *
          ((J.Z : Int) * (fpInv J.Z : Int)) * ((J.Z : Int) * (fpInv J.Z : Int)))) := by
      have hm := fpCong_trans
        (fpMul_int_cast (fpMul J.Y (fpMul (fpSqr (fpInv J.Z)) (fpInv J.Z)))
          (fpMul (fpSqr J.Z) J.Z))
        (fpCong_mul
          (fpCong_trans (fpMul_int_cast J.Y (fpMul (fpSqr (fpInv J.Z)) (fpInv J.Z)))
            (fpCong_mul (fpCong_refl (J.Y : Int))
              (fpCong_trans (fpMul_int_cast (fpSqr (fpInv J.Z)) (fpInv J.Z))
                (fpCong_mul (fpSqr_int_cast (fpInv J.Z)) (fpCong_refl (fpInv J.Z : Int))))))
          (fpCong_trans (fpMul_int_cast (fpSqr J.Z) J.Z)
            (fpCong_mul (fpSqr_int_cast J.Z) (fpCong_refl (J.Z : Int)))))
      have heq : (J.Y : Int) * ((fpInv J.Z : Int) * (fpInv J.Z : Int) * (fpInv J.Z : Int)) *
            ((J.Z : Int) * (J.Z : Int) * (J.Z : Int)) =
          (J.Y : Int) * (((J.Z : Int) * (fpInv J.Z : Int)) *
            ((J.Z : Int) * (fpInv J.Z : Int)) * ((J.Z : Int) * (fpInv J.Z : Int))) := by grind
      rwa [heq] at hm
    have h2 := fpCong_mul (fpCong_refl (J.Y : Int)) (fpCong_mul (fpCong_mul hi hi) hi)
    simp only [Int.mul_one] at h2
    exact fpCong_trans (by simp [FpCong]) (fpCong_symm (fpCong_trans h1 h2))
  exact ⟨hZ, hX, hY⟩

private theorem jacRep_x_int {J : JacPt} {x y : Nat} (hrep : jacRepresentsAff J x y) :
    (J.X : Int) % (p256 : Int) = ((x : Int) * J.Z * J.Z) % (p256 : Int) := by
  have h := congrArg (fun n : Nat => (n : Int)) hrep.2.1
  simp only [fpMul, fpSqr, Int.natCast_emod, Int.natCast_mul] at h
  rw [h, Int.mul_emod, Int.emod_emod, ← Int.mul_emod, Int.mul_assoc]

private theorem jacRep_y_int {J : JacPt} {x y : Nat} (hrep : jacRepresentsAff J x y) :
    (J.Y : Int) % (p256 : Int) = ((y : Int) * J.Z * J.Z * J.Z) % (p256 : Int) := by
  have h := congrArg (fun n : Nat => (n : Int)) hrep.2.2
  simp only [fpMul, fpSqr, Int.natCast_emod, Int.natCast_mul] at h
  rw [h]
  have hcube : ((J.Z : Int) * J.Z % (p256 : Int) * J.Z % (p256 : Int)) % (p256 : Int) =
      ((J.Z : Int) * J.Z * J.Z) % (p256 : Int) := by
    rw [Int.emod_emod, Int.mul_emod, Int.emod_emod, ← Int.mul_emod]
  rw [Int.mul_emod, hcube, ← Int.mul_emod]; congr 1; grind

private theorem jacRep_of_int {J : JacPt} {x y : Nat} (hZ : J.Z % p256 ≠ 0)
    (hX : FpCong (J.X : Int) ((x : Int) * J.Z * J.Z))
    (hY : FpCong (J.Y : Int) ((y : Int) * J.Z * J.Z * J.Z)) :
    jacRepresentsAff J x y := by
  refine ⟨hZ, ?_, ?_⟩
  · refine fpCong_nat_eq (Nat.mod_lt _ p256_pos) (fpMul_lt _ _) ?_
    have h2 : FpCong ((fpMul x (fpSqr J.Z) : Nat) : Int) ((x : Int) * J.Z * J.Z) := by
      unfold FpCong
      rw [fpMul_int_cast, Int.mul_emod, fpSqr_int_cast, ← Int.mul_emod, Int.mul_assoc]
    exact fpCong_trans (by simp [FpCong]) (fpCong_trans hX (fpCong_symm h2))
  · refine fpCong_nat_eq (Nat.mod_lt _ p256_pos) (fpMul_lt _ _) ?_
    have h2 : FpCong ((fpMul y (fpMul (fpSqr J.Z) J.Z) : Nat) : Int)
        ((y : Int) * J.Z * J.Z * J.Z) := by
      have hm := fpCong_trans (fpMul_int_cast y (fpMul (fpSqr J.Z) J.Z))
        (fpCong_mul (fpCong_refl (y : Int))
          (fpCong_trans (fpMul_int_cast (fpSqr J.Z) J.Z)
            (fpCong_mul (fpSqr_int_cast J.Z) (fpCong_refl (J.Z : Int)))))
      have heq : (y : Int) * ((J.Z : Int) * J.Z * J.Z) = (y : Int) * J.Z * J.Z * J.Z := by grind
      rwa [heq] at hm
    exact fpCong_trans (by simp [FpCong]) (fpCong_trans hY (fpCong_symm h2))

@[expose] public section

theorem jacToAffPt_onCurve {J : JacPt} (hJ : J.onCurve) : (jacToAffPt J).onCurve := by
  unfold jacToAffPt
  by_cases hZ : J.Z % p256 = 0
  · simp [hZ, AffPt.onCurve]
  · simp only [hZ, ↓reduceIte]
    have hrep := jacToAffPt_representsAff hZ
    have hx : (jacToAffPair J).1 < p256 := by rw [jacToAffPair_eq_fpInv]; exact fpMul_lt _ _
    have hy : (jacToAffPair J).2 < p256 := by rw [jacToAffPair_eq_fpInv]; exact fpMul_lt _ _
    refine affPt_onCurve_of_cong hx hy ?_
    rcases hJ.2 with hZ0 | hEq
    · exact absurd (by simp [hZ0]) hZ
    · have hX : FpCong (J.X : Int) (((jacToAffPair J).1 : Int) * J.Z * J.Z) := jacRep_x_int hrep
      have hY : FpCong (J.Y : Int) (((jacToAffPair J).2 : Int) * J.Z * J.Z * J.Z) :=
        jacRep_y_int hrep
      have hL : FpCong ((J.Y : Int) * J.Y)
          (((jacToAffPair J).2 : Int) * (jacToAffPair J).2 *
            ((J.Z : Int) * J.Z * J.Z * J.Z * J.Z * J.Z)) := by
        have h := fpCong_mul hY hY
        simpa [show (((jacToAffPair J).2 : Int) * J.Z * J.Z * J.Z) *
            (((jacToAffPair J).2 : Int) * J.Z * J.Z * J.Z) =
            ((jacToAffPair J).2 : Int) * (jacToAffPair J).2 *
              ((J.Z : Int) * J.Z * J.Z * J.Z * J.Z * J.Z) by grind] using h
      have ha : FpCong (a256 : Int) (-3) := by decide
      have hR : FpCong ((fpAdd (fpAdd (fpMul (fpSqr J.X) J.X)
            (fpMul a256 (fpMul J.X (fpSqr (fpSqr J.Z)))))
            (fpMul b256 (fpMul (fpSqr (fpSqr J.Z)) (fpSqr J.Z))) : Nat) : Int)
          ((((jacToAffPair J).1 : Int) * (jacToAffPair J).1 * (jacToAffPair J).1 -
            3 * (jacToAffPair J).1 + b256) * ((J.Z : Int) * J.Z * J.Z * J.Z * J.Z * J.Z)) := by
        have hX3 : FpCong ((fpMul (fpSqr J.X) J.X : Nat) : Int)
            (((jacToAffPair J).1 : Int) * (jacToAffPair J).1 * (jacToAffPair J).1 *
              ((J.Z : Int) * J.Z * J.Z * J.Z * J.Z * J.Z)) := by
          have h := fpCong_mul (fpCong_mul hX hX) hX
          have hm : FpCong ((fpMul (fpSqr J.X) J.X : Nat) : Int) ((J.X : Int) * J.X * J.X) := by
            unfold FpCong; rw [fpMul_int_cast, Int.mul_emod, fpSqr_int_cast, ← Int.mul_emod]
          refine fpCong_trans hm (fpCong_trans h ?_)
          congr 1; grind
        have hZ4 : FpCong ((fpSqr (fpSqr J.Z) : Nat) : Int) ((J.Z : Int) * J.Z * J.Z * J.Z) := by
          have hm := fpCong_trans (fpSqr_int_cast _)
            (fpCong_mul (fpSqr_int_cast J.Z) (fpSqr_int_cast J.Z))
          have heq : ((J.Z : Int) * J.Z) * ((J.Z : Int) * J.Z) = (J.Z : Int) * J.Z * J.Z * J.Z := by
            grind
          rwa [heq] at hm
        have hZ6 : FpCong ((fpMul (fpSqr (fpSqr J.Z)) (fpSqr J.Z) : Nat) : Int)
            ((J.Z : Int) * J.Z * J.Z * J.Z * J.Z * J.Z) := by
          have h := fpCong_mul hZ4 (fpSqr_int_cast J.Z)
          unfold FpCong at h ⊢; rw [fpMul_int_cast, h]; congr 1; grind
        have haX : FpCong ((fpMul a256 (fpMul J.X (fpSqr (fpSqr J.Z))) : Nat) : Int)
            (-(3 * ((jacToAffPair J).1 : Int)) * ((J.Z : Int) * J.Z * J.Z * J.Z * J.Z * J.Z)) := by
          have hm1 : FpCong ((fpMul J.X (fpSqr (fpSqr J.Z)) : Nat) : Int)
              (((jacToAffPair J).1 : Int) * ((J.Z : Int) * J.Z * J.Z * J.Z * J.Z * J.Z)) := by
            have h := fpCong_mul hX hZ4
            unfold FpCong at h ⊢; rw [fpMul_int_cast, h]; congr 1; grind
          have hm2 := fpCong_mul ha hm1
          unfold FpCong at hm2 ⊢; rw [fpMul_int_cast, hm2]; congr 1; grind
        have hbZ : FpCong ((fpMul b256 (fpMul (fpSqr (fpSqr J.Z)) (fpSqr J.Z)) : Nat) : Int)
            ((b256 : Int) * ((J.Z : Int) * J.Z * J.Z * J.Z * J.Z * J.Z)) := by
          have h := fpCong_mul (fpCong_refl (b256 : Int)) hZ6
          unfold FpCong at h ⊢; rw [fpMul_int_cast, h]
        have hall := fpCong_add (fpCong_add hX3 haX) hbZ
        unfold FpCong at hall ⊢
        rw [fpAdd_int_cast, Int.add_emod, fpAdd_int_cast, ← Int.add_emod, hall]
        congr 1; grind
      have hEqI : FpCong ((J.Y : Int) * J.Y)
          ((fpAdd (fpAdd (fpMul (fpSqr J.X) J.X)
            (fpMul a256 (fpMul J.X (fpSqr (fpSqr J.Z)))))
            (fpMul b256 (fpMul (fpSqr (fpSqr J.Z)) (fpSqr J.Z))) : Nat) : Int) :=
        fpCong_trans (fpCong_symm (fpSqr_int_cast J.Y))
          (congrArg (fun n : Nat => (n : Int) % (p256 : Int)) hEq)
      have hZ6nz : ¬ FpCong ((J.Z : Int) * J.Z * J.Z * J.Z * J.Z * J.Z) 0 := by
        have hZnz : ¬ FpCong (J.Z : Int) 0 := fun h0 => hZ (by
          have : ((J.Z % p256 : Nat) : Int) = 0 := by rwa [Int.natCast_emod]
          exact Int.ofNat.inj this)
        intro h0
        rcases fpCong_mul_zero_iff h0 with h5 | h1
        · rcases fpCong_mul_zero_iff h5 with h4 | h1
          · rcases fpCong_mul_zero_iff h4 with h3 | h1
            · rcases fpCong_mul_zero_iff h3 with h2 | h1
              · exact (fpCong_mul_zero_iff h2).elim hZnz hZnz
              · exact hZnz h1
            · exact hZnz h1
          · exact hZnz h1
        · exact hZnz h1
      have hmul := fpCong_trans (fpCong_symm hL) (fpCong_trans hEqI hR)
      rw [Int.mul_comm (((jacToAffPair J).2 : Int) * _),
        Int.mul_comm (_ + (b256 : Int))] at hmul
      exact fpCong_cancel_left hZ6nz hmul

theorem jacToAffPt_double {J : JacPt} (hJ : J.onCurve) :
    jacToAffPt (jacDouble J) = affAdd (jacToAffPt J) (jacToAffPt J) := by
  by_cases hZ : J.Z % p256 = 0
  · have hZd := jacDouble_inf hZ
    simp [jacToAffPt, hZ, hZd, affAdd]
  · have hrep := jacToAffPt_representsAff hZ
    have hP := jacToAffPt_onCurve hJ
    unfold jacToAffPt at hP ⊢
    simp only [hZ, ↓reduceIte] at hP ⊢
    generalize hxdef : (jacToAffPair J).1 = x at hrep hP ⊢
    generalize hydef : (jacToAffPair J).2 = y at hrep hP ⊢
    by_cases hy0 : y = 0
    · have hJY0 : J.Y % p256 = 0 := by rw [hrep.2.2, hy0]; simp [fpMul]
      have hZd := jacDouble_two_torsion hJY0
      simp [hZd, affAdd, hy0]
    · have hy_nz : y % p256 ≠ 0 := by rwa [Nat.mod_eq_of_lt hP.2.1]
      have hXY := (jacToXyzz_representsAff J x y).mp hrep
      obtain ⟨_, hJZ_nz, _⟩ := xyzzDbl_matches_jacDouble hXY hrep hy_nz
      simp only [hJZ_nz, ↓reduceIte]
      cases hA : affAdd (.pt x y) (.pt x y) with
      | inf => exact absurd ((affAdd_pt_eq_pt_iff hP hP).1.mp hA).2 (by simp [hy0])
      | pt x3 y3 =>
        obtain ⟨hx3, hy3, lam, hs⟩ := (affAdd_pt_eq_pt_iff hP hP).2 x3 y3 hA
        have hlamI : (2 * (y : Int) * lam) % (p256 : Int) =
          (3 * (x : Int) * x - 3) % (p256 : Int) := by
          simpa [show (y : Int) + y = 2 * (y : Int) by omega,
            show (x : Int) * x + x * x + x * x - 3 = 3 * (x : Int) * x - 3 by grind] using hs.hslope
        obtain ⟨_, hJX3, hJY3⟩ :=
          jacDouble_affine J x y lam (jacRep_x_int hrep) (jacRep_y_int hrep) hlamI
        have hx3' : FpCong (lam * lam - 2 * (x : Int)) (x3 : Int) :=
          fpCong_symm (by simpa [show lam * lam - x - x = lam * lam - 2 * x by omega] using hs.hx3)
        have hy3' : FpCong (lam * ((x : Int) - (lam * lam - 2 * x)) - y) (y3 : Int) :=
          fpCong_trans (fpCong_sub (fpCong_mul (fpCong_refl lam)
            (fpCong_sub (fpCong_refl (x : Int)) hx3')) (fpCong_refl (y : Int)))
            (fpCong_symm hs.hy3)
        have hrep3 : jacRepresentsAff (jacDouble J) x3 y3 :=
          jacRep_of_int hJZ_nz
            (fpCong_trans hJX3 (fpCong_mul (fpCong_mul hx3' (fpCong_refl _)) (fpCong_refl _)))
            (fpCong_trans hJY3 (fpCong_mul (fpCong_mul (fpCong_mul hy3' (fpCong_refl _))
              (fpCong_refl _)) (fpCong_refl _)))
        have hEq := jacRepresentsAff_toAffPt hx3 hy3 hrep3
        unfold jacToAffPt at hEq
        simpa [hJZ_nz] using hEq

theorem jacToAffPt_add {J1 J2 : JacPt} (h1 : J1.onCurve) (h2 : J2.onCurve) :
    jacToAffPt (jacAdd J1 J2) = affAdd (jacToAffPt J1) (jacToAffPt J2) := by
  by_cases hZ1 : J1.Z % p256 = 0
  · rw [jacAdd_left_inf hZ1 h2.1]; simp [jacToAffPt, hZ1, affAdd_inf_left]
  · by_cases hZ2 : J2.Z % p256 = 0
    · rw [jacAdd_right_inf hZ1 h1.1 hZ2]; simp [jacToAffPt, hZ2, affAdd_inf_right]
    · have hrep1 := jacToAffPt_representsAff hZ1
      have hrep2 := jacToAffPt_representsAff hZ2
      have hP1 := jacToAffPt_onCurve h1
      have hP2 := jacToAffPt_onCurve h2
      unfold jacToAffPt at hP1 hP2
      simp only [hZ1, hZ2, ↓reduceIte] at hP1 hP2
      let x1 := (jacToAffPair J1).1; let y1 := (jacToAffPair J1).2
      let x2 := (jacToAffPair J2).1; let y2 := (jacToAffPair J2).2
      have hpt1 : jacToAffPt J1 = .pt x1 y1 := by simp [jacToAffPt, hZ1, x1, y1]
      have hpt2 : jacToAffPt J2 = .pt x2 y2 := by simp [jacToAffPt, hZ2, x2, y2]
      rw [hpt1, hpt2]
      by_cases hx : x1 = x2
      · have hU1 : FpCong ((fpMul J1.X (fpSqr J2.Z) : Nat) : Int)
            ((x1 : Int) * (J1.Z * J2.Z) * (J1.Z * J2.Z)) := by
          have h := fpCong_mul (jacRep_x_int hrep1) (fpSqr_int_cast J2.Z)
          have hm : FpCong ((fpMul J1.X (fpSqr J2.Z) : Nat) : Int)
              ((J1.X : Int) * (fpSqr J2.Z : Nat)) := fpMul_int_cast _ _
          exact fpCong_trans hm (fpCong_trans h (by congr 1; grind))
        have hU2 : FpCong ((fpMul J2.X (fpSqr J1.Z) : Nat) : Int)
            ((x2 : Int) * (J1.Z * J2.Z) * (J1.Z * J2.Z)) := by
          have h := fpCong_mul (jacRep_x_int hrep2) (fpSqr_int_cast J1.Z)
          have hm : FpCong ((fpMul J2.X (fpSqr J1.Z) : Nat) : Int)
              ((J2.X : Int) * (fpSqr J1.Z : Nat)) := fpMul_int_cast _ _
          exact fpCong_trans hm (fpCong_trans h (by congr 1; grind))
        have hH0 : (jacAddCore J1 J2).2.1 = 0 := by
          unfold jacAddCore; dsimp only
          refine fpCong_nat_eq (fpSub_lt _ _) p256_pos ?_
          rw [← hx] at hU2
          exact fpCong_trans (fpSub_int_cast _ _)
            (fpCong_zero_iff.mpr (fpCong_trans hU2 (fpCong_symm hU1)))
        have hZ2c : FpCong ((fpMul (fpSqr J2.Z) J2.Z : Nat) : Int) ((J2.Z : Int) * J2.Z * J2.Z) :=
          by
          unfold FpCong; rw [fpMul_int_cast, Int.mul_emod, fpSqr_int_cast, ← Int.mul_emod]
        have hZ1c : FpCong ((fpMul (fpSqr J1.Z) J1.Z : Nat) : Int) ((J1.Z : Int) * J1.Z * J1.Z) :=
          by
          unfold FpCong; rw [fpMul_int_cast, Int.mul_emod, fpSqr_int_cast, ← Int.mul_emod]
        have hS1 : FpCong ((fpMul J1.Y (fpMul (fpSqr J2.Z) J2.Z) : Nat) : Int)
            ((y1 : Int) * ((J1.Z * J2.Z) * (J1.Z * J2.Z) * (J1.Z * J2.Z))) := by
          have h := fpCong_mul (jacRep_y_int hrep1) hZ2c
          have hm : FpCong ((fpMul J1.Y (fpMul (fpSqr J2.Z) J2.Z) : Nat) : Int)
              ((J1.Y : Int) * (fpMul (fpSqr J2.Z) J2.Z : Nat)) := fpMul_int_cast _ _
          exact fpCong_trans hm (fpCong_trans h (by congr 1; grind))
        have hS2 : FpCong ((fpMul J2.Y (fpMul (fpSqr J1.Z) J1.Z) : Nat) : Int)
            ((y2 : Int) * ((J1.Z * J2.Z) * (J1.Z * J2.Z) * (J1.Z * J2.Z))) := by
          have h := fpCong_mul (jacRep_y_int hrep2) hZ1c
          have hm : FpCong ((fpMul J2.Y (fpMul (fpSqr J1.Z) J1.Z) : Nat) : Int)
              ((J2.Y : Int) * (fpMul (fpSqr J1.Z) J1.Z : Nat)) := fpMul_int_cast _ _
          exact fpCong_trans hm (fpCong_trans h (by congr 1; grind))
        by_cases hy : y1 = y2
        · have hR0 : (jacAddCore J1 J2).2.2 = 0 := by
            unfold jacAddCore; dsimp only
            refine fpCong_nat_eq (fpSub_lt _ _) p256_pos ?_
            rw [← hy] at hS2
            exact fpCong_trans (fpSub_int_cast _ _)
              (fpCong_zero_iff.mpr (fpCong_trans hS2 (fpCong_symm hS1)))
          have haddEq : jacAdd J1 J2 = jacDouble J1 := by unfold jacAdd; simp [hZ1, hZ2, hH0, hR0]
          rw [haddEq, jacToAffPt_double h1, hpt1, hx, hy]
        · have hRnz : (jacAddCore J1 J2).2.2 ≠ 0 := fun hR0 => by
            unfold jacAddCore at hR0; dsimp only at hR0
            have hsub := fpCong_trans (fpSub_int_cast _ _) (fpCong_sub hS2 hS1)
            rw [hR0] at hsub
            have hZ1' : ¬ FpCong (J1.Z : Int) 0 := fun h0 => hZ1 (by
              have : ((J1.Z % p256 : Nat) : Int) = 0 := by rwa [Int.natCast_emod]
              exact Int.ofNat.inj this)
            have hZ2' : ¬ FpCong (J2.Z : Int) 0 := fun h0 => hZ2 (by
              have : ((J2.Z % p256 : Nat) : Int) = 0 := by rwa [Int.natCast_emod]
              exact Int.ofNat.inj this)
            have h12 : ¬ FpCong ((J1.Z : Int) * J2.Z) 0 := fun h0 =>
              (fpCong_mul_zero_iff h0).elim hZ1' hZ2'
            have hZ12nz : ¬ FpCong ((J1.Z : Int) * J2.Z * (J1.Z * J2.Z) * (J1.Z * J2.Z)) 0 :=
              fun h0 => by
                rcases fpCong_mul_zero_iff h0 with hA | hB
                · exact (fpCong_mul_zero_iff hA).elim h12 h12
                · exact h12 hB
            have hfac : (y2 : Int) * ((J1.Z * J2.Z) * (J1.Z * J2.Z) * (J1.Z * J2.Z)) -
                (y1 : Int) * ((J1.Z * J2.Z) * (J1.Z * J2.Z) * (J1.Z * J2.Z)) =
                ((y2 : Int) - y1) * ((J1.Z * J2.Z) * (J1.Z * J2.Z) * (J1.Z * J2.Z)) := by grind
            rw [hfac] at hsub
            have hyEq :=
              fpCong_zero_iff.mp ((fpCong_mul_zero_iff (fpCong_symm hsub)).resolve_right hZ12nz)
            exact hy (fpCong_nat_eq hP2.2.1 hP1.2.1 hyEq).symm
          have haddEq : jacAdd J1 J2 = (jacAddCore J1 J2).1 := by
            unfold jacAdd; simp [hZ1, hZ2, hH0, hRnz]
          have hZa0 : (jacAddCore J1 J2).1.Z = 0 := by
            have hd : (jacAddCore J1 J2).1.Z = fpMul (fpMul J1.Z J2.Z) (jacAddCore J1 J2).2.1 := rfl
            rw [hd, hH0]; simp [fpMul]
          rw [haddEq]
          simp only [jacToAffPt, hZa0, Nat.zero_mod, ↓reduceIte]
          exact ((affAdd_pt_eq_pt_iff hP1 hP2).1.mpr ⟨hx, Or.inl hy⟩).symm
      · have hneMod : x1 % p256 ≠ x2 % p256 := by
          rwa [Nat.mod_eq_of_lt hP1.1, Nat.mod_eq_of_lt hP2.1]
        have hX1 := (jacToXyzz_representsAff J1 x1 y1).mp hrep1
        have hX2 := (jacToXyzz_representsAff J2 x2 y2).mp hrep2
        obtain ⟨_, hJZ_nz, _⟩ := xyzzAdd_matches_jacAdd hX1 hX2 hrep1 hrep2 hneMod
        cases hA : affAdd (.pt x1 y1) (.pt x2 y2) with
        | inf => exact absurd ((affAdd_pt_eq_pt_iff hP1 hP2).1.mp hA).1 hx
        | pt x3 y3 =>
          obtain ⟨hx3, hy3, lam, hs⟩ := (affAdd_pt_eq_pt_iff hP1 hP2).2 x3 y3 hA
          obtain ⟨hRZ, hRX, hRY⟩ := jacAddCore_affine J1 J2 x1 y1 x2 y2 lam
            (jacRep_x_int hrep1) (jacRep_y_int hrep1) (jacRep_x_int hrep2) (jacRep_y_int hrep2)
            hs.hline
          have hHnz : (jacAddCore J1 J2).2.1 ≠ 0 := fun h0 => by
            have hZ0 : (jacAddCore J1 J2).1.Z = 0 := by
              have hd : (jacAddCore J1 J2).1.Z = fpMul (fpMul J1.Z J2.Z) (jacAddCore J1 J2).2.1 :=
                rfl
              rw [hd, h0]; simp [fpMul]
            rw [hZ0] at hRZ
            have hdx_nz : ¬ FpCong ((x2 : Int) - x1) 0 := fun hc =>
              hx (fpCong_nat_eq hP2.1 hP1.1 (fpCong_zero_iff.mp hc)).symm
            have hZ1' : ¬ FpCong (J1.Z : Int) 0 := fun hc => hZ1 (by
              have : ((J1.Z % p256 : Nat) : Int) = 0 := by rwa [Int.natCast_emod]
              exact Int.ofNat.inj this)
            have hZ2' : ¬ FpCong (J2.Z : Int) 0 := fun hc => hZ2 (by
              have : ((J2.Z % p256 : Nat) : Int) = 0 := by rwa [Int.natCast_emod]
              exact Int.ofNat.inj this)
            have hz : FpCong (((x2 : Int) - x1) * J1.Z * J1.Z * J1.Z * J2.Z * J2.Z * J2.Z) 0 :=
              fpCong_symm hRZ
            rcases fpCong_mul_zero_iff hz with h6 | h1
            · rcases fpCong_mul_zero_iff h6 with h5 | h1
              · rcases fpCong_mul_zero_iff h5 with h4 | h1
                · rcases fpCong_mul_zero_iff h4 with h3 | h1
                  · rcases fpCong_mul_zero_iff h3 with h2 | h1
                    · exact (fpCong_mul_zero_iff h2).elim hdx_nz hZ1'
                    · exact hZ1' h1
                  · exact hZ1' h1
                · exact hZ2' h1
              · exact hZ2' h1
            · exact hZ2' h1
          have haddEq : jacAdd J1 J2 = (jacAddCore J1 J2).1 := by
            unfold jacAdd; simp [hZ1, hZ2, hHnz]
          rw [haddEq] at hJZ_nz ⊢
          have hy3' : FpCong (lam * ((x1 : Int) - (lam * lam - x1 - x2)) - y1) (y3 : Int) :=
            fpCong_trans (fpCong_sub (fpCong_mul (fpCong_refl lam)
              (fpCong_sub (fpCong_refl (x1 : Int)) (fpCong_symm hs.hx3))) (fpCong_refl (y1 : Int)))
              (fpCong_symm hs.hy3)
          have hrep3 : jacRepresentsAff (jacAddCore J1 J2).1 x3 y3 :=
            jacRep_of_int hJZ_nz
              (fpCong_trans hRX (fpCong_mul (fpCong_mul (fpCong_symm hs.hx3) (fpCong_refl _))
                (fpCong_refl _)))
              (fpCong_trans hRY (fpCong_mul (fpCong_mul (fpCong_mul hy3' (fpCong_refl _))
                (fpCong_refl _)) (fpCong_refl _)))
          exact jacRepresentsAff_toAffPt hx3 hy3 hrep3

theorem jacToAffPt_scalarMulLoop (k : Nat) {P : JacPt} (hP : P.onCurve) :
    ∀ (rem : Nat) (acc : JacPt), acc.onCurve →
      jacToAffPt (jacScalarMulLoop k P rem acc) =
        affAdd (affScalarMul (2 ^ rem) (jacToAffPt acc))
          (affScalarMul (k % 2 ^ rem) (jacToAffPt P))
  | 0, acc, _ => by
    simp [jacScalarMulLoop, Nat.mod_one, affScalarMul_one, affScalarMul_zero, affAdd_inf_right]
  | rem + 1, acc, hacc => by
    rw [jacScalarMulLoop_succ]
    have hstepC : (jacScalarStep (k / 2 ^ rem % 2) P acc).onCurve := by
      unfold jacScalarStep
      split
      · exact jacDouble_onCurve hacc
      · exact jacAdd_onCurve (jacDouble_onCurve hacc) hP
    rw [jacToAffPt_scalarMulLoop k hP rem _ hstepC]
    have hPa := jacToAffPt_onCurve hP
    have hAa := jacToAffPt_onCurve hacc
    have hmod_split : k % 2 ^ (rem + 1) = (k / 2 ^ rem % 2) * 2 ^ rem + k % 2 ^ rem := by
      have h1 : 2 ^ (rem + 1) = 2 ^ rem * 2 := Nat.pow_succ 2 rem
      have h2 := @Nat.mod_mul (2 ^ rem) 2 k
      rw [h1, h2, Nat.add_comm, Nat.mul_comm]
    have hstepA : jacToAffPt (jacScalarStep (k / 2 ^ rem % 2) P acc) =
        if (k / 2 ^ rem) % 2 = 0 then
          affAdd (jacToAffPt acc) (jacToAffPt acc)
        else
          affAdd (affAdd (jacToAffPt acc) (jacToAffPt acc)) (jacToAffPt P) := by
      unfold jacScalarStep
      split
      · exact jacToAffPt_double hacc
      · rw [jacToAffPt_add (jacDouble_onCurve hacc) hP, jacToAffPt_double hacc]
    rw [hstepA, hmod_split]
    have hpow : 2 ^ (rem + 1) = 2 ^ rem * 2 := Nat.pow_succ 2 rem
    have h2a : affAdd (jacToAffPt acc) (jacToAffPt acc) = affScalarMul 2 (jacToAffPt acc) := by
      rw [show (2 : Nat) = 2 * 1 from rfl, affScalarMul_two_mul, affScalarMul_one]
    split
    · rename_i h0
      rw [h0, Nat.zero_mul, Nat.zero_add, h2a, ← affScalarMul_mul (2 ^ rem) 2 hAa, ← hpow]
    · rename_i hne0
      have h1 : k / 2 ^ rem % 2 = 1 := by omega
      rw [h1, Nat.one_mul, affScalarMul_add _ _ hPa]
      have hdist : ∀ n (A B : AffPt), A.onCurve → B.onCurve →
          affScalarMul n (affAdd A B) = affAdd (affScalarMul n A) (affScalarMul n B) := by
        intro n A B hA hB
        induction n with
        | zero => simp [affScalarMul_zero, affAdd_inf_left]
        | succ m ihm =>
          rw [affScalarMul_add m 1 (affAdd_onCurve hA hB), affScalarMul_one, ihm,
            affScalarMul_add m 1 hA, affScalarMul_one,
            affScalarMul_add m 1 hB, affScalarMul_one]
          have hAm := affScalarMul_onCurve m hA; have hBm := affScalarMul_onCurve m hB
          rw [← affAdd_assoc (affAdd_onCurve hAm hBm) hA hB,
            affAdd_assoc hAm hBm hA, affAdd_comm hBm hA,
            ← affAdd_assoc hAm hA hBm, affAdd_assoc (affAdd_onCurve hAm hA) hBm hB]
      rw [hdist (2 ^ rem) _ _ (affAdd_onCurve hAa hAa) hPa, h2a,
        ← affScalarMul_mul (2 ^ rem) 2 hAa, ← hpow,
        affAdd_assoc (affScalarMul_onCurve (2 ^ (rem + 1)) hAa)
          (affScalarMul_onCurve (2 ^ rem) hPa) (affScalarMul_onCurve (k % 2 ^ rem) hPa)]

/-- Exact equality between `FiatCrypto.P256Ecc.p256ScalarMul` (and `p256ScalarMulMont`) and
`affScalarMul` for EVERY `k < 2^256` and EVERY on-curve `(x, y)`! -/
theorem p256ScalarMul_eq_affScalarMul {k x y : Nat} (hk : k < 2 ^ 256)
    (hcurve : (AffPt.pt x y).onCurve) :
    p256ScalarMul k x y = (affScalarMul k (.pt x y)).toPair ∧
    p256ScalarMulMont k x y = (affScalarMul k (.pt x y)).toPair := by
  have h1lt : 1 < p256 := by decide
  have h1mod : 1 % p256 = 1 := by decide
  have h1ne : 1 % p256 ≠ 0 := by decide
  have hZ2 : fpSqr 1 = 1 := by decide
  have hZ6 : fpMul 1 1 = 1 := by decide
  have hX1 : fpMul x 1 = x := by unfold fpMul; rw [Nat.mul_one, Nat.mod_eq_of_lt hcurve.1]
  have hB1 : fpMul b256 1 = b256 := by decide
  have hJ : (⟨x, y, 1⟩ : JacPt).onCurve := by
    refine ⟨⟨hcurve.1, hcurve.2.1, h1lt⟩, Or.inr ?_⟩
    dsimp only
    rw [hZ2, hZ2, hZ6, hX1, hB1]
    exact hcurve.2.2
  have hinfC : JacPt.inf.onCurve := ⟨⟨p256_pos, p256_pos, p256_pos⟩, Or.inl rfl⟩
  have hJpt : jacToAffPt ⟨x, y, 1⟩ = .pt x y :=
    jacRepresentsAff_toAffPt hcurve.1 hcurve.2.1 ⟨h1ne, by
      simp [fpMul, fpSqr, Nat.mod_eq_of_lt hcurve.1, h1mod], by
      simp [fpMul, fpSqr, Nat.mod_eq_of_lt hcurve.2.1, h1mod]⟩
  have hloop := jacToAffPt_scalarMulLoop k hJ 256 JacPt.inf hinfC
  rw [hJpt, Nat.mod_eq_of_lt hk] at hloop
  have hinfA : jacToAffPt JacPt.inf = .inf := by simp [jacToAffPt, JacPt.inf]
  rw [hinfA, affScalarMul_inf, affAdd_inf_left] at hloop
  have h1 : p256ScalarMul k x y = (affScalarMul k (.pt x y)).toPair := by
    unfold p256ScalarMul
    dsimp only
    have hxy : ¬ (x = 0 ∧ y = 0) := by
      rintro ⟨rfl, rfl⟩
      have hc := hcurve.2.2
      exact absurd hc (by decide)
    simp only [Nat.mod_eq_of_lt hcurve.1, Nat.mod_eq_of_lt hcurve.2.1, hxy, ↓reduceIte]
    by_cases hZ : (jacScalarMulLoop k ⟨x, y, 1⟩ 256 JacPt.inf).Z % p256 = 0
    · have hA : affScalarMul k (.pt x y) = .inf := by
        rw [← hloop]; simp [jacToAffPt, hZ]
      rw [hA]
      unfold jacToAffPair AffPt.toPair
      have hZi : fpInvChain (jacScalarMulLoop k ⟨x, y, 1⟩ 256 JacPt.inf).Z = 0 := by
        rw [fpInvChain_eq_fpInv]; unfold fpInv
        rw [Nat.pow_mod, hZ]
        have hp2 : 0 < p256 - 2 := by decide
        rw [Nat.zero_pow hp2]; decide
      simp [hZi, fpMul, fpSqr]
    · have hA : affScalarMul k (.pt x y) =
          .pt (jacToAffPair (jacScalarMulLoop k ⟨x, y, 1⟩ 256 JacPt.inf)).1
            (jacToAffPair (jacScalarMulLoop k ⟨x, y, 1⟩ 256 JacPt.inf)).2 := by
        rw [← hloop]; simp [jacToAffPt, hZ]
      rw [hA]
      have hlt1 : (jacToAffPair (jacScalarMulLoop k ⟨x, y, 1⟩ 256 JacPt.inf)).1 < p256 := by
        rw [jacToAffPair_eq_fpInv]; exact fpMul_lt _ _
      have hlt2 : (jacToAffPair (jacScalarMulLoop k ⟨x, y, 1⟩ 256 JacPt.inf)).2 < p256 := by
        rw [jacToAffPair_eq_fpInv]; exact fpMul_lt _ _
      simp [AffPt.toPair, Nat.mod_eq_of_lt hlt1, Nat.mod_eq_of_lt hlt2]
  exact ⟨h1, (p256ScalarMulMont_eq_p256ScalarMul k x y).trans h1⟩

/-- Kernel-verified subgroup order of NIST P-256 base point `G`: `n256 • G = O`! -/
theorem affScalarMul_n256_G : affScalarMul n256 G_aff = .inf := by
  have hG : (⟨Gx, Gy, 1⟩ : JacPt).onCurve := by
    refine ⟨⟨by decide, by decide, by decide⟩, Or.inr ?_⟩; decide
  have hinfC : JacPt.inf.onCurve := ⟨⟨p256_pos, p256_pos, p256_pos⟩, Or.inl rfl⟩
  have hZ0 : (jacScalarMulLoop n256 ⟨Gx, Gy, 1⟩ 256 JacPt.inf).Z % p256 = 0 := by decide +kernel
  have hloop := jacToAffPt_scalarMulLoop n256 hG 256 JacPt.inf hinfC
  have hJpt : jacToAffPt ⟨Gx, Gy, 1⟩ = G_aff :=
    jacRepresentsAff_toAffPt (by decide) (by decide) ⟨by decide, by decide, by decide⟩
  have hinfA : jacToAffPt JacPt.inf = .inf := by simp [jacToAffPt, JacPt.inf]
  rw [hJpt, hinfA, affScalarMul_inf, affAdd_inf_left, Nat.mod_eq_of_lt n256_lt_pow256] at hloop
  rw [← hloop]
  simp [jacToAffPt, hZ0]

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Ecdh1Bio
