import P384AArch64.CurveSpec
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option exponentiation.threshold 512
set_option linter.concreteInstances false

open WeierstrassCurve

namespace P384.EccAlgebra

theorem limbs6_toFpMont_eq_zero_iff {x : Limbs6} (hx : x.Canonical) :
    x.toFpMont = 0 ↔ x = .zero := by
  have hmont : x.toFpMont = 0 ↔ x.toFp = 0 := by
    refine ⟨fun h => ?_, fun h => by rw [Limbs6.toFpMont, h, zero_mul]⟩
    calc x.toFp = x.toFp * ((R : Fp) * R_inv_p) := by rw [R_mul_R_inv_p, mul_one]
      _ = x.toFpMont * R := by rw [Limbs6.toFpMont]; ring
      _ = 0 := by rw [h, zero_mul]
  rw [hmont]
  refine ⟨fun h => ?_, by rintro rfl; simp [Limbs6.zero, Limbs6.toFp, Limbs6.toNat]⟩
  have h0 : x.toNat = 0 := Nat.eq_zero_of_dvd_of_lt ((ZMod.natCast_eq_zero_iff x.toNat p).mp h) hx
  rcases x with ⟨l0, l1, l2, l3, l4, l5⟩
  simp only [Limbs6.toNat, Limbs6.zero, Limbs6.mk.injEq] at h0 ⊢
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    exact BitVec.eq_of_toNat_eq (by simp only [BitVec.toNat_zero]; omega)

theorem limbs6_or64_eq_zero_iff (x : Limbs6) :
    (x.l0 ||| x.l1 ||| x.l2 ||| x.l3 ||| x.l4 ||| x.l5) = 0#64 ↔ x = .zero := by
  rcases x with ⟨l0, l1, l2, l3, l4, l5⟩
  simp [BitVec.or_eq_zero_iff, Limbs6.zero, Limbs6.mk.injEq, and_assoc]

section Field
variable [Fact p.Prime]

private theorem aff_eq_iff (x y : Fp) :
    curve.toAffine.Equation x y ↔ y ^ 2 = x ^ 3 - 3 * x + b := by
  simp only [Affine.equation_iff, curve]
  constructor <;> (intro h; linear_combination h)

private theorem toAffineEquiv_mk {X Y Z : Fp}
    (hns : curve.toJacobian.Nonsingular ![X, Y, Z]) (hZ : Z ≠ 0) :
    ∃ ha : curve.toAffine.Nonsingular (X / Z ^ 2) (Y / Z ^ 3),
      jacobianToAffineEquiv (Jacobian.Point.mk (point := ⟦![X, Y, Z]⟧) hns) =
        Affine.Point.some (X / Z ^ 2) (Y / Z ^ 3) ha := by
  have ha : curve.toAffine.Nonsingular (X / Z ^ 2) (Y / Z ^ 3) :=
    (Jacobian.nonsingular_of_Z_ne_zero (W := curve.toJacobian) (P := ![X, Y, Z]) hZ).mp hns
  refine ⟨ha, ?_⟩
  rw [jacobianToAffineEquiv, Jacobian.Point.toAffineAddEquiv_apply]
  exact Jacobian.Point.toAffine_of_Z_ne_zero (W := curve.toJacobian) (P := ![X, Y, Z]) hns hZ

private theorem jacobianRep_toAffine_of_Z_ne_zero {raw : RawJacobianPoint} {P : JacobianPoint}
    (hrep : JacobianRep raw P) (hZ : raw.Z.toFpMont ≠ 0) :
    ∃ ha : curve.toAffine.Nonsingular
        (raw.X.toFpMont / raw.Z.toFpMont ^ 2) (raw.Y.toFpMont / raw.Z.toFpMont ^ 3),
      jacobianToAffineEquiv P =
        Affine.Point.some
          (raw.X.toFpMont / raw.Z.toFpMont ^ 2) (raw.Y.toFpMont / raw.Z.toFpMont ^ 3) ha := by
  rcases hrep with ⟨_, _, _, hbody⟩
  rw [ite_eq_right hZ] at hbody
  rcases hbody with ⟨hns, rfl⟩
  exact toAffineEquiv_mk hns hZ

private theorem jacobianRep_of_toAffine_some {raw : RawJacobianPoint} {P : JacobianPoint}
    (hX : raw.X.Canonical) (hY : raw.Y.Canonical) (hZ : raw.Z.Canonical)
    (hZnz : raw.Z.toFpMont ≠ 0)
    {x y : Fp} {ha : curve.toAffine.Nonsingular x y}
    (hP : jacobianToAffineEquiv P = Affine.Point.some x y ha)
    (hx : raw.X.toFpMont / raw.Z.toFpMont ^ 2 = x)
    (hy : raw.Y.toFpMont / raw.Z.toFpMont ^ 3 = y) :
    JacobianRep raw P := by
  have hns : curve.toJacobian.Nonsingular ![raw.X.toFpMont, raw.Y.toFpMont, raw.Z.toFpMont] :=
    (Jacobian.nonsingular_of_Z_ne_zero hZnz).mpr (by simpa [hx, hy] using ha)
  refine ⟨hX, hY, hZ, ?_⟩
  rw [ite_eq_right hZnz]
  refine ⟨hns, jacobianToAffineEquiv.injective ?_⟩
  rcases toAffineEquiv_mk hns hZnz with ⟨_, hmk⟩
  rw [hP, hmk]
  congr 1 <;> [exact hx.symm; exact hy.symm]

private theorem jacobianRep_of_toAffine_zero {raw : RawJacobianPoint} {P : JacobianPoint}
    (hX : raw.X.Canonical) (hY : raw.Y.Canonical) (hZ : raw.Z.Canonical)
    (hZz : raw.Z.toFpMont = 0)
    (hP : jacobianToAffineEquiv P = 0) :
    JacobianRep raw P := by
  refine ⟨hX, hY, hZ, ?_⟩
  rw [ite_eq_left hZz]
  exact jacobianToAffineEquiv.injective (by rw [hP, map_zero])

private theorem jacobianRep_of_affineRep_ne_zero {raw : RawAffinePoint} {Q : AffinePoint}
    (hrep : AffineRep raw Q) (hnz : ¬(raw.X.toFpMont = 0 ∧ raw.Y.toFpMont = 0)) :
    JacobianRep ⟨raw.X, raw.Y, .LONE_mont⟩ Q.toJacobian := by
  rcases hrep with ⟨hX, hY, hbody⟩
  rw [ite_eq_right hnz] at hbody
  rcases hbody with ⟨ha, rfl⟩
  have h1nz : Limbs6.LONE_mont.toFpMont ≠ 0 := by rw [Limbs6.LONE_mont_toFpMont]; exact one_ne_zero
  refine ⟨hX, hY, Limbs6.LONE_mont_canonical, ?_⟩
  rw [ite_eq_right h1nz]
  have hns : curve.toJacobian.Nonsingular
      ![raw.X.toFpMont, raw.Y.toFpMont, Limbs6.LONE_mont.toFpMont] := by
    rw [Limbs6.LONE_mont_toFpMont]
    exact (Jacobian.nonsingular_some _ _).mpr ha
  refine ⟨hns, ?_⟩
  apply Jacobian.Point.ext
  simp [Affine.Point.toJacobian, Jacobian.Point.fromAffine, Limbs6.LONE_mont_toFpMont]

private theorem curve_negY_eq (x y : Fp) : curve.toAffine.negY x y = -y := by
  simp [Affine.negY, curve]

private theorem curve_slope_eq_of_eq {x y : Fp} (hy : y ≠ -y) :
    curve.toAffine.slope x x y y = (3 * x ^ 2 - 3) / (2 * y) := by
  rw [Affine.slope_of_Y_ne rfl (by rwa [curve_negY_eq])]
  simp only [Affine.negY, curve]
  exact congrArg₂ (· / ·) (by ring) (by ring)

private theorem curve_addX_eq (x₁ x₂ ℓ : Fp) :
    curve.toAffine.addX x₁ x₂ ℓ = ℓ ^ 2 - x₁ - x₂ := by
  simp only [Affine.addX, curve]
  ring

private theorem curve_addY_eq (x₁ x₂ y₁ ℓ : Fp) :
    curve.toAffine.addY x₁ x₂ y₁ ℓ = ℓ * (x₁ - (ℓ ^ 2 - x₁ - x₂)) - y₁ := by
  rw [Affine.addY, curve_negY_eq, Affine.negAddY, curve_addX_eq]
  ring

theorem point_double_algebra
    {raw1 raw3 : RawJacobianPoint} {P : JacobianPoint}
    (hrep1 : JacobianRep raw1 P)
    (hX3c : raw3.X.Canonical) (hY3c : raw3.Y.Canonical) (hZ3c : raw3.Z.Canonical)
    {Y8 : Fp}
    (hY8 : 2 * Y8 = ((2 * raw1.Y.toFpMont) * (2 * raw1.Y.toFpMont)) *
                     ((2 * raw1.Y.toFpMont) * (2 * raw1.Y.toFpMont)))
    (hZ3 : raw3.Z.toFpMont = 2 * (raw1.Y.toFpMont * raw1.Z.toFpMont))
    (hX3 : let X1 := raw1.X.toFpMont; let Y1 := raw1.Y.toFpMont; let Z1 := raw1.Z.toFpMont
           let Z2 := Z1 * Z1; let Y4 := (2 * Y1) * (2 * Y1)
           let M1 := (X1 + Z2) * (X1 - Z2); let M := 2 * M1 + M1
           let S := X1 * Y4
           raw3.X.toFpMont = M * M - 2 * S)
    (hY3 : let X1 := raw1.X.toFpMont; let Y1 := raw1.Y.toFpMont; let Z1 := raw1.Z.toFpMont
           let Z2 := Z1 * Z1; let Y4 := (2 * Y1) * (2 * Y1)
           let M1 := (X1 + Z2) * (X1 - Z2); let M := 2 * M1 + M1
           let S := X1 * Y4
           raw3.Y.toFpMont = M * (S - raw3.X.toFpMont) - Y8) :
    JacobianRep raw3 (P + P) := by
  by_cases hZ1 : raw1.Z.toFpMont = 0
  · have hP0 : P = 0 := by rcases hrep1 with ⟨_, _, _, hb⟩; rwa [ite_eq_left hZ1] at hb
    refine ⟨hX3c, hY3c, hZ3c, ?_⟩
    rw [ite_eq_left (by rw [hZ3, hZ1, mul_zero, mul_zero]), hP0, add_zero]
  · rcases jacobianRep_toAffine_of_Z_ne_zero hrep1 hZ1 with ⟨ha1, hPa1⟩
    have h2 : (2 : Fp) ≠ 0 := by
      rw [ne_eq, ← Nat.cast_ofNat, ZMod.natCast_eq_zero_iff]
      unfold p
      norm_num
    by_cases hY1 : raw1.Y.toFpMont = 0
    · apply jacobianRep_of_toAffine_zero hX3c hY3c hZ3c (by rw [hZ3, hY1, zero_mul, mul_zero])
      rw [map_add, hPa1, Affine.Point.add_self_of_Y_eq (by rw [curve_negY_eq, hY1]; ring)]
    · have hZ3nz : raw3.Z.toFpMont ≠ 0 := by
        rw [hZ3]; exact mul_ne_zero h2 (mul_ne_zero hY1 hZ1)
      have hy_ne : raw1.Y.toFpMont / raw1.Z.toFpMont ^ 3 ≠ -(raw1.Y.toFpMont / raw1.Z.toFpMont ^ 3) := by
        intro heq
        field_simp at heq
        exact h2 (by linear_combination heq)
      apply jacobianRep_of_toAffine_some hX3c hY3c hZ3c hZ3nz
        (by rw [map_add, hPa1, Affine.Point.add_self_of_Y_ne (by rwa [curve_negY_eq])])
      · rw [curve_addX_eq, curve_slope_eq_of_eq hy_ne, hX3, hZ3]
        field_simp
        ring
      · rw [curve_addY_eq, curve_slope_eq_of_eq hy_ne, hY3, hX3, hZ3]
        have hY8' : Y8 = 8 * raw1.Y.toFpMont ^ 4 := by
          have : 2 * (Y8 - 8 * raw1.Y.toFpMont ^ 4) = 0 := by linear_combination hY8
          exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_left h2)
        rw [hY8']
        field_simp
        ring

private theorem generic_jac_add_coords
    {X1 Y1 Z1 X2 Y2 Z2 X3 Y3 Z3 : Fp}
    (hZ1 : Z1 ≠ 0) (hZ2 : Z2 ≠ 0)
    (hHnz : X2 * (Z1 * Z1) - X1 * (Z2 * Z2) ≠ 0)
    (hZ3 : Z3 = Z2 * (Z1 * (X2 * (Z1 * Z1) - X1 * (Z2 * Z2))))
    (hX3 : let U1 := X1 * (Z2 * Z2); let U2 := X2 * (Z1 * Z1); let H := U2 - U1
           let S1 := Y1 * (Z2 * (Z2 * Z2)); let S2 := Y2 * (Z1 * (Z1 * Z1)); let R := S2 - S1
           let H2 := H * H; let H3 := H * H2; let U1H2 := U1 * H2
           X3 = (R * R - 2 * U1H2) - H3)
    (hY3 : let U1 := X1 * (Z2 * Z2); let U2 := X2 * (Z1 * Z1); let H := U2 - U1
           let S1 := Y1 * (Z2 * (Z2 * Z2)); let S2 := Y2 * (Z1 * (Z1 * Z1)); let R := S2 - S1
           let H2 := H * H; let H3 := H * H2; let U1H2 := U1 * H2
           Y3 = R * (U1H2 - X3) - S1 * H3) :
    let x₁ := X1 / Z1 ^ 2; let y₁ := Y1 / Z1 ^ 3
    let x₂ := X2 / Z2 ^ 2; let y₂ := Y2 / Z2 ^ 3
    let ℓ := (y₁ - y₂) / (x₁ - x₂)
    x₁ ≠ x₂ ∧ Z3 ≠ 0 ∧
      X3 / Z3 ^ 2 = ℓ ^ 2 - x₁ - x₂ ∧
      Y3 / Z3 ^ 3 = ℓ * (x₁ - (ℓ ^ 2 - x₁ - x₂)) - y₁ := by
  have hxne : X1 / Z1 ^ 2 ≠ X2 / Z2 ^ 2 := by
    intro heq
    apply hHnz
    field_simp at heq
    linear_combination -heq
  have hZ3nz : Z3 ≠ 0 := by
    rw [hZ3]; exact mul_ne_zero hZ2 (mul_ne_zero hZ1 hHnz)
  dsimp only at hX3 hY3 ⊢
  set H := X2 * (Z1 * Z1) - X1 * (Z2 * Z2)
  set R := Y2 * (Z1 * (Z1 * Z1)) - Y1 * (Z2 * (Z2 * Z2))
  have hℓ : (Y1 / Z1 ^ 3 - Y2 / Z2 ^ 3) / (X1 / Z1 ^ 2 - X2 / Z2 ^ 2) = R / (Z1 * Z2 * H) := by
    rw [div_eq_div_iff (sub_ne_zero.mpr hxne) (mul_ne_zero (mul_ne_zero hZ1 hZ2) hHnz)]
    field_simp
    dsimp only [H, R]
    ring
  refine ⟨hxne, hZ3nz, ?_, ?_⟩
  · rw [hℓ, hX3, hZ3]
    field_simp
    dsimp only [H]
    ring
  · rw [hℓ, hY3, hX3, hZ3]
    field_simp
    dsimp only [H, R]
    ring

theorem point_add_affine_algebra
    {raw1 raw3 : RawJacobianPoint} {raw2 : RawAffinePoint}
    {P : JacobianPoint} {Q : AffinePoint}
    (hrep1 : JacobianRep raw1 P) (hrep2 : AffineRep raw2 Q)
    (hpre : P = Q.toJacobian → P = 0 ∨ P + P = 0)
    (hX3c : raw3.X.Canonical) (hY3c : raw3.Y.Canonical) (hZ3c : raw3.Z.Canonical)
    (hZ3 : raw3.Z.toFpMont = raw1.Z.toFpMont * (raw2.X.toFpMont * (raw1.Z.toFpMont * raw1.Z.toFpMont) - raw1.X.toFpMont))
    (hX3 : let X1 := raw1.X.toFpMont; let Y1 := raw1.Y.toFpMont; let Z1 := raw1.Z.toFpMont
           let X2 := raw2.X.toFpMont; let Y2 := raw2.Y.toFpMont
           let Z1Z1 := Z1 * Z1; let H := X2 * Z1Z1 - X1
           let R := Y2 * (Z1 * Z1Z1) - Y1
           let H2 := H * H; let H3 := H * H2; let U1H2 := X1 * H2
           raw3.X.toFpMont = (R * R - 2 * U1H2) - H3)
    (hY3 : let X1 := raw1.X.toFpMont; let Y1 := raw1.Y.toFpMont; let Z1 := raw1.Z.toFpMont
           let X2 := raw2.X.toFpMont; let Y2 := raw2.Y.toFpMont
           let Z1Z1 := Z1 * Z1; let H := X2 * Z1Z1 - X1
           let R := Y2 * (Z1 * Z1Z1) - Y1
           let H2 := H * H; let H3 := H * H2; let U1H2 := X1 * H2
           raw3.Y.toFpMont = R * (U1H2 - raw3.X.toFpMont) - Y1 * H3) :
    let out := if raw2.X = .zero ∧ raw2.Y = .zero then raw1
               else if raw1.Z = .zero then ⟨raw2.X, raw2.Y, .LONE_mont⟩
               else raw3
    JacobianRep out (P + Q.toJacobian) := by
  dsimp only
  have hZ1_iff := limbs6_toFpMont_eq_zero_iff hrep1.2.2.1
  have hX2_iff := limbs6_toFpMont_eq_zero_iff hrep2.1
  have hY2_iff := limbs6_toFpMont_eq_zero_iff hrep2.2.1
  by_cases hQ0 : raw2.X = .zero ∧ raw2.Y = .zero
  · rw [ite_eq_left hQ0]
    have hQeq : Q = 0 := by
      rcases hrep2 with ⟨_, _, hb⟩
      rwa [ite_eq_left ⟨hX2_iff.mpr hQ0.1, hY2_iff.mpr hQ0.2⟩] at hb
    rw [hQeq, show (0 : AffinePoint).toJacobian = 0 from map_zero jacobianToAffineEquiv.symm, add_zero]
    exact hrep1
  · rw [ite_eq_right hQ0]
    have hQnz : ¬(raw2.X.toFpMont = 0 ∧ raw2.Y.toFpMont = 0) := fun ⟨hx, hy⟩ =>
      hQ0 ⟨hX2_iff.mp hx, hY2_iff.mp hy⟩
    by_cases hP0 : raw1.Z = .zero
    · rw [ite_eq_left hP0]
      have hPeq : P = 0 := by
        rcases hrep1 with ⟨_, _, _, hb⟩
        rwa [ite_eq_left (hZ1_iff.mpr hP0)] at hb
      rw [hPeq, zero_add]
      exact jacobianRep_of_affineRep_ne_zero hrep2 hQnz
    · rw [ite_eq_right hP0]
      have hZ1nz : raw1.Z.toFpMont ≠ 0 := fun h => hP0 (hZ1_iff.mp h)
      rcases jacobianRep_toAffine_of_Z_ne_zero hrep1 hZ1nz with ⟨ha1, hPa1⟩
      have ⟨ha2, hQ⟩ : ∃ ha2, Q = Affine.Point.some raw2.X.toFpMont raw2.Y.toFpMont ha2 := by
        rcases hrep2 with ⟨_, _, hb⟩; rwa [ite_eq_right hQnz] at hb
      subst hQ
      have hQtoA : jacobianToAffineEquiv (Affine.Point.some raw2.X.toFpMont raw2.Y.toFpMont ha2).toJacobian =
          Affine.Point.some raw2.X.toFpMont raw2.Y.toFpMont ha2 :=
        jacobianToAffineEquiv.apply_symm_apply _
      set X1 := raw1.X.toFpMont; set Y1 := raw1.Y.toFpMont; set Z1 := raw1.Z.toFpMont
      set X2 := raw2.X.toFpMont; set Y2 := raw2.Y.toFpMont
      by_cases hH : X2 * (Z1 * Z1) - X1 = 0
      · have hxeq : X1 / Z1 ^ 2 = X2 := by field_simp; linear_combination -hH
        have hy_sq : (Y1 / Z1 ^ 3) ^ 2 = Y2 ^ 2 := by
          have he1 := (aff_eq_iff _ _).mp ha1.1
          have he2 := (aff_eq_iff _ _).mp ha2.1
          rw [hxeq] at he1
          linear_combination he1 - he2
        apply jacobianRep_of_toAffine_zero hX3c hY3c hZ3c (by rw [hZ3, hH, mul_zero])
        rcases sq_eq_sq_iff_eq_or_eq_neg.mp hy_sq with hy | hy
        · have hPQ : P = (Affine.Point.some X2 Y2 ha2).toJacobian :=
            jacobianToAffineEquiv.injective (by rw [hPa1, hQtoA]; congr 1)
          rcases hpre hPQ with hPzero | h2P
          · simp [hPzero] at hPa1
          · rw [← hPQ, h2P, map_zero]
        · rw [map_add, hPa1, hQtoA, Affine.Point.add_of_Y_eq hxeq (by rw [curve_negY_eq]; exact hy)]
      · rcases generic_jac_add_coords (X1 := X1) (Y1 := Y1) (Z1 := Z1)
            (X2 := X2) (Y2 := Y2) (Z2 := 1)
            (X3 := raw3.X.toFpMont) (Y3 := raw3.Y.toFpMont) (Z3 := raw3.Z.toFpMont)
            hZ1nz one_ne_zero (by simpa using hH) (by simpa using hZ3)
            (by simpa using hX3) (by simpa using hY3) with ⟨hxne, hZ3nz, hx3_eq, hy3_eq⟩
        simp only [one_pow, div_one] at hxne hx3_eq hy3_eq
        apply jacobianRep_of_toAffine_some hX3c hY3c hZ3c hZ3nz
          (by rw [map_add, hPa1, hQtoA, Affine.Point.add_of_X_ne hxne])
        · rw [curve_addX_eq, Affine.slope_of_X_ne hxne]; exact hx3_eq
        · rw [curve_addY_eq, Affine.slope_of_X_ne hxne]; exact hy3_eq

theorem point_add_eq_of_H_R_zero
    {raw1 raw2 : RawJacobianPoint} {P Q : JacobianPoint}
    (hrep1 : JacobianRep raw1 P) (hrep2 : JacobianRep raw2 Q)
    (hZ1 : raw1.Z.toFpMont ≠ 0) (hZ2 : raw2.Z.toFpMont ≠ 0)
    (hH : raw2.X.toFpMont * (raw1.Z.toFpMont * raw1.Z.toFpMont) -
          raw1.X.toFpMont * (raw2.Z.toFpMont * raw2.Z.toFpMont) = 0)
    (hR : raw2.Y.toFpMont * (raw1.Z.toFpMont * (raw1.Z.toFpMont * raw1.Z.toFpMont)) -
          raw1.Y.toFpMont * (raw2.Z.toFpMont * (raw2.Z.toFpMont * raw2.Z.toFpMont)) = 0) :
    P = Q := by
  rcases jacobianRep_toAffine_of_Z_ne_zero hrep1 hZ1 with ⟨_, hPa1⟩
  rcases jacobianRep_toAffine_of_Z_ne_zero hrep2 hZ2 with ⟨_, hQa2⟩
  apply jacobianToAffineEquiv.injective
  rw [hPa1, hQa2, Affine.Point.some.injEq]
  exact ⟨by field_simp; linear_combination -hH, by field_simp; linear_combination -hR⟩

theorem point_add_neg_of_H_zero_R_ne
    {raw1 raw2 : RawJacobianPoint} {P Q : JacobianPoint}
    (hrep1 : JacobianRep raw1 P) (hrep2 : JacobianRep raw2 Q)
    (hZ1 : raw1.Z.toFpMont ≠ 0) (hZ2 : raw2.Z.toFpMont ≠ 0)
    (hH : raw2.X.toFpMont * (raw1.Z.toFpMont * raw1.Z.toFpMont) -
          raw1.X.toFpMont * (raw2.Z.toFpMont * raw2.Z.toFpMont) = 0)
    (hR : raw2.Y.toFpMont * (raw1.Z.toFpMont * (raw1.Z.toFpMont * raw1.Z.toFpMont)) -
          raw1.Y.toFpMont * (raw2.Z.toFpMont * (raw2.Z.toFpMont * raw2.Z.toFpMont)) ≠ 0) :
    P + Q = 0 := by
  rcases jacobianRep_toAffine_of_Z_ne_zero hrep1 hZ1 with ⟨ha1, hPa1⟩
  rcases jacobianRep_toAffine_of_Z_ne_zero hrep2 hZ2 with ⟨ha2, hQa2⟩
  apply jacobianToAffineEquiv.injective
  have hx : raw1.X.toFpMont / raw1.Z.toFpMont ^ 2 = raw2.X.toFpMont / raw2.Z.toFpMont ^ 2 := by
    field_simp; linear_combination -hH
  have hyne : raw1.Y.toFpMont / raw1.Z.toFpMont ^ 3 ≠ raw2.Y.toFpMont / raw2.Z.toFpMont ^ 3 := by
    intro heq; apply hR; field_simp at heq; linear_combination -heq
  have hy_sq : (raw1.Y.toFpMont / raw1.Z.toFpMont ^ 3) ^ 2 =
      (raw2.Y.toFpMont / raw2.Z.toFpMont ^ 3) ^ 2 := by
    have he1 := (aff_eq_iff _ _).mp ha1.1
    have he2 := (aff_eq_iff _ _).mp ha2.1
    rw [hx] at he1
    linear_combination he1 - he2
  have hyneg := (sq_eq_sq_iff_eq_or_eq_neg.mp hy_sq).resolve_left hyne
  rw [map_add, map_zero, hPa1, hQa2, Affine.Point.add_of_Y_eq hx (by rw [curve_negY_eq]; exact hyneg)]

/-- Covers all non-doubling cases of `ecp_nistz384_point_add`, including `H = 0 ∧ R ≠ 0`
    (where `P + Q = 0` and `Z3 = Z2 * (Z1 * H) = 0` directly represents `0`). -/
theorem point_add_proceed_algebra
    {raw1 raw2 raw3 : RawJacobianPoint} {P Q : JacobianPoint}
    (hrep1 : JacobianRep raw1 P) (hrep2 : JacobianRep raw2 Q)
    (hbr : raw1.Z = .zero ∨ raw2.Z = .zero ∨
           raw2.X.toFpMont * (raw1.Z.toFpMont * raw1.Z.toFpMont) -
           raw1.X.toFpMont * (raw2.Z.toFpMont * raw2.Z.toFpMont) ≠ 0 ∨
           raw2.Y.toFpMont * (raw1.Z.toFpMont * (raw1.Z.toFpMont * raw1.Z.toFpMont)) -
           raw1.Y.toFpMont * (raw2.Z.toFpMont * (raw2.Z.toFpMont * raw2.Z.toFpMont)) ≠ 0)
    (hX3c : raw3.X.Canonical) (hY3c : raw3.Y.Canonical) (hZ3c : raw3.Z.Canonical)
    (hZ3 : raw3.Z.toFpMont = raw2.Z.toFpMont * (raw1.Z.toFpMont *
            (raw2.X.toFpMont * (raw1.Z.toFpMont * raw1.Z.toFpMont) -
             raw1.X.toFpMont * (raw2.Z.toFpMont * raw2.Z.toFpMont))))
    (hX3 : let X1 := raw1.X.toFpMont; let Y1 := raw1.Y.toFpMont; let Z1 := raw1.Z.toFpMont
           let X2 := raw2.X.toFpMont; let Y2 := raw2.Y.toFpMont; let Z2 := raw2.Z.toFpMont
           let U1 := X1 * (Z2 * Z2); let U2 := X2 * (Z1 * Z1); let H := U2 - U1
           let S1 := Y1 * (Z2 * (Z2 * Z2)); let S2 := Y2 * (Z1 * (Z1 * Z1)); let R := S2 - S1
           let H2 := H * H; let H3 := H * H2; let U1H2 := U1 * H2
           raw3.X.toFpMont = (R * R - 2 * U1H2) - H3)
    (hY3 : let X1 := raw1.X.toFpMont; let Y1 := raw1.Y.toFpMont; let Z1 := raw1.Z.toFpMont
           let X2 := raw2.X.toFpMont; let Y2 := raw2.Y.toFpMont; let Z2 := raw2.Z.toFpMont
           let U1 := X1 * (Z2 * Z2); let U2 := X2 * (Z1 * Z1); let H := U2 - U1
           let S1 := Y1 * (Z2 * (Z2 * Z2)); let S2 := Y2 * (Z1 * (Z1 * Z1)); let R := S2 - S1
           let H2 := H * H; let H3 := H * H2; let U1H2 := U1 * H2
           raw3.Y.toFpMont = R * (U1H2 - raw3.X.toFpMont) - S1 * H3) :
    let out := if raw2.Z = .zero then raw1
               else if raw1.Z = .zero then raw2
               else raw3
    JacobianRep out (P + Q) := by
  dsimp only
  have hZ1_iff := limbs6_toFpMont_eq_zero_iff hrep1.2.2.1
  have hZ2_iff := limbs6_toFpMont_eq_zero_iff hrep2.2.2.1
  by_cases hQ0 : raw2.Z = .zero
  · rw [ite_eq_left hQ0]
    have hQeq : Q = 0 := by rcases hrep2 with ⟨_, _, _, hb⟩; rwa [ite_eq_left (hZ2_iff.mpr hQ0)] at hb
    rw [hQeq, add_zero]; exact hrep1
  · rw [ite_eq_right hQ0]
    by_cases hP0 : raw1.Z = .zero
    · rw [ite_eq_left hP0]
      have hPeq : P = 0 := by rcases hrep1 with ⟨_, _, _, hb⟩; rwa [ite_eq_left (hZ1_iff.mpr hP0)] at hb
      rw [hPeq, zero_add]; exact hrep2
    · rw [ite_eq_right hP0]
      have hZ1nz : raw1.Z.toFpMont ≠ 0 := fun h => hP0 (hZ1_iff.mp h)
      have hZ2nz : raw2.Z.toFpMont ≠ 0 := fun h => hQ0 (hZ2_iff.mp h)
      rcases (hbr.resolve_left hP0).resolve_left hQ0 with hHnz | hRnz
      · rcases jacobianRep_toAffine_of_Z_ne_zero hrep1 hZ1nz with ⟨ha1, hPa1⟩
        rcases jacobianRep_toAffine_of_Z_ne_zero hrep2 hZ2nz with ⟨ha2, hQa2⟩
        rcases generic_jac_add_coords hZ1nz hZ2nz hHnz hZ3 hX3 hY3 with ⟨hxne, hZ3nz, hx3_eq, hy3_eq⟩
        apply jacobianRep_of_toAffine_some hX3c hY3c hZ3c hZ3nz
          (by rw [map_add, hPa1, hQa2, Affine.Point.add_of_X_ne hxne])
        · rw [curve_addX_eq, Affine.slope_of_X_ne hxne]; exact hx3_eq
        · rw [curve_addY_eq, Affine.slope_of_X_ne hxne]; exact hy3_eq
      · by_cases hH : raw2.X.toFpMont * (raw1.Z.toFpMont * raw1.Z.toFpMont) -
            raw1.X.toFpMont * (raw2.Z.toFpMont * raw2.Z.toFpMont) = 0
        · have hPQ0 := point_add_neg_of_H_zero_R_ne hrep1 hrep2 hZ1nz hZ2nz hH hRnz
          refine ⟨hX3c, hY3c, hZ3c, ?_⟩
          rw [ite_eq_left (by rw [hZ3, hH, mul_zero, mul_zero]), hPQ0]
        · rcases jacobianRep_toAffine_of_Z_ne_zero hrep1 hZ1nz with ⟨ha1, hPa1⟩
          rcases jacobianRep_toAffine_of_Z_ne_zero hrep2 hZ2nz with ⟨ha2, hQa2⟩
          rcases generic_jac_add_coords hZ1nz hZ2nz hH hZ3 hX3 hY3 with ⟨hxne, hZ3nz, hx3_eq, hy3_eq⟩
          apply jacobianRep_of_toAffine_some hX3c hY3c hZ3c hZ3nz
            (by rw [map_add, hPa1, hQa2, Affine.Point.add_of_X_ne hxne])
          · rw [curve_addX_eq, Affine.slope_of_X_ne hxne]; exact hx3_eq
          · rw [curve_addY_eq, Affine.slope_of_X_ne hxne]; exact hy3_eq

end Field

end P384.EccAlgebra
