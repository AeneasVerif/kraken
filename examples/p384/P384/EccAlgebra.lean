import P384.CurveSpec
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option exponentiation.threshold 512

open WeierstrassCurve

namespace P384.EccAlgebra

theorem two_ne_zero_fp : (2 : Fp) ≠ 0 := by
  intro h
  have hdvd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h)
  have hle : p ≤ 2 := Nat.le_of_dvd (by decide) hdvd
  unfold p at hle; norm_num at hle

theorem limbs6_toFp_eq_zero_iff {x : Limbs6} (hx : x.Canonical) :
    x.toFp = 0 ↔ x = .zero := by
  constructor
  · intro h
    have hdvd : p ∣ x.toNat := (ZMod.natCast_eq_zero_iff x.toNat p).mp h
    have h0 : x.toNat = 0 := by
      rcases eq_or_ne x.toNat 0 with h0 | hne
      · exact h0
      · exact absurd (Nat.le_of_dvd (Nat.pos_of_ne_zero hne) hdvd) (Nat.not_le.mpr hx)
    unfold Limbs6.toNat at h0
    cases x with | mk l0 l1 l2 l3 l4 l5 =>
    dsimp only at h0
    have hz0 : (0#64).toNat = 0 := rfl
    have hl0 : l0 = 0#64 := BitVec.eq_of_toNat_eq (by rw [hz0]; omega)
    have hl1 : l1 = 0#64 := BitVec.eq_of_toNat_eq (by rw [hz0]; omega)
    have hl2 : l2 = 0#64 := BitVec.eq_of_toNat_eq (by rw [hz0]; omega)
    have hl3 : l3 = 0#64 := BitVec.eq_of_toNat_eq (by rw [hz0]; omega)
    have hl4 : l4 = 0#64 := BitVec.eq_of_toNat_eq (by rw [hz0]; omega)
    have hl5 : l5 = 0#64 := BitVec.eq_of_toNat_eq (by rw [hz0]; omega)
    subst hl0; subst hl1; subst hl2; subst hl3; subst hl4; subst hl5; rfl
  · rintro rfl; simp [Limbs6.zero, Limbs6.toFp, Limbs6.toNat]

theorem limbs6_toFpMont_eq_zero_iff {x : Limbs6} (hx : x.Canonical) :
    x.toFpMont = 0 ↔ x = .zero := by
  rw [← limbs6_toFp_eq_zero_iff hx, Limbs6.toFpMont]
  constructor
  · intro h
    have h1 := congrArg (· * (R : Fp)) h
    rw [zero_mul, mul_assoc, mul_comm (R_inv_p : Fp), R_mul_R_inv_p, mul_one] at h1
    exact h1
  · intro h; rw [h, zero_mul]

private theorem bv_or_eq_zero_iff {w : Nat} (a b : BitVec w) :
    a ||| b = 0#w ↔ a = 0#w ∧ b = 0#w := by
  constructor
  · intro h
    constructor
    · apply BitVec.eq_of_getLsbD_eq; intro i _
      have hb := congrArg (fun v => v.getLsbD i) h
      simp only [BitVec.getLsbD_or, BitVec.getLsbD_zero, Bool.or_eq_false_iff] at hb
      simp [hb.1]
    · apply BitVec.eq_of_getLsbD_eq; intro i _
      have hb := congrArg (fun v => v.getLsbD i) h
      simp only [BitVec.getLsbD_or, BitVec.getLsbD_zero, Bool.or_eq_false_iff] at hb
      simp [hb.2]
  · rintro ⟨rfl, rfl⟩; simp

private theorem bv_append_eq_zero_iff (hi lo : BitVec 64) :
    hi ++ lo = 0#(64 + 64) ↔ lo = 0#64 ∧ hi = 0#64 := by
  constructor
  · intro h
    constructor
    · apply BitVec.eq_of_getLsbD_eq; intro i hi_lt
      have hb := congrArg (fun v => v.getLsbD i) h
      rw [BitVec.getLsbD_append, ite_eq_left hi_lt, BitVec.getLsbD_zero] at hb
      rw [BitVec.getLsbD_zero]; exact hb
    · apply BitVec.eq_of_getLsbD_eq; intro i hi_lt
      have hb := congrArg (fun v => v.getLsbD (64 + i)) h
      rw [BitVec.getLsbD_append, ite_eq_right (by omega), BitVec.getLsbD_zero,
          show 64 + i - 64 = i by omega] at hb
      rw [BitVec.getLsbD_zero]; exact hb
  · rintro ⟨rfl, rfl⟩; decide

theorem limbs6_or_w128_eq_zero_iff (x : Limbs6) :
    ((x.l1 ++ x.l0) ||| (x.l3 ++ x.l2) ||| (x.l5 ++ x.l4)) = 0#128 ↔ x = .zero := by
  cases x with | mk l0 l1 l2 l3 l4 l5 =>
  simp only [bv_or_eq_zero_iff, bv_append_eq_zero_iff, Limbs6.zero, Limbs6.mk.injEq]
  tauto

theorem limbs6_or64_eq_zero_iff (x : Limbs6) :
    (x.l0 ||| x.l1 ||| x.l2 ||| x.l3 ||| x.l4 ||| x.l5) = 0#64 ↔ x = .zero := by
  cases x with | mk l0 l1 l2 l3 l4 l5 =>
  simp only [bv_or_eq_zero_iff, Limbs6.zero, Limbs6.mk.injEq]
  tauto

section Field
variable [Fact p.Prime]

theorem aff_eq_iff (x y : Fp) :
    curve.toAffine.Equation x y ↔ y ^ 2 = x ^ 3 - 3 * x + b := by
  rw [Affine.equation_iff]
  change y ^ 2 + 0 * x * y + 0 * y = x ^ 3 + 0 * x ^ 2 + (-3) * x + b ↔ _
  constructor <;> (intro h; linear_combination h)

theorem jac_eq_iff (X Y Z : Fp) :
    curve.toJacobian.Equation ![X, Y, Z] ↔
      Y ^ 2 = X ^ 3 - 3 * X * Z ^ 4 + b * Z ^ 6 := by
  rw [Jacobian.equation_iff]
  change Y ^ 2 + 0 * X * Y * Z + 0 * Y * Z ^ 3 -
      (X ^ 3 + 0 * X ^ 2 * Z ^ 2 + (-3) * X * Z ^ 4 + b * Z ^ 6) = 0 ↔ _
  constructor <;> (intro h; linear_combination h)

theorem jac_eq_to_aff_eq {X Y Z : Fp} (hZ : Z ≠ 0)
    (heq : Y ^ 2 = X ^ 3 - 3 * X * Z ^ 4 + b * Z ^ 6) :
    curve.toAffine.Equation (X / Z ^ 2) (Y / Z ^ 3) := by
  rw [aff_eq_iff]
  field_simp
  linear_combination heq

private theorem ca1 : curve.toAffine.a₁ = 0 := rfl
private theorem ca2 : curve.toAffine.a₂ = 0 := rfl
private theorem ca3 : curve.toAffine.a₃ = 0 := rfl
private theorem ca4 : curve.toAffine.a₄ = -3 := rfl
private theorem cj1 : curve.toJacobian.a₁ = 0 := rfl
private theorem cj2 : curve.toJacobian.a₂ = 0 := rfl
private theorem cj3 : curve.toJacobian.a₃ = 0 := rfl
private theorem cj4 : curve.toJacobian.a₄ = -3 := rfl

theorem jac_nonsingular_of_eq {X Y Z : Fp} (hZ : Z ≠ 0)
    (heq : Y ^ 2 = X ^ 3 - 3 * X * Z ^ 4 + b * Z ^ 6) :
    curve.toJacobian.Nonsingular ![X, Y, Z] := by
  have haff_eq : curve.toAffine.Equation (X / Z ^ 2) (Y / Z ^ 3) :=
    jac_eq_to_aff_eq hZ heq
  have haff_ns : curve.toAffine.Nonsingular (X / Z ^ 2) (Y / Z ^ 3) :=
    (Affine.equation_iff_nonsingular_of_Δ_ne_zero curve_Δ_ne_zero).mp haff_eq
  rw [Affine.nonsingular_iff] at haff_ns
  rw [Jacobian.nonsingular_iff]
  refine ⟨(jac_eq_iff X Y Z).mpr heq, ?_⟩
  rcases haff_ns.2 with hx | hy
  · left
    simp only [cj1, cj2, cj4, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    intro h0
    apply hx
    simp only [ca1, ca2, ca4]
    have hsimp : 3 * (X / Z ^ 2) ^ 2 + -3 = (3 * X ^ 2 + -3 * Z ^ 4) / Z ^ 4 := by
      field_simp
    have hnum : 3 * X ^ 2 + -3 * Z ^ 4 = 0 := by linear_combination -h0
    have hzero : 3 * (X / Z ^ 2) ^ 2 + -3 = 0 := hsimp.trans (by rw [hnum, zero_div])
    linear_combination -hzero
  · right; left
    simp only [cj1, cj3, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    intro h0
    apply hy
    simp only [ca1, ca3]
    have hnum : 2 * Y = 0 := by linear_combination h0
    have hY0 : Y = 0 := (mul_eq_zero.mp hnum).resolve_left two_ne_zero_fp
    rw [hY0, zero_div]; ring

theorem toAffineEquiv_mk {X Y Z : Fp}
    (hns : curve.toJacobian.Nonsingular ![X, Y, Z]) (hZ : Z ≠ 0) :
    ∃ ha : curve.toAffine.Nonsingular (X / Z ^ 2) (Y / Z ^ 3),
      jacobianToAffineEquiv
        (Jacobian.Point.mk (point := ⟦![X, Y, Z]⟧) hns) =
        Affine.Point.some (X / Z ^ 2) (Y / Z ^ 3) ha := by
  refine ⟨(Affine.equation_iff_nonsingular_of_Δ_ne_zero curve_Δ_ne_zero).mp
    (jac_eq_to_aff_eq hZ ((jac_eq_iff X Y Z).mp hns.1)), ?_⟩
  change Jacobian.Point.toAffine curve.toJacobian ![X, Y, Z] = _
  rw [Jacobian.Point.toAffine_of_Z_ne_zero hns hZ]
  rfl

theorem jacobianRep_toAffine_of_Z_ne_zero {raw : RawJacobianPoint} {P : JacobianPoint}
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

theorem jacobianRep_of_toAffine_some {raw : RawJacobianPoint} {P : JacobianPoint}
    (hX : raw.X.Canonical) (hY : raw.Y.Canonical) (hZ : raw.Z.Canonical)
    (hZnz : raw.Z.toFpMont ≠ 0)
    {x y : Fp} {ha : curve.toAffine.Nonsingular x y}
    (hP : jacobianToAffineEquiv P = Affine.Point.some x y ha)
    (hx : raw.X.toFpMont / raw.Z.toFpMont ^ 2 = x)
    (hy : raw.Y.toFpMont / raw.Z.toFpMont ^ 3 = y) :
    JacobianRep raw P := by
  have heq_aff : y ^ 2 = x ^ 3 - 3 * x + b := (aff_eq_iff x y).mp ha.1
  have heq_jac : raw.Y.toFpMont ^ 2 = raw.X.toFpMont ^ 3 -
      3 * raw.X.toFpMont * raw.Z.toFpMont ^ 4 + b * raw.Z.toFpMont ^ 6 := by
    rw [← hx, ← hy] at heq_aff
    field_simp at heq_aff
    linear_combination heq_aff
  have hns : curve.toJacobian.Nonsingular ![raw.X.toFpMont, raw.Y.toFpMont, raw.Z.toFpMont] :=
    jac_nonsingular_of_eq hZnz heq_jac
  refine ⟨hX, hY, hZ, ?_⟩
  rw [ite_eq_right hZnz]
  refine ⟨hns, jacobianToAffineEquiv.injective ?_⟩
  rcases toAffineEquiv_mk hns hZnz with ⟨ha', hmk⟩
  rw [hP, hmk]
  congr 1
  · exact hx.symm
  · exact hy.symm

theorem jacobianRep_of_toAffine_zero {raw : RawJacobianPoint} {P : JacobianPoint}
    (hX : raw.X.Canonical) (hY : raw.Y.Canonical) (hZ : raw.Z.Canonical)
    (hZz : raw.Z.toFpMont = 0)
    (hP : jacobianToAffineEquiv P = 0) :
    JacobianRep raw P := by
  refine ⟨hX, hY, hZ, ?_⟩
  rw [ite_eq_left hZz]
  exact jacobianToAffineEquiv.injective (by rw [hP, map_zero])

private theorem jacobianRep_of_affineRep_one {raw : RawAffinePoint} {z : Limbs6} {Q : AffinePoint}
    (hrep : AffineRep raw Q) (hnz : ¬(raw.X.toFpMont = 0 ∧ raw.Y.toFpMont = 0))
    (hzc : z.Canonical) (hz1 : z.toFpMont = 1) :
    JacobianRep ⟨raw.X, raw.Y, z⟩ Q.toJacobian := by
  rcases hrep with ⟨hX, hY, hbody⟩
  rw [ite_eq_right hnz] at hbody
  rcases hbody with ⟨ha, rfl⟩
  have h1nz : z.toFpMont ≠ 0 := by rw [hz1]; exact one_ne_zero
  refine ⟨hX, hY, hzc, ?_⟩
  rw [ite_eq_right h1nz]
  have heq : raw.Y.toFpMont ^ 2 = raw.X.toFpMont ^ 3 -
      3 * raw.X.toFpMont * z.toFpMont ^ 4 + b * z.toFpMont ^ 6 := by
    rw [hz1]
    have := (aff_eq_iff _ _).mp ha.1
    linear_combination this
  refine ⟨jac_nonsingular_of_eq h1nz heq, ?_⟩
  apply Jacobian.Point.ext
  change ⟦![raw.X.toFpMont, raw.Y.toFpMont, 1]⟧ = ⟦![raw.X.toFpMont, raw.Y.toFpMont, z.toFpMont]⟧
  rw [hz1]

theorem jacobianRep_of_affineRep_ne_zero {raw : RawAffinePoint} {Q : AffinePoint}
    (hrep : AffineRep raw Q) (hnz : ¬(raw.X.toFpMont = 0 ∧ raw.Y.toFpMont = 0)) :
    JacobianRep ⟨raw.X, raw.Y, .LONE_mont⟩ Q.toJacobian :=
  jacobianRep_of_affineRep_one hrep hnz Limbs6.LONE_mont_canonical Limbs6.LONE_mont_toFpMont

theorem curve_negY_eq (x y : Fp) : curve.toAffine.negY x y = -y := by
  simp only [Affine.negY, ca1, ca3]; ring

theorem curve_slope_eq_of_ne {x₁ x₂ y₁ y₂ : Fp} (hne : x₁ ≠ x₂) :
    curve.toAffine.slope x₁ x₂ y₁ y₂ = (y₁ - y₂) / (x₁ - x₂) := by
  rw [Affine.slope_of_X_ne hne]

theorem curve_slope_eq_of_eq {x y : Fp} (hy : y ≠ -y) :
    curve.toAffine.slope x x y y = (3 * x ^ 2 - 3) / (2 * y) := by
  rw [Affine.slope_of_Y_ne rfl (by rwa [curve_negY_eq])]
  simp only [ca1, ca2, ca3, ca4, Affine.negY]
  exact congrArg₂ (· / ·) (by ring) (by ring)

theorem curve_addX_eq (x₁ x₂ ℓ : Fp) :
    curve.toAffine.addX x₁ x₂ ℓ = ℓ ^ 2 - x₁ - x₂ := by
  simp only [Affine.addX, ca1, ca2]; ring

theorem curve_addY_eq (x₁ x₂ y₁ ℓ : Fp) :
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
    set X1 := raw1.X.toFpMont
    set Y1 := raw1.Y.toFpMont
    set Z1 := raw1.Z.toFpMont
    have h2 : (2 : Fp) ≠ 0 := two_ne_zero_fp
    by_cases hY1 : Y1 = 0
    · apply jacobianRep_of_toAffine_zero hX3c hY3c hZ3c
      · rw [hZ3, hY1, zero_mul, mul_zero]
      · rw [map_add, hPa1, Affine.Point.add_def]
        dsimp only [Affine.Point.add]
        have hneg : Y1 / Z1 ^ 3 = curve.toAffine.negY (X1 / Z1 ^ 2) (Y1 / Z1 ^ 3) := by
          rw [curve_negY_eq, hY1]; ring
        rw [dite_eq_left ⟨rfl, hneg⟩]
    · have hZ3nz : raw3.Z.toFpMont ≠ 0 := by
        rw [hZ3]; exact mul_ne_zero h2 (mul_ne_zero hY1 hZ1)
      have hy_ne : Y1 / Z1 ^ 3 ≠ -(Y1 / Z1 ^ 3) := by
        intro heq
        have : 2 * (Y1 / Z1 ^ 3) = 0 := by linear_combination heq
        have : Y1 / Z1 ^ 3 = 0 := (mul_eq_zero.mp this).resolve_left h2
        exact hY1 (by field_simp at this; exact this)
      have hadd : jacobianToAffineEquiv (P + P) =
          Affine.Point.some
            (curve.toAffine.addX (X1 / Z1 ^ 2) (X1 / Z1 ^ 2)
              (curve.toAffine.slope (X1 / Z1 ^ 2) (X1 / Z1 ^ 2) (Y1 / Z1 ^ 3) (Y1 / Z1 ^ 3)))
            (curve.toAffine.addY (X1 / Z1 ^ 2) (X1 / Z1 ^ 2) (Y1 / Z1 ^ 3)
              (curve.toAffine.slope (X1 / Z1 ^ 2) (X1 / Z1 ^ 2) (Y1 / Z1 ^ 3) (Y1 / Z1 ^ 3)))
            (Affine.nonsingular_add ha1 ha1 (by intro h; rw [curve_negY_eq] at h; exact hy_ne h.2)) := by
        rw [map_add, hPa1, Affine.Point.add_def]
        dsimp only [Affine.Point.add]
        rw [dite_eq_right (by intro h; rw [curve_negY_eq] at h; exact hy_ne h.2)]
      apply jacobianRep_of_toAffine_some hX3c hY3c hZ3c hZ3nz hadd
      · rw [curve_addX_eq, curve_slope_eq_of_eq hy_ne, hX3, hZ3]
        field_simp
        ring
      · rw [curve_addY_eq, curve_slope_eq_of_eq hy_ne, hY3, hX3, hZ3]
        have hY8' : Y8 = 8 * Y1 ^ 4 := by
          have : 2 * (Y8 - 8 * Y1 ^ 4) = 0 := by linear_combination hY8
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
  have hsub_ne : X1 / Z1 ^ 2 - X2 / Z2 ^ 2 ≠ 0 := sub_ne_zero.mpr hxne
  set H := X2 * (Z1 * Z1) - X1 * (Z2 * Z2)
  set R := Y2 * (Z1 * (Z1 * Z1)) - Y1 * (Z2 * (Z2 * Z2))
  have hℓ : (Y1 / Z1 ^ 3 - Y2 / Z2 ^ 3) / (X1 / Z1 ^ 2 - X2 / Z2 ^ 2) = R / (Z1 * Z2 * H) := by
    rw [div_eq_div_iff hsub_ne (mul_ne_zero (mul_ne_zero hZ1 hZ2) hHnz)]
    field_simp
    dsimp only [H, R]
    ring
  refine ⟨hxne, hZ3nz, ?_, ?_⟩
  · rw [hℓ, hX3, hZ3]
    change ((R * R - 2 * (X1 * (Z2 * Z2) * (H * H))) - H * (H * H)) / (Z2 * (Z1 * H)) ^ 2 = _
    field_simp
    dsimp only [H]
    ring
  · rw [hℓ, hY3, hX3, hZ3]
    change (R * (X1 * (Z2 * Z2) * (H * H) - (R * R - 2 * (X1 * (Z2 * Z2) * (H * H)) - H * (H * H))) -
        Y1 * (Z2 * (Z2 * Z2)) * (H * (H * H))) / (Z2 * (Z1 * H)) ^ 3 = _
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
    have hQnz : ¬(raw2.X.toFpMont = 0 ∧ raw2.Y.toFpMont = 0) := by
      rintro ⟨hx, hy⟩; exact hQ0 ⟨hX2_iff.mp hx, hY2_iff.mp hy⟩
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
      have hQa : ∃ ha2 : curve.toAffine.Nonsingular raw2.X.toFpMont raw2.Y.toFpMont,
          Q = Affine.Point.some raw2.X.toFpMont raw2.Y.toFpMont ha2 := by
        rcases hrep2 with ⟨_, _, hb⟩; rwa [ite_eq_right hQnz] at hb
      rcases hQa with ⟨ha2, rfl⟩
      have hQtoA : jacobianToAffineEquiv (Affine.Point.some raw2.X.toFpMont raw2.Y.toFpMont ha2).toJacobian =
          Affine.Point.some raw2.X.toFpMont raw2.Y.toFpMont ha2 :=
        jacobianToAffineEquiv.apply_symm_apply _
      set X1 := raw1.X.toFpMont; set Y1 := raw1.Y.toFpMont; set Z1 := raw1.Z.toFpMont
      set X2 := raw2.X.toFpMont; set Y2 := raw2.Y.toFpMont
      by_cases hH : X2 * (Z1 * Z1) - X1 = 0
      · have hxeq : X1 / Z1 ^ 2 = X2 := by
          field_simp; linear_combination -hH
        have he1 : (Y1 / Z1 ^ 3) ^ 2 = (X1 / Z1 ^ 2) ^ 3 - 3 * (X1 / Z1 ^ 2) + b :=
          (aff_eq_iff _ _).mp ha1.1
        have he2 : Y2 ^ 2 = X2 ^ 3 - 3 * X2 + b := (aff_eq_iff _ _).mp ha2.1
        rw [hxeq] at he1
        have hysq : (Y1 / Z1 ^ 3 - Y2) * (Y1 / Z1 ^ 3 + Y2) = 0 := by linear_combination he1 - he2
        apply jacobianRep_of_toAffine_zero hX3c hY3c hZ3c (by rw [hZ3, hH, mul_zero])
        rcases mul_eq_zero.mp hysq with hyeq | hyneg
        · have hy : Y1 / Z1 ^ 3 = Y2 := sub_eq_zero.mp hyeq
          have hPQ : P = (Affine.Point.some X2 Y2 ha2).toJacobian :=
            jacobianToAffineEquiv.injective (by rw [hPa1, hQtoA]; congr 1)
          rcases hpre hPQ with hPzero | h2P
          · exfalso
            have := congrArg jacobianToAffineEquiv hPzero
            rw [hPa1, map_zero] at this
            change Affine.Point.some _ _ _ = Affine.Point.zero at this
            cases this
          · rw [← hPQ, h2P, map_zero]
        · have hy : Y1 / Z1 ^ 3 = -Y2 := eq_neg_of_add_eq_zero_left hyneg
          rw [map_add, hPa1, hQtoA, Affine.Point.add_def]
          dsimp only [Affine.Point.add]
          rw [dite_eq_left ⟨hxeq, by rw [curve_negY_eq]; exact hy⟩]
      · have hg := generic_jac_add_coords (X1 := X1) (Y1 := Y1) (Z1 := Z1)
          (X2 := X2) (Y2 := Y2) (Z2 := 1)
          (X3 := raw3.X.toFpMont) (Y3 := raw3.Y.toFpMont) (Z3 := raw3.Z.toFpMont)
          hZ1nz one_ne_zero (by simpa using hH) (by simpa using hZ3)
          (by simpa using hX3) (by simpa using hY3)
        rcases hg with ⟨hxne, hZ3nz, hx3_eq, hy3_eq⟩
        simp only [one_pow, div_one] at hxne hx3_eq hy3_eq
        have hadd : jacobianToAffineEquiv (P + (Affine.Point.some X2 Y2 ha2).toJacobian) =
            Affine.Point.some
              (curve.toAffine.addX (X1 / Z1 ^ 2) X2
                (curve.toAffine.slope (X1 / Z1 ^ 2) X2 (Y1 / Z1 ^ 3) Y2))
              (curve.toAffine.addY (X1 / Z1 ^ 2) X2 (Y1 / Z1 ^ 3)
                (curve.toAffine.slope (X1 / Z1 ^ 2) X2 (Y1 / Z1 ^ 3) Y2))
              (Affine.nonsingular_add ha1 ha2 (by rintro ⟨h, _⟩; exact hxne h)) := by
          rw [map_add, hPa1, hQtoA, Affine.Point.add_def]
          dsimp only [Affine.Point.add]
          rw [dite_eq_right (by rintro ⟨h, _⟩; exact hxne h)]
        apply jacobianRep_of_toAffine_some hX3c hY3c hZ3c hZ3nz hadd
        · rw [curve_addX_eq, curve_slope_eq_of_ne hxne]; exact hx3_eq
        · rw [curve_addY_eq, curve_slope_eq_of_ne hxne]; exact hy3_eq

theorem point_add_eq_of_H_R_zero
    {raw1 raw2 : RawJacobianPoint} {P Q : JacobianPoint}
    (hrep1 : JacobianRep raw1 P) (hrep2 : JacobianRep raw2 Q)
    (hZ1 : raw1.Z.toFpMont ≠ 0) (hZ2 : raw2.Z.toFpMont ≠ 0)
    (hH : raw2.X.toFpMont * (raw1.Z.toFpMont * raw1.Z.toFpMont) -
          raw1.X.toFpMont * (raw2.Z.toFpMont * raw2.Z.toFpMont) = 0)
    (hR : raw2.Y.toFpMont * (raw1.Z.toFpMont * (raw1.Z.toFpMont * raw1.Z.toFpMont)) -
          raw1.Y.toFpMont * (raw2.Z.toFpMont * (raw2.Z.toFpMont * raw2.Z.toFpMont)) = 0) :
    P = Q := by
  rcases jacobianRep_toAffine_of_Z_ne_zero hrep1 hZ1 with ⟨ha1, hPa1⟩
  rcases jacobianRep_toAffine_of_Z_ne_zero hrep2 hZ2 with ⟨ha2, hQa2⟩
  apply jacobianToAffineEquiv.injective
  rw [hPa1, hQa2]
  have hx : raw1.X.toFpMont / raw1.Z.toFpMont ^ 2 = raw2.X.toFpMont / raw2.Z.toFpMont ^ 2 := by
    field_simp; linear_combination -hH
  have hy : raw1.Y.toFpMont / raw1.Z.toFpMont ^ 3 = raw2.Y.toFpMont / raw2.Z.toFpMont ^ 3 := by
    field_simp; linear_combination -hR
  congr 1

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
  rw [map_add, map_zero, hPa1, hQa2, Affine.Point.add_def]
  dsimp only [Affine.Point.add]
  have hx : raw1.X.toFpMont / raw1.Z.toFpMont ^ 2 = raw2.X.toFpMont / raw2.Z.toFpMont ^ 2 := by
    field_simp; linear_combination -hH
  have hyne : raw1.Y.toFpMont / raw1.Z.toFpMont ^ 3 ≠ raw2.Y.toFpMont / raw2.Z.toFpMont ^ 3 := by
    intro heq; apply hR; field_simp at heq; linear_combination -heq
  have he1 := (aff_eq_iff _ _).mp ha1.1
  have he2 := (aff_eq_iff _ _).mp ha2.1
  rw [hx] at he1
  have hysq : (raw1.Y.toFpMont / raw1.Z.toFpMont ^ 3 - raw2.Y.toFpMont / raw2.Z.toFpMont ^ 3) *
      (raw1.Y.toFpMont / raw1.Z.toFpMont ^ 3 + raw2.Y.toFpMont / raw2.Z.toFpMont ^ 3) = 0 := by
    linear_combination he1 - he2
  have hyneg : raw1.Y.toFpMont / raw1.Z.toFpMont ^ 3 = -(raw2.Y.toFpMont / raw2.Z.toFpMont ^ 3) :=
    eq_neg_of_add_eq_zero_left ((mul_eq_zero.mp hysq).resolve_left (sub_ne_zero.mpr hyne))
  rw [dite_eq_left ⟨hx, by rw [curve_negY_eq]; exact hyneg⟩]

theorem point_add_proceed_algebra
    {raw1 raw2 raw3 : RawJacobianPoint} {P Q : JacobianPoint}
    (hrep1 : JacobianRep raw1 P) (hrep2 : JacobianRep raw2 Q)
    (hbr : raw1.Z = .zero ∨ raw2.Z = .zero ∨
           raw2.X.toFpMont * (raw1.Z.toFpMont * raw1.Z.toFpMont) -
           raw1.X.toFpMont * (raw2.Z.toFpMont * raw2.Z.toFpMont) ≠ 0)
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
      have hHnz : raw2.X.toFpMont * (raw1.Z.toFpMont * raw1.Z.toFpMont) -
          raw1.X.toFpMont * (raw2.Z.toFpMont * raw2.Z.toFpMont) ≠ 0 := by
        rcases hbr with h | h | h
        · exact absurd h hP0
        · exact absurd h hQ0
        · exact h
      rcases jacobianRep_toAffine_of_Z_ne_zero hrep1 hZ1nz with ⟨ha1, hPa1⟩
      rcases jacobianRep_toAffine_of_Z_ne_zero hrep2 hZ2nz with ⟨ha2, hQa2⟩
      have hg := generic_jac_add_coords hZ1nz hZ2nz hHnz hZ3 hX3 hY3
      rcases hg with ⟨hxne, hZ3nz, hx3_eq, hy3_eq⟩
      set X1 := raw1.X.toFpMont; set Y1 := raw1.Y.toFpMont; set Z1 := raw1.Z.toFpMont
      set X2 := raw2.X.toFpMont; set Y2 := raw2.Y.toFpMont; set Z2 := raw2.Z.toFpMont
      have hadd : jacobianToAffineEquiv (P + Q) =
          Affine.Point.some
            (curve.toAffine.addX (X1 / Z1 ^ 2) (X2 / Z2 ^ 2)
              (curve.toAffine.slope (X1 / Z1 ^ 2) (X2 / Z2 ^ 2) (Y1 / Z1 ^ 3) (Y2 / Z2 ^ 3)))
            (curve.toAffine.addY (X1 / Z1 ^ 2) (X2 / Z2 ^ 2) (Y1 / Z1 ^ 3)
              (curve.toAffine.slope (X1 / Z1 ^ 2) (X2 / Z2 ^ 2) (Y1 / Z1 ^ 3) (Y2 / Z2 ^ 3)))
            (Affine.nonsingular_add ha1 ha2 (by rintro ⟨h, _⟩; exact hxne h)) := by
        rw [map_add, hPa1, hQa2, Affine.Point.add_def]
        dsimp only [Affine.Point.add]
        rw [dite_eq_right (by rintro ⟨h, _⟩; exact hxne h)]
      apply jacobianRep_of_toAffine_some hX3c hY3c hZ3c hZ3nz hadd
      · rw [curve_addX_eq, curve_slope_eq_of_ne hxne]; exact hx3_eq
      · rw [curve_addY_eq, curve_slope_eq_of_ne hxne]; exact hy3_eq

end Field

end P384.EccAlgebra
