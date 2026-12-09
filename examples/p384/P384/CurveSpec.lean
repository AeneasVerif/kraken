import P384.FieldSpec
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Point
import Mathlib.AlgebraicGeometry.EllipticCurve.Jacobian.Point

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace P384

def bNat : ℕ :=
  0xb3312fa7e23ee7e4988e056be3f82d19181d9c6efe8141120314088f5013875ac656398d8a2ed19d2a85c8edd3ec2aef

def b : Fp := (bNat : Fp)

theorem bNat_lt_p : bNat < p := by
  unfold bNat p; norm_num

theorem b_ne_zero : b ≠ 0 := by
  intro h
  have hdvd : p ∣ bNat := (ZMod.natCast_eq_zero_iff bNat p).mp h
  have hbpos : 0 < bNat := by unfold bNat; norm_num
  exact Nat.not_lt.mpr (Nat.le_of_dvd hbpos hdvd) bNat_lt_p

def curve : WeierstrassCurve Fp :=
  { a₁ := 0, a₂ := 0, a₃ := 0, a₄ := -3, a₆ := b }

def discInvNat : ℕ :=
  0x7bba5dcb8b9797e3370ba83c3adbe3b531d3d656af271b552a9d064bb33a32d34646be22d16a086a2db36524869e8208

theorem curve_Δ_eq : curve.Δ = -16 * (4 * (-3 : Fp) ^ 3 + 27 * b ^ 2) := by
  simp [curve, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
        WeierstrassCurve.b₆, WeierstrassCurve.b₈]
  ring

def discNat : ℕ :=
  0xf8adec8866891eab3ca72394d2e0f5eabd13d5c5bb3ebd1ea9968f366864a74288beff97ff84f4cd829a140bbaa1ee31

theorem curve_Δ_eq_discNat : curve.Δ = (discNat : Fp) := by
  rw [curve_Δ_eq]
  have hmod :
      ((-16 : ℤ) * (4 * (-3) ^ 3 + 27 * (bNat : ℤ) ^ 2) - (discNat : ℤ)) % (p : ℤ) = 0 := by
    unfold bNat discNat p; decide
  have hcast :
      (((-16 : ℤ) * (4 * (-3) ^ 3 + 27 * (bNat : ℤ) ^ 2) - (discNat : ℤ) : ℤ) : Fp) = 0 :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr (Int.dvd_of_emod_eq_zero hmod)
  rw [Int.cast_sub, Int.cast_mul, Int.cast_neg, Int.cast_ofNat,
      Int.cast_add, Int.cast_mul, Int.cast_ofNat, Int.cast_pow, Int.cast_neg, Int.cast_ofNat,
      Int.cast_mul, Int.cast_ofNat, Int.cast_pow, Int.cast_natCast, Int.cast_natCast] at hcast
  exact sub_eq_zero.mp hcast

theorem isUnit_curve_Δ : IsUnit curve.Δ := by
  have hmul : curve.Δ * (discInvNat : Fp) = 1 := by
    rw [curve_Δ_eq_discNat, ← Nat.cast_mul]
    have hmod : (discNat * discInvNat) % p = 1 := by
      unfold discNat discInvNat p; decide
    have h : ((discNat * discInvNat : ℕ) : Fp) = ((1 : ℕ) : Fp) :=
      (ZMod.natCast_eq_natCast_iff' _ _ p).mpr (by rw [hmod]; unfold p; norm_num)
    simpa using h
  exact ⟨⟨curve.Δ, (discInvNat : Fp), hmul, by rw [mul_comm, hmul]⟩, rfl⟩

instance curve_isElliptic : curve.IsElliptic :=
  ⟨isUnit_curve_Δ⟩

instance fp_nontrivial : Nontrivial Fp :=
  ZMod.nontrivial_iff.mpr (by unfold p; norm_num)

theorem curve_Δ_ne_zero : curve.Δ ≠ 0 :=
  isUnit_curve_Δ.ne_zero

theorem zero_zero_not_on_curve : ¬ curve.toAffine.Equation 0 0 := by
  rw [WeierstrassCurve.Affine.equation_iff]
  change ¬ ((0 : Fp) ^ 2 + 0 * 0 * 0 + 0 * 0 = 0 ^ 3 + 0 * 0 ^ 2 + (-3) * 0 + b)
  intro h
  apply b_ne_zero
  linear_combination -h

structure RawJacobianPoint where
  X : Limbs6
  Y : Limbs6
  Z : Limbs6
  deriving Repr, BEq, DecidableEq

structure RawAffinePoint where
  X : Limbs6
  Y : Limbs6
  deriving Repr, BEq, DecidableEq

abbrev AffinePoint : Type := curve.toAffine.Point
abbrev JacobianPoint : Type := curve.toJacobian.Point

def AffineRep (raw : RawAffinePoint) (P : AffinePoint) : Prop :=
  raw.X.Canonical ∧ raw.Y.Canonical ∧
  if raw.X.toFpMont = 0 ∧ raw.Y.toFpMont = 0 then
    P = 0
  else
    ∃ h : curve.toAffine.Nonsingular raw.X.toFpMont raw.Y.toFpMont,
      P = .some raw.X.toFpMont raw.Y.toFpMont h

def JacobianRep (raw : RawJacobianPoint) (P : JacobianPoint) : Prop :=
  raw.X.Canonical ∧ raw.Y.Canonical ∧ raw.Z.Canonical ∧
  if raw.Z.toFpMont = 0 then
    P = 0
  else
    ∃ h : curve.toJacobian.Nonsingular ![raw.X.toFpMont, raw.Y.toFpMont, raw.Z.toFpMont],
      P = WeierstrassCurve.Jacobian.Point.mk
            (point := ⟦![raw.X.toFpMont, raw.Y.toFpMont, raw.Z.toFpMont]⟧) h

theorem affineRep_zero : AffineRep ⟨.zero, .zero⟩ 0 := by
  simp [AffineRep, Limbs6.zero_canonical]

theorem jacobianRep_zero : JacobianRep ⟨.zero, .zero, .zero⟩ 0 := by
  simp [JacobianRep, Limbs6.zero_canonical]

noncomputable def jacobianToAffineEquiv [Fact p.Prime] : JacobianPoint ≃+ AffinePoint :=
  WeierstrassCurve.Jacobian.Point.toAffineAddEquiv curve.toJacobian

end P384
