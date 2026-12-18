import P384AArch64.FieldSpec
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Point
import Mathlib.AlgebraicGeometry.EllipticCurve.Jacobian.Point

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace P384

private def bNat : ℕ :=
  0xb3312fa7e23ee7e4988e056be3f82d19181d9c6efe8141120314088f5013875ac656398d8a2ed19d2a85c8edd3ec2aef

def b : Fp := (bNat : Fp)

private theorem b_ne_zero : b ≠ 0 := by
  intro h
  have hdvd : p ∣ bNat := (ZMod.natCast_eq_zero_iff bNat p).mp h
  have hbpos : 0 < bNat := by unfold bNat; norm_num
  have hblt : bNat < p := by unfold bNat p; norm_num
  exact Nat.not_lt.mpr (Nat.le_of_dvd hbpos hdvd) hblt

def curve : WeierstrassCurve Fp :=
  { a₁ := 0, a₂ := 0, a₃ := 0, a₄ := -3, a₆ := b }

private def discInvNat : ℕ :=
  0x7bba5dcb8b9797e3370ba83c3adbe3b531d3d656af271b552a9d064bb33a32d34646be22d16a086a2db36524869e8208

private theorem curve_Δ_eq : curve.Δ = -16 * (4 * (-3 : Fp) ^ 3 + 27 * b ^ 2) := by
  simp only [curve, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
        WeierstrassCurve.b₆, WeierstrassCurve.b₈]
  ring

private def discNat : ℕ :=
  0xf8adec8866891eab3ca72394d2e0f5eabd13d5c5bb3ebd1ea9968f366864a74288beff97ff84f4cd829a140bbaa1ee31

private theorem curve_Δ_eq_discNat : curve.Δ = (discNat : Fp) := by
  rw [curve_Δ_eq, b]
  have hmod :
      ((-16 : ℤ) * (4 * (-3) ^ 3 + 27 * (bNat : ℤ) ^ 2) - (discNat : ℤ)) % (p : ℤ) = 0 := by
    unfold bNat discNat p; decide
  have hcast :
      (((-16 : ℤ) * (4 * (-3) ^ 3 + 27 * (bNat : ℤ) ^ 2) - (discNat : ℤ) : ℤ) : Fp) = 0 :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr (Int.dvd_of_emod_eq_zero hmod)
  push_cast at hcast
  exact sub_eq_zero.mp hcast

theorem isUnit_curve_Δ : IsUnit curve.Δ := by
  have hmul : curve.Δ * (discInvNat : Fp) = 1 := by
    rw [curve_Δ_eq_discNat, ← Nat.cast_mul, ← Nat.cast_one, ZMod.natCast_eq_natCast_iff']
    unfold discNat discInvNat p; norm_num
  exact isUnit_iff_exists_inv.mpr ⟨_, hmul⟩

instance curve_isElliptic : curve.IsElliptic :=
  ⟨isUnit_curve_Δ⟩

instance fp_nontrivial : Nontrivial Fp :=
  ZMod.nontrivial_iff.mpr (by unfold p; norm_num)

theorem zero_zero_not_on_curve : ¬ curve.toAffine.Equation 0 0 := by
  simpa [WeierstrassCurve.Affine.equation_iff, curve] using b_ne_zero.symm

structure RawJacobianPoint where
  X : Limbs6
  Y : Limbs6
  Z : Limbs6
  deriving Repr, BEq, DecidableEq

structure RawAffinePoint where
  X : Limbs6
  Y : Limbs6
  deriving Repr, BEq, DecidableEq

def RawJacobianPoint.zero : RawJacobianPoint := ⟨.zero, .zero, .zero⟩
def RawAffinePoint.zero : RawAffinePoint := ⟨.zero, .zero⟩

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

theorem affineRep_zero : AffineRep .zero 0 := by
  simp [AffineRep, RawAffinePoint.zero, Limbs6.zero_canonical]

theorem jacobianRep_zero : JacobianRep .zero 0 := by
  simp [JacobianRep, RawJacobianPoint.zero, Limbs6.zero_canonical]

noncomputable def jacobianToAffineEquiv [Fact p.Prime] : JacobianPoint ≃+ AffinePoint :=
  WeierstrassCurve.Jacobian.Point.toAffineAddEquiv curve.toJacobian

end P384
