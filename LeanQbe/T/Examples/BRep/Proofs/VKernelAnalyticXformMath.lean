/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Flint.Ref.Real
public import LeanQbe.T.Examples.BRep.Ref.Set3
public import LeanQbe.T.Examples.BRep.Ref.Bsp3D
public import LeanQbe.T.Examples.BRep.Ref.VKernelPoly
public import LeanQbe.T.Examples.BRep.Ref.VKernelAnalyticBool
public import LeanQbe.T.Examples.BRep.Ref.VKernelAnalyticXform
import LeanQbe.T.Examples.Flint.Proofs.RealAlgebra
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Native.Std3Guard
import Init.Grind.Ring.Field
import Init.Grind.Ordered.Ring
import Init.Grind.Ordered.Field
import Init.Data.Rat.Lemmas
import Init.Grind.Ordered.Rat
import Init.Grind
import Init.Omega

/-!
# Flagship Mathematical Proofs (Part 1: Rigid Transform Equivariance & Watertightness)
  (`BRep/Proofs/VKernelAnalyticXformMath.lean`)

Zero-Mathlib (`<= std3`, `0 sorry`, `0 admit`, `0 maxHeartbeats`, `0` ISA imports,
`100%` `#assert_std3`, all public decls prefixed `vkax*` / `Vkax*`) flagship theorems:
1. `vkax_isqrt_spec`, `vkax_sdiv_pos_exact`, `vkax_rigid_mat_det_sign`, `vkax_rigid_mat_row_ortho`,
   `vkax_applyRigidReal_left_inv`, `vkax_applyRigidReal_right_inv`, `vkax_applyRigidReal_isometry`,
   `vkax_applyRigidReal_regularize_iff`.
2. `vkax_xform_surf_valid` & **`vkax_xform_surf_set3_equivariant`**: exact algebraic scaling AND
   exact `CReal³` sign/half-space equivariance across ALL 5 analytic surfaces (`Plane`, `Cylinder`,
   `Cone`, `Sphere`, `Torus`) for BOTH `det = +1` (rigid) AND `det = -1` (mirror).
3. `vkax_xform_csg_valid` & **`vkax_xform_csg_set3_equivariant`**: structural induction over
   arbitrary bottom-up CSG DAGs (including finite axial slabs) proving exact `Set3` equivariance
   `vkabSolidSet3 (vkaxXformCsg M sol) (vkaxApplyRigidReal M p) ↔ vkabSolidSet3 sol p`.
4. **`vkax_xform_shell_preserves_watertight_and_cones`**: exact preservation of
   `VkabShellWatertight` and `VkabShellConesOk` under BOTH `det = +1` and `det = -1` (with full
   single-cycle loop reversal & twin-involution preservation).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.BRep.Proofs

open LeanQbe.T.Examples.Flint.Ref
open LeanQbe.T.Examples.Flint.Proofs
open LeanQbe.T.Examples.BRep.Ref

/-! ## 0. Private `noncomputable` `Lean.Grind.Field CReal` & Shared Helpers -/

private noncomputable def vkaxPowNC (x : CReal) : Nat → CReal
  | 0 => (1 : CReal)
  | n + 1 => x * vkaxPowNC x n

private noncomputable def vkaxZPowNC (x : CReal) : Int → CReal
  | .ofNat n => vkaxPowNC x n
  | .negSucc n => (vkaxPowNC x (n + 1))⁻¹

public theorem vkax_ofRat_lt_iff (p q : Rat) : CReal.ofRat p < CReal.ofRat q ↔ p < q := by
  constructor
  · rintro ⟨hle, hne⟩
    have hpq : p ≤ q := (CReal.ofRat_le_iff p q).mp hle
    exact Rat.not_le.mp fun hqp => hne (congrArg CReal.ofRat (Rat.le_antisymm hpq hqp))
  · intro hlt
    exact ⟨(CReal.ofRat_le_iff p q).mpr (Rat.le_of_lt hlt),
      fun heq => Rat.ne_of_lt hlt (CReal.ofRat_inj.mp heq)⟩

private theorem vkax_lt_iff {a b : CReal} : a < b ↔ a ≤ b ∧ ¬ b ≤ a :=
  ⟨fun ⟨h1, h2⟩ => ⟨h1, fun hba => h2 (CReal.le_antisymm h1 hba)⟩,
   fun ⟨h1, h2⟩ => ⟨h1, fun heq => h2 (heq ▸ CReal.le_refl _)⟩⟩

private theorem vkax_zero_lt_one : (0 : CReal) < (1 : CReal) :=
  (vkax_ofRat_lt_iff 0 1).mpr (by decide)

private theorem vkax_inv_one : (1 : CReal)⁻¹ = (1 : CReal) := by
  have h := CReal.mul_inv_cancel (x := (1 : CReal)) CReal.one_ne_zero
  rwa [CReal.one_mul] at h

private theorem vkax_inv_inv (a : CReal) : (a⁻¹)⁻¹ = a := by
  by_cases ha : a = 0
  · subst ha; rw [CReal.inv_zero, CReal.inv_zero]
  · have hne : a⁻¹ ≠ 0 := fun h0 => by
      have h1 := CReal.mul_inv_cancel ha; rw [h0, CReal.mul_zero] at h1
      exact CReal.one_ne_zero h1.symm
    have h1 : a⁻¹ * (a⁻¹)⁻¹ = 1 := CReal.mul_inv_cancel hne
    have h2 : a * (a⁻¹ * (a⁻¹)⁻¹) = a * 1 := congrArg (a * ·) h1
    rw [← CReal.mul_assoc, CReal.mul_inv_cancel ha, CReal.one_mul, CReal.mul_one] at h2
    exact h2

private theorem vkax_zpow_neg (a : CReal) (n : Int) :
    vkaxZPowNC a (-n) = (vkaxZPowNC a n)⁻¹ := by
  cases n with
  | ofNat k => cases k with | zero => exact vkax_inv_one.symm | succ _ => rfl
  | negSucc j => exact (vkax_inv_inv (vkaxPowNC a (j + 1))).symm

private noncomputable local instance : Pow CReal Nat := ⟨vkaxPowNC⟩
private noncomputable local instance : Pow CReal Int := ⟨vkaxZPowNC⟩

private noncomputable local instance : Lean.Grind.Field CReal where
  nsmul := ⟨fun (n : Nat) (a : CReal) => (n : CReal) * a⟩
  zsmul := ⟨fun (i : Int) (a : CReal) => (i : CReal) * a⟩
  add_assoc := CReal.add_assoc; add_comm := CReal.add_comm; add_zero := CReal.add_zero
  neg_add_cancel := CReal.neg_add_cancel; sub_eq_add_neg := CReal.sub_eq_add_neg
  mul_assoc := CReal.mul_assoc; mul_comm := CReal.mul_comm; mul_one := CReal.mul_one
  one_mul := CReal.one_mul; left_distrib := CReal.mul_add; right_distrib := CReal.add_mul
  zero_mul := CReal.zero_mul; mul_zero := CReal.mul_zero; pow_zero _ := rfl
  pow_succ a n := CReal.mul_comm a (vkaxPowNC a n)
  ofNat_succ n := by
    change CReal.ofRat ((n + 1 : Nat) : Rat) = CReal.ofRat (n : Rat) + CReal.ofRat 1
    rw [Rat.natCast_add, CReal.ofRat_add]; rfl
  neg_zsmul i a := by
    change CReal.ofRat ((-i : Int) : Rat) * a = -(CReal.ofRat (i : Rat) * a)
    rw [Rat.intCast_neg, CReal.ofRat_neg, CReal.neg_mul]
  ofNat_eq_natCast _ := rfl
  zsmul_natCast_eq_nsmul n a := by
    change CReal.ofRat ((n : Int) : Rat) * a = CReal.ofRat (n : Rat) * a; rfl
  intCast_neg i := by
    change CReal.ofRat ((-i : Int) : Rat) = -CReal.ofRat (i : Rat)
    rw [Rat.intCast_neg, CReal.ofRat_neg]
  intCast_ofNat _ := rfl
  zero_ne_one := CReal.one_ne_zero.symm
  inv_zero := CReal.inv_zero
  mul_inv_cancel := CReal.mul_inv_cancel
  div_eq_mul_inv := CReal.div_eq_mul_inv
  zpow_zero _ := rfl
  zpow_succ a n := by rw [← Int.natCast_add_one]; exact CReal.mul_comm a (vkaxPowNC a n)
  zpow_neg := vkax_zpow_neg

private local instance : Lean.Grind.IsCharP CReal 0 :=
  Lean.Grind.IsCharP.mk' 0 CReal fun x => by
    change CReal.ofRat (x : Rat) = CReal.ofRat 0 ↔ x % 0 = 0
    rw [CReal.ofRat_inj, Nat.mod_zero]
    refine ⟨fun h => Classical.byContradiction fun hne => ?_, fun h => by subst h; rfl⟩
    have hpos : (0 : Rat) < (x : Rat) := Rat.natCast_pos.mpr (Nat.pos_of_ne_zero hne)
    rw [h] at hpos; exact absurd hpos (by decide)

private local instance : Lean.Grind.NoNatZeroDivisors CReal :=
  Lean.Grind.Field.noNatZeroDivisors.ofIsCharPZero

public theorem vkax_sq_nonneg (x : Int) : 0 ≤ x * x := by
  rcases Int.lt_trichotomy x 0 with hn | rfl | hp
  · exact Int.le_of_lt (Int.mul_pos_of_neg_of_neg hn hn)
  · decide
  · exact Int.le_of_lt (Int.mul_pos hp hp)

public theorem vkax_ofI_pos {n : Int} (hn : 0 < n) : (0 : CReal) < CReal.ofRat (n : Rat) :=
  (vkax_ofRat_lt_iff 0 (n : Rat)).mpr (by exact_mod_cast hn)

public theorem vkax_ofI_ne_zero {n : Int} (hn : n ≠ 0) : CReal.ofRat (n : Rat) ≠ (0 : CReal) :=
  fun h => hn (by have := CReal.ofRat_inj.mp h; exact_mod_cast this)

public theorem vkax_ofI_add (a b : Int) :
    CReal.ofRat ((a + b : Int) : Rat) = CReal.ofRat (a : Rat) + CReal.ofRat (b : Rat) := by
  rw [Rat.intCast_add, CReal.ofRat_add]

public theorem vkax_ofI_mul (a b : Int) :
    CReal.ofRat ((a * b : Int) : Rat) = CReal.ofRat (a : Rat) * CReal.ofRat (b : Rat) := by
  rw [Rat.intCast_mul, CReal.ofRat_mul]

public theorem vkax_mul_pos {a b : CReal} (ha : (0 : CReal) < a) (hb : (0 : CReal) < b) :
    (0 : CReal) < a * b := by
  refine ⟨by simpa [CReal.zero_mul] using CReal.mul_le_mul_of_nonneg_right ha.1 hb.1, fun h => ?_⟩
  rcases CReal.mul_eq_zero_iff.mp h.symm with h0 | h0
  · exact ha.2 h0.symm
  · exact hb.2 h0.symm

public theorem vkax_inv_pos {a : CReal} (ha : (0 : CReal) < a) : (0 : CReal) < a⁻¹ := by
  have hne : a ≠ 0 := fun h => ha.2 h.symm
  have h1 : a * a⁻¹ = 1 := CReal.mul_inv_cancel hne
  have hneInv : a⁻¹ ≠ 0 := fun h => by
    rw [h, CReal.mul_zero] at h1; exact CReal.one_ne_zero h1.symm
  rcases CReal.le_total (0 : CReal) a⁻¹ with hge | hle
  · exact ⟨hge, fun h => hneInv h.symm⟩
  · exfalso
    have hmul : a * a⁻¹ ≤ a * 0 := CReal.mul_le_mul_of_nonneg_left hle ha.1
    rw [h1, CReal.mul_zero] at hmul
    exact vkax_zero_lt_one.2 (CReal.le_antisymm vkax_zero_lt_one.1 hmul)

public theorem vkax_mul_le_zero_iff {c x : CReal} (hc : (0 : CReal) < c) :
    c * x ≤ (0 : CReal) ↔ x ≤ (0 : CReal) := by
  constructor
  · intro h
    have hi := vkax_inv_pos hc
    have h1 := CReal.mul_le_mul_of_nonneg_left h hi.1
    rw [← CReal.mul_assoc, CReal.mul_comm c⁻¹ c, CReal.mul_inv_cancel (fun h0 => hc.2 h0.symm),
        CReal.one_mul, CReal.mul_zero] at h1
    exact h1
  · intro h
    simpa [CReal.mul_zero] using CReal.mul_le_mul_of_nonneg_left h hc.1

public theorem vkax_zero_le_mul_iff {c x : CReal} (hc : (0 : CReal) < c) :
    (0 : CReal) ≤ c * x ↔ (0 : CReal) ≤ x := by
  constructor
  · intro h
    have hi := vkax_inv_pos hc
    have h1 := CReal.mul_le_mul_of_nonneg_left h hi.1
    rw [← CReal.mul_assoc, CReal.mul_comm c⁻¹ c, CReal.mul_inv_cancel (fun h0 => hc.2 h0.symm),
        CReal.one_mul, CReal.mul_zero] at h1
    exact h1
  · intro h
    simpa [CReal.mul_zero] using CReal.mul_le_mul_of_nonneg_left h hc.1

public theorem vkax_mul_le_mul_left_iff {c a b : CReal} (hc : (0 : CReal) < c) :
    c * a ≤ c * b ↔ a ≤ b := by
  constructor
  · intro h
    have hi := vkax_inv_pos hc
    have h1 := CReal.mul_le_mul_of_nonneg_left h hi.1
    rw [← CReal.mul_assoc, ← CReal.mul_assoc, CReal.mul_comm c⁻¹ c,
        CReal.mul_inv_cancel (fun h0 => hc.2 h0.symm), CReal.one_mul, CReal.one_mul] at h1
    exact h1
  · intro h; exact CReal.mul_le_mul_of_nonneg_left h hc.1

/-! ## 1. Exact Integer Arithmetic, `isqrt`, & Signed Magnitude Division -/

private theorem vkax_isqrtAux_spec :
    ∀ (fuel n lo hi : Nat),
      hi - lo ≤ 2 ^ fuel → lo < hi → lo * lo ≤ n → n < hi * hi →
      let r := vkaxIsqrtAux n lo hi fuel
      r * r ≤ n ∧ n < (r + 1) * (r + 1)
  | 0, n, lo, hi, hspan, hlt, hlo, hhi => by
      have hEq : hi = lo + 1 := by omega
      subst hEq
      simp only [vkaxIsqrtAux]
      exact ⟨hlo, hhi⟩
  | fuel + 1, n, lo, hi, hspan, hlt, hlo, hhi => by
      simp only [vkaxIsqrtAux]
      split
      · rename_i hstep
        have hloMid : lo < (lo + hi) / 2 := by omega
        have hmidHi : (lo + hi) / 2 < hi := by omega
        have hpow : 2 ^ (fuel + 1) = 2 * 2 ^ fuel := by rw [Nat.pow_succ]; omega
        split
        · rename_i hle
          exact vkax_isqrtAux_spec fuel n ((lo + hi) / 2) hi (by omega) hmidHi hle hhi
        · rename_i hgt
          exact vkax_isqrtAux_spec fuel n lo ((lo + hi) / 2) (by omega) hloMid hlo (by omega)
      · rename_i hdone
        have hEq : hi = lo + 1 := by omega
        subst hEq
        exact ⟨hlo, hhi⟩

/-- Exact integer square root specification for all `n < 2^32`. -/
public theorem vkax_isqrt_spec {n : Nat} (hn : n < 2 ^ 32) :
    vkaxIsqrt n * vkaxIsqrt n ≤ n ∧ n < (vkaxIsqrt n + 1) * (vkaxIsqrt n + 1) := by
  unfold vkaxIsqrt
  split
  · subst_vars; decide
  · exact vkax_isqrtAux_spec 20 n 0 65536 (by decide) (by decide) (by omega) (by omega)

/-- Exact signed division inverse identity when `d ∣ v.natAbs`. -/
public theorem vkax_sdiv_pos_exact {v : Int} {d : Nat} (hd : (v.natAbs / d) * d = v.natAbs) :
    vkaxSDivPos v d * (d : Int) = v := by
  unfold vkaxSDivPos
  split
  · rename_i hlt
    have h1 : (((v.natAbs / d) * d : Nat) : Int) = (v.natAbs : Int) := by exact_mod_cast hd
    have h2 : -(v.natAbs : Int) = v := by omega
    calc -((v.natAbs / d : Nat) : Int) * (d : Int)
        = -(((v.natAbs / d) * d : Nat) : Int) := by rw [Int.natCast_mul, Int.neg_mul]
      _ = -(v.natAbs : Int) := by rw [h1]
      _ = v := h2
  · rename_i hge
    have h1 : (((v.natAbs / d) * d : Nat) : Int) = (v.natAbs : Int) := by exact_mod_cast hd
    have h2 : (v.natAbs : Int) = v := by omega
    calc ((v.natAbs / d : Nat) : Int) * (d : Int)
        = (((v.natAbs / d) * d : Nat) : Int) := by rw [Int.natCast_mul]
      _ = (v.natAbs : Int) := h1
      _ = v := h2

/-- Divisibility of `a` by `g` gives exact `(a / g) * g = a`. -/
public theorem vkax_div_mul_of_dvd {a g : Nat} (hd : g ∣ a) : (a / g) * g = a :=
  Nat.div_mul_cancel hd

/-- `vkaxSDivPos` bound: `|vkaxSDivPos v d| ≤ |v|` for `d ≥ 1`. -/
public theorem vkax_sdiv_pos_abs_le {v : Int} {d : Nat} (_ : 0 < d) :
    (vkaxSDivPos v d).natAbs ≤ v.natAbs := by
  unfold vkaxSDivPos
  split <;> simp only [Int.natAbs_neg, Int.natAbs_natCast] <;> exact Nat.div_le_self _ _

/-! ## 2. Exact Orthogonal Matrix Algebra & `CReal³` Euclidean Isometry -/

/-- Determinant sign of any valid rigid/mirror matrix is strictly `±1`. -/
public theorem vkax_rigid_mat_det_sign {mat : VkaxMat3Model} (hM : VkaxRigidMatOk mat) :
    (vkaxMatDetSign mat = 1 ∨ vkaxMatDetSign mat = -1) ∧
    vkaxMatDet mat = vkaxMatDetSign mat * (mat.s * mat.s * mat.s) := by
  rcases hM with ⟨hs1, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hdet⟩
  have hs3 : 0 < mat.s * mat.s * mat.s :=
    Int.mul_pos (Int.mul_pos (by omega) (by omega)) (by omega)
  unfold vkaxMatDetSign
  rcases hdet with hp | hm
  · rw [ite_eq_left hp]; exact ⟨Or.inl rfl, by omega⟩
  · have hne : vkaxMatDet mat ≠ mat.s * mat.s * mat.s := by omega
    rw [ite_eq_right hne, ite_eq_left hm]; exact ⟨Or.inr rfl, by omega⟩

private theorem vkax_adj_col_id (m00 m01 m02 m10 m11 m12 m20 m21 m22 : Int) :
    let a00 := m11 * m22 - m12 * m21
    let a01 := -(m01 * m22 - m02 * m21)
    let a02 := m01 * m12 - m02 * m11
    let a10 := -(m10 * m22 - m12 * m20)
    let a11 := m00 * m22 - m02 * m20
    let a12 := -(m00 * m12 - m02 * m10)
    let a20 := m10 * m21 - m11 * m20
    let a21 := -(m00 * m21 - m01 * m20)
    let a22 := m00 * m11 - m01 * m10
    let c00 := m00*m00 + m10*m10 + m20*m20
    let c11 := m01*m01 + m11*m11 + m21*m21
    let c22 := m02*m02 + m12*m12 + m22*m22
    let c01 := m00*m01 + m10*m11 + m20*m21
    let c02 := m00*m02 + m10*m12 + m20*m22
    let c12 := m01*m02 + m11*m12 + m21*m22
    let det := m00*a00 + m01*a10 + m02*a20
    (c00*a00 + c01*a10 + c02*a20 = m00*det) ∧
    (c00*a01 + c01*a11 + c02*a21 = m10*det) ∧
    (c00*a02 + c01*a12 + c02*a22 = m20*det) ∧
    (c01*a00 + c11*a10 + c12*a20 = m01*det) ∧
    (c01*a01 + c11*a11 + c12*a21 = m11*det) ∧
    (c01*a02 + c11*a12 + c12*a22 = m21*det) ∧
    (c02*a00 + c12*a10 + c22*a20 = m02*det) ∧
    (c02*a01 + c12*a11 + c22*a21 = m12*det) ∧
    (c02*a02 + c12*a12 + c22*a22 = m22*det) ∧
    (m10*a01 + m11*a11 + m12*a21 = det) ∧
    (m20*a02 + m21*a12 + m22*a22 = det) ∧
    (m00*a01 + m01*a11 + m02*a21 = 0) ∧
    (m00*a02 + m01*a12 + m02*a22 = 0) ∧
    (m10*a02 + m11*a12 + m12*a22 = 0) := by
  refine ⟨by grind, by grind, by grind, by grind, by grind, by grind, by grind, by grind,
          by grind, by grind, by grind, by grind, by grind, by grind⟩

/-- From `M^T M = s² I_3` and `det(M) = ±s³`, deduce `M M^T = s² I_3` (exact row orthogonality!). -/
public theorem vkax_rigid_mat_row_ortho {mat : VkaxMat3Model} (hM : VkaxRigidMatOk mat) :
    let s2 := mat.s * mat.s
    mat.m00 * mat.m00 + mat.m01 * mat.m01 + mat.m02 * mat.m02 = s2 ∧
    mat.m10 * mat.m10 + mat.m11 * mat.m11 + mat.m12 * mat.m12 = s2 ∧
    mat.m20 * mat.m20 + mat.m21 * mat.m21 + mat.m22 * mat.m22 = s2 ∧
    mat.m00 * mat.m10 + mat.m01 * mat.m11 + mat.m02 * mat.m12 = 0 ∧
    mat.m00 * mat.m20 + mat.m01 * mat.m21 + mat.m02 * mat.m22 = 0 ∧
    mat.m10 * mat.m20 + mat.m11 * mat.m21 + mat.m12 * mat.m22 = 0 := by
  have ⟨hds, hdetEq⟩ := vkax_rigid_mat_det_sign hM
  rcases hM with ⟨hs1, _, _, _, _, _, _, _, _, _, _, _, _, _, c00, c11, c22, c01, c02, c12, _⟩
  let ds := vkaxMatDetSign mat
  let s := mat.s
  let s2 := s * s
  have hs2Ne : s2 ≠ 0 := Int.ne_of_gt (Int.mul_pos (by omega) (by omega))
  have ⟨i00, i01, i02, i10, i11, i12, i20, i21, i22, r1, r2, z01, z02, z12⟩ :=
    vkax_adj_col_id mat.m00 mat.m01 mat.m02 mat.m10 mat.m11 mat.m12 mat.m20 mat.m21 mat.m22
  have hd : mat.m00 * (mat.m11 * mat.m22 - mat.m12 * mat.m21) +
      mat.m01 * -(mat.m10 * mat.m22 - mat.m12 * mat.m20) +
      mat.m02 * (mat.m10 * mat.m21 - mat.m11 * mat.m20) = ds * (s * s * s) := by
    have h1 : mat.m00 * (mat.m11 * mat.m22 - mat.m12 * mat.m21) +
        mat.m01 * -(mat.m10 * mat.m22 - mat.m12 * mat.m20) +
        mat.m02 * (mat.m10 * mat.m21 - mat.m11 * mat.m20) = vkaxMatDet mat := by
      clear c00 c11 c22 c01 c02 c12 i00 i01 i02 i10 i11 i12 i20 i21 i22 r1 r2 z01 z02 z12 hdetEq hds
      unfold vkaxMatDet; grind
    rw [h1, hdetEq]
  have hStep : ∀ (a b c m : Int), s2 * a + 0 * b + 0 * c = m * (ds * (s * s * s)) →
      a = ds * s * m := fun a b c m h => by
    apply Int.eq_of_mul_eq_mul_left hs2Ne
    have h1 : s2 * a = m * (ds * (s * s * s)) := by
      rw [Int.zero_mul, Int.zero_mul, Int.add_zero, Int.add_zero] at h; exact h
    rw [h1]; clear c00 c11 c22 c01 c02 c12 i00 i01 i02 i10 i11 i12 i20 i21 i22 r1 r2 z01 z02 z12 hd
      hdetEq hds h h1
    dsimp only [s2]; grind
  have hStepM : ∀ (a b c m : Int), 0 * b + s2 * a + 0 * c = m * (ds * (s * s * s)) →
      a = ds * s * m := fun a b c m h => by
    apply Int.eq_of_mul_eq_mul_left hs2Ne
    have h1 : s2 * a = m * (ds * (s * s * s)) := by
      rw [Int.zero_mul, Int.zero_mul, Int.zero_add, Int.add_zero] at h; exact h
    rw [h1]; clear c00 c11 c22 c01 c02 c12 i00 i01 i02 i10 i11 i12 i20 i21 i22 r1 r2 z01 z02 z12 hd
      hdetEq hds h h1
    dsimp only [s2]; grind
  have hStepR : ∀ (a b c m : Int), 0 * b + 0 * c + s2 * a = m * (ds * (s * s * s)) →
      a = ds * s * m := fun a b c m h => by
    apply Int.eq_of_mul_eq_mul_left hs2Ne
    have h1 : s2 * a = m * (ds * (s * s * s)) := by
      rw [Int.zero_mul, Int.zero_mul, Int.add_zero, Int.zero_add] at h; exact h
    rw [h1]; clear c00 c11 c22 c01 c02 c12 i00 i01 i02 i10 i11 i12 i20 i21 i22 r1 r2 z01 z02 z12 hd
      hdetEq hds h h1
    dsimp only [s2]; grind
  rw [c00, c01, c02, hd] at i00 i01 i02
  rw [c01, c11, c12, hd] at i10 i11 i12
  rw [c02, c12, c22, hd] at i20 i21 i22
  have hadj00 := hStep _ _ _ _ i00; have hadj01 := hStep _ _ _ _ i01
  have hadj02 := hStep _ _ _ _ i02
  have hadj10 := hStepM _ _ _ _ i10; have hadj11 := hStepM _ _ _ _ i11
  have hadj12 := hStepM _ _ _ _ i12
  have hadj20 := hStepR _ _ _ _ i20; have hadj21 := hStepR _ _ _ _ i21
  have hadj22 := hStepR _ _ _ _ i22
  have hdsNe : ds * s ≠ 0 := by
    dsimp only [ds, s]; rcases hds with h | h <;> rw [h] <;> omega
  have hRowEq : ∀ (x y z : Int), x * (ds * s * x) + y * (ds * s * y) + z * (ds * s * z) =
      ds * (s * s * s) → x * x + y * y + z * z = s * s := fun x y z h => by
    apply Int.eq_of_mul_eq_mul_left hdsNe
    have h1 : (ds * s) * (x * x + y * y + z * z) =
        x * (ds * s * x) + y * (ds * s * y) + z * (ds * s * z) := by
      clear c00 c11 c22 c01 c02 c12 i00 i01 i02 i10 i11 i12 i20 i21 i22 r1 r2 z01 z02 z12
        hadj00 hadj01 hadj02 hadj10 hadj11 hadj12 hadj20 hadj21 hadj22 hd hdetEq hds h
      grind
    rw [h1, h]
    clear c00 c11 c22 c01 c02 c12 i00 i01 i02 i10 i11 i12 i20 i21 i22 r1 r2 z01 z02 z12
      hadj00 hadj01 hadj02 hadj10 hadj11 hadj12 hadj20 hadj21 hadj22 hd hdetEq hds h h1
    grind
  have hRowZ : ∀ (x y z u v w : Int), x * (ds * s * u) + y * (ds * s * v) + z * (ds * s * w) = 0 →
      x * u + y * v + z * w = 0 := fun x y z u v w h => by
    apply Int.eq_of_mul_eq_mul_left hdsNe
    have h1 : (ds * s) * (x * u + y * v + z * w) =
        x * (ds * s * u) + y * (ds * s * v) + z * (ds * s * w) := by
      clear c00 c11 c22 c01 c02 c12 i00 i01 i02 i10 i11 i12 i20 i21 i22 r1 r2 z01 z02 z12
        hadj00 hadj01 hadj02 hadj10 hadj11 hadj12 hadj20 hadj21 hadj22 hd hdetEq hds h
      grind
    rw [h1, h, Int.mul_zero]
  rw [hd, hadj01, hadj11, hadj21] at r1
  rw [hd, hadj02, hadj12, hadj22] at r2
  rw [hadj00, hadj10, hadj20] at hd
  rw [hadj01, hadj11, hadj21] at z01
  rw [hadj02, hadj12, hadj22] at z02 z12
  exact ⟨hRowEq _ _ _ hd, hRowEq _ _ _ r1, hRowEq _ _ _ r2,
         hRowZ _ _ _ _ _ _ z01, hRowZ _ _ _ _ _ _ z02, hRowZ _ _ _ _ _ _ z12⟩

private theorem vkax_cancel_inv2 {invS s a : CReal} (hInv2 : invS * invS * (s * s) = 1) :
    invS * invS * (s * s * a) = a := by
  rw [← CReal.mul_assoc, hInv2, CReal.one_mul]

/-- Exact left-inverse identity `T⁻¹(T(p)) = p` in `CReal³`. -/
public theorem vkax_applyRigidReal_left_inv {mat : VkaxMat3Model} (hM : VkaxRigidMatOk mat)
    (p : Pt3) : vkaxApplyRigidInvReal mat (vkaxApplyRigidReal mat p) = p := by
  rcases hM with ⟨hs1, _, _, _, _, _, _, _, _, _, _, _, _, _, c00, c11, c22, c01, c02, c12, _⟩
  have hsNe : CReal.ofRat (mat.s : Rat) ≠ (0 : CReal) := vkax_ofI_ne_zero (by omega)
  have hinv : (CReal.ofRat (mat.s : Rat))⁻¹ * CReal.ofRat (mat.s : Rat) = (1 : CReal) := by
    rw [CReal.mul_comm]; exact CReal.mul_inv_cancel hsNe
  let invS := (CReal.ofRat (mat.s : Rat))⁻¹
  let s := CReal.ofRat (mat.s : Rat)
  let m00 := CReal.ofRat (mat.m00 : Rat); let m01 := CReal.ofRat (mat.m01 : Rat)
  let m02 := CReal.ofRat (mat.m02 : Rat)
  let m10 := CReal.ofRat (mat.m10 : Rat); let m11 := CReal.ofRat (mat.m11 : Rat)
  let m12 := CReal.ofRat (mat.m12 : Rat)
  let m20 := CReal.ofRat (mat.m20 : Rat); let m21 := CReal.ofRat (mat.m21 : Rat)
  let m22 := CReal.ofRat (mat.m22 : Rat)
  have hc00 : m00 * m00 + m10 * m10 + m20 * m20 = s * s := by
    simp only [m00, m10, m20, s, ← vkax_ofI_mul, ← vkax_ofI_add]
    exact congrArg (fun x : Int => CReal.ofRat (x : Rat)) c00
  have hc11 : m01 * m01 + m11 * m11 + m21 * m21 = s * s := by
    simp only [m01, m11, m21, s, ← vkax_ofI_mul, ← vkax_ofI_add]
    exact congrArg (fun x : Int => CReal.ofRat (x : Rat)) c11
  have hc22 : m02 * m02 + m12 * m12 + m22 * m22 = s * s := by
    simp only [m02, m12, m22, s, ← vkax_ofI_mul, ← vkax_ofI_add]
    exact congrArg (fun x : Int => CReal.ofRat (x : Rat)) c22
  have hc01 : m00 * m01 + m10 * m11 + m20 * m21 = (0 : CReal) := by
    simp only [m00, m01, m10, m11, m20, m21, ← vkax_ofI_mul, ← vkax_ofI_add]
    exact congrArg (fun x : Int => CReal.ofRat (x : Rat)) c01
  have hc02 : m00 * m02 + m10 * m12 + m20 * m22 = (0 : CReal) := by
    simp only [m00, m02, m10, m12, m20, m22, ← vkax_ofI_mul, ← vkax_ofI_add]
    exact congrArg (fun x : Int => CReal.ofRat (x : Rat)) c02
  have hc12 : m01 * m02 + m11 * m12 + m21 * m22 = (0 : CReal) := by
    simp only [m01, m02, m11, m12, m21, m22, ← vkax_ofI_mul, ← vkax_ofI_add]
    exact congrArg (fun x : Int => CReal.ofRat (x : Rat)) c12
  have hInv2 : invS * invS * (s * s) = (1 : CReal) := by
    calc invS * invS * (s * s) = (invS * s) * (invS * s) := by
          clear hc00 hc11 hc22 hc01 hc02 hc12 hinv; grind
      _ = 1 * 1 := by rw [hinv]
      _ = 1 := CReal.mul_one 1
  rcases p with ⟨px, py, pz⟩
  unfold vkaxApplyRigidInvReal vkaxApplyRigidReal; dsimp only
  have hx : invS *
    (m00 * (invS * (m00 * px + m01 * py + m02 * pz) + CReal.ofRat (mat.tx : Rat) -
      CReal.ofRat (mat.tx : Rat)) +
      m10 * (invS * (m10 * px + m11 * py + m12 * pz) + CReal.ofRat (mat.ty : Rat) -
        CReal.ofRat (mat.ty : Rat)) +
      m20 * (invS * (m20 * px + m21 * py + m22 * pz) + CReal.ofRat (mat.tz : Rat) -
        CReal.ofRat (mat.tz : Rat))) = px := by
    have h1 : invS *
      (m00 * (invS * (m00 * px + m01 * py + m02 * pz) + CReal.ofRat (mat.tx : Rat) -
        CReal.ofRat (mat.tx : Rat)) +
        m10 * (invS * (m10 * px + m11 * py + m12 * pz) + CReal.ofRat (mat.ty : Rat) -
          CReal.ofRat (mat.ty : Rat)) +
        m20 * (invS * (m20 * px + m21 * py + m22 * pz) + CReal.ofRat (mat.tz : Rat) -
          CReal.ofRat (mat.tz : Rat))) =
        invS * invS * ((m00 * m00 + m10 * m10 + m20 * m20) * px +
          (m00 * m01 + m10 * m11 + m20 * m21) * py + (m00 * m02 + m10 * m12 + m20 * m22) * pz) := by
      clear hc00 hc11 hc22 hc01 hc02 hc12 hInv2 hinv; grind
    rw [h1, hc00, hc01, hc02, CReal.zero_mul, CReal.zero_mul, CReal.add_zero, CReal.add_zero]
    exact vkax_cancel_inv2 hInv2
  have hy : invS *
    (m01 * (invS * (m00 * px + m01 * py + m02 * pz) + CReal.ofRat (mat.tx : Rat) -
      CReal.ofRat (mat.tx : Rat)) +
      m11 * (invS * (m10 * px + m11 * py + m12 * pz) + CReal.ofRat (mat.ty : Rat) -
        CReal.ofRat (mat.ty : Rat)) +
      m21 * (invS * (m20 * px + m21 * py + m22 * pz) + CReal.ofRat (mat.tz : Rat) -
        CReal.ofRat (mat.tz : Rat))) = py := by
    have h1 : invS *
      (m01 * (invS * (m00 * px + m01 * py + m02 * pz) + CReal.ofRat (mat.tx : Rat) -
        CReal.ofRat (mat.tx : Rat)) +
        m11 * (invS * (m10 * px + m11 * py + m12 * pz) + CReal.ofRat (mat.ty : Rat) -
          CReal.ofRat (mat.ty : Rat)) +
        m21 * (invS * (m20 * px + m21 * py + m22 * pz) + CReal.ofRat (mat.tz : Rat) -
          CReal.ofRat (mat.tz : Rat))) =
        invS * invS * ((m00 * m01 + m10 * m11 + m20 * m21) * px +
          (m01 * m01 + m11 * m11 + m21 * m21) * py + (m01 * m02 + m11 * m12 + m21 * m22) * pz) := by
      clear hc00 hc11 hc22 hc01 hc02 hc12 hInv2 hinv hx; grind
    rw [h1, hc01, hc11, hc12, CReal.zero_mul, CReal.zero_mul, CReal.zero_add, CReal.add_zero]
    exact vkax_cancel_inv2 hInv2
  have hz : invS *
    (m02 * (invS * (m00 * px + m01 * py + m02 * pz) + CReal.ofRat (mat.tx : Rat) -
      CReal.ofRat (mat.tx : Rat)) +
      m12 * (invS * (m10 * px + m11 * py + m12 * pz) + CReal.ofRat (mat.ty : Rat) -
        CReal.ofRat (mat.ty : Rat)) +
      m22 * (invS * (m20 * px + m21 * py + m22 * pz) + CReal.ofRat (mat.tz : Rat) -
        CReal.ofRat (mat.tz : Rat))) = pz := by
    have h1 : invS *
      (m02 * (invS * (m00 * px + m01 * py + m02 * pz) + CReal.ofRat (mat.tx : Rat) -
        CReal.ofRat (mat.tx : Rat)) +
        m12 * (invS * (m10 * px + m11 * py + m12 * pz) + CReal.ofRat (mat.ty : Rat) -
          CReal.ofRat (mat.ty : Rat)) +
        m22 * (invS * (m20 * px + m21 * py + m22 * pz) + CReal.ofRat (mat.tz : Rat) -
          CReal.ofRat (mat.tz : Rat))) =
        invS * invS * ((m00 * m02 + m10 * m12 + m20 * m22) * px +
          (m01 * m02 + m11 * m12 + m21 * m22) * py + (m02 * m02 + m12 * m12 + m22 * m22) * pz) := by
      clear hc00 hc11 hc22 hc01 hc02 hc12 hInv2 hinv hx hy; grind
    rw [h1, hc02, hc12, hc22, CReal.zero_mul, CReal.zero_mul, CReal.zero_add, CReal.zero_add]
    exact vkax_cancel_inv2 hInv2
  exact Prod.ext hx (Prod.ext hy hz)

/-- Exact right-inverse identity `T(T⁻¹(q)) = q` in `CReal³`. -/
public theorem vkax_applyRigidReal_right_inv {mat : VkaxMat3Model} (hM : VkaxRigidMatOk mat)
    (q : Pt3) : vkaxApplyRigidReal mat (vkaxApplyRigidInvReal mat q) = q := by
  have ⟨r00, r11, r22, r01, r02, r12⟩ := vkax_rigid_mat_row_ortho hM
  have hs1 : 1 ≤ mat.s := hM.1
  have hsNe : CReal.ofRat (mat.s : Rat) ≠ (0 : CReal) := vkax_ofI_ne_zero (by omega)
  have hinv : (CReal.ofRat (mat.s : Rat))⁻¹ * CReal.ofRat (mat.s : Rat) = (1 : CReal) := by
    rw [CReal.mul_comm]; exact CReal.mul_inv_cancel hsNe
  let invS := (CReal.ofRat (mat.s : Rat))⁻¹
  let s := CReal.ofRat (mat.s : Rat)
  let m00 := CReal.ofRat (mat.m00 : Rat); let m01 := CReal.ofRat (mat.m01 : Rat)
  let m02 := CReal.ofRat (mat.m02 : Rat)
  let m10 := CReal.ofRat (mat.m10 : Rat); let m11 := CReal.ofRat (mat.m11 : Rat)
  let m12 := CReal.ofRat (mat.m12 : Rat)
  let m20 := CReal.ofRat (mat.m20 : Rat); let m21 := CReal.ofRat (mat.m21 : Rat)
  let m22 := CReal.ofRat (mat.m22 : Rat)
  have hr00 : m00 * m00 + m01 * m01 + m02 * m02 = s * s := by
    simp only [m00, m01, m02, s, ← vkax_ofI_mul, ← vkax_ofI_add]
    exact congrArg (fun x : Int => CReal.ofRat (x : Rat)) r00
  have hr11 : m10 * m10 + m11 * m11 + m12 * m12 = s * s := by
    simp only [m10, m11, m12, s, ← vkax_ofI_mul, ← vkax_ofI_add]
    exact congrArg (fun x : Int => CReal.ofRat (x : Rat)) r11
  have hr22 : m20 * m20 + m21 * m21 + m22 * m22 = s * s := by
    simp only [m20, m21, m22, s, ← vkax_ofI_mul, ← vkax_ofI_add]
    exact congrArg (fun x : Int => CReal.ofRat (x : Rat)) r22
  have hr01 : m00 * m10 + m01 * m11 + m02 * m12 = (0 : CReal) := by
    simp only [m00, m01, m02, m10, m11, m12, ← vkax_ofI_mul, ← vkax_ofI_add]
    exact congrArg (fun x : Int => CReal.ofRat (x : Rat)) r01
  have hr02 : m00 * m20 + m01 * m21 + m02 * m22 = (0 : CReal) := by
    simp only [m00, m01, m02, m20, m21, m22, ← vkax_ofI_mul, ← vkax_ofI_add]
    exact congrArg (fun x : Int => CReal.ofRat (x : Rat)) r02
  have hr12 : m10 * m20 + m11 * m21 + m12 * m22 = (0 : CReal) := by
    simp only [m10, m11, m12, m20, m21, m22, ← vkax_ofI_mul, ← vkax_ofI_add]
    exact congrArg (fun x : Int => CReal.ofRat (x : Rat)) r12
  have hInv2 : invS * invS * (s * s) = (1 : CReal) := by
    calc invS * invS * (s * s) = (invS * s) * (invS * s) := by
          clear hr00 hr11 hr22 hr01 hr02 hr12 hinv; grind
      _ = 1 * 1 := by rw [hinv]
      _ = 1 := CReal.mul_one 1
  rcases q with ⟨qx, qy, qz⟩
  unfold vkaxApplyRigidReal vkaxApplyRigidInvReal; dsimp only
  let rx := qx - CReal.ofRat (mat.tx : Rat)
  let ry := qy - CReal.ofRat (mat.ty : Rat)
  let rz := qz - CReal.ofRat (mat.tz : Rat)
  have hx : invS * (m00 * (invS * (m00 * rx + m10 * ry + m20 * rz)) +
      m01 * (invS * (m01 * rx + m11 * ry + m21 * rz)) +
      m02 * (invS * (m02 * rx + m12 * ry + m22 * rz))) + CReal.ofRat (mat.tx : Rat) = qx := by
    have h1 : invS * (m00 * (invS * (m00 * rx + m10 * ry + m20 * rz)) +
        m01 * (invS * (m01 * rx + m11 * ry + m21 * rz)) +
        m02 * (invS * (m02 * rx + m12 * ry + m22 * rz))) =
        invS * invS * ((m00 * m00 + m01 * m01 + m02 * m02) * rx +
          (m00 * m10 + m01 * m11 + m02 * m12) * ry + (m00 * m20 + m01 * m21 + m02 * m22) * rz) := by
      clear hr00 hr11 hr22 hr01 hr02 hr12 hInv2 hinv; grind
    rw [h1, hr00, hr01, hr02, CReal.zero_mul, CReal.zero_mul, CReal.add_zero, CReal.add_zero,
        vkax_cancel_inv2 hInv2]
    dsimp only [rx]; clear h1 hr00 hr11 hr22 hr01 hr02 hr12 hInv2 hinv; grind
  have hy : invS * (m10 * (invS * (m00 * rx + m10 * ry + m20 * rz)) +
      m11 * (invS * (m01 * rx + m11 * ry + m21 * rz)) +
      m12 * (invS * (m02 * rx + m12 * ry + m22 * rz))) + CReal.ofRat (mat.ty : Rat) = qy := by
    have h1 : invS * (m10 * (invS * (m00 * rx + m10 * ry + m20 * rz)) +
        m11 * (invS * (m01 * rx + m11 * ry + m21 * rz)) +
        m12 * (invS * (m02 * rx + m12 * ry + m22 * rz))) =
        invS * invS * ((m00 * m10 + m01 * m11 + m02 * m12) * rx +
          (m10 * m10 + m11 * m11 + m12 * m12) * ry + (m10 * m20 + m11 * m21 + m12 * m22) * rz) := by
      clear hr00 hr11 hr22 hr01 hr02 hr12 hInv2 hinv hx; grind
    rw [h1, hr01, hr11, hr12, CReal.zero_mul, CReal.zero_mul, CReal.zero_add, CReal.add_zero,
        vkax_cancel_inv2 hInv2]
    dsimp only [ry]; clear h1 hr00 hr11 hr22 hr01 hr02 hr12 hInv2 hinv hx; grind
  have hz : invS * (m20 * (invS * (m00 * rx + m10 * ry + m20 * rz)) +
      m21 * (invS * (m01 * rx + m11 * ry + m21 * rz)) +
      m22 * (invS * (m02 * rx + m12 * ry + m22 * rz))) + CReal.ofRat (mat.tz : Rat) = qz := by
    have h1 : invS * (m20 * (invS * (m00 * rx + m10 * ry + m20 * rz)) +
        m21 * (invS * (m01 * rx + m11 * ry + m21 * rz)) +
        m22 * (invS * (m02 * rx + m12 * ry + m22 * rz))) =
        invS * invS * ((m00 * m20 + m01 * m21 + m02 * m22) * rx +
          (m10 * m20 + m11 * m21 + m12 * m22) * ry + (m20 * m20 + m21 * m21 + m22 * m22) * rz) := by
      clear hr00 hr11 hr22 hr01 hr02 hr12 hInv2 hinv hx hy; grind
    rw [h1, hr02, hr12, hr22, CReal.zero_mul, CReal.zero_mul, CReal.zero_add, CReal.zero_add,
        vkax_cancel_inv2 hInv2]
    dsimp only [rz]; clear h1 hr00 hr11 hr22 hr01 hr02 hr12 hInv2 hinv hx hy; grind
  exact Prod.ext hx (Prod.ext hy hz)

/-- Exact Euclidean isometry `distSq (T p) (T q) = distSq p q` in `CReal³`. -/
public theorem vkax_applyRigidReal_isometry {mat : VkaxMat3Model} (hM : VkaxRigidMatOk mat)
    (p q : Pt3) : distSq (vkaxApplyRigidReal mat p) (vkaxApplyRigidReal mat q) = distSq p q := by
  rcases hM with ⟨hs1, _, _, _, _, _, _, _, _, _, _, _, _, _, c00, c11, c22, c01, c02, c12, _⟩
  have hsNe : CReal.ofRat (mat.s : Rat) ≠ (0 : CReal) := vkax_ofI_ne_zero (by omega)
  have hinv : (CReal.ofRat (mat.s : Rat))⁻¹ * CReal.ofRat (mat.s : Rat) = (1 : CReal) := by
    rw [CReal.mul_comm]; exact CReal.mul_inv_cancel hsNe
  let invS := (CReal.ofRat (mat.s : Rat))⁻¹
  let s := CReal.ofRat (mat.s : Rat)
  let dx := p.1 - q.1; let dy := p.2.1 - q.2.1; let dz := p.2.2 - q.2.2
  let m00 := CReal.ofRat (mat.m00 : Rat); let m01 := CReal.ofRat (mat.m01 : Rat)
  let m02 := CReal.ofRat (mat.m02 : Rat)
  let m10 := CReal.ofRat (mat.m10 : Rat); let m11 := CReal.ofRat (mat.m11 : Rat)
  let m12 := CReal.ofRat (mat.m12 : Rat)
  let m20 := CReal.ofRat (mat.m20 : Rat); let m21 := CReal.ofRat (mat.m21 : Rat)
  let m22 := CReal.ofRat (mat.m22 : Rat)
  have hc00 : m00 * m00 + m10 * m10 + m20 * m20 = s * s := by
    simp only [m00, m10, m20, s, ← vkax_ofI_mul, ← vkax_ofI_add]
    exact congrArg (fun x : Int => CReal.ofRat (x : Rat)) c00
  have hc11 : m01 * m01 + m11 * m11 + m21 * m21 = s * s := by
    simp only [m01, m11, m21, s, ← vkax_ofI_mul, ← vkax_ofI_add]
    exact congrArg (fun x : Int => CReal.ofRat (x : Rat)) c11
  have hc22 : m02 * m02 + m12 * m12 + m22 * m22 = s * s := by
    simp only [m02, m12, m22, s, ← vkax_ofI_mul, ← vkax_ofI_add]
    exact congrArg (fun x : Int => CReal.ofRat (x : Rat)) c22
  have hc01 : m00 * m01 + m10 * m11 + m20 * m21 = (0 : CReal) := by
    simp only [m00, m01, m10, m11, m20, m21, ← vkax_ofI_mul, ← vkax_ofI_add]
    exact congrArg (fun x : Int => CReal.ofRat (x : Rat)) c01
  have hc02 : m00 * m02 + m10 * m12 + m20 * m22 = (0 : CReal) := by
    simp only [m00, m02, m10, m12, m20, m22, ← vkax_ofI_mul, ← vkax_ofI_add]
    exact congrArg (fun x : Int => CReal.ofRat (x : Rat)) c02
  have hc12 : m01 * m02 + m11 * m12 + m21 * m22 = (0 : CReal) := by
    simp only [m01, m02, m11, m12, m21, m22, ← vkax_ofI_mul, ← vkax_ofI_add]
    exact congrArg (fun x : Int => CReal.ofRat (x : Rat)) c12
  have hInv2 : invS * invS * (s * s) = (1 : CReal) := by
    calc invS * invS * (s * s) = (invS * s) * (invS * s) := by
          clear hc00 hc11 hc22 hc01 hc02 hc12 hinv; grind
      _ = 1 * 1 := by rw [hinv]
      _ = 1 := CReal.mul_one 1
  unfold distSq vkaxApplyRigidReal; dsimp only
  have hFac :
      (invS * (m00 * p.1 + m01 * p.2.1 + m02 * p.2.2) + CReal.ofRat (mat.tx : Rat) -
        (invS * (m00 * q.1 + m01 * q.2.1 + m02 * q.2.2) + CReal.ofRat (mat.tx : Rat))) *
      (invS * (m00 * p.1 + m01 * p.2.1 + m02 * p.2.2) + CReal.ofRat (mat.tx : Rat) -
        (invS * (m00 * q.1 + m01 * q.2.1 + m02 * q.2.2) + CReal.ofRat (mat.tx : Rat))) +
      (invS * (m10 * p.1 + m11 * p.2.1 + m12 * p.2.2) + CReal.ofRat (mat.ty : Rat) -
        (invS * (m10 * q.1 + m11 * q.2.1 + m12 * q.2.2) + CReal.ofRat (mat.ty : Rat))) *
      (invS * (m10 * p.1 + m11 * p.2.1 + m12 * p.2.2) + CReal.ofRat (mat.ty : Rat) -
        (invS * (m10 * q.1 + m11 * q.2.1 + m12 * q.2.2) + CReal.ofRat (mat.ty : Rat))) +
      (invS * (m20 * p.1 + m21 * p.2.1 + m22 * p.2.2) + CReal.ofRat (mat.tz : Rat) -
        (invS * (m20 * q.1 + m21 * q.2.1 + m22 * q.2.2) + CReal.ofRat (mat.tz : Rat))) *
      (invS * (m20 * p.1 + m21 * p.2.1 + m22 * p.2.2) + CReal.ofRat (mat.tz : Rat) -
        (invS * (m20 * q.1 + m21 * q.2.1 + m22 * q.2.2) + CReal.ofRat (mat.tz : Rat))) =
      invS * invS * ((m00 * m00 + m10 * m10 + m20 * m20) * (dx * dx) +
        (m01 * m01 + m11 * m11 + m21 * m21) * (dy * dy) +
        (m02 * m02 + m12 * m12 + m22 * m22) * (dz * dz) +
        (2 : CReal) * (m00 * m01 + m10 * m11 + m20 * m21) * (dx * dy) +
        (2 : CReal) * (m00 * m02 + m10 * m12 + m20 * m22) * (dx * dz) +
        (2 : CReal) * (m01 * m02 + m11 * m12 + m21 * m22) * (dy * dz)) := by
    clear hc00 hc11 hc22 hc01 hc02 hc12 hInv2 hinv; grind
  rw [hFac, hc00, hc11, hc22, hc01, hc02, hc12]
  have h2 : invS * invS * (s * s * (dx * dx) + s * s * (dy * dy) + s * s * (dz * dz) +
      (2 : CReal) * 0 * (dx * dy) + (2 : CReal) * 0 * (dx * dz) + (2 : CReal) * 0 * (dy * dz)) =
      invS * invS * (s * s * (dx * dx + dy * dy + dz * dz)) := by
    clear hFac hc00 hc11 hc22 hc01 hc02 hc12 hInv2 hinv; grind
  rw [h2]
  exact vkax_cancel_inv2 hInv2

/-- Requicha `Regularize` commutes identically with every rigid/mirror isometry `T`. -/
public theorem vkax_applyRigidReal_regularize_iff {mat : VkaxMat3Model} (hM : VkaxRigidMatOk mat)
    {S S' : Set3} (heq : ∀ q : Pt3, S' (vkaxApplyRigidReal mat q) ↔ S q) (p : Pt3) :
    Regularize S' (vkaxApplyRigidReal mat p) ↔ Regularize S p := by
  have hBall : ∀ x y r, Ball (vkaxApplyRigidReal mat x) r (vkaxApplyRigidReal mat y) ↔
      Ball x r y := fun x y r => by
    unfold Ball; rw [vkax_applyRigidReal_isometry hM x y]
  have hInt : ∀ q, Interior S' (vkaxApplyRigidReal mat q) ↔ Interior S q := fun q => by
    constructor
    · rintro ⟨r, hr, hb⟩
      exact ⟨r, hr, fun y hy => (heq y).mp (hb _ ((hBall q y r).mpr hy))⟩
    · rintro ⟨r, hr, hb⟩
      refine ⟨r, hr, fun z hz => ?_⟩
      have hz' := vkax_applyRigidReal_right_inv hM z
      rw [← hz'] at hz ⊢
      exact (heq _).mpr (hb _ ((hBall q _ r).mp hz))
  constructor
  · intro hCl r hr
    obtain ⟨z, hz, hIntZ⟩ := hCl r hr
    have hz' := vkax_applyRigidReal_right_inv hM z
    rw [← hz'] at hz hIntZ
    exact ⟨vkaxApplyRigidInvReal mat z, (hBall p _ r).mp hz, (hInt _).mp hIntZ⟩
  · intro hCl r hr
    obtain ⟨y, hy, hIntY⟩ := hCl r hr
    exact ⟨vkaxApplyRigidReal mat y, (hBall p y r).mpr hy, (hInt y).mpr hIntY⟩

/-! ## 3. Flagship Theorem 1: Analytic Surface Validity & Exact `CReal³` Equivariance -/

private theorem vkax_xformSurfGcd_dvd {mat : VkaxMat3Model} {s : VkabSurfModel}
    (hM : VkaxRigidMatOk mat) (hS : VkabSurfValid s) :
    let g := vkaxXformSurfGcd mat s
    let (ux, uy, uz) := vkaxMatMulVec mat s.ux s.uy s.uz
    let (vx, vy, vz) := vkaxMatMulVec mat s.vx s.vy s.vz
    let (wx, wy, wz) := vkaxMatMulVec mat s.wx s.wy s.wz
    0 < g ∧
    g ∣ (mat.s.natAbs * s.frameScale) ∧
    g ∣ ux.natAbs ∧ g ∣ uy.natAbs ∧ g ∣ uz.natAbs ∧
    g ∣ vx.natAbs ∧ g ∣ vy.natAbs ∧ g ∣ vz.natAbs ∧
    g ∣ wx.natAbs ∧ g ∣ wy.natAbs ∧ g ∣ wz.natAbs := by
  have hsPos : 0 < mat.s.natAbs * s.frameScale := by
    have h1 : 0 < mat.s.natAbs := by have := hM.1; omega
    have h2 : 0 < s.frameScale := hS.2.2.1
    exact Nat.mul_pos h1 h2
  have h10 : ∀ (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 : Nat), 0 < a0 →
      let g := ((((((((a0.gcd a1).gcd a2).gcd a3).gcd a4).gcd a5).gcd a6).gcd a7).gcd a8).gcd a9
      0 < g ∧ g ∣ a0 ∧ g ∣ a1 ∧ g ∣ a2 ∧ g ∣ a3 ∧ g ∣ a4 ∧ g ∣ a5 ∧ g ∣ a6 ∧ g ∣ a7 ∧ g ∣ a8 ∧
        g ∣ a9 := by
    intro a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 ha0
    have d0 : ((((((((a0.gcd a1).gcd a2).gcd a3).gcd a4).gcd a5).gcd a6).gcd a7).gcd a8).gcd a9 ∣
      a0 :=
      Nat.dvd_trans (Nat.gcd_dvd_left _ _) <| Nat.dvd_trans (Nat.gcd_dvd_left _ _) <|
      Nat.dvd_trans (Nat.gcd_dvd_left _ _) <| Nat.dvd_trans (Nat.gcd_dvd_left _ _) <|
      Nat.dvd_trans (Nat.gcd_dvd_left _ _) <| Nat.dvd_trans (Nat.gcd_dvd_left _ _) <|
      Nat.dvd_trans (Nat.gcd_dvd_left _ _) <| Nat.dvd_trans (Nat.gcd_dvd_left _ _) <|
      Nat.gcd_dvd_left _ _
    refine ⟨Nat.pos_of_dvd_of_pos d0 ha0, d0, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · exact Nat.dvd_trans (Nat.gcd_dvd_left _ _) <| Nat.dvd_trans (Nat.gcd_dvd_left _ _) <|
        Nat.dvd_trans (Nat.gcd_dvd_left _ _) <| Nat.dvd_trans (Nat.gcd_dvd_left _ _) <|
        Nat.dvd_trans (Nat.gcd_dvd_left _ _) <| Nat.dvd_trans (Nat.gcd_dvd_left _ _) <|
        Nat.dvd_trans (Nat.gcd_dvd_left _ _) <| Nat.dvd_trans (Nat.gcd_dvd_left _ _) <|
        Nat.gcd_dvd_right _ _
    · exact Nat.dvd_trans (Nat.gcd_dvd_left _ _) <| Nat.dvd_trans (Nat.gcd_dvd_left _ _) <|
        Nat.dvd_trans (Nat.gcd_dvd_left _ _) <| Nat.dvd_trans (Nat.gcd_dvd_left _ _) <|
        Nat.dvd_trans (Nat.gcd_dvd_left _ _) <| Nat.dvd_trans (Nat.gcd_dvd_left _ _) <|
        Nat.dvd_trans (Nat.gcd_dvd_left _ _) <| Nat.gcd_dvd_right _ _
    · exact Nat.dvd_trans (Nat.gcd_dvd_left _ _) <| Nat.dvd_trans (Nat.gcd_dvd_left _ _) <|
        Nat.dvd_trans (Nat.gcd_dvd_left _ _) <| Nat.dvd_trans (Nat.gcd_dvd_left _ _) <|
        Nat.dvd_trans (Nat.gcd_dvd_left _ _) <| Nat.dvd_trans (Nat.gcd_dvd_left _ _) <|
        Nat.gcd_dvd_right _ _
    · exact Nat.dvd_trans (Nat.gcd_dvd_left _ _) <| Nat.dvd_trans (Nat.gcd_dvd_left _ _) <|
        Nat.dvd_trans (Nat.gcd_dvd_left _ _) <| Nat.dvd_trans (Nat.gcd_dvd_left _ _) <|
        Nat.dvd_trans (Nat.gcd_dvd_left _ _) <| Nat.gcd_dvd_right _ _
    · exact Nat.dvd_trans (Nat.gcd_dvd_left _ _) <| Nat.dvd_trans (Nat.gcd_dvd_left _ _) <|
        Nat.dvd_trans (Nat.gcd_dvd_left _ _) <| Nat.dvd_trans (Nat.gcd_dvd_left _ _) <|
        Nat.gcd_dvd_right _ _
    · exact Nat.dvd_trans (Nat.gcd_dvd_left _ _) <| Nat.dvd_trans (Nat.gcd_dvd_left _ _) <|
        Nat.dvd_trans (Nat.gcd_dvd_left _ _) <| Nat.gcd_dvd_right _ _
    · exact Nat.dvd_trans (Nat.gcd_dvd_left _ _) <| Nat.dvd_trans (Nat.gcd_dvd_left _ _) <|
        Nat.gcd_dvd_right _ _
    · exact Nat.dvd_trans (Nat.gcd_dvd_left _ _) <| Nat.gcd_dvd_right _ _
    · exact Nat.gcd_dvd_right _ _
  by_cases hneg : vkaxMatDetSign mat < 0 <;>
    simpa only [vkaxXformSurfGcd, hneg, ite_true, ite_false, Int.natAbs_neg] using
      h10 _ _ _ _ _ _ _ _ _ _ hsPos

private theorem vkax_xformSurf_scaled_frame {mat : VkaxMat3Model} {s : VkabSurfModel}
    (hM : VkaxRigidMatOk mat) (hS : VkabSurfValid s) :
    let out := vkaxXformSurf mat s
    let g := vkaxXformSurfGcd mat s
    let gi : Int := (g : Int)
    let ds := vkaxMatDetSign mat
    0 < g ∧
    (out.frameScale : Int) * gi = mat.s * (s.frameScale : Int) ∧
    out.ux * gi = mat.m00 * s.ux + mat.m01 * s.uy + mat.m02 * s.uz ∧
    out.uy * gi = mat.m10 * s.ux + mat.m11 * s.uy + mat.m12 * s.uz ∧
    out.uz * gi = mat.m20 * s.ux + mat.m21 * s.uy + mat.m22 * s.uz ∧
    out.vx * gi = ds * (mat.m00 * s.vx + mat.m01 * s.vy + mat.m02 * s.vz) ∧
    out.vy * gi = ds * (mat.m10 * s.vx + mat.m11 * s.vy + mat.m12 * s.vz) ∧
    out.vz * gi = ds * (mat.m20 * s.vx + mat.m21 * s.vy + mat.m22 * s.vz) ∧
    out.wx * gi = mat.m00 * s.wx + mat.m01 * s.wy + mat.m02 * s.wz ∧
    out.wy * gi = mat.m10 * s.wx + mat.m11 * s.wy + mat.m12 * s.wz ∧
    out.wz * gi = mat.m20 * s.wx + mat.m21 * s.wy + mat.m22 * s.wz := by
  have ⟨hgPos, d0, dux, duy, duz, dvx, dvy, dvz, dwx, dwy, dwz⟩ := vkax_xformSurfGcd_dvd hM hS
  have ⟨hds, _⟩ := vkax_rigid_mat_det_sign hM
  have hs1 : 1 ≤ mat.s := hM.1
  have hms : (mat.s.natAbs : Int) = mat.s := by omega
  have hfsEq : ((vkaxXformSurf mat s).frameScale : Int) * (vkaxXformSurfGcd mat s : Int) =
      mat.s * (s.frameScale : Int) := by
    have hdm := Nat.div_mul_cancel d0
    have h1 : ((((mat.s.natAbs * s.frameScale) / vkaxXformSurfGcd mat s) *
        vkaxXformSurfGcd mat s : Nat) : Int) = ((mat.s.natAbs * s.frameScale : Nat) : Int) := by
      exact_mod_cast hdm
    rw [Int.natCast_mul, Int.natCast_mul, hms] at h1
    exact h1
  have hV :
      (vkaxXformSurf mat s).vx * (vkaxXformSurfGcd mat s : Int) =
        vkaxMatDetSign mat * (mat.m00 * s.vx + mat.m01 * s.vy + mat.m02 * s.vz) ∧
      (vkaxXformSurf mat s).vy * (vkaxXformSurfGcd mat s : Int) =
        vkaxMatDetSign mat * (mat.m10 * s.vx + mat.m11 * s.vy + mat.m12 * s.vz) ∧
      (vkaxXformSurf mat s).vz * (vkaxXformSurfGcd mat s : Int) =
        vkaxMatDetSign mat * (mat.m20 * s.vx + mat.m21 * s.vy + mat.m22 * s.vz) := by
    rcases hds with h1 | h1
    · have hne : ¬ vkaxMatDetSign mat < 0 := by rw [h1]; decide
      have hx := vkax_sdiv_pos_exact (Nat.div_mul_cancel dvx)
      have hy := vkax_sdiv_pos_exact (Nat.div_mul_cancel dvy)
      have hz := vkax_sdiv_pos_exact (Nat.div_mul_cancel dvz)
      unfold vkaxXformSurf; dsimp only [vkaxMatMulVec] at hx hy hz ⊢
      rw [ite_eq_right hne, h1, Int.one_mul, Int.one_mul, Int.one_mul]
      exact ⟨hx, hy, hz⟩
    · have hlt : vkaxMatDetSign mat < 0 := by rw [h1]; decide
      have dvx' : vkaxXformSurfGcd mat s ∣ (-(mat.m00 * s.vx + mat.m01 * s.vy + mat.m02 *
        s.vz)).natAbs := by
        simpa only [Int.natAbs_neg] using dvx
      have dvy' : vkaxXformSurfGcd mat s ∣ (-(mat.m10 * s.vx + mat.m11 * s.vy + mat.m12 *
        s.vz)).natAbs := by
        simpa only [Int.natAbs_neg] using dvy
      have dvz' : vkaxXformSurfGcd mat s ∣ (-(mat.m20 * s.vx + mat.m21 * s.vy + mat.m22 *
        s.vz)).natAbs := by
        simpa only [Int.natAbs_neg] using dvz
      have hx := vkax_sdiv_pos_exact (Nat.div_mul_cancel dvx')
      have hy := vkax_sdiv_pos_exact (Nat.div_mul_cancel dvy')
      have hz := vkax_sdiv_pos_exact (Nat.div_mul_cancel dvz')
      unfold vkaxXformSurf; dsimp only [vkaxMatMulVec]
      rw [ite_eq_left hlt, h1]
      exact ⟨by rw [hx]; omega, by rw [hy]; omega, by rw [hz]; omega⟩
  exact ⟨hgPos, hfsEq,
    vkax_sdiv_pos_exact (Nat.div_mul_cancel dux),
    vkax_sdiv_pos_exact (Nat.div_mul_cancel duy),
    vkax_sdiv_pos_exact (Nat.div_mul_cancel duz),
    hV.1, hV.2.1, hV.2.2,
    vkax_sdiv_pos_exact (Nat.div_mul_cancel dwx),
    vkax_sdiv_pos_exact (Nat.div_mul_cancel dwy),
    vkax_sdiv_pos_exact (Nat.div_mul_cancel dwz)⟩

/-- `vkaxXformSurf` preserves FULL `VkabSurfValid` (exact right-handed orthonormal frame,
exact scale, exact `r1`/`r2` constraints) for BOTH `det = +1` AND `det = -1`! -/
public theorem vkax_xform_surf_valid {mat : VkaxMat3Model} {s : VkabSurfModel}
    (hOk : VkaxXformSurfOk mat s) : VkabSurfValid (vkaxXformSurf mat s) := by
  rcases hOk with ⟨hM, hS, _, _, _, hocx, hocy, hocz, hfs1, hfsMax⟩
  have ⟨hgPos, hfsEq, huxE, huyE, huzE, hvxE, hvyE, hvzE, hwxE, hwyE, hwzE⟩ :=
    vkax_xformSurf_scaled_frame hM hS
  have ⟨hds, hdetM⟩ := vkax_rigid_mat_det_sign hM
  rcases hM with ⟨hs1, _, _, _, _, _, _, _, _, _, _, _, _, _, c00, c11, c22, c01, c02, c12, _⟩
  rcases hS with ⟨hsid, hkind, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    hr1, hr2, hu2, hv2, hw2, huv, hvw, hwu, hdetS, hCyl, hCone, hTor⟩
  let out := vkaxXformSurf mat s
  let g := vkaxXformSurfGcd mat s
  let gi : Int := (g : Int)
  let ds := vkaxMatDetSign mat
  have hgi2Ne : gi * gi ≠ 0 := Int.ne_of_gt (Int.mul_pos (by omega) (by omega))
  have hgi3Ne : gi * gi * gi ≠ 0 :=
    Int.ne_of_gt (Int.mul_pos (Int.mul_pos (by omega) (by omega)) (by omega))
  have hds2 : ds * ds = 1 := by
    dsimp only [ds]; rcases hds with h1 | h1 <;> rw [h1] <;> decide
  have hDotM : ∀ (ax ay az bx by_ bz : Int),
      (mat.m00*ax + mat.m01*ay + mat.m02*az) * (mat.m00*bx + mat.m01*by_ + mat.m02*bz) +
      (mat.m10*ax + mat.m11*ay + mat.m12*az) * (mat.m10*bx + mat.m11*by_ + mat.m12*bz) +
      (mat.m20*ax + mat.m21*ay + mat.m22*az) * (mat.m20*bx + mat.m21*by_ + mat.m22*bz) =
      (mat.s * mat.s) * (ax * bx + ay * by_ + az * bz) := fun ax ay az bx by_ bz => by
    have hid :
        (mat.m00*ax + mat.m01*ay + mat.m02*az) * (mat.m00*bx + mat.m01*by_ + mat.m02*bz) +
        (mat.m10*ax + mat.m11*ay + mat.m12*az) * (mat.m10*bx + mat.m11*by_ + mat.m12*bz) +
        (mat.m20*ax + mat.m21*ay + mat.m22*az) * (mat.m20*bx + mat.m21*by_ + mat.m22*bz) =
        (mat.m00*mat.m00 + mat.m10*mat.m10 + mat.m20*mat.m20) * (ax * bx) +
        (mat.m01*mat.m01 + mat.m11*mat.m11 + mat.m21*mat.m21) * (ay * by_) +
        (mat.m02*mat.m02 + mat.m12*mat.m12 + mat.m22*mat.m22) * (az * bz) +
        (mat.m00*mat.m01 + mat.m10*mat.m11 + mat.m20*mat.m21) * (ax * by_ + ay * bx) +
        (mat.m00*mat.m02 + mat.m10*mat.m12 + mat.m20*mat.m22) * (ax * bz + az * bx) +
        (mat.m01*mat.m02 + mat.m11*mat.m12 + mat.m21*mat.m22) * (ay * bz + az * by_) := by
      clear hfsEq huxE huyE huzE hvxE hvyE hvzE hwxE hwyE hwzE hdetM c00 c11 c22 c01 c02 c12
        hu2 hv2 hw2 huv hvw hwu hdetS hds hds2; grind
    rw [hid, c00, c11, c22, c01, c02, c12]
    clear hid hfsEq huxE huyE huzE hvxE hvyE hvzE hwxE hwyE hwzE hdetM c00 c11 c22 c01 c02 c12
      hu2 hv2 hw2 huv hvw hwu hdetS hds hds2; grind
  have hou2 : out.ux * out.ux + out.uy * out.uy + out.uz * out.uz =
      (out.frameScale : Int) * (out.frameScale : Int) := by
    apply Int.eq_of_mul_eq_mul_left hgi2Ne
    have h1 : gi * gi * (out.ux * out.ux + out.uy * out.uy + out.uz * out.uz) =
        (out.ux * gi) * (out.ux * gi) + (out.uy * gi) * (out.uy * gi) + (out.uz * gi) *
          (out.uz * gi) := by
      clear hfsEq huxE huyE huzE hvxE hvyE hvzE hwxE hwyE hwzE hdetM c00 c11 c22 c01 c02 c12
        hu2 hv2 hw2 huv hvw hwu hdetS hds hds2 hDotM; grind
    have h2 : gi * gi * ((out.frameScale : Int) * (out.frameScale : Int)) =
        ((out.frameScale : Int) * gi) * ((out.frameScale : Int) * gi) := by
      clear h1 hfsEq huxE huyE huzE hvxE hvyE hvzE hwxE hwyE hwzE hdetM c00 c11 c22 c01 c02 c12
        hu2 hv2 hw2 huv hvw hwu hdetS hds hds2 hDotM; grind
    rw [h1, h2, huxE, huyE, huzE, hDotM, hu2, hfsEq]
    clear h1 h2 hfsEq huxE huyE huzE hvxE hvyE hvzE hwxE hwyE hwzE hdetM c00 c11 c22 c01 c02 c12
      hu2 hv2 hw2 huv hvw hwu hdetS hds hds2 hDotM; grind
  have hov2 : out.vx * out.vx + out.vy * out.vy + out.vz * out.vz =
      (out.frameScale : Int) * (out.frameScale : Int) := by
    apply Int.eq_of_mul_eq_mul_left hgi2Ne
    have h1 : gi * gi * (out.vx * out.vx + out.vy * out.vy + out.vz * out.vz) =
        (out.vx * gi) * (out.vx * gi) + (out.vy * gi) * (out.vy * gi) + (out.vz * gi) *
          (out.vz * gi) := by
      clear hou2 hfsEq huxE huyE huzE hvxE hvyE hvzE hwxE hwyE hwzE hdetM c00 c11 c22 c01 c02 c12
        hu2 hv2 hw2 huv hvw hwu hdetS hds hds2 hDotM; grind
    have h2 : gi * gi * ((out.frameScale : Int) * (out.frameScale : Int)) =
        ((out.frameScale : Int) * gi) * ((out.frameScale : Int) * gi) := by
      clear h1 hou2 hfsEq huxE huyE huzE hvxE hvyE hvzE hwxE hwyE hwzE hdetM c00 c11 c22 c01 c02 c12
        hu2 hv2 hw2 huv hvw hwu hdetS hds hds2 hDotM; grind
    rw [h1, h2, hvxE, hvyE, hvzE]
    have h3 : (ds * (mat.m00 * s.vx + mat.m01 * s.vy + mat.m02 * s.vz)) *
          (ds * (mat.m00 * s.vx + mat.m01 * s.vy + mat.m02 * s.vz)) +
        (ds * (mat.m10 * s.vx + mat.m11 * s.vy + mat.m12 * s.vz)) *
          (ds * (mat.m10 * s.vx + mat.m11 * s.vy + mat.m12 * s.vz)) +
        (ds * (mat.m20 * s.vx + mat.m21 * s.vy + mat.m22 * s.vz)) *
          (ds * (mat.m20 * s.vx + mat.m21 * s.vy + mat.m22 * s.vz)) =
        (ds * ds) * ((mat.m00 * s.vx + mat.m01 * s.vy + mat.m02 * s.vz) *
          (mat.m00 * s.vx + mat.m01 * s.vy + mat.m02 * s.vz) +
        (mat.m10 * s.vx + mat.m11 * s.vy + mat.m12 * s.vz) *
          (mat.m10 * s.vx + mat.m11 * s.vy + mat.m12 * s.vz) +
        (mat.m20 * s.vx + mat.m21 * s.vy + mat.m22 * s.vz) *
          (mat.m20 * s.vx + mat.m21 * s.vy + mat.m22 * s.vz)) := by
      clear h1 h2 hou2 hfsEq huxE huyE huzE hvxE hvyE hvzE hwxE hwyE hwzE hdetM c00 c11 c22 c01 c02
        c12
        hu2 hv2 hw2 huv hvw hwu hdetS hds hds2 hDotM; grind
    rw [h3, hds2, hDotM, hv2, hfsEq]
    clear h1 h2 h3 hou2 hfsEq huxE huyE huzE hvxE hvyE hvzE hwxE hwyE hwzE hdetM c00 c11 c22 c01 c02
      c12
      hu2 hv2 hw2 huv hvw hwu hdetS hds hds2 hDotM; grind
  have how2 : out.wx * out.wx + out.wy * out.wy + out.wz * out.wz =
      (out.frameScale : Int) * (out.frameScale : Int) := by
    apply Int.eq_of_mul_eq_mul_left hgi2Ne
    have h1 : gi * gi * (out.wx * out.wx + out.wy * out.wy + out.wz * out.wz) =
        (out.wx * gi) * (out.wx * gi) + (out.wy * gi) * (out.wy * gi) + (out.wz * gi) *
          (out.wz * gi) := by
      clear hou2 hov2 hfsEq huxE huyE huzE hvxE hvyE hvzE hwxE hwyE hwzE hdetM c00 c11 c22 c01 c02
        c12
        hu2 hv2 hw2 huv hvw hwu hdetS hds hds2 hDotM; grind
    have h2 : gi * gi * ((out.frameScale : Int) * (out.frameScale : Int)) =
        ((out.frameScale : Int) * gi) * ((out.frameScale : Int) * gi) := by
      clear h1 hou2 hov2 hfsEq huxE huyE huzE hvxE hvyE hvzE hwxE hwyE hwzE hdetM c00 c11 c22 c01
        c02 c12
        hu2 hv2 hw2 huv hvw hwu hdetS hds hds2 hDotM; grind
    rw [h1, h2, hwxE, hwyE, hwzE, hDotM, hw2, hfsEq]
    clear h1 h2 hou2 hov2 hfsEq huxE huyE huzE hvxE hvyE hvzE hwxE hwyE hwzE hdetM c00 c11 c22 c01
      c02 c12
      hu2 hv2 hw2 huv hvw hwu hdetS hds hds2 hDotM; grind
  have houv : out.ux * out.vx + out.uy * out.vy + out.uz * out.vz = 0 := by
    apply Int.eq_of_mul_eq_mul_left hgi2Ne
    have h1 : gi * gi * (out.ux * out.vx + out.uy * out.vy + out.uz * out.vz) =
        (out.ux * gi) * (out.vx * gi) + (out.uy * gi) * (out.vy * gi) + (out.uz * gi) *
          (out.vz * gi) := by
      clear hou2 hov2 how2 hfsEq huxE huyE huzE hvxE hvyE hvzE hwxE hwyE hwzE hdetM c00 c11 c22 c01
        c02 c12
        hu2 hv2 hw2 huv hvw hwu hdetS hds hds2 hDotM; grind
    rw [h1, huxE, huyE, huzE, hvxE, hvyE, hvzE]
    have h2 : (mat.m00 * s.ux + mat.m01 * s.uy + mat.m02 * s.uz) *
          (ds * (mat.m00 * s.vx + mat.m01 * s.vy + mat.m02 * s.vz)) +
        (mat.m10 * s.ux + mat.m11 * s.uy + mat.m12 * s.uz) *
          (ds * (mat.m10 * s.vx + mat.m11 * s.vy + mat.m12 * s.vz)) +
        (mat.m20 * s.ux + mat.m21 * s.uy + mat.m22 * s.uz) *
          (ds * (mat.m20 * s.vx + mat.m21 * s.vy + mat.m22 * s.vz)) =
        ds * ((mat.m00 * s.ux + mat.m01 * s.uy + mat.m02 * s.uz) *
          (mat.m00 * s.vx + mat.m01 * s.vy + mat.m02 * s.vz) +
        (mat.m10 * s.ux + mat.m11 * s.uy + mat.m12 * s.uz) *
          (mat.m10 * s.vx + mat.m11 * s.vy + mat.m12 * s.vz) +
        (mat.m20 * s.ux + mat.m21 * s.uy + mat.m22 * s.uz) *
          (mat.m20 * s.vx + mat.m21 * s.vy + mat.m22 * s.vz)) := by
      clear h1 hou2 hov2 how2 hfsEq huxE huyE huzE hvxE hvyE hvzE hwxE hwyE hwzE hdetM c00 c11 c22
        c01 c02 c12
        hu2 hv2 hw2 huv hvw hwu hdetS hds hds2 hDotM; grind
    rw [h2, hDotM, huv, Int.mul_zero, Int.mul_zero, Int.mul_zero]
  have hovw : out.vx * out.wx + out.vy * out.wy + out.vz * out.wz = 0 := by
    apply Int.eq_of_mul_eq_mul_left hgi2Ne
    have h1 : gi * gi * (out.vx * out.wx + out.vy * out.wy + out.vz * out.wz) =
        (out.vx * gi) * (out.wx * gi) + (out.vy * gi) * (out.wy * gi) + (out.vz * gi) *
          (out.wz * gi) := by
      clear hou2 hov2 how2 houv hfsEq huxE huyE huzE hvxE hvyE hvzE hwxE hwyE hwzE hdetM c00 c11 c22
        c01 c02 c12
        hu2 hv2 hw2 huv hvw hwu hdetS hds hds2 hDotM; grind
    rw [h1, hvxE, hvyE, hvzE, hwxE, hwyE, hwzE]
    have h2 : (ds * (mat.m00 * s.vx + mat.m01 * s.vy + mat.m02 * s.vz)) *
          (mat.m00 * s.wx + mat.m01 * s.wy + mat.m02 * s.wz) +
        (ds * (mat.m10 * s.vx + mat.m11 * s.vy + mat.m12 * s.vz)) *
          (mat.m10 * s.wx + mat.m11 * s.wy + mat.m12 * s.wz) +
        (ds * (mat.m20 * s.vx + mat.m21 * s.vy + mat.m22 * s.vz)) *
          (mat.m20 * s.wx + mat.m21 * s.wy + mat.m22 * s.wz) =
        ds * ((mat.m00 * s.vx + mat.m01 * s.vy + mat.m02 * s.vz) *
          (mat.m00 * s.wx + mat.m01 * s.wy + mat.m02 * s.wz) +
        (mat.m10 * s.vx + mat.m11 * s.vy + mat.m12 * s.vz) *
          (mat.m10 * s.wx + mat.m11 * s.wy + mat.m12 * s.wz) +
        (mat.m20 * s.vx + mat.m21 * s.vy + mat.m22 * s.vz) *
          (mat.m20 * s.wx + mat.m21 * s.wy + mat.m22 * s.wz)) := by
      clear h1 hou2 hov2 how2 houv hfsEq huxE huyE huzE hvxE hvyE hvzE hwxE hwyE hwzE hdetM c00 c11
        c22 c01 c02 c12
        hu2 hv2 hw2 huv hvw hwu hdetS hds hds2 hDotM; grind
    rw [h2, hDotM, hvw, Int.mul_zero, Int.mul_zero, Int.mul_zero]
  have howu : out.wx * out.ux + out.wy * out.uy + out.wz * out.uz = 0 := by
    apply Int.eq_of_mul_eq_mul_left hgi2Ne
    have h1 : gi * gi * (out.wx * out.ux + out.wy * out.uy + out.wz * out.uz) =
        (out.wx * gi) * (out.ux * gi) + (out.wy * gi) * (out.uy * gi) + (out.wz * gi) *
          (out.uz * gi) := by
      clear hou2 hov2 how2 houv hovw hfsEq huxE huyE huzE hvxE hvyE hvzE hwxE hwyE hwzE hdetM c00
        c11 c22 c01 c02 c12
        hu2 hv2 hw2 huv hvw hwu hdetS hds hds2 hDotM; grind
    rw [h1, hwxE, hwyE, hwzE, huxE, huyE, huzE, hDotM, hwu, Int.mul_zero, Int.mul_zero]
  have hodet : (out.uy * out.vz - out.uz * out.vy) * out.wx +
      (out.uz * out.vx - out.ux * out.vz) * out.wy +
      (out.ux * out.vy - out.uy * out.vx) * out.wz =
      (out.frameScale : Int) * (out.frameScale : Int) * (out.frameScale : Int) := by
    apply Int.eq_of_mul_eq_mul_left hgi3Ne
    have h1 : gi * gi * gi * ((out.uy * out.vz - out.uz * out.vy) * out.wx +
        (out.uz * out.vx - out.ux * out.vz) * out.wy +
        (out.ux * out.vy - out.uy * out.vx) * out.wz) =
        ((out.uy * gi) * (out.vz * gi) - (out.uz * gi) * (out.vy * gi)) * (out.wx * gi) +
        ((out.uz * gi) * (out.vx * gi) - (out.ux * gi) * (out.vz * gi)) * (out.wy * gi) +
        ((out.ux * gi) * (out.vy * gi) - (out.uy * gi) * (out.vx * gi)) * (out.wz * gi) := by
      clear hou2 hov2 how2 houv hovw howu hfsEq huxE huyE huzE hvxE hvyE hvzE hwxE hwyE hwzE hdetM
        c00 c11 c22 c01 c02 c12 hu2 hv2 hw2 huv hvw hwu hdetS hds hds2 hDotM; grind
    have h2 : gi * gi * gi *
      ((out.frameScale : Int) * (out.frameScale : Int) * (out.frameScale : Int)) =
        ((out.frameScale : Int) * gi) * ((out.frameScale : Int) * gi) *
          ((out.frameScale : Int) * gi) := by
      clear h1 hou2 hov2 how2 houv hovw howu hfsEq huxE huyE huzE hvxE hvyE hvzE hwxE hwyE hwzE
        hdetM
        c00 c11 c22 c01 c02 c12 hu2 hv2 hw2 huv hvw hwu hdetS hds hds2 hDotM; grind
    have hDetMul :
        ((mat.m10*s.ux + mat.m11*s.uy + mat.m12*s.uz) *
          (ds * (mat.m20*s.vx + mat.m21*s.vy + mat.m22*s.vz)) -
         (mat.m20*s.ux + mat.m21*s.uy + mat.m22*s.uz) *
           (ds * (mat.m10*s.vx + mat.m11*s.vy + mat.m12*s.vz))) *
          (mat.m00*s.wx + mat.m01*s.wy + mat.m02*s.wz) +
        ((mat.m20*s.ux + mat.m21*s.uy + mat.m22*s.uz) *
          (ds * (mat.m00*s.vx + mat.m01*s.vy + mat.m02*s.vz)) -
         (mat.m00*s.ux + mat.m01*s.uy + mat.m02*s.uz) *
           (ds * (mat.m20*s.vx + mat.m21*s.vy + mat.m22*s.vz))) *
          (mat.m10*s.wx + mat.m11*s.wy + mat.m12*s.wz) +
        ((mat.m00*s.ux + mat.m01*s.uy + mat.m02*s.uz) *
          (ds * (mat.m10*s.vx + mat.m11*s.vy + mat.m12*s.vz)) -
         (mat.m10*s.ux + mat.m11*s.uy + mat.m12*s.uz) *
           (ds * (mat.m00*s.vx + mat.m01*s.vy + mat.m02*s.vz))) *
          (mat.m20*s.wx + mat.m21*s.wy + mat.m22*s.wz) =
        ds * vkaxMatDet mat *
          ((s.uy * s.vz - s.uz * s.vy) * s.wx + (s.uz * s.vx - s.ux * s.vz) * s.wy +
           (s.ux * s.vy - s.uy * s.vx) * s.wz) := by
      clear h1 h2 hou2 hov2 how2 houv hovw howu hfsEq huxE huyE huzE hvxE hvyE hvzE hwxE hwyE hwzE
        hdetM c00 c11 c22 c01 c02 c12 hu2 hv2 hw2 huv hvw hwu hdetS hds hds2 hDotM
      unfold vkaxMatDet; grind
    rw [h1, h2, huxE, huyE, huzE, hvxE, hvyE, hvzE, hwxE, hwyE, hwzE, hDetMul, hdetM, hdetS, hfsEq]
    clear h1 h2 hDetMul hou2 hov2 how2 houv hovw howu hfsEq huxE huyE huzE hvxE hvyE hvzE hwxE hwyE
      hwzE
      hdetM c00 c11 c22 c01 c02 c12 hu2 hv2 hw2 huv hvw hwu hdetS hds hDotM
    grind
  have hBoundOfSq : ∀ x y z : Int,
      x * x + y * y + z * z = (out.frameScale : Int) * (out.frameScale : Int) →
      vkabInFrame x ∧ vkabInFrame y ∧ vkabInFrame z := fun x y z hsq => by
    have hfsI : (out.frameScale : Int) ≤ 1024 := by
      have : out.frameScale ≤ 1024 := hfsMax; omega
    have hfs2 : (out.frameScale : Int) * (out.frameScale : Int) ≤ 1024 * 1024 :=
      Int.mul_le_mul hfsI hfsI (by omega) (by decide)
    have hSqB : ∀ t : Int, t * t ≤ 1024 * 1024 → -1024 ≤ t ∧ t ≤ 1024 := fun t ht => by
      constructor
      · apply Classical.byContradiction; intro h
        have h1 : 1025 ≤ -t := by omega
        have h2 : 1025 * 1025 ≤ (-t) * (-t) := Int.mul_le_mul h1 h1 (by decide) (by omega)
        have h3 : (-t) * (-t) = t * t := by rw [Int.neg_mul, Int.mul_neg, Int.neg_neg]
        omega
      · apply Classical.byContradiction; intro h
        have h1 : 1025 ≤ t := by omega
        have h2 : 1025 * 1025 ≤ t * t := Int.mul_le_mul h1 h1 (by decide) (by omega)
        omega
    have hx2 := vkax_sq_nonneg x
    have hy2 := vkax_sq_nonneg y
    have hz2 := vkax_sq_nonneg z
    exact ⟨hSqB x (by omega), hSqB y (by omega), hSqB z (by omega)⟩
  have ⟨hbu1, hbu2, hbu3⟩ := hBoundOfSq out.ux out.uy out.uz hou2
  have ⟨hbv1, hbv2, hbv3⟩ := hBoundOfSq out.vx out.vy out.vz hov2
  have ⟨hbw1, hbw2, hbw3⟩ := hBoundOfSq out.wx out.wy out.wz how2
  exact ⟨hsid, hkind, hfs1, hfsMax, hocx, hocy, hocz,
    hbu1, hbu2, hbu3, hbv1, hbv2, hbv3, hbw1, hbw2, hbw3,
    hr1, hr2, hou2, hov2, how2, houv, hovw, howu, hodet, hCyl, hCone, hTor⟩

/-- Local coordinate transformation identity for `vkaxXformSurf` in `CReal`:
`(lx', ly', lz') = (λ * lx, det_sign * λ * ly, λ * lz)` where `λ = s / g > 0`. -/
public theorem vkax_xform_surf_local_real {mat : VkaxMat3Model} {s : VkabSurfModel}
    (hOk : VkaxXformSurfOk mat s) (p : Pt3) :
    let out := vkaxXformSurf mat s
    let ofI (v : Int) : CReal := CReal.ofRat (v : Rat)
    let p' := vkaxApplyRigidReal mat p
    let lam : CReal := ofI mat.s * (ofI (vkaxXformSurfGcd mat s : Int))⁻¹
    let dx := p.1 - ofI s.cx; let dy := p.2.1 - ofI s.cy; let dz := p.2.2 - ofI s.cz
    let dx' := p'.1 - ofI out.cx; let dy' := p'.2.1 - ofI out.cy; let dz' := p'.2.2 - ofI out.cz
    (dx' * ofI out.ux + dy' * ofI out.uy + dz' * ofI out.uz =
      lam * (dx * ofI s.ux + dy * ofI s.uy + dz * ofI s.uz)) ∧
    (dx' * ofI out.vx + dy' * ofI out.vy + dz' * ofI out.vz =
      ofI (vkaxMatDetSign mat) * lam * (dx * ofI s.vx + dy * ofI s.vy + dz * ofI s.vz)) ∧
    (dx' * ofI out.wx + dy' * ofI out.wy + dz' * ofI out.wz =
      lam * (dx * ofI s.wx + dy * ofI s.wy + dz * ofI s.wz)) ∧
    (ofI (out.frameScale : Int) = lam * ofI (s.frameScale : Int)) ∧
    (0 : CReal) < lam := by
  rcases hOk with ⟨hM, hS, hdx, hdy, hdz, _, _, _, _, _⟩
  have ⟨hgPos, hfsE, huxE, huyE, huzE, hvxE, hvyE, hvzE, hwxE, hwyE, hwzE⟩ :=
    vkax_xformSurf_scaled_frame hM hS
  rcases hM with ⟨hs1, _, _, _, _, _, _, _, _, _, _, _, _, _, c00, c11, c22, c01, c02, c12, _⟩
  let ofI := fun (v : Int) => CReal.ofRat (v : Rat)
  have hsPos : (0 : CReal) < ofI mat.s := vkax_ofI_pos (by omega)
  have hgPosR : (0 : CReal) < ofI (vkaxXformSurfGcd mat s : Int) := vkax_ofI_pos (by omega)
  have hsInv : (ofI mat.s)⁻¹ * ofI mat.s = (1 : CReal) := by
    rw [CReal.mul_comm]; exact CReal.mul_inv_cancel (fun h => hsPos.2 h.symm)
  have hgInv : (ofI (vkaxXformSurfGcd mat s : Int))⁻¹ * ofI (vkaxXformSurfGcd mat s : Int) = 1 := by
    rw [CReal.mul_comm]; exact CReal.mul_inv_cancel (fun h => hgPosR.2 h.symm)
  have hDivS : ∀ (x y : CReal), x * ofI mat.s = y → x = (ofI mat.s)⁻¹ * y := fun x y h => by
    rw [← h, CReal.mul_comm x (ofI mat.s), ← CReal.mul_assoc, hsInv, CReal.one_mul]
  have hDivG : ∀ (x y : CReal), x * ofI (vkaxXformSurfGcd mat s : Int) = y →
      x = (ofI (vkaxXformSurfGcd mat s : Int))⁻¹ * y := fun x y h => by
    rw [← h, CReal.mul_comm x _, ← CReal.mul_assoc, hgInv, CReal.one_mul]
  have hms : (mat.s.natAbs : Int) = mat.s := by omega
  have liftEq : ∀ (a b : Int), a = b → ofI a = ofI b := fun _ _ h => congrArg ofI h
  have hcx : ofI (vkaxXformSurf mat s).cx = (ofI mat.s)⁻¹ *
      (ofI mat.m00 * ofI s.cx + ofI mat.m01 * ofI s.cy + ofI mat.m02 * ofI s.cz) + ofI mat.tx := by
    have h1 := vkax_sdiv_pos_exact hdx; rw [hms] at h1
    have h2 : ofI (vkaxSDivPos (vkaxMatMulVec mat s.cx s.cy s.cz).1 mat.s.natAbs) * ofI mat.s =
        ofI mat.m00 * ofI s.cx + ofI mat.m01 * ofI s.cy + ofI mat.m02 * ofI s.cz := by
      simpa only [ofI, vkaxMatMulVec, vkax_ofI_mul, vkax_ofI_add] using liftEq _ _ h1
    have h3 : ofI (vkaxXformSurf mat s).cx =
        ofI (vkaxSDivPos (vkaxMatMulVec mat s.cx s.cy s.cz).1 mat.s.natAbs) + ofI mat.tx := by
      simp only [vkaxXformSurf, ofI, ← vkax_ofI_add]
    rw [h3, hDivS _ _ h2]
  have hcy : ofI (vkaxXformSurf mat s).cy = (ofI mat.s)⁻¹ *
      (ofI mat.m10 * ofI s.cx + ofI mat.m11 * ofI s.cy + ofI mat.m12 * ofI s.cz) + ofI mat.ty := by
    have h1 := vkax_sdiv_pos_exact hdy; rw [hms] at h1
    have h2 : ofI (vkaxSDivPos (vkaxMatMulVec mat s.cx s.cy s.cz).2.1 mat.s.natAbs) * ofI mat.s =
        ofI mat.m10 * ofI s.cx + ofI mat.m11 * ofI s.cy + ofI mat.m12 * ofI s.cz := by
      simpa only [ofI, vkaxMatMulVec, vkax_ofI_mul, vkax_ofI_add] using liftEq _ _ h1
    have h3 : ofI (vkaxXformSurf mat s).cy =
        ofI (vkaxSDivPos (vkaxMatMulVec mat s.cx s.cy s.cz).2.1 mat.s.natAbs) + ofI mat.ty := by
      simp only [vkaxXformSurf, ofI, ← vkax_ofI_add]
    rw [h3, hDivS _ _ h2]
  have hcz : ofI (vkaxXformSurf mat s).cz = (ofI mat.s)⁻¹ *
      (ofI mat.m20 * ofI s.cx + ofI mat.m21 * ofI s.cy + ofI mat.m22 * ofI s.cz) + ofI mat.tz := by
    have h1 := vkax_sdiv_pos_exact hdz; rw [hms] at h1
    have h2 : ofI (vkaxSDivPos (vkaxMatMulVec mat s.cx s.cy s.cz).2.2 mat.s.natAbs) * ofI mat.s =
        ofI mat.m20 * ofI s.cx + ofI mat.m21 * ofI s.cy + ofI mat.m22 * ofI s.cz := by
      simpa only [ofI, vkaxMatMulVec, vkax_ofI_mul, vkax_ofI_add] using liftEq _ _ h1
    have h3 : ofI (vkaxXformSurf mat s).cz =
        ofI (vkaxSDivPos (vkaxMatMulVec mat s.cx s.cy s.cz).2.2 mat.s.natAbs) + ofI mat.tz := by
      simp only [vkaxXformSurf, ofI, ← vkax_ofI_add]
    rw [h3, hDivS _ _ h2]
  have huxR : ofI (vkaxXformSurf mat s).ux = (ofI (vkaxXformSurfGcd mat s : Int))⁻¹ *
      (ofI mat.m00 * ofI s.ux + ofI mat.m01 * ofI s.uy + ofI mat.m02 * ofI s.uz) :=
    hDivG _ _ (by simpa only [ofI, vkax_ofI_mul, vkax_ofI_add] using liftEq _ _ huxE)
  have huyR : ofI (vkaxXformSurf mat s).uy = (ofI (vkaxXformSurfGcd mat s : Int))⁻¹ *
      (ofI mat.m10 * ofI s.ux + ofI mat.m11 * ofI s.uy + ofI mat.m12 * ofI s.uz) :=
    hDivG _ _ (by simpa only [ofI, vkax_ofI_mul, vkax_ofI_add] using liftEq _ _ huyE)
  have huzR : ofI (vkaxXformSurf mat s).uz = (ofI (vkaxXformSurfGcd mat s : Int))⁻¹ *
      (ofI mat.m20 * ofI s.ux + ofI mat.m21 * ofI s.uy + ofI mat.m22 * ofI s.uz) :=
    hDivG _ _ (by simpa only [ofI, vkax_ofI_mul, vkax_ofI_add] using liftEq _ _ huzE)
  have hvxR : ofI (vkaxXformSurf mat s).vx = (ofI (vkaxXformSurfGcd mat s : Int))⁻¹ *
      (ofI (vkaxMatDetSign mat) *
        (ofI mat.m00 * ofI s.vx + ofI mat.m01 * ofI s.vy + ofI mat.m02 * ofI s.vz)) :=
    hDivG _ _ (by simpa only [ofI, vkax_ofI_mul, vkax_ofI_add] using liftEq _ _ hvxE)
  have hvyR : ofI (vkaxXformSurf mat s).vy = (ofI (vkaxXformSurfGcd mat s : Int))⁻¹ *
      (ofI (vkaxMatDetSign mat) *
        (ofI mat.m10 * ofI s.vx + ofI mat.m11 * ofI s.vy + ofI mat.m12 * ofI s.vz)) :=
    hDivG _ _ (by simpa only [ofI, vkax_ofI_mul, vkax_ofI_add] using liftEq _ _ hvyE)
  have hvzR : ofI (vkaxXformSurf mat s).vz = (ofI (vkaxXformSurfGcd mat s : Int))⁻¹ *
      (ofI (vkaxMatDetSign mat) *
        (ofI mat.m20 * ofI s.vx + ofI mat.m21 * ofI s.vy + ofI mat.m22 * ofI s.vz)) :=
    hDivG _ _ (by simpa only [ofI, vkax_ofI_mul, vkax_ofI_add] using liftEq _ _ hvzE)
  have hwxR : ofI (vkaxXformSurf mat s).wx = (ofI (vkaxXformSurfGcd mat s : Int))⁻¹ *
      (ofI mat.m00 * ofI s.wx + ofI mat.m01 * ofI s.wy + ofI mat.m02 * ofI s.wz) :=
    hDivG _ _ (by simpa only [ofI, vkax_ofI_mul, vkax_ofI_add] using liftEq _ _ hwxE)
  have hwyR : ofI (vkaxXformSurf mat s).wy = (ofI (vkaxXformSurfGcd mat s : Int))⁻¹ *
      (ofI mat.m10 * ofI s.wx + ofI mat.m11 * ofI s.wy + ofI mat.m12 * ofI s.wz) :=
    hDivG _ _ (by simpa only [ofI, vkax_ofI_mul, vkax_ofI_add] using liftEq _ _ hwyE)
  have hwzR : ofI (vkaxXformSurf mat s).wz = (ofI (vkaxXformSurfGcd mat s : Int))⁻¹ *
      (ofI mat.m20 * ofI s.wx + ofI mat.m21 * ofI s.wy + ofI mat.m22 * ofI s.wz) :=
    hDivG _ _ (by simpa only [ofI, vkax_ofI_mul, vkax_ofI_add] using liftEq _ _ hwzE)
  have hfsR : ofI ((vkaxXformSurf mat s).frameScale : Int) =
      (ofI (vkaxXformSurfGcd mat s : Int))⁻¹ * (ofI mat.s * ofI (s.frameScale : Int)) :=
    hDivG _ _ (by simpa only [ofI, vkax_ofI_mul] using liftEq _ _ hfsE)
  have hc00R : ofI mat.m00 * ofI mat.m00 + ofI mat.m10 * ofI mat.m10 + ofI mat.m20 * ofI mat.m20 =
      ofI mat.s * ofI mat.s := by simpa only [ofI, vkax_ofI_mul, vkax_ofI_add] using liftEq _ _ c00
  have hc11R : ofI mat.m01 * ofI mat.m01 + ofI mat.m11 * ofI mat.m11 + ofI mat.m21 * ofI mat.m21 =
      ofI mat.s * ofI mat.s := by simpa only [ofI, vkax_ofI_mul, vkax_ofI_add] using liftEq _ _ c11
  have hc22R : ofI mat.m02 * ofI mat.m02 + ofI mat.m12 * ofI mat.m12 + ofI mat.m22 * ofI mat.m22 =
      ofI mat.s * ofI mat.s := by simpa only [ofI, vkax_ofI_mul, vkax_ofI_add] using liftEq _ _ c22
  have hZeroR : ofI 0 = (0 : CReal) := rfl
  have hc01R : ofI mat.m00 * ofI mat.m01 + ofI mat.m10 * ofI mat.m11 + ofI mat.m20 * ofI mat.m21 =
      (0 : CReal) := by
    have h := liftEq _ _ c01
    rw [hZeroR] at h; simpa only [ofI, vkax_ofI_mul, vkax_ofI_add] using h
  have hc02R : ofI mat.m00 * ofI mat.m02 + ofI mat.m10 * ofI mat.m12 + ofI mat.m20 * ofI mat.m22 =
      (0 : CReal) := by
    have h := liftEq _ _ c02
    rw [hZeroR] at h; simpa only [ofI, vkax_ofI_mul, vkax_ofI_add] using h
  have hc12R : ofI mat.m01 * ofI mat.m02 + ofI mat.m11 * ofI mat.m12 + ofI mat.m21 * ofI mat.m22 =
      (0 : CReal) := by
    have h := liftEq _ _ c12
    rw [hZeroR] at h; simpa only [ofI, vkax_ofI_mul, vkax_ofI_add] using h
  have hDotR : ∀ (ax ay az bx by_ bz : CReal),
      (ofI mat.m00*ax + ofI mat.m01*ay + ofI mat.m02*az) *
        (ofI mat.m00*bx + ofI mat.m01*by_ + ofI mat.m02*bz) +
      (ofI mat.m10*ax + ofI mat.m11*ay + ofI mat.m12*az) *
        (ofI mat.m10*bx + ofI mat.m11*by_ + ofI mat.m12*bz) +
      (ofI mat.m20*ax + ofI mat.m21*ay + ofI mat.m22*az) *
        (ofI mat.m20*bx + ofI mat.m21*by_ + ofI mat.m22*bz) =
      (ofI mat.s * ofI mat.s) * (ax * bx + ay * by_ + az * bz) := fun ax ay az bx by_ bz => by
    have hid :
        (ofI mat.m00*ax + ofI mat.m01*ay + ofI mat.m02*az) *
          (ofI mat.m00*bx + ofI mat.m01*by_ + ofI mat.m02*bz) +
        (ofI mat.m10*ax + ofI mat.m11*ay + ofI mat.m12*az) *
          (ofI mat.m10*bx + ofI mat.m11*by_ + ofI mat.m12*bz) +
        (ofI mat.m20*ax + ofI mat.m21*ay + ofI mat.m22*az) *
          (ofI mat.m20*bx + ofI mat.m21*by_ + ofI mat.m22*bz) =
        (ofI mat.m00*ofI mat.m00 + ofI mat.m10*ofI mat.m10 + ofI mat.m20*ofI mat.m20) * (ax * bx) +
        (ofI mat.m01*ofI mat.m01 + ofI mat.m11*ofI mat.m11 + ofI mat.m21*ofI mat.m21) * (ay * by_) +
        (ofI mat.m02*ofI mat.m02 + ofI mat.m12*ofI mat.m12 + ofI mat.m22*ofI mat.m22) * (az * bz) +
        (ofI mat.m00*ofI mat.m01 + ofI mat.m10*ofI mat.m11 + ofI mat.m20*ofI mat.m21) *
          (ax * by_ + ay * bx) +
        (ofI mat.m00*ofI mat.m02 + ofI mat.m10*ofI mat.m12 + ofI mat.m20*ofI mat.m22) *
          (ax * bz + az * bx) +
        (ofI mat.m01*ofI mat.m02 + ofI mat.m11*ofI mat.m12 + ofI mat.m21*ofI mat.m22) *
          (ay * bz + az * by_) := by
      clear huxR huyR huzR hvxR hvyR hvzR hwxR hwyR hwzR hfsR hc00R hc11R hc22R hc01R hc02R hc12R
        hcx hcy hcz hsInv hgInv hDivS hDivG; grind
    rw [hid, hc00R, hc11R, hc22R, hc01R, hc02R, hc12R]
    clear hid huxR huyR huzR hvxR hvyR hvzR hwxR hwyR hwzR hfsR hc00R hc11R hc22R hc01R hc02R hc12R
      hcx hcy hcz hsInv hgInv hDivS hDivG; grind
  have hDiffX : (ofI mat.s)⁻¹ * (ofI mat.m00 * p.1 + ofI mat.m01 * p.2.1 + ofI mat.m02 * p.2.2) +
      ofI mat.tx - ofI (vkaxXformSurf mat s).cx =
      (ofI mat.s)⁻¹ * (ofI mat.m00 * (p.1 - ofI s.cx) + ofI mat.m01 * (p.2.1 - ofI s.cy) +
        ofI mat.m02 * (p.2.2 - ofI s.cz)) := by
    rw [hcx]; clear huxR huyR huzR hvxR hvyR hvzR hwxR hwyR hwzR hfsR hc00R hc11R hc22R hc01R hc02R
      hc12R hcx hcy hcz hsInv hgInv hDivS hDivG hDotR; grind
  have hDiffY : (ofI mat.s)⁻¹ * (ofI mat.m10 * p.1 + ofI mat.m11 * p.2.1 + ofI mat.m12 * p.2.2) +
      ofI mat.ty - ofI (vkaxXformSurf mat s).cy =
      (ofI mat.s)⁻¹ * (ofI mat.m10 * (p.1 - ofI s.cx) + ofI mat.m11 * (p.2.1 - ofI s.cy) +
        ofI mat.m12 * (p.2.2 - ofI s.cz)) := by
    rw [hcy]; clear huxR huyR huzR hvxR hvyR hvzR hwxR hwyR hwzR hfsR hc00R hc11R hc22R hc01R hc02R
      hc12R hcx hcy hcz hsInv hgInv hDivS hDivG hDotR hDiffX; grind
  have hDiffZ : (ofI mat.s)⁻¹ * (ofI mat.m20 * p.1 + ofI mat.m21 * p.2.1 + ofI mat.m22 * p.2.2) +
      ofI mat.tz - ofI (vkaxXformSurf mat s).cz =
      (ofI mat.s)⁻¹ * (ofI mat.m20 * (p.1 - ofI s.cx) + ofI mat.m21 * (p.2.1 - ofI s.cy) +
        ofI mat.m22 * (p.2.2 - ofI s.cz)) := by
    rw [hcz]; clear huxR huyR huzR hvxR hvyR hvzR hwxR hwyR hwzR hfsR hc00R hc11R hc22R hc01R hc02R
      hc12R hcx hcy hcz hsInv hgInv hDivS hDivG hDotR hDiffX hDiffY; grind
  have hStepInv : ∀ (b x : CReal),
      (ofI mat.s)⁻¹ * b * (ofI mat.s * ofI mat.s * x) = ofI mat.s * b * x := fun b x => by
    calc (ofI mat.s)⁻¹ * b * (ofI mat.s * ofI mat.s * x)
        = ((ofI mat.s)⁻¹ * ofI mat.s) * (ofI mat.s * b * x) := by
            clear huxR huyR huzR hvxR hvyR hvzR hwxR hwyR hwzR hfsR hc00R hc11R hc22R hc01R hc02R
              hc12R hcx hcy hcz hsInv hgInv hDivS hDivG hDotR hDiffX hDiffY hDiffZ; grind
      _ = 1 * (ofI mat.s * b * x) := by rw [hsInv]
      _ = ofI mat.s * b * x := CReal.one_mul _
  unfold vkaxApplyRigidReal; dsimp only
  dsimp only [ofI] at hDiffX hDiffY hDiffZ huxR huyR huzR hvxR hvyR hvzR
  dsimp only [ofI] at hwxR hwyR hwzR hfsR hDotR hStepInv hsPos hgPosR
  rw [hDiffX, hDiffY, hDiffZ]
  refine ⟨?_, ?_, ?_, ?_, vkax_mul_pos hsPos (vkax_inv_pos hgPosR)⟩
  · rw [huxR, huyR, huzR]
    have h1 :
        (CReal.ofRat (mat.s : Rat))⁻¹ *
          (CReal.ofRat (mat.m00 : Rat) * (p.1 - CReal.ofRat (s.cx : Rat)) +
            CReal.ofRat (mat.m01 : Rat) * (p.2.1 - CReal.ofRat (s.cy : Rat)) +
              CReal.ofRat (mat.m02 : Rat) * (p.2.2 - CReal.ofRat (s.cz : Rat))) *
          ((CReal.ofRat ((vkaxXformSurfGcd mat s : Int) : Rat))⁻¹ *
            (CReal.ofRat (mat.m00 : Rat) * CReal.ofRat (s.ux : Rat) + CReal.ofRat (mat.m01 : Rat) *
              CReal.ofRat (s.uy : Rat) + CReal.ofRat (mat.m02 : Rat) * CReal.ofRat (s.uz : Rat))) +
        (CReal.ofRat (mat.s : Rat))⁻¹ *
          (CReal.ofRat (mat.m10 : Rat) * (p.1 - CReal.ofRat (s.cx : Rat)) +
            CReal.ofRat (mat.m11 : Rat) * (p.2.1 - CReal.ofRat (s.cy : Rat)) +
              CReal.ofRat (mat.m12 : Rat) * (p.2.2 - CReal.ofRat (s.cz : Rat))) *
          ((CReal.ofRat ((vkaxXformSurfGcd mat s : Int) : Rat))⁻¹ *
            (CReal.ofRat (mat.m10 : Rat) * CReal.ofRat (s.ux : Rat) + CReal.ofRat (mat.m11 : Rat) *
              CReal.ofRat (s.uy : Rat) + CReal.ofRat (mat.m12 : Rat) * CReal.ofRat (s.uz : Rat))) +
        (CReal.ofRat (mat.s : Rat))⁻¹ *
          (CReal.ofRat (mat.m20 : Rat) * (p.1 - CReal.ofRat (s.cx : Rat)) +
            CReal.ofRat (mat.m21 : Rat) * (p.2.1 - CReal.ofRat (s.cy : Rat)) +
              CReal.ofRat (mat.m22 : Rat) * (p.2.2 - CReal.ofRat (s.cz : Rat))) *
          ((CReal.ofRat ((vkaxXformSurfGcd mat s : Int) : Rat))⁻¹ *
            (CReal.ofRat (mat.m20 : Rat) * CReal.ofRat (s.ux : Rat) + CReal.ofRat (mat.m21 : Rat) *
              CReal.ofRat (s.uy : Rat) + CReal.ofRat (mat.m22 : Rat) * CReal.ofRat (s.uz : Rat))) =
        (CReal.ofRat (mat.s : Rat))⁻¹ * (CReal.ofRat ((vkaxXformSurfGcd mat s : Int) : Rat))⁻¹ * (
          (CReal.ofRat (mat.m00 : Rat) * (p.1 - CReal.ofRat (s.cx : Rat)) +
            CReal.ofRat (mat.m01 : Rat) * (p.2.1 - CReal.ofRat (s.cy : Rat)) +
              CReal.ofRat (mat.m02 : Rat) * (p.2.2 - CReal.ofRat (s.cz : Rat))) *
            (CReal.ofRat (mat.m00 : Rat) * CReal.ofRat (s.ux : Rat) + CReal.ofRat (mat.m01 : Rat) *
              CReal.ofRat (s.uy : Rat) + CReal.ofRat (mat.m02 : Rat) * CReal.ofRat (s.uz : Rat)) +
          (CReal.ofRat (mat.m10 : Rat) * (p.1 - CReal.ofRat (s.cx : Rat)) +
            CReal.ofRat (mat.m11 : Rat) * (p.2.1 - CReal.ofRat (s.cy : Rat)) +
              CReal.ofRat (mat.m12 : Rat) * (p.2.2 - CReal.ofRat (s.cz : Rat))) *
            (CReal.ofRat (mat.m10 : Rat) * CReal.ofRat (s.ux : Rat) + CReal.ofRat (mat.m11 : Rat) *
              CReal.ofRat (s.uy : Rat) + CReal.ofRat (mat.m12 : Rat) * CReal.ofRat (s.uz : Rat)) +
          (CReal.ofRat (mat.m20 : Rat) * (p.1 - CReal.ofRat (s.cx : Rat)) +
            CReal.ofRat (mat.m21 : Rat) * (p.2.1 - CReal.ofRat (s.cy : Rat)) +
              CReal.ofRat (mat.m22 : Rat) * (p.2.2 - CReal.ofRat (s.cz : Rat))) *
            (CReal.ofRat (mat.m20 : Rat) * CReal.ofRat (s.ux : Rat) + CReal.ofRat (mat.m21 : Rat) *
              CReal.ofRat (s.uy : Rat) + CReal.ofRat (mat.m22 : Rat) * CReal.ofRat (s.uz : Rat))) :=
                by
      clear huxR huyR huzR hvxR hvyR hvzR hwxR hwyR hwzR hfsR hc00R hc11R hc22R hc01R hc02R hc12R
        hcx hcy hcz hsInv hgInv hDivS hDivG hDotR hDiffX hDiffY hDiffZ hStepInv; grind
    rw [h1, hDotR]; exact hStepInv _ _
  · rw [hvxR, hvyR, hvzR]
    have h1 :
        (CReal.ofRat (mat.s : Rat))⁻¹ *
          (CReal.ofRat (mat.m00 : Rat) * (p.1 - CReal.ofRat (s.cx : Rat)) +
            CReal.ofRat (mat.m01 : Rat) * (p.2.1 - CReal.ofRat (s.cy : Rat)) +
              CReal.ofRat (mat.m02 : Rat) * (p.2.2 - CReal.ofRat (s.cz : Rat))) *
          ((CReal.ofRat ((vkaxXformSurfGcd mat s : Int) : Rat))⁻¹ *
            (CReal.ofRat (vkaxMatDetSign mat : Rat) *
              (CReal.ofRat (mat.m00 : Rat) * CReal.ofRat (s.vx : Rat) +
                CReal.ofRat (mat.m01 : Rat) * CReal.ofRat (s.vy : Rat) +
                  CReal.ofRat (mat.m02 : Rat) * CReal.ofRat (s.vz : Rat)))) +
        (CReal.ofRat (mat.s : Rat))⁻¹ *
          (CReal.ofRat (mat.m10 : Rat) * (p.1 - CReal.ofRat (s.cx : Rat)) +
            CReal.ofRat (mat.m11 : Rat) * (p.2.1 - CReal.ofRat (s.cy : Rat)) +
              CReal.ofRat (mat.m12 : Rat) * (p.2.2 - CReal.ofRat (s.cz : Rat))) *
          ((CReal.ofRat ((vkaxXformSurfGcd mat s : Int) : Rat))⁻¹ *
            (CReal.ofRat (vkaxMatDetSign mat : Rat) *
              (CReal.ofRat (mat.m10 : Rat) * CReal.ofRat (s.vx : Rat) +
                CReal.ofRat (mat.m11 : Rat) * CReal.ofRat (s.vy : Rat) +
                  CReal.ofRat (mat.m12 : Rat) * CReal.ofRat (s.vz : Rat)))) +
        (CReal.ofRat (mat.s : Rat))⁻¹ *
          (CReal.ofRat (mat.m20 : Rat) * (p.1 - CReal.ofRat (s.cx : Rat)) +
            CReal.ofRat (mat.m21 : Rat) * (p.2.1 - CReal.ofRat (s.cy : Rat)) +
              CReal.ofRat (mat.m22 : Rat) * (p.2.2 - CReal.ofRat (s.cz : Rat))) *
          ((CReal.ofRat ((vkaxXformSurfGcd mat s : Int) : Rat))⁻¹ *
            (CReal.ofRat (vkaxMatDetSign mat : Rat) *
              (CReal.ofRat (mat.m20 : Rat) * CReal.ofRat (s.vx : Rat) +
                CReal.ofRat (mat.m21 : Rat) * CReal.ofRat (s.vy : Rat) +
                  CReal.ofRat (mat.m22 : Rat) * CReal.ofRat (s.vz : Rat)))) =
        CReal.ofRat (vkaxMatDetSign mat : Rat) *
          ((CReal.ofRat (mat.s : Rat))⁻¹ * (CReal.ofRat ((vkaxXformSurfGcd mat s : Int) : Rat))⁻¹ *
            (
          (CReal.ofRat (mat.m00 : Rat) * (p.1 - CReal.ofRat (s.cx : Rat)) +
            CReal.ofRat (mat.m01 : Rat) * (p.2.1 - CReal.ofRat (s.cy : Rat)) +
              CReal.ofRat (mat.m02 : Rat) * (p.2.2 - CReal.ofRat (s.cz : Rat))) *
            (CReal.ofRat (mat.m00 : Rat) * CReal.ofRat (s.vx : Rat) + CReal.ofRat (mat.m01 : Rat) *
              CReal.ofRat (s.vy : Rat) + CReal.ofRat (mat.m02 : Rat) * CReal.ofRat (s.vz : Rat)) +
          (CReal.ofRat (mat.m10 : Rat) * (p.1 - CReal.ofRat (s.cx : Rat)) +
            CReal.ofRat (mat.m11 : Rat) * (p.2.1 - CReal.ofRat (s.cy : Rat)) +
              CReal.ofRat (mat.m12 : Rat) * (p.2.2 - CReal.ofRat (s.cz : Rat))) *
            (CReal.ofRat (mat.m10 : Rat) * CReal.ofRat (s.vx : Rat) + CReal.ofRat (mat.m11 : Rat) *
              CReal.ofRat (s.vy : Rat) + CReal.ofRat (mat.m12 : Rat) * CReal.ofRat (s.vz : Rat)) +
          (CReal.ofRat (mat.m20 : Rat) * (p.1 - CReal.ofRat (s.cx : Rat)) +
            CReal.ofRat (mat.m21 : Rat) * (p.2.1 - CReal.ofRat (s.cy : Rat)) +
              CReal.ofRat (mat.m22 : Rat) * (p.2.2 - CReal.ofRat (s.cz : Rat))) *
            (CReal.ofRat (mat.m20 : Rat) * CReal.ofRat (s.vx : Rat) + CReal.ofRat (mat.m21 : Rat) *
              CReal.ofRat (s.vy : Rat) + CReal.ofRat (mat.m22 : Rat) *
                CReal.ofRat (s.vz : Rat)))) := by
      clear huxR huyR huzR hvxR hvyR hvzR hwxR hwyR hwzR hfsR hc00R hc11R hc22R hc01R hc02R hc12R
        hcx hcy hcz hsInv hgInv hDivS hDivG hDotR hDiffX hDiffY hDiffZ hStepInv; grind
    rw [h1, hDotR, hStepInv, ← CReal.mul_assoc]
  · rw [hwxR, hwyR, hwzR]
    have h1 :
        (CReal.ofRat (mat.s : Rat))⁻¹ *
          (CReal.ofRat (mat.m00 : Rat) * (p.1 - CReal.ofRat (s.cx : Rat)) +
            CReal.ofRat (mat.m01 : Rat) * (p.2.1 - CReal.ofRat (s.cy : Rat)) +
              CReal.ofRat (mat.m02 : Rat) * (p.2.2 - CReal.ofRat (s.cz : Rat))) *
          ((CReal.ofRat ((vkaxXformSurfGcd mat s : Int) : Rat))⁻¹ *
            (CReal.ofRat (mat.m00 : Rat) * CReal.ofRat (s.wx : Rat) + CReal.ofRat (mat.m01 : Rat) *
              CReal.ofRat (s.wy : Rat) + CReal.ofRat (mat.m02 : Rat) * CReal.ofRat (s.wz : Rat))) +
        (CReal.ofRat (mat.s : Rat))⁻¹ *
          (CReal.ofRat (mat.m10 : Rat) * (p.1 - CReal.ofRat (s.cx : Rat)) +
            CReal.ofRat (mat.m11 : Rat) * (p.2.1 - CReal.ofRat (s.cy : Rat)) +
              CReal.ofRat (mat.m12 : Rat) * (p.2.2 - CReal.ofRat (s.cz : Rat))) *
          ((CReal.ofRat ((vkaxXformSurfGcd mat s : Int) : Rat))⁻¹ *
            (CReal.ofRat (mat.m10 : Rat) * CReal.ofRat (s.wx : Rat) + CReal.ofRat (mat.m11 : Rat) *
              CReal.ofRat (s.wy : Rat) + CReal.ofRat (mat.m12 : Rat) * CReal.ofRat (s.wz : Rat))) +
        (CReal.ofRat (mat.s : Rat))⁻¹ *
          (CReal.ofRat (mat.m20 : Rat) * (p.1 - CReal.ofRat (s.cx : Rat)) +
            CReal.ofRat (mat.m21 : Rat) * (p.2.1 - CReal.ofRat (s.cy : Rat)) +
              CReal.ofRat (mat.m22 : Rat) * (p.2.2 - CReal.ofRat (s.cz : Rat))) *
          ((CReal.ofRat ((vkaxXformSurfGcd mat s : Int) : Rat))⁻¹ *
            (CReal.ofRat (mat.m20 : Rat) * CReal.ofRat (s.wx : Rat) + CReal.ofRat (mat.m21 : Rat) *
              CReal.ofRat (s.wy : Rat) + CReal.ofRat (mat.m22 : Rat) * CReal.ofRat (s.wz : Rat))) =
        (CReal.ofRat (mat.s : Rat))⁻¹ * (CReal.ofRat ((vkaxXformSurfGcd mat s : Int) : Rat))⁻¹ * (
          (CReal.ofRat (mat.m00 : Rat) * (p.1 - CReal.ofRat (s.cx : Rat)) +
            CReal.ofRat (mat.m01 : Rat) * (p.2.1 - CReal.ofRat (s.cy : Rat)) +
              CReal.ofRat (mat.m02 : Rat) * (p.2.2 - CReal.ofRat (s.cz : Rat))) *
            (CReal.ofRat (mat.m00 : Rat) * CReal.ofRat (s.wx : Rat) + CReal.ofRat (mat.m01 : Rat) *
              CReal.ofRat (s.wy : Rat) + CReal.ofRat (mat.m02 : Rat) * CReal.ofRat (s.wz : Rat)) +
          (CReal.ofRat (mat.m10 : Rat) * (p.1 - CReal.ofRat (s.cx : Rat)) +
            CReal.ofRat (mat.m11 : Rat) * (p.2.1 - CReal.ofRat (s.cy : Rat)) +
              CReal.ofRat (mat.m12 : Rat) * (p.2.2 - CReal.ofRat (s.cz : Rat))) *
            (CReal.ofRat (mat.m10 : Rat) * CReal.ofRat (s.wx : Rat) + CReal.ofRat (mat.m11 : Rat) *
              CReal.ofRat (s.wy : Rat) + CReal.ofRat (mat.m12 : Rat) * CReal.ofRat (s.wz : Rat)) +
          (CReal.ofRat (mat.m20 : Rat) * (p.1 - CReal.ofRat (s.cx : Rat)) +
            CReal.ofRat (mat.m21 : Rat) * (p.2.1 - CReal.ofRat (s.cy : Rat)) +
              CReal.ofRat (mat.m22 : Rat) * (p.2.2 - CReal.ofRat (s.cz : Rat))) *
            (CReal.ofRat (mat.m20 : Rat) * CReal.ofRat (s.wx : Rat) + CReal.ofRat (mat.m21 : Rat) *
              CReal.ofRat (s.wy : Rat) + CReal.ofRat (mat.m22 : Rat) * CReal.ofRat (s.wz : Rat))) :=
                by
      clear huxR huyR huzR hvxR hvyR hvzR hwxR hwyR hwzR hfsR hc00R hc11R hc22R hc01R hc02R hc12R
        hcx hcy hcz hsInv hgInv hDivS hDivG hDotR hDiffX hDiffY hDiffZ hStepInv; grind
    rw [h1, hDotR]; exact hStepInv _ _
  · rw [hfsR, ← CReal.mul_assoc, CReal.mul_comm _ (CReal.ofRat (mat.s : Rat))]

private theorem vkax_torus_scale (L dsR lx ly lz sc r1 r2 c4 : CReal) (hds : dsR * dsR = 1) :
    let rho2' := (L * lx) * (L * lx) + (dsR * L * ly) * (dsR * L * ly)
    let lz2' := (L * lz) * (L * lz)
    let sr1' := (L * sc) * r1; let sr2' := (L * sc) * r2
    let q' := rho2' + lz2' + sr1' * sr1' - sr2' * sr2'
    let rho2 := lx * lx + ly * ly; let lz2 := lz * lz
    let sr1 := sc * r1; let sr2 := sc * r2
    let q := rho2 + lz2 + sr1 * sr1 - sr2 * sr2
    q' * q' - (c4 * (sr1' * sr1')) * rho2' =
    (L * L) * (L * L) * (q * q - (c4 * (sr1 * sr1)) * rho2) := by
  dsimp only
  have hRho : (L * lx) * (L * lx) + (dsR * L * ly) * (dsR * L * ly) =
      (L * L) * (lx * lx + ly * ly) := by grind
  rw [hRho]; clear hRho hds; grind

/-- **Flagship Theorem 1 (`vkax_xform_surf_set3_equivariant`):**
Exact algebraic scaling AND exact `CReal³` sign/half-space equivariance across ALL **5** analytic
surface kinds (`Plane`, `Cylinder`, `Cone`, `Sphere`, `Torus`) and BOTH `det = +1` (rigid) AND
`det = -1` (mirror/reflection)! -/
public theorem vkax_xform_surf_set3_equivariant {mat : VkaxMat3Model} {s : VkabSurfModel}
    (hOk : VkaxXformSurfOk mat s) (inward : Nat) (p : Pt3) :
    (vkabSurfEvalReal (vkaxXformSurf mat s) (vkaxApplyRigidReal mat p) ≤ (0 : CReal) ↔
      vkabSurfEvalReal s p ≤ (0 : CReal)) ∧
    ((0 : CReal) ≤ vkabSurfEvalReal (vkaxXformSurf mat s) (vkaxApplyRigidReal mat p) ↔
      (0 : CReal) ≤ vkabSurfEvalReal s p) ∧
    (vkabSurfHalfSet3 (vkaxXformSurf mat s) inward (vkaxApplyRigidReal mat p) ↔
      vkabSurfHalfSet3 s inward p) := by
  have ⟨hlx, hly, hlz, hfs, hlam⟩ := vkax_xform_surf_local_real hOk p
  have ⟨hds, _⟩ := vkax_rigid_mat_det_sign hOk.1
  let out := vkaxXformSurf mat s
  let lam : CReal := CReal.ofRat (mat.s : Rat) *
    (CReal.ofRat ((vkaxXformSurfGcd mat s : Int) : Rat))⁻¹
  have hdsSq : CReal.ofRat (vkaxMatDetSign mat : Rat) *
      CReal.ofRat (vkaxMatDetSign mat : Rat) = (1 : CReal) := by
    rcases hds with h1 | h1 <;> rw [h1]
    · exact CReal.mul_one _
    · rw [← vkax_ofI_mul]; rfl
  have hkind : out.kind = s.kind := rfl
  have hr1 : out.r1 = s.r1 := rfl
  have hr2 : out.r2 = s.r2 := rfl
  have hScale : ∃ c : CReal, (0 : CReal) < c ∧
      vkabSurfEvalReal out (vkaxApplyRigidReal mat p) = c * vkabSurfEvalReal s p := by
    unfold vkabSurfEvalReal
    rw [hkind, hr1, hr2]
    dsimp only [out, lam] at hkind hr1 hr2 hlx hly hlz hfs hlam ⊢
    rw [hlx, hly, hlz, hfs]
    split
    · exact ⟨lam, hlam, rfl⟩
    · split
      · exact ⟨lam * lam, vkax_mul_pos hlam hlam,
        by dsimp only [lam]; clear hlx hly hlz hfs hlam hds; grind⟩
      · split
        · exact ⟨lam * lam, vkax_mul_pos hlam hlam,
          by dsimp only [lam]; clear hlx hly hlz hfs hlam hds; grind⟩
        · split
          · exact ⟨lam * lam, vkax_mul_pos hlam hlam,
            by dsimp only [lam]; clear hlx hly hlz hfs hlam hds; grind⟩
          · refine ⟨(lam * lam) * (lam * lam),
              vkax_mul_pos (vkax_mul_pos hlam hlam) (vkax_mul_pos hlam hlam), ?_⟩
            exact vkax_torus_scale _ _ _ _ _ _ _ _ _ hdsSq
  obtain ⟨c, hcPos, hEq⟩ := hScale
  have hLe0 : vkabSurfEvalReal out (vkaxApplyRigidReal mat p) ≤ 0 ↔ vkabSurfEvalReal s p ≤ 0 := by
    rw [hEq]; exact vkax_mul_le_zero_iff hcPos
  have hGe0 : 0 ≤ vkabSurfEvalReal out (vkaxApplyRigidReal mat p) ↔ 0 ≤ vkabSurfEvalReal s p := by
    rw [hEq]; exact vkax_zero_le_mul_iff hcPos
  refine ⟨hLe0, hGe0, ?_⟩
  unfold vkabSurfHalfSet3
  split
  · exact hLe0
  · exact hGe0

/-! ## 4. Flagship Theorem 2: CSG DAG Validity & Exact `CReal³` Equivariance -/

private theorem vkax_xformCsgNode_meta (mat : VkaxMat3Model) (surfs : List VkabSurfModel)
    (nd : VkabCsgNodeModel) :
    (vkaxXformCsgNode mat surfs nd).op = nd.op ∧
    (vkaxXformCsgNode mat surfs nd).leftIdx = nd.leftIdx ∧
    (vkaxXformCsgNode mat surfs nd).rightIdx = nd.rightIdx ∧
    (vkaxXformCsgNode mat surfs nd).hasSlab = nd.hasSlab := by
  unfold vkaxXformCsgNode
  split
  · dsimp only; split <;> exact ⟨rfl, rfl, rfl, rfl⟩
  · exact ⟨rfl, rfl, rfl, rfl⟩

/-- `vkaxXformCsg` preserves `VkabSolidDescValid`. -/
public theorem vkax_xform_csg_valid {mat : VkaxMat3Model} {sol : VkabSolidDescModel}
    {sCap nCap : Nat} (hOk : VkaxXformCsgOk mat sol sCap nCap) :
    VkabSolidDescValid (vkaxXformCsg mat sol) := by
  rcases hOk with ⟨_, hns0, hnsM, hnn0, hnnM, _, _, hSurfs, hNodes⟩
  refine ⟨by simpa [vkaxXformCsg] using hns0, by simpa [vkaxXformCsg] using hnsM,
          by simpa [vkaxXformCsg] using hnn0, by simpa [vkaxXformCsg] using hnnM, ?_⟩
  intro i hi
  have hi' : i < sol.nodes.length := by simpa [vkaxXformCsg] using hi
  have ⟨hndV, hndSl⟩ := hNodes i hi'
  let nd := sol.nodes[i]'hi'
  have hGet : (vkaxXformCsg mat sol).nodes[i]'hi = vkaxXformCsgNode mat sol.surfs nd := by
    simp [vkaxXformCsg, nd]
  rw [hGet]
  have ⟨hOpEq, hLiEq, hRiEq, hHsEq⟩ := vkax_xformCsgNode_meta mat sol.surfs nd
  have hNodeOk : VkabCsgNodeValid sol.surfs.length i (vkaxXformCsgNode mat sol.surfs nd) := by
    by_cases hLS : nd.op = vkabCsgLeaf ∧ nd.hasSlab = 1
    · unfold VkabCsgNodeValid at hndV ⊢
      rw [ite_eq_left hLS.1] at hndV
      rw [hOpEq, ite_eq_left hLS.1, hLiEq, hRiEq, hHsEq]
      rcases hndV with ⟨hli, hri, hhsl, hslB⟩
      have ⟨hloI, hhiI, hlt⟩ := hslB hLS.2
      refine ⟨hli, hri, hhsl, fun _ => ?_⟩
      unfold vkaxXformCsgNode
      rw [ite_eq_left hLS]; dsimp only
      split
      · exact ⟨hloI, hhiI, hlt⟩
      · rename_i hne
        have ⟨hloSl, hhiSl, hloD, hhiD⟩ := hndSl hLS.1 hLS.2 hne
        have hSurfI : VkaxXformSurfOk mat (sol.surfs.getD nd.leftIdx default) := by
          have hE : sol.surfs.getD nd.leftIdx default = sol.surfs[nd.leftIdx]'hli := by
            dsimp only [nd]
            rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hli]; rfl
          rw [hE]; exact hSurfs _ hli
        rcases hSurfI with ⟨_, hSvIn, _, _, _, _, _, _, hfsOutPos, hfsOutLe⟩
        have hfsInPos : 0 < (sol.surfs.getD nd.leftIdx default).frameScale := hSvIn.2.2.1
        refine ⟨?_, ?_, ?_⟩
        · have hAbs := vkax_sdiv_pos_abs_le
            (v := nd.zLo *
              (vkaxXformSurf mat (sol.surfs.getD nd.leftIdx default)).frameScale) hfsInPos
          have hB1 : nd.zLo.natAbs ≤ vkaxSlabBound.toNat := by
            have : -vkaxSlabBound ≤ nd.zLo ∧ nd.zLo ≤ vkaxSlabBound := hloSl; omega
          have hProd : (nd.zLo *
            (vkaxXformSurf mat (sol.surfs.getD nd.leftIdx default)).frameScale).natAbs ≤
              vkaxSlabBound.toNat * 1024 := by
            rw [Int.natAbs_mul, Int.natAbs_natCast]; exact Nat.mul_le_mul hB1 hfsOutLe
          dsimp only [vkabInI64, vkaxSlabBound] at hProd ⊢; omega
        · have hAbs := vkax_sdiv_pos_abs_le
            (v := nd.zHi *
              (vkaxXformSurf mat (sol.surfs.getD nd.leftIdx default)).frameScale) hfsInPos
          have hB1 : nd.zHi.natAbs ≤ vkaxSlabBound.toNat := by
            have : -vkaxSlabBound ≤ nd.zHi ∧ nd.zHi ≤ vkaxSlabBound := hhiSl; omega
          have hProd : (nd.zHi *
            (vkaxXformSurf mat (sol.surfs.getD nd.leftIdx default)).frameScale).natAbs ≤
              vkaxSlabBound.toNat * 1024 := by
            rw [Int.natAbs_mul, Int.natAbs_natCast]; exact Nat.mul_le_mul hB1 hfsOutLe
          dsimp only [vkabInI64, vkaxSlabBound] at hProd ⊢; omega
        · have h1 := vkax_sdiv_pos_exact hloD
          have h2 := vkax_sdiv_pos_exact hhiD
          have hOutPos : 1 ≤ (vkaxXformSurf mat (sol.surfs.getD nd.leftIdx default)).frameScale :=
            hfsOutPos
          have hZlt : nd.zLo < nd.zHi := hlt
          have hDiff : 0 < (nd.zHi - nd.zLo) *
              ((vkaxXformSurf mat (sol.surfs.getD nd.leftIdx default)).frameScale : Int) :=
            Int.mul_pos (by omega) (by omega)
          have hMulLt : vkaxSDivPos (nd.zLo *
            (vkaxXformSurf mat (sol.surfs.getD nd.leftIdx default)).frameScale)
              (sol.surfs.getD nd.leftIdx default).frameScale *
              ((sol.surfs.getD nd.leftIdx default).frameScale : Int) <
              vkaxSDivPos (nd.zHi *
                (vkaxXformSurf mat (sol.surfs.getD nd.leftIdx default)).frameScale)
              (sol.surfs.getD nd.leftIdx default).frameScale *
              ((sol.surfs.getD nd.leftIdx default).frameScale : Int) := by
            rw [h1, h2]; clear h1 h2; grind
          exact Int.lt_of_mul_lt_mul_right hMulLt (Int.natCast_nonneg _)
    · have hEq : vkaxXformCsgNode mat sol.surfs nd = nd := by
        unfold vkaxXformCsgNode; rw [ite_eq_right hLS]
      rw [hEq]; exact hndV
  refine ⟨by simpa [vkaxXformCsg] using hNodeOk, ?_⟩
  intro hLeaf
  rw [hOpEq] at hLeaf
  rw [hLiEq]
  unfold VkabCsgNodeValid at hndV; rw [ite_eq_left hLeaf] at hndV
  have hli : nd.leftIdx < sol.surfs.length := hndV.1
  have hGetS : (vkaxXformCsg mat sol).surfs.getD nd.leftIdx default =
      vkaxXformSurf mat (sol.surfs[nd.leftIdx]'hli) := by
    simp [vkaxXformCsg, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hli]
  rw [hGetS]
  exact vkax_xform_surf_valid (hSurfs nd.leftIdx hli)

/-- Bottom-up prefix invariance for `vkabSolidRawSet3Aux` under `vkaxApplyRigidReal`. -/
private theorem vkax_xform_csg_raw_aux {mat : VkaxMat3Model} {sol : VkabSolidDescModel}
    {sCap nCap : Nat} (hOk : VkaxXformCsgOk mat sol sCap nCap) :
    ∀ (k : Nat), k ≤ sol.nodes.length →
      let r1 := vkabSolidRawSet3Aux (vkaxXformCsg mat sol).surfs
        ((vkaxXformCsg mat sol).nodes.take k) []
      let r0 := vkabSolidRawSet3Aux sol.surfs (sol.nodes.take k) []
      r1.length = k ∧ r0.length = k ∧
      ∀ j, j < k → ∀ p : Pt3,
        r1.getD j (fun _ => False) (vkaxApplyRigidReal mat p) ↔
        r0.getD j (fun _ => False) p := by
  have hAuxAppend : ∀ (surfs : List VkabSurfModel) (nds : List VkabCsgNodeModel)
      (nd : VkabCsgNodeModel) (acc : List Set3),
      vkabSolidRawSet3Aux surfs (nds ++ [nd]) acc =
      vkabSolidRawSet3Aux surfs [nd] (vkabSolidRawSet3Aux surfs nds acc) := by
    intro surfs nds
    induction nds with
    | nil => intro _ _; rfl
    | cons x xs ih => intro nd acc; simp only [List.cons_append, vkabSolidRawSet3Aux, ih]
  intro k
  induction k with
  | zero => intro _; simp [vkabSolidRawSet3Aux]
  | succ k ih =>
      intro hk
      have hkLt : k < sol.nodes.length := by omega
      have ⟨hL1, hL0, hPrev⟩ := ih (by omega)
      have hTake0 : sol.nodes.take (k + 1) = sol.nodes.take k ++ [sol.nodes[k]'hkLt] :=
        List.take_succ_eq_append_getElem hkLt
      have hkLt1 : k < (vkaxXformCsg mat sol).nodes.length := by simpa [vkaxXformCsg] using hkLt
      have hTake1 : (vkaxXformCsg mat sol).nodes.take (k + 1) =
          (vkaxXformCsg mat sol).nodes.take k ++ [(vkaxXformCsg mat sol).nodes[k]'hkLt1] :=
        List.take_succ_eq_append_getElem hkLt1
      let acc0 := vkabSolidRawSet3Aux sol.surfs (sol.nodes.take k) []
      let acc1 := vkabSolidRawSet3Aux (vkaxXformCsg mat sol).surfs
        ((vkaxXformCsg mat sol).nodes.take k) []
      rw [hTake1, hTake0, hAuxAppend, hAuxAppend]
      dsimp only [vkabSolidRawSet3Aux]
      have hLen1 : ∀ x : Set3, (acc1 ++ [x]).length = k + 1 := fun _ => by simp [acc1, hL1]
      have hLen0 : ∀ x : Set3, (acc0 ++ [x]).length = k + 1 := fun _ => by simp [acc0, hL0]
      refine ⟨hLen1 _, hLen0 _, fun j hj p => ?_⟩
      by_cases hjk : j < k
      · have h1 : ∀ x : Set3, (acc1 ++ [x]).getD j (fun _ => False) = acc1.getD j (fun _ =>
        False) :=
          fun _ => by
            have hj1 : j < acc1.length := by dsimp only [acc1]; omega
            simp [List.getD_eq_getElem?_getD, List.getElem?_append_left hj1]
        have h0 : ∀ x : Set3, (acc0 ++ [x]).getD j (fun _ => False) = acc0.getD j (fun _ =>
          False) :=
          fun _ => by
            have hj0 : j < acc0.length := by dsimp only [acc0]; omega
            simp [List.getD_eq_getElem?_getD, List.getElem?_append_left hj0]
        rw [h1, h0]; exact hPrev j hjk p
      · have hjeq : j = k := by omega
        subst j
        have h1 : ∀ x : Set3, (acc1 ++ [x]).getD k (fun _ => False) = x := fun x => by
          simp [List.getD_eq_getElem?_getD, acc1, hL1]
        have h0 : ∀ x : Set3, (acc0 ++ [x]).getD k (fun _ => False) = x := fun x => by
          simp [List.getD_eq_getElem?_getD, acc0, hL0]
        rw [h1, h0]
        let nd := sol.nodes[k]'hkLt
        have hNd1 : (vkaxXformCsg mat sol).nodes[k]'hkLt1 = vkaxXformCsgNode mat sol.surfs nd := by
          simp [vkaxXformCsg, nd]
        rw [hNd1]
        have ⟨hndV, hndSl⟩ := hOk.2.2.2.2.2.2.2.2 k hkLt
        have ⟨hOpEq, hLiEq, hRiEq, hHsEq⟩ := vkax_xformCsgNode_meta mat sol.surfs nd
        rw [hOpEq, hLiEq, hRiEq, hHsEq]
        split
        · rename_i hLeaf
          unfold VkabCsgNodeValid at hndV; rw [ite_eq_left hLeaf] at hndV
          have hli : nd.leftIdx < sol.surfs.length := hndV.1
          have hS0 : sol.surfs.getD nd.leftIdx default = sol.surfs[nd.leftIdx]'hli := by
            simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hli]
          have hS1 : (vkaxXformCsg mat sol).surfs.getD nd.leftIdx default =
              vkaxXformSurf mat (sol.surfs[nd.leftIdx]'hli) := by
            simp [vkaxXformCsg, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hli]
          rw [hS1, hS0]
          have hSOk := hOk.2.2.2.2.2.2.2.1 nd.leftIdx hli
          have hBase := (vkax_xform_surf_set3_equivariant hSOk nd.rightIdx p).2.2
          split
          · exact hBase
          · rename_i hHasSlab
            have hSlab1 : nd.hasSlab = 1 := by
              have hle : nd.hasSlab ≤ 1 := hndV.2.2.1
              have hne : nd.hasSlab ≠ 0 := hHasSlab
              omega
            have ⟨_, _, hlz, hfs, hlam⟩ := vkax_xform_surf_local_real hSOk p
            let sIn := sol.surfs[nd.leftIdx]'hli
            let sOut := vkaxXformSurf mat sIn
            let ofI := fun (v : Int) => CReal.ofRat (v : Rat)
            let lam : CReal := ofI mat.s * (ofI (vkaxXformSurfGcd mat sIn : Int))⁻¹
            have hfsPos : (0 : CReal) < ofI (sIn.frameScale : Int) :=
              vkax_ofI_pos (by have : 1 ≤ sIn.frameScale := hSOk.2.1.2.2.1; omega)
            have hfsInv : (ofI (sIn.frameScale : Int))⁻¹ * ofI (sIn.frameScale : Int) = 1 := by
              rw [CReal.mul_comm]; exact CReal.mul_inv_cancel (fun h => hfsPos.2 h.symm)
            have hfs' : ofI (sOut.frameScale : Int) = lam * ofI (sIn.frameScale : Int) := hfs
            have hScaleZ : ∀ (z : Int),
                (sIn.frameScale ≠ sOut.frameScale →
                  ((z * (sOut.frameScale : Int)).natAbs / sIn.frameScale) * sIn.frameScale =
                  (z * (sOut.frameScale : Int)).natAbs) →
                ofI (if sIn.frameScale = sOut.frameScale then z
                     else vkaxSDivPos (z * (sOut.frameScale : Int)) sIn.frameScale) =
                lam * ofI z := fun z hdiv => by
              split
              · rename_i hfsEq
                have hlam1 : lam = 1 := by
                  have h1 : ofI (sIn.frameScale : Int) = lam * ofI (sIn.frameScale : Int) := by
                    simpa only [hfsEq] using hfs'
                  calc lam = lam * (ofI (sIn.frameScale : Int) * (ofI (sIn.frameScale : Int))⁻¹) :=
                    by
                        rw [CReal.mul_comm _ (ofI (sIn.frameScale : Int))⁻¹, hfsInv, CReal.mul_one]
                    _ = (lam * ofI (sIn.frameScale : Int)) * (ofI (sIn.frameScale : Int))⁻¹ := by
                        rw [← CReal.mul_assoc]
                    _ = ofI (sIn.frameScale : Int) * (ofI (sIn.frameScale : Int))⁻¹ := by rw [← h1]
                    _ = 1 := by rw [CReal.mul_comm, hfsInv]
                rw [hlam1, CReal.one_mul]
              · rename_i hfsNe
                have h1 := vkax_sdiv_pos_exact (hdiv hfsNe)
                have h2 : ofI (vkaxSDivPos (z * (sOut.frameScale : Int)) sIn.frameScale) *
                    ofI (sIn.frameScale : Int) = ofI z * ofI (sOut.frameScale : Int) := by
                  simpa only [ofI, vkax_ofI_mul] using congrArg ofI h1
                rw [hfs'] at h2
                calc ofI (vkaxSDivPos (z * (sOut.frameScale : Int)) sIn.frameScale)
                    = ofI (vkaxSDivPos (z * (sOut.frameScale : Int)) sIn.frameScale) *
                        (ofI (sIn.frameScale : Int) * (ofI (sIn.frameScale : Int))⁻¹) := by
                        rw [CReal.mul_comm _ (ofI (sIn.frameScale : Int))⁻¹, hfsInv, CReal.mul_one]
                  _ = (ofI (vkaxSDivPos (z * (sOut.frameScale : Int)) sIn.frameScale) *
                        ofI (sIn.frameScale : Int)) * (ofI (sIn.frameScale : Int))⁻¹ := by
                        rw [CReal.mul_assoc]
                  _ = (ofI z * (lam * ofI (sIn.frameScale : Int))) *
                        (ofI (sIn.frameScale : Int))⁻¹ := by rw [h2]
                  _ = (lam * ofI z) * (ofI (sIn.frameScale : Int) *
                        (ofI (sIn.frameScale : Int))⁻¹) := by
                        clear h1 h2 hfs hfs' hlz hfsInv; grind
                  _ = lam * ofI z := by
                        rw [CReal.mul_comm _ (ofI (sIn.frameScale : Int))⁻¹, hfsInv, CReal.mul_one]
            have hZloEq : ofI (vkaxXformCsgNode mat sol.surfs nd).zLo = lam * ofI nd.zLo := by
              have hEq : (vkaxXformCsgNode mat sol.surfs nd).zLo =
                  if sIn.frameScale = sOut.frameScale then nd.zLo
                  else vkaxSDivPos (nd.zLo * (sOut.frameScale : Int)) sIn.frameScale := by
                unfold vkaxXformCsgNode; rw [ite_eq_left ⟨hLeaf, hSlab1⟩, hS0]
                dsimp only [sIn, sOut]; split <;> rfl
              rw [hEq]
              exact hScaleZ nd.zLo (fun hne => by
                have hSl := hndSl hLeaf hSlab1 (by rwa [hS0])
                rw [hS0] at hSl; exact hSl.2.2.1)
            have hZhiEq : ofI (vkaxXformCsgNode mat sol.surfs nd).zHi = lam * ofI nd.zHi := by
              have hEq : (vkaxXformCsgNode mat sol.surfs nd).zHi =
                  if sIn.frameScale = sOut.frameScale then nd.zHi
                  else vkaxSDivPos (nd.zHi * (sOut.frameScale : Int)) sIn.frameScale := by
                unfold vkaxXformCsgNode; rw [ite_eq_left ⟨hLeaf, hSlab1⟩, hS0]
                dsimp only [sIn, sOut]; split <;> rfl
              rw [hEq]
              exact hScaleZ nd.zHi (fun hne => by
                have hSl := hndSl hLeaf hSlab1 (by rwa [hS0])
                rw [hS0] at hSl; exact hSl.2.2.2)
            dsimp only
            dsimp only [ofI, lam, sIn, sOut] at hlz hZloEq hZhiEq hlam
            rw [hlz, hZloEq, hZhiEq, vkax_mul_le_mul_left_iff hlam,
                vkax_mul_le_mul_left_iff hlam]
            exact and_congr hBase Iff.rfl
        · rename_i hNotLeaf
          unfold VkabCsgNodeValid at hndV; rw [ite_eq_right hNotLeaf] at hndV
          split
          · rename_i hUn
            rw [ite_eq_left (Or.inl hUn)] at hndV
            exact or_congr (hPrev nd.leftIdx hndV.1 p) (hPrev nd.rightIdx hndV.2 p)
          · rename_i hNotUn
            split
            · rename_i hIn
              rw [ite_eq_left (Or.inr (Or.inl hIn))] at hndV
              exact and_congr (hPrev nd.leftIdx hndV.1 p) (hPrev nd.rightIdx hndV.2 p)
            · rename_i hNotIn
              split
              · rename_i hDf
                rw [ite_eq_left (Or.inr (Or.inr hDf))] at hndV
                exact and_congr (hPrev nd.leftIdx hndV.1 p) (not_congr (hPrev nd.rightIdx hndV.2 p))
              · rename_i hNotDf
                rw [ite_eq_right (fun h => by rcases h with h | h | h <;> contradiction)] at hndV
                split at hndV
                · exact not_congr (hPrev nd.leftIdx hndV p)
                · exact False.elim hndV

/-- **Flagship Theorem 2 (`vkax_xform_csg_set3_equivariant`):**
Structural induction over arbitrary bottom-up CSG DAGs proving exact Requicha `Set3` equivariance
for BOTH proper rotations/translations (`det = +1`) AND mirror reflections (`det = -1`)! -/
public theorem vkax_xform_csg_set3_equivariant {mat : VkaxMat3Model} {sol : VkabSolidDescModel}
    {sCap nCap : Nat} (hOk : VkaxXformCsgOk mat sol sCap nCap) (p : Pt3) :
    vkabSolidSet3 (vkaxXformCsg mat sol) (vkaxApplyRigidReal mat p) ↔ vkabSolidSet3 sol p := by
  have ⟨_, _, hRaw⟩ := vkax_xform_csg_raw_aux hOk sol.nodes.length (Nat.le_refl _)
  have hTake0 : sol.nodes.take sol.nodes.length = sol.nodes := List.take_length
  have hTake1 : (vkaxXformCsg mat sol).nodes.take sol.nodes.length =
      (vkaxXformCsg mat sol).nodes := by
    have : sol.nodes.length = (vkaxXformCsg mat sol).nodes.length := by simp [vkaxXformCsg]
    rw [this]; exact List.take_length
  rw [hTake0, hTake1] at hRaw
  have hRoot : sol.nodes.length - 1 < sol.nodes.length := by have := hOk.2.2.2.1; omega
  have hLenEq : (vkaxXformCsg mat sol).nodes.length = sol.nodes.length := by simp [vkaxXformCsg]
  unfold vkabSolidSet3
  rw [hLenEq]
  exact vkax_applyRigidReal_regularize_iff hOk.1 (fun q => hRaw (sol.nodes.length - 1) hRoot q) p

/-! ## 5. Flagship Theorem 3: Shell Watertightness, `StepV3` Loops, Pcurves & Cones (`det = ±1`) -/

private theorem vkax_walkHeNext_add (hes : List VkabStepHeModel) (start : Nat) :
    ∀ a b,
      vkabWalkHeNext hes start (a + b) = vkabWalkHeNext hes (vkabWalkHeNext hes start a) b := by
  intro a b
  induction b with
  | zero => rfl
  | succ b ih => rw [Nat.add_succ]; dsimp only [vkabWalkHeNext]; rw [ih]

private theorem vkax_walkHeNext_mod {hes : List VkabStepHeModel} {start len : Nat}
    (hClose : vkabWalkHeNext hes start len = start) :
    ∀ k, vkabWalkHeNext hes start (k % len) = vkabWalkHeNext hes start k := by
  intro k
  have hDiv : ∀ q r, vkabWalkHeNext hes start (len * q + r) = vkabWalkHeNext hes start r := by
    intro q
    induction q with
    | zero => intro r; simp
    | succ q ih =>
        intro r
        rw [Nat.mul_succ, Nat.add_assoc, Nat.add_comm len r, ← Nat.add_assoc,
            vkax_walkHeNext_add, ih, ← vkax_walkHeNext_add, Nat.add_comm r len,
            vkax_walkHeNext_add, hClose]
  calc vkabWalkHeNext hes start (k % len)
      = vkabWalkHeNext hes start (len * (k / len) + k % len) := (hDiv _ _).symm
    _ = vkabWalkHeNext hes start k := by rw [Nat.div_add_mod]

private theorem vkax_nodup_len_le {α : Type} [DecidableEq α] {l1 l2 : List α}
    (hnd : l1.Nodup) (hsub : ∀ x ∈ l1, x ∈ l2) : l1.length ≤ l2.length := by
  induction l1 generalizing l2 with
  | nil => simp
  | cons a tl ih =>
      have ⟨hna, hntl⟩ := List.nodup_cons.mp hnd
      have ha2 : a ∈ l2 := hsub a (by simp)
      have h1 := ih hntl (l2 := l2.erase a) fun x hx =>
        (List.mem_erase_of_ne (fun (h : x = a) => hna (h ▸ hx))).mpr (hsub x (by simp [hx]))
      have h2 := List.length_erase_of_mem ha2
      have hPos : 0 < l2.length := List.length_pos_of_mem ha2
      simp only [List.length_cons]; omega

private theorem vkax_nodup_map_inj' {α β : Type} {f : α → β} {l : List α}
    (hnd : l.Nodup) (hinj : ∀ a ∈ l, ∀ b ∈ l, f a = f b → a = b) : (l.map f).Nodup := by
  induction l with
  | nil => simp
  | cons x xs ih =>
      have ⟨hx, hxs⟩ := List.nodup_cons.mp hnd
      rw [List.map_cons, List.nodup_cons]
      refine ⟨fun hm => ?_, ih hxs fun a ha b hb heq =>
        hinj a (List.mem_cons_of_mem x ha) b (List.mem_cons_of_mem x hb) heq⟩
      obtain ⟨y, hy, hfy⟩ := List.mem_map.mp hm
      have : y = x := hinj y (List.mem_cons_of_mem x hy) x List.mem_cons_self hfy
      exact hx (this ▸ hy)

private theorem vkax_nodup_range_cover {st c : Nat} {f : Nat → Nat}
    (hBnd : ∀ k, k < c → st ≤ f k ∧ f k < st + c)
    (hInj : ∀ a b, a < c → b < c → f a = f b → a = b) :
    ∀ h, st ≤ h → h < st + c → ∃ k, k < c ∧ f k = h := by
  intro h hlo hhi
  apply Classical.byContradiction
  intro hNot
  let L := (List.range c).map f
  let R := (List.range c).map (st + ·)
  have hnd : L.Nodup :=
    vkax_nodup_map_inj' List.nodup_range fun a ha b hb heq =>
      hInj a b (List.mem_range.mp ha) (List.mem_range.mp hb) heq
  have hhInR : h ∈ R := by
    simp only [R, List.mem_map, List.mem_range]
    exact ⟨h - st, by omega, by omega⟩
  have hSub : ∀ x ∈ L, x ∈ R.erase h := by
    intro x hx
    simp only [L, List.mem_map, List.mem_range] at hx
    obtain ⟨k, hk, rfl⟩ := hx
    refine (List.mem_erase_of_ne fun heq => hNot ⟨k, hk, heq⟩).mpr ?_
    simp only [R, List.mem_map, List.mem_range]
    have ⟨h1, h2⟩ := hBnd k hk
    exact ⟨f k - st, by omega, by omega⟩
  have hLe := vkax_nodup_len_le hnd hSub
  have hEr := List.length_erase_of_mem hhInR
  have hRLen : R.length = c := by simp [R]
  have hLLen : L.length = c := by simp [L]
  omega

private theorem vkax_foldl_add_shift {α : Type} (f : α → Nat) :
    ∀ (xs : List α) (a : Nat), xs.foldl (fun s x => s + f x) a =
      a + xs.foldl (fun s x => s + f x) 0 := by
  intro xs
  induction xs with
  | nil => intro a; simp
  | cons x xs ih =>
      intro a; simp only [List.foldl_cons, Nat.zero_add]
      rw [ih (a + f x), ih (f x)]; omega

private theorem vkax_loops_cover_idx :
    ∀ (lps : List VkabStepLoopModel) (h : Nat),
      h < lps.foldl (fun a x => a + x.heCnt) 0 →
      ∃ (li : Nat) (hli : li < lps.length),
        let st := (lps.take li).foldl (fun a x => a + x.heCnt) 0
        st ≤ h ∧ h < st + (lps[li]'hli).heCnt := by
  intro lps
  induction lps with
  | nil => intro h hh; simp at hh
  | cons lp tl ih =>
      intro h hh
      simp only [List.foldl_cons, Nat.zero_add] at hh
      rw [vkax_foldl_add_shift (fun x : VkabStepLoopModel => x.heCnt)] at hh
      by_cases hIn : h < lp.heCnt
      · exact ⟨0, Nat.succ_pos _, by simp, by simpa using hIn⟩
      · obtain ⟨li, hli, h1, h2⟩ := ih (h - lp.heCnt) (by omega)
        refine ⟨li + 1, Nat.succ_lt_succ hli, ?_, ?_⟩
        · simp only [List.take_succ_cons, List.foldl_cons, Nat.zero_add]
          rw [vkax_foldl_add_shift (fun x : VkabStepLoopModel => x.heCnt)]; omega
        · simp only [List.take_succ_cons, List.foldl_cons, Nat.zero_add, List.getElem_cons_succ]
          rw [vkax_foldl_add_shift (fun x : VkabStepLoopModel => x.heCnt)]; omega

/-- Every half-edge `h < sh.hes.length` of a `VkabShellLoopsOk` shell has an exact in-bounds
mirror involution `π(h) = st + (st + cnt - 1 - h)` inside its loop slice. -/
private theorem vkax_mirror_he_involution {sh : VkabShellModel} (hL : VkabShellLoopsOk sh) :
    (∀ (li : Nat) (hli : li < sh.loops.length) (h : Nat),
      let lp := sh.loops[li]'hli
      lp.heStart ≤ h → h < lp.heStart + lp.heCnt →
        (∃ k, k < lp.heCnt ∧ vkabWalkHeNext sh.hes lp.heStart k = h) ∧
        (sh.hes.getD h default).loopId = li ∧
        vkaxMirrorHeIdx? sh h = some (lp.heStart + (lp.heStart + lp.heCnt - 1 - h))) ∧
    (∀ h, h < sh.hes.length →
      ∃ p, vkaxMirrorHeIdx? sh h = some p ∧ p < sh.hes.length ∧
        vkaxMirrorHeIdx? sh p = some h) := by
  rcases hL with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hHL,
    _, _, hLL, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hSumLH, _, _, _, hLps⟩
  have hInLoop : ∀ (li : Nat) (hli : li < sh.loops.length) (h : Nat),
      let lp := sh.loops[li]'hli
      lp.heStart ≤ h → h < lp.heStart + lp.heCnt →
        (∃ k, k < lp.heCnt ∧ vkabWalkHeNext sh.hes lp.heStart k = h) ∧
        (sh.hes.getD h default).loopId = li ∧
        vkaxMirrorHeIdx? sh h = some (lp.heStart + (lp.heStart + lp.heCnt - 1 - h)) := by
    intro li hli h lp hlo hhi
    dsimp only [lp] at hlo hhi ⊢
    rcases hLps li hli with ⟨b1, _, b3, _, b5, hStep⟩
    have hInjLt : ∀ a b, a < b → b < (sh.loops[li]'hli).heCnt →
        vkabWalkHeNext sh.hes (sh.loops[li]'hli).heStart a =
        vkabWalkHeNext sh.hes (sh.loops[li]'hli).heStart b → False := fun a b hlt hb heq => by
      have h1 := congrArg (fun x => vkabWalkHeNext sh.hes x ((sh.loops[li]'hli).heCnt - b)) heq
      rw [← vkax_walkHeNext_add, ← vkax_walkHeNext_add,
          Nat.add_sub_cancel' (Nat.le_of_lt hb), b5] at h1
      have hDiff : 0 < a + ((sh.loops[li]'hli).heCnt - b) ∧
          a + ((sh.loops[li]'hli).heCnt - b) < (sh.loops[li]'hli).heCnt := by omega
      exact absurd h1 ((hStep _ hDiff.2).2.2.1 hDiff.1)
    have hInj : ∀ a b, a < (sh.loops[li]'hli).heCnt → b < (sh.loops[li]'hli).heCnt →
        vkabWalkHeNext sh.hes (sh.loops[li]'hli).heStart a =
        vkabWalkHeNext sh.hes (sh.loops[li]'hli).heStart b → a = b := fun a b ha hb heq => by
      by_cases hab : a = b
      · exact hab
      · by_cases hlt : a < b
        · exact False.elim (hInjLt a b hlt hb heq)
        · exact False.elim (hInjLt b a (by omega) ha heq.symm)
    have ⟨k, hk, hWk⟩ := vkax_nodup_range_cover (fun k hk => ⟨(hStep k hk).1, (hStep k hk).2.1⟩)
      hInj h hlo hhi
    have hLid : (sh.hes.getD h default).loopId = li := by
      rw [← hWk]; exact (hStep k hk).2.2.2.2.2.1
    have hGetLp : sh.loops.getD li default = sh.loops[li]'hli := by
      simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hli]
    have hMir : vkaxMirrorHeIdx? sh h =
        some ((sh.loops[li]'hli).heStart +
          ((sh.loops[li]'hli).heStart + (sh.loops[li]'hli).heCnt - 1 - h)) := by
      unfold vkaxMirrorHeIdx?; dsimp only
      have hhLt : h < sh.hdr.nHes := by omega
      have hliLt : li < sh.hdr.nLoops := by omega
      rw [ite_eq_left hhLt, hLid, ite_eq_left hliLt, hGetLp]
      rw [ite_eq_left ⟨b1, by omega, by omega, hlo, hhi⟩]
    exact ⟨⟨k, hk, hWk⟩, hLid, hMir⟩
  refine ⟨hInLoop, fun h hh => ?_⟩
  obtain ⟨li, hli, hlo, hhi⟩ := vkax_loops_cover_idx sh.loops h (by omega)
  have hStEq : (sh.loops[li]'hli).heStart = (sh.loops.take li).foldl (fun a x => a + x.heCnt) 0 :=
    (hLps li hli).2.1
  rw [← hStEq] at hlo hhi
  have ⟨_, _, hM1⟩ := hInLoop li hli h hlo hhi
  let p := (sh.loops[li]'hli).heStart +
    ((sh.loops[li]'hli).heStart + (sh.loops[li]'hli).heCnt - 1 - h)
  have hpLo : (sh.loops[li]'hli).heStart ≤ p := by dsimp only [p]; omega
  have hpHi : p < (sh.loops[li]'hli).heStart + (sh.loops[li]'hli).heCnt := by dsimp only [p]; omega
  have ⟨_, _, hM2⟩ := hInLoop li hli p hpLo hpHi
  have hb3 : (sh.loops[li]'hli).heStart + (sh.loops[li]'hli).heCnt ≤ sh.hdr.nHes :=
    (hLps li hli).2.2.1
  have hBack : (sh.loops[li]'hli).heStart +
      ((sh.loops[li]'hli).heStart + (sh.loops[li]'hli).heCnt - 1 - p) = h := by
    dsimp only [p]; omega
  rw [hBack] at hM2
  exact ⟨p, hM1, by omega, hM2⟩

/-- **Flagship Theorem 3 (`vkax_xform_shell_preserves_watertight_and_cones`):**
Applying ANY valid orthogonal rigid/mirror transform (`det = +1` OR `det = -1`) to a watertight
`VkabShellModel` preserves BOTH `VkabShellWatertight` AND `VkabShellConesOk`! Under mirror
(`det = -1`), the closed-form loop-slice reversal involution `π` ALSO preserves `StepExportV3`
contiguous `EDGE_LOOP` ordering (`vkax_xform_shell_preserves_stepV3_loops`). -/
public theorem vkax_xform_shell_preserves_watertight_and_cones
    {mat : VkaxMat3Model} {sh : VkabShellModel} {inC outC : VkaxShellCaps}
    (hWt : VkabShellWatertight sh) (hOk : VkaxXformShellOk mat sh inC outC) :
    VkabShellWatertight (vkaxXformShell mat sh) ∧
    (∀ stepFlags, VkabShellConesOk sh stepFlags →
      VkabShellConesOk (vkaxXformShell mat sh) stepFlags) := by
  have ⟨hds, _⟩ := vkax_rigid_mat_det_sign hOk.1
  let out := vkaxXformShell mat sh
  have ⟨hSL, hEL, hHL⟩ :
      sh.surfs.length = sh.hdr.nSurfs ∧ sh.edges.length = sh.hdr.nEdges ∧
        sh.hes.length = sh.hdr.nHes := by
    rcases hWt.1 with ⟨_, _, _, _, _, hS, _, _, _, _, _, _, _, _, _, _, hE, _, _, _, hH, _⟩
    exact ⟨hS, hE, hH⟩
  have hCones : ∀ sf, VkabShellConesOk sh sf → VkabShellConesOk out sf := by
    intro sf hC f hf
    have hf' : f < sh.faces.length := by simpa [out, vkaxXformShell] using hf
    have hSurfIdx : (sh.faces[f]'hf').surfId < sh.surfs.length := by
      rcases hWt.1 with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
        _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hFcs, _⟩
      have := (hFcs f hf').2.1; omega
    have hGetS : out.surfs.getD (out.faces[f]'hf).surfId default =
        vkaxXformSurf mat (sh.surfs.getD (sh.faces[f]'hf').surfId default) := by
      have hfEq : out.faces[f]'hf = sh.faces[f]'hf' := rfl
      rw [hfEq]
      simp [out, vkaxXformShell, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hSurfIdx]
    dsimp only; rw [hGetS]; exact hC f hf'
  have hSurfsOk : ∀ s ∈ out.surfs, VkabSurfValid s := by
    intro s hs
    simp only [out, vkaxXformShell, List.mem_map] at hs
    obtain ⟨s0, hs0, rfl⟩ := hs
    rcases hOk with ⟨_, _, _, _, _, hSurfsIn, _⟩
    exact vkax_xform_surf_valid (hSurfsIn s0 hs0)
  rcases hds with hPos | hNeg
  · -- det = +1: hes, loops, faces, shells, solids, and edge topology are IDENTICAL!
    have hHesEq : out.hes = sh.hes := by
      apply List.ext_getElem (by simp [out, vkaxXformShell])
      intro i hi1 hi2
      simp [out, vkaxXformShell, vkaxXformStepHeAt, hPos,
        List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi2]
    have hEdgeTopo : ∀ i, i < sh.edges.length →
        let e1 := out.edges.getD i default
        let e0 := sh.edges.getD i default
        e1.geomEdgeId = e0.geomEdgeId ∧ e1.curveKind = e0.curveKind ∧
        e1.vStart = e0.vStart ∧ e1.vEnd = e0.vEnd ∧
        e1.hePos = e0.hePos ∧ e1.heNeg = e0.heNeg := by
      intro i hi
      simp [out, vkaxXformShell, vkaxXformStepEdge, hPos,
        List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]
    have hLoopsOk : VkabShellLoopsOk out := by
      rcases hWt.1 with ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15,
        a16, a17, a18, a19, a20, a21, a22, a23, a24, a25, a26, a27, a28, a29, a30, a31,
        a32, a33, a34, a35, a36, a37, a38, a39, a40, a41, a42, hLps⟩
      refine ⟨a1, a2, by simpa [out, vkaxXformShell] using a3,
        a4, a5, by simpa [out, vkaxXformShell] using a6,
        a7, by simpa [out, vkaxXformShell] using a8,
        a9, by simpa [out, vkaxXformShell] using a10,
        a11, by simpa [out, vkaxXformShell] using a12,
        a13, by simpa [out, vkaxXformShell] using a14,
        a15, a16, by simpa [out, vkaxXformShell] using a17,
        a18, a19, a20, by simpa [out, vkaxXformShell] using a21,
        a22, a23, a24, a25, a26, a27, a28, a29, a30, a31, a32, a33,
        a34, a35, a36, a37, a38, a39, a40, a41, a42, ?_⟩
      intro li hli
      dsimp only [out, vkaxXformShell]
      rw [show (List.range sh.hes.length).map (vkaxXformStepHeAt mat sh) = sh.hes from hHesEq]
      rcases hLps li hli with ⟨b1, b2, b3, b4, b5, hStep⟩
      refine ⟨b1, b2, b3, b4, b5, fun k hk => ?_⟩
      rcases hStep k hk with ⟨c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13, hEnd⟩
      refine ⟨c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13, ?_⟩
      unfold vkabHeEndVert vkabHeStartVert at hEnd ⊢
      have he1 := hEdgeTopo
        (sh.hes.getD (vkabWalkHeNext sh.hes (sh.loops[li]'hli).heStart k) default).geomEdgeId
        (by omega)
      have he2 := hEdgeTopo
        (sh.hes.getD (sh.hes.getD (vkabWalkHeNext sh.hes (sh.loops[li]'hli).heStart k)
          default).next default).geomEdgeId
        (by omega)
      change (if (sh.hes.getD (vkabWalkHeNext sh.hes (sh.loops[li]'hli).heStart k) default).sense =
        0 then (out.edges.getD _ default).vStart else (out.edges.getD _ default).vEnd) =
        (if (sh.hes.getD (sh.hes.getD (vkabWalkHeNext sh.hes (sh.loops[li]'hli).heStart k)
          default).next default).sense = 0
         then (out.edges.getD _ default).vEnd else (out.edges.getD _ default).vStart)
      rw [he1.2.2.1, he1.2.2.2.1, he2.2.2.1, he2.2.2.2.1]; exact hEnd
    refine ⟨⟨hLoopsOk, hSurfsOk, ?_, ?_⟩, hCones⟩
    · intro e he
      have he' : e < sh.edges.length := by simpa [out, vkaxXformShell] using he
      have h0 := hWt.2.2.1 e he'
      have hE : out.edges[e]'he =
          vkaxXformStepEdge mat sh (sh.hdr.coordScale : Int) (sh.edges[e]'he') := by
        simp [out, vkaxXformShell]
      dsimp only; rw [hE, hHesEq]
      simpa [out, vkaxXformShell, vkaxXformStepEdge, hPos] using h0
    · intro hi hhi
      have hhi' : hi < sh.hes.length := by rw [hHesEq] at hhi; exact hhi
      have h0 := hWt.2.2.2 hi hhi'
      have hHeEq : out.hes[hi]'hhi = sh.hes[hi]'hhi' := by
        simp [out, vkaxXformShell, vkaxXformStepHeAt, hPos,
          List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hhi']
      dsimp only; rw [hHeEq, hHesEq]
      rcases h0 with ⟨d1, d2, d3, d4, d5, d6, d7, d8, d9⟩
      refine ⟨d1, d2, d3, d4, d5, d6, d7, d8, ?_⟩
      have hET := hEdgeTopo _ (by omega : (sh.hes[hi]'hhi').geomEdgeId < sh.edges.length)
      rw [hET.2.2.2.2.1, hET.2.2.2.2.2]; exact d9
  · -- det = -1: loop-slice reversal involution `π` on half-edges + edge `hePos`/`heNeg`!
    have ⟨hInLp, hPiInv⟩ := vkax_mirror_he_involution hWt.1
    let pi : Nat → Nat := fun h => (vkaxMirrorHeIdx? sh h).getD 0
    have hPiSome : ∀ h, h < sh.hes.length → vkaxMirrorHeIdx? sh h = some (pi h) ∧
        pi h < sh.hes.length ∧ pi (pi h) = h := fun h hh => by
      obtain ⟨p, hp, hplt, hback⟩ := hPiInv h hh
      have hpi : pi h = p := by dsimp only [pi]; rw [hp]; rfl
      refine ⟨by rw [hpi]; exact hp, by rw [hpi]; exact hplt, ?_⟩
      dsimp only [pi]; rw [hp]; dsimp only [Option.getD]; rw [hback]
    have hPiInj : ∀ a b, a < sh.hes.length → b < sh.hes.length → pi a = pi b → a = b :=
      fun a b ha hb heq => by
        rw [← (hPiSome a ha).2.2, heq, (hPiSome b hb).2.2]
    have hGetHe : ∀ idx, idx < sh.hes.length →
        out.hes.getD idx default =
          let he := sh.hes.getD (pi idx) default
          { he with sense := 1 - he.sense, twin := pi he.twin,
                    next := pi he.prev, prev := pi he.next } := fun idx hi => by
      rw [List.getD_eq_getElem?_getD]
      simp only [out, vkaxXformShell, List.getElem?_map, List.getElem?_range hi, Option.map_some,
        Option.getD_some, vkaxXformStepHeAt, hNeg, show (-1 : Int) < 0 by decide, ite_true, pi]
    have hEdgeTopo : ∀ i, i < sh.edges.length →
        let e1 := out.edges.getD i default
        let e0 := sh.edges.getD i default
        e1.geomEdgeId = e0.geomEdgeId ∧ e1.curveKind = e0.curveKind ∧
        e1.vStart = e0.vStart ∧ e1.vEnd = e0.vEnd ∧
        e1.hePos = pi e0.heNeg ∧ e1.heNeg = pi e0.hePos := fun i hi => by
      simp [out, vkaxXformShell, vkaxXformStepEdge, hNeg, pi,
        List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]
    have hLoopsOk : VkabShellLoopsOk out := by
      rcases hWt.1 with ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15,
        a16, a17, a18, a19, a20, a21, a22, a23, a24, a25, a26, a27, a28, a29, a30, a31,
        a32, a33, a34, a35, a36, a37, a38, a39, a40, a41, a42, hLps⟩
      refine ⟨a1, a2, by simpa [out, vkaxXformShell] using a3,
        a4, a5, by simpa [out, vkaxXformShell] using a6,
        a7, by simpa [out, vkaxXformShell] using a8,
        a9, by simpa [out, vkaxXformShell] using a10,
        a11, by simpa [out, vkaxXformShell] using a12,
        a13, by simpa [out, vkaxXformShell] using a14,
        a15, a16, by simpa [out, vkaxXformShell] using a17,
        a18, a19, a20, by simpa [out, vkaxXformShell] using a21,
        a22, a23, a24, a25, a26, a27, a28, a29, a30, a31, a32, a33,
        a34, a35, a36, a37, a38, a39, a40, a41, a42, ?_⟩
      intro li hli
      rcases hLps li hli with ⟨b1, b2, b3, b4, b5, hStep⟩
      have hLpEq : out.loops[li]'hli = sh.loops[li]'hli := rfl
      have hPiSt : pi (sh.loops[li]'hli).heStart =
          (sh.loops[li]'hli).heStart + (sh.loops[li]'hli).heCnt - 1 := by
        have hM := (hInLp li hli (sh.loops[li]'hli).heStart (Nat.le_refl _) (by omega)).2.2
        dsimp only [pi]; rw [hM]; dsimp only [Option.getD]; omega
      have ⟨k0, hk0Lt, hk0Eq⟩ := (hInLp li hli
        ((sh.loops[li]'hli).heStart + (sh.loops[li]'hli).heCnt - 1) (by omega) (by omega)).1
      have hWalkRev : ∀ j, j ≤ (sh.loops[li]'hli).heCnt →
          vkabWalkHeNext out.hes (sh.loops[li]'hli).heStart j =
            pi (vkabWalkHeNext sh.hes (sh.loops[li]'hli).heStart
              ((k0 + (sh.loops[li]'hli).heCnt - j) % (sh.loops[li]'hli).heCnt)) := by
        intro j
        induction j with
        | zero =>
            intro _
            have hMod : (k0 + (sh.loops[li]'hli).heCnt - 0) % (sh.loops[li]'hli).heCnt = k0 := by
              rw [Nat.sub_zero, Nat.add_mod_right, Nat.mod_eq_of_lt hk0Lt]
            rw [hMod, hk0Eq, ← hPiSt, (hPiSome (sh.loops[li]'hli).heStart (by omega)).2.2]; rfl
        | succ j ih =>
            intro hj
            simp only [vkabWalkHeNext]
            rw [ih (by omega)]
            let m := (k0 + (sh.loops[li]'hli).heCnt - j) % (sh.loops[li]'hli).heCnt
            let mP := (k0 + (sh.loops[li]'hli).heCnt - (j + 1)) % (sh.loops[li]'hli).heCnt
            have hmLt : m < (sh.loops[li]'hli).heCnt := Nat.mod_lt _ b1
            have hmPLt : mP < (sh.loops[li]'hli).heCnt := Nat.mod_lt _ b1
            have hCurLt : vkabWalkHeNext sh.hes (sh.loops[li]'hli).heStart m < sh.hes.length := by
              have hC := (hStep m hmLt).2.1; omega
            have hPiLt : pi (vkabWalkHeNext sh.hes (sh.loops[li]'hli).heStart m) < sh.hes.length :=
              (hPiSome _ hCurLt).2.1
            rw [hGetHe _ hPiLt, (hPiSome _ hCurLt).2.2]
            have hMpSucc : (mP + 1) % (sh.loops[li]'hli).heCnt = m := by
              dsimp only [m, mP]
              rw [Nat.mod_add_mod,
                  show k0 + (sh.loops[li]'hli).heCnt - (j + 1) + 1 =
                    k0 + (sh.loops[li]'hli).heCnt - j by omega]
            have hNxEq : (sh.hes.getD (vkabWalkHeNext sh.hes (sh.loops[li]'hli).heStart mP)
                default).next = vkabWalkHeNext sh.hes (sh.loops[li]'hli).heStart m := by
              have h1 : vkabWalkHeNext sh.hes (sh.loops[li]'hli).heStart (mP + 1) =
                  vkabWalkHeNext sh.hes (sh.loops[li]'hli).heStart m := by
                rw [← vkax_walkHeNext_mod b5 (mP + 1), hMpSucc]
              simpa [vkabWalkHeNext] using h1
            have hPrevEq := (hStep mP hmPLt).2.2.2.2.2.2.2.1
            rw [hNxEq] at hPrevEq
            dsimp only; rw [hPrevEq]
      have hClose' : vkabWalkHeNext out.hes (sh.loops[li]'hli).heStart (sh.loops[li]'hli).heCnt =
          (sh.loops[li]'hli).heStart := by
        rw [hWalkRev (sh.loops[li]'hli).heCnt (Nat.le_refl _), Nat.add_sub_cancel,
            Nat.mod_eq_of_lt hk0Lt, hk0Eq, ← hPiSt,
            (hPiSome (sh.loops[li]'hli).heStart (by omega)).2.2]
      dsimp only; rw [hLpEq]
      refine ⟨b1, b2, b3, b4, hClose', fun k hk => ?_⟩
      let m := (k0 + (sh.loops[li]'hli).heCnt - k) % (sh.loops[li]'hli).heCnt
      let mP := (k0 + (sh.loops[li]'hli).heCnt - (k + 1)) % (sh.loops[li]'hli).heCnt
      have hmLt : m < (sh.loops[li]'hli).heCnt := Nat.mod_lt _ b1
      have hmPLt : mP < (sh.loops[li]'hli).heCnt := Nat.mod_lt _ b1
      have hCurStep := hStep m hmLt
      have hPrevStep := hStep mP hmPLt
      have hCurM : vkabWalkHeNext out.hes (sh.loops[li]'hli).heStart k =
          pi (vkabWalkHeNext sh.hes (sh.loops[li]'hli).heStart m) := hWalkRev k (Nat.le_of_lt hk)
      have hCurLtH : vkabWalkHeNext sh.hes (sh.loops[li]'hli).heStart m < sh.hes.length := by
        have hC := hCurStep.2.1; omega
      have hPiCurLt : pi (vkabWalkHeNext sh.hes (sh.loops[li]'hli).heStart m) < sh.hes.length :=
        (hPiSome _ hCurLtH).2.1
      have hMpSucc : (mP + 1) % (sh.loops[li]'hli).heCnt = m := by
        dsimp only [m, mP]
        rw [Nat.mod_add_mod,
            show k0 + (sh.loops[li]'hli).heCnt - (k + 1) + 1 =
              k0 + (sh.loops[li]'hli).heCnt - k by omega]
      have hNxMp : (sh.hes.getD (vkabWalkHeNext sh.hes (sh.loops[li]'hli).heStart mP)
          default).next = vkabWalkHeNext sh.hes (sh.loops[li]'hli).heStart m := by
        have h1 : vkabWalkHeNext sh.hes (sh.loops[li]'hli).heStart (mP + 1) =
            vkabWalkHeNext sh.hes (sh.loops[li]'hli).heStart m := by
          rw [← vkax_walkHeNext_mod b5 (mP + 1), hMpSucc]
        simpa [vkabWalkHeNext] using h1
      have hPrevEq : (sh.hes.getD (vkabWalkHeNext sh.hes (sh.loops[li]'hli).heStart m)
          default).prev = vkabWalkHeNext sh.hes (sh.loops[li]'hli).heStart mP := by
        have hBack := hPrevStep.2.2.2.2.2.2.2.1; rwa [hNxMp] at hBack
      have hPrevLtH : vkabWalkHeNext sh.hes (sh.loops[li]'hli).heStart mP < sh.hes.length := by
        have hC := hPrevStep.2.1; omega
      have hNxLtH : (sh.hes.getD (vkabWalkHeNext sh.hes (sh.loops[li]'hli).heStart m)
          default).next < sh.hes.length := by have hC := hCurStep.2.2.2.1; omega
      have hPiBnd : (sh.loops[li]'hli).heStart ≤
          pi (vkabWalkHeNext sh.hes (sh.loops[li]'hli).heStart m) ∧
          pi (vkabWalkHeNext sh.hes (sh.loops[li]'hli).heStart m) <
          (sh.loops[li]'hli).heStart + (sh.loops[li]'hli).heCnt := by
        have hM := (hInLp li hli _ hCurStep.1 hCurStep.2.1).2.2
        dsimp only [pi]; rw [hM]; dsimp only [Option.getD]
        have h1 := hCurStep.1; have h2 := hCurStep.2.1; omega
      rw [hCurM, hGetHe _ hPiCurLt, (hPiSome _ hCurLtH).2.2]
      dsimp only
      rw [hPrevEq, hGetHe _ (hPiSome _ hPrevLtH).2.1, (hPiSome _ hPrevLtH).2.2,
          hGetHe _ (hPiSome _ hNxLtH).2.1, (hPiSome _ hNxLtH).2.2]
      refine ⟨hPiBnd.1, hPiBnd.2, fun hkPos heq => ?_,
        by change pi _ < sh.hdr.nHes; have h1 := (hPiSome _ hPrevLtH).2.1; omega,
        by change pi _ < sh.hdr.nHes; have h1 := (hPiSome _ hNxLtH).2.1; omega,
        hCurStep.2.2.2.2.2.1, hCurStep.2.2.2.2.2.2.1, ?_, ?_,
        hCurStep.2.2.2.2.2.2.2.2.2.1, hPrevStep.2.2.2.2.2.2.2.2.2.1,
        by have h1 := hCurStep.2.2.2.2.2.2.2.2.2.2.2.1; omega,
        by dsimp only; have h1 := hPrevStep.2.2.2.2.2.2.2.2.2.2.2.1; omega, ?_⟩
      · have hEq2 : vkabWalkHeNext sh.hes (sh.loops[li]'hli).heStart m =
            vkabWalkHeNext sh.hes (sh.loops[li]'hli).heStart k0 := by
          rw [hk0Eq, ← hPiSt]
          exact hPiInj _ _ hCurLtH
            (by have := (hPiSome (sh.loops[li]'hli).heStart (by omega)).2.1; omega)
            (by rw [heq, (hPiSome (sh.loops[li]'hli).heStart (by omega)).2.2])
        have hmNe : m ≠ k0 := by
          dsimp only [m]
          by_cases hle : k ≤ k0
          · rw [show k0 + (sh.loops[li]'hli).heCnt - k =
                  (k0 - k) + (sh.loops[li]'hli).heCnt by omega,
                Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]; omega
          · rw [Nat.mod_eq_of_lt (by omega)]; omega
        have hStepC := congrArg (fun x => vkabWalkHeNext sh.hes x
          ((sh.loops[li]'hli).heCnt - k0)) hEq2
        rw [← vkax_walkHeNext_add, ← vkax_walkHeNext_add,
            Nat.add_sub_cancel' (Nat.le_of_lt hk0Lt), b5,
            ← vkax_walkHeNext_mod b5] at hStepC
        have hModNe : (m + ((sh.loops[li]'hli).heCnt - k0)) % (sh.loops[li]'hli).heCnt ≠ 0 := by
          by_cases hle : m < k0
          · rw [Nat.mod_eq_of_lt (by omega)]; omega
          · rw [show m + ((sh.loops[li]'hli).heCnt - k0) =
                  (m - k0) + (sh.loops[li]'hli).heCnt by omega,
                Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]; omega
        exact absurd hStepC ((hStep _ (Nat.mod_lt _ b1)).2.2.1 (Nat.pos_of_ne_zero hModNe))
      · dsimp only; rw [hNxMp]
      · dsimp only; rw [hCurStep.2.2.2.2.2.2.2.1]
      · have hEndPrev := hPrevStep.2.2.2.2.2.2.2.2.2.2.2.2.2
        rw [hNxMp] at hEndPrev
        unfold vkabHeEndVert vkabHeStartVert at hEndPrev ⊢; dsimp only at hEndPrev ⊢
        have heCur := hEdgeTopo
          (sh.hes.getD (vkabWalkHeNext sh.hes (sh.loops[li]'hli).heStart m) default).geomEdgeId
          (by have h1 := hCurStep.2.2.2.2.2.2.2.2.2.1; omega)
        have hePrev := hEdgeTopo
          (sh.hes.getD (vkabWalkHeNext sh.hes (sh.loops[li]'hli).heStart mP) default).geomEdgeId
          (by have h1 := hPrevStep.2.2.2.2.2.2.2.2.2.1; omega)
        rw [heCur.2.2.1, heCur.2.2.2.1, hePrev.2.2.1, hePrev.2.2.2.1]
        have hs1 := hCurStep.2.2.2.2.2.2.2.2.2.2.2.1
        have hs2 := hPrevStep.2.2.2.2.2.2.2.2.2.2.2.1
        by_cases h1 : (sh.hes.getD (vkabWalkHeNext sh.hes (sh.loops[li]'hli).heStart m)
            default).sense = 0
        · by_cases h2 : (sh.hes.getD (vkabWalkHeNext sh.hes (sh.loops[li]'hli).heStart mP)
              default).sense = 0
          · simp only [h1, h2, Nat.sub_zero, show (1 : Nat) ≠ 0 by decide, ite_true, ite_false]
              at hEndPrev ⊢; exact hEndPrev.symm
          · have h2' : (sh.hes.getD (vkabWalkHeNext sh.hes (sh.loops[li]'hli).heStart mP)
                default).sense = 1 := by omega
            simp only [h1, h2', Nat.sub_zero, Nat.sub_self, show (1 : Nat) ≠ 0 by decide,
              ite_true, ite_false] at hEndPrev ⊢; exact hEndPrev.symm
        · have h1' : (sh.hes.getD (vkabWalkHeNext sh.hes (sh.loops[li]'hli).heStart m)
              default).sense = 1 := by omega
          by_cases h2 : (sh.hes.getD (vkabWalkHeNext sh.hes (sh.loops[li]'hli).heStart mP)
              default).sense = 0
          · simp only [h1', h2, Nat.sub_zero, Nat.sub_self, show (1 : Nat) ≠ 0 by decide,
              ite_true, ite_false] at hEndPrev ⊢; exact hEndPrev.symm
          · have h2' : (sh.hes.getD (vkabWalkHeNext sh.hes (sh.loops[li]'hli).heStart mP)
                default).sense = 1 := by omega
            simp only [h1', h2', Nat.sub_self, show (1 : Nat) ≠ 0 by decide,
              ite_true, ite_false] at hEndPrev ⊢; exact hEndPrev.symm
    refine ⟨⟨hLoopsOk, hSurfsOk, ?_, ?_⟩, hCones⟩
    · intro e he
      have he' : e < sh.edges.length := by simpa [out, vkaxXformShell] using he
      rcases hWt.2.2.1 e he' with ⟨g1, g2, g3, g4, g5, g6, g7, g8, g9, g10, g11, g12, g13, g14, g15,
        g16⟩
      have hE : out.edges[e]'he =
          vkaxXformStepEdge mat sh (sh.hdr.coordScale : Int) (sh.edges[e]'he') := by
        simp [out, vkaxXformShell]
      dsimp only; rw [hE]
      simp only [vkaxXformStepEdge, hNeg, show (-1 : Int) < 0 by decide, ite_true]
      have hg4' : (sh.edges[e]'he').hePos < sh.hes.length := by omega
      have hg5' : (sh.edges[e]'he').heNeg < sh.hes.length := by omega
      have ⟨_, hpLt, hpInv⟩ := hPiSome _ hg4'
      have ⟨_, hnLt, hnInv⟩ := hPiSome _ hg5'
      change (sh.edges[e]'he').geomEdgeId = e ∧ (sh.edges[e]'he').vStart < sh.hdr.nVerts ∧
        (sh.edges[e]'he').vEnd < sh.hdr.nVerts ∧
        pi (sh.edges[e]'he').heNeg < sh.hdr.nHes ∧ pi (sh.edges[e]'he').hePos < sh.hdr.nHes ∧
        pi (sh.edges[e]'he').heNeg ≠ pi (sh.edges[e]'he').hePos ∧
        vkabCurveLine ≤ (sh.edges[e]'he').curveKind ∧
        (sh.edges[e]'he').curveKind ≤ vkabCurveRatBspline ∧
        ((sh.edges[e]'he').curveKind = vkabCurveLine →
          (sh.edges[e]'he').vStart ≠ (sh.edges[e]'he').vEnd) ∧
        (out.hes.getD (pi (sh.edges[e]'he').heNeg) default).geomEdgeId = e ∧
        (out.hes.getD (pi (sh.edges[e]'he').heNeg) default).sense = 1 ∧
        (out.hes.getD (pi (sh.edges[e]'he').heNeg) default).twin = pi (sh.edges[e]'he').hePos ∧
        (out.hes.getD (pi (sh.edges[e]'he').hePos) default).geomEdgeId = e ∧
        (out.hes.getD (pi (sh.edges[e]'he').hePos) default).sense = 0 ∧
        (out.hes.getD (pi (sh.edges[e]'he').hePos) default).twin = pi (sh.edges[e]'he').heNeg ∧
        (out.hes.getD (pi (sh.edges[e]'he').heNeg) default).shellId =
          (out.hes.getD (pi (sh.edges[e]'he').hePos) default).shellId
      rw [hGetHe _ hnLt, hGetHe _ hpLt, hnInv, hpInv]
      dsimp only
      refine ⟨g1, g2, g3, by omega, by omega,
        fun heq => g6 (hPiInj _ _ hg5' hg4' heq).symm, g7, g8, g9,
        g13, by rw [g14], by rw [g15], g10, by rw [g11], by rw [g12], g16.symm⟩
    · intro hi hhi
      have hhi' : hi < sh.hes.length := by simpa [out, vkaxXformShell] using hhi
      have ⟨_, hSrcLt, hSrcInv⟩ := hPiSome hi hhi'
      rcases hWt.2.2.2 (pi hi) hSrcLt with ⟨d1, d2, d3, d4, d5, d6, d7, d8, d9⟩
      have hGetSrc : sh.hes.getD (pi hi) default = sh.hes[pi hi]'hSrcLt := by
        simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hSrcLt]
      have hGetSelf : out.hes[hi]'hhi =
          let he := sh.hes[pi hi]'hSrcLt
          { he with sense := 1 - he.sense, twin := pi he.twin,
                    next := pi he.prev, prev := pi he.next } := by
        simp only [out, vkaxXformShell, List.getElem_map, List.getElem_range,
          vkaxXformStepHeAt, hNeg, show (-1 : Int) < 0 by decide, ite_true, pi, hGetSrc]
      have hTwLt : (sh.hes[pi hi]'hSrcLt).twin < sh.hes.length := by omega
      have ⟨_, hPiTwLt, hPiTwInv⟩ := hPiSome _ hTwLt
      dsimp only; rw [hGetSelf]; dsimp only
      rw [hGetHe _ hPiTwLt, hPiTwInv]; dsimp only
      have hET := hEdgeTopo _ (by omega : (sh.hes[pi hi]'hSrcLt).geomEdgeId < sh.edges.length)
      refine ⟨by change pi _ < sh.hdr.nHes; omega,
        fun heq => d2 (by have h1 := congrArg pi heq; rw [hPiTwInv] at h1; exact h1),
        d3, by omega, by rw [d5, hSrcInv], d6, by omega, d8, ?_⟩
      rw [hET.2.2.2.2.1, hET.2.2.2.2.2]
      by_cases hs0 : (sh.hes[pi hi]'hSrcLt).sense = 0
      · simp [hs0] at d9 ⊢; rw [← d9, hSrcInv]
      · have hs1 : (sh.hes[pi hi]'hSrcLt).sense = 1 := by omega
        simp [hs1] at d9 ⊢; rw [← d9, hSrcInv]

/-- **P1-1 Theorem (`vkax_xform_shell_preserves_stepV3_loops`):**
Applying ANY valid orthogonal rigid/mirror transform (`det = +1` OR `det = -1`) to a watertight
`VkabShellModel` with contiguous `StepExportV3` `EDGE_LOOP` ordering (`VkaxShellStepV3LoopsOk`)
preserves `VkaxShellStepV3LoopsOk` for ALL loop lengths `heCnt ≥ 1` (including `heCnt ≥ 3`)! -/
public theorem vkax_xform_shell_preserves_stepV3_loops
    {mat : VkaxMat3Model} {sh : VkabShellModel} {inC outC : VkaxShellCaps}
    (hWt : VkabShellWatertight sh) (hOk : VkaxXformShellOk mat sh inC outC)
    (hStepV3 : VkaxShellStepV3LoopsOk sh) :
    VkaxShellStepV3LoopsOk (vkaxXformShell mat sh) := by
  have ⟨hds, _⟩ := vkax_rigid_mat_det_sign hOk.1
  let out := vkaxXformShell mat sh
  have hHL : sh.hes.length = sh.hdr.nHes := by
    rcases hWt.1 with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hH, _⟩; exact hH
  rcases hds with hPos | hNeg
  · have hHesEq : out.hes = sh.hes := by
      apply List.ext_getElem (by simp [out, vkaxXformShell])
      intro i _ hi2
      simp [out, vkaxXformShell, vkaxXformStepHeAt, hPos,
        List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi2]
    intro li hli
    have hli' : li < sh.loops.length := hli
    rcases hStepV3 li hli' with ⟨h1, h2, h3⟩
    exact ⟨h1, by rw [hHesEq]; exact h2, fun k hk => by rw [hHesEq]; exact h3 k hk⟩
  · have ⟨hInLp, _⟩ := vkax_mirror_he_involution hWt.1
    intro li hli
    have hli' : li < sh.loops.length := hli
    rcases hStepV3 li hli' with ⟨hcPos, hEndLe, hOrd⟩
    refine ⟨hcPos, by simpa [out, vkaxXformShell] using hEndLe, fun k hk => ?_⟩
    have hk' : k < (sh.loops[li]'hli').heCnt := hk
    let h := (sh.loops[li]'hli').heStart + k
    let k' := (sh.loops[li]'hli').heCnt - 1 - k
    have hk'Lt : k' < (sh.loops[li]'hli').heCnt := by dsimp only [k']; omega
    have hhLt : h < sh.hes.length := by dsimp only [h]; omega
    have hMirH : vkaxMirrorHeIdx? sh h = some ((sh.loops[li]'hli').heStart + k') := by
      have hM := (hInLp li hli' h (by dsimp only [h]; omega) (by dsimp only [h]; omega)).2.2
      rwa [show (sh.loops[li]'hli').heStart +
          ((sh.loops[li]'hli').heStart + (sh.loops[li]'hli').heCnt - 1 - h) =
          (sh.loops[li]'hli').heStart + k' by dsimp only [h, k']; omega] at hM
    have hGetOut : out.hes.getD h default =
        let he := sh.hes.getD ((sh.loops[li]'hli').heStart + k') default
        { he with sense := 1 - he.sense
                  twin := (vkaxMirrorHeIdx? sh he.twin).getD 0
                  next := (vkaxMirrorHeIdx? sh he.prev).getD 0
                  prev := (vkaxMirrorHeIdx? sh he.next).getD 0 } := by
      rw [List.getD_eq_getElem?_getD]
      simp only [out, vkaxXformShell, List.getElem?_map, List.getElem?_range hhLt, Option.map_some,
        Option.getD_some, vkaxXformStepHeAt, hNeg, show (-1 : Int) < 0 by decide, ite_true,
        hMirH, Option.getD_some]
    rcases hOrd k' hk'Lt with ⟨hLid, hNx, hPv⟩
    have hMirPv : vkaxMirrorHeIdx? sh (sh.hes.getD ((sh.loops[li]'hli').heStart + k')
        default).prev =
        some ((sh.loops[li]'hli').heStart +
          (if k + 1 < (sh.loops[li]'hli').heCnt then k + 1 else 0)) := by
      rw [hPv]
      have hM := (hInLp li hli' ((sh.loops[li]'hli').heStart +
        (if k' = 0 then (sh.loops[li]'hli').heCnt - 1 else k' - 1))
        (by omega) (by split <;> omega)).2.2
      rwa [show (sh.loops[li]'hli').heStart +
            ((sh.loops[li]'hli').heStart + (sh.loops[li]'hli').heCnt - 1 -
            ((sh.loops[li]'hli').heStart +
              (if k' = 0 then (sh.loops[li]'hli').heCnt - 1 else k' - 1))) =
            (sh.loops[li]'hli').heStart +
              (if k + 1 < (sh.loops[li]'hli').heCnt then k + 1 else 0) by
        dsimp only [k']; split <;> split <;> omega] at hM
    have hMirNx : vkaxMirrorHeIdx? sh (sh.hes.getD ((sh.loops[li]'hli').heStart + k')
        default).next =
        some ((sh.loops[li]'hli').heStart +
          (if k = 0 then (sh.loops[li]'hli').heCnt - 1 else k - 1)) := by
      rw [hNx]
      have hM := (hInLp li hli' ((sh.loops[li]'hli').heStart +
        (if k' + 1 < (sh.loops[li]'hli').heCnt then k' + 1 else 0))
        (by omega) (by split <;> omega)).2.2
      rwa [show (sh.loops[li]'hli').heStart +
            ((sh.loops[li]'hli').heStart + (sh.loops[li]'hli').heCnt - 1 -
            ((sh.loops[li]'hli').heStart +
              (if k' + 1 < (sh.loops[li]'hli').heCnt then k' + 1 else 0))) =
            (sh.loops[li]'hli').heStart +
              (if k = 0 then (sh.loops[li]'hli').heCnt - 1 else k - 1) by
        dsimp only [k']; split <;> split <;> omega] at hM
    change (out.hes.getD h default).loopId = li ∧
      (out.hes.getD h default).next = (sh.loops[li]'hli').heStart +
        (if k + 1 < (sh.loops[li]'hli').heCnt then k + 1 else 0) ∧
      (out.hes.getD h default).prev = (sh.loops[li]'hli').heStart +
        (if k = 0 then (sh.loops[li]'hli').heCnt - 1 else k - 1)
    rw [hGetOut]; dsimp only
    rw [hMirPv, hMirNx]; exact ⟨hLid, rfl, rfl⟩

/-- **P0-3 Theorem (`vkax_xform_shell_pcurve_mirror_kind`):**
Under mirror (`det = -1`), `vkaxXformShell` transforms every pcurve point `i` according to its
owning surface kind (`PLANE`: `(uS, -vS)`, curved `CYLINDER`/`CONE`/`SPHERE`/`TORUS`: `(-uS, vS)`),
matching ISO 10303-42 parameterization equivariance `(U', V', W') = (M U, -M V, M W)`. -/
public theorem vkax_xform_shell_pcurve_mirror_kind
    {mat : VkaxMat3Model} {sh : VkabShellModel} {i : Nat}
    (hNeg : vkaxMatDetSign mat < 0) (hi : i < sh.pcurvePts.length) :
    let out := vkaxXformShell mat sh
    let p := sh.pcurvePts[i]'hi
    (vkaxPcurvePtKind sh i = 0 →
      out.pcurvePts.getD i default = { uS := p.uS, vS := -p.vS }) ∧
    (vkaxPcurvePtKind sh i = 1 →
      out.pcurvePts.getD i default = { uS := -p.uS, vS := p.vS }) := by
  have hGet : (vkaxXformShell mat sh).pcurvePts.getD i default =
      if vkaxPcurvePtKind sh i = 1 then
        { uS := -(sh.pcurvePts[i]'hi).uS, vS := (sh.pcurvePts[i]'hi).vS }
      else { uS := (sh.pcurvePts[i]'hi).uS, vS := -(sh.pcurvePts[i]'hi).vS } := by
    rw [List.getD_eq_getElem?_getD]
    simp only [vkaxXformShell, List.getElem?_map, List.getElem?_range hi, Option.map_some,
      Option.getD_some, hNeg, ite_true, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]
  refine ⟨fun h0 => by rw [hGet, h0]; rfl, fun h1 => by rw [hGet, h1]; rfl⟩

#assert_std3 vkax_ofRat_lt_iff
#assert_std3 vkax_sq_nonneg
#assert_std3 vkax_ofI_pos
#assert_std3 vkax_ofI_ne_zero
#assert_std3 vkax_ofI_add
#assert_std3 vkax_ofI_mul
#assert_std3 vkax_mul_pos
#assert_std3 vkax_inv_pos
#assert_std3 vkax_mul_le_zero_iff
#assert_std3 vkax_zero_le_mul_iff
#assert_std3 vkax_mul_le_mul_left_iff
#assert_std3 vkax_isqrt_spec
#assert_std3 vkax_sdiv_pos_exact
#assert_std3 vkax_div_mul_of_dvd
#assert_std3 vkax_sdiv_pos_abs_le
#assert_std3 vkax_rigid_mat_det_sign
#assert_std3 vkax_rigid_mat_row_ortho
#assert_std3 vkax_applyRigidReal_left_inv
#assert_std3 vkax_applyRigidReal_right_inv
#assert_std3 vkax_applyRigidReal_isometry
#assert_std3 vkax_applyRigidReal_regularize_iff
#assert_std3 vkax_xform_surf_valid
#assert_std3 vkax_xform_surf_local_real
#assert_std3 vkax_xform_surf_set3_equivariant
#assert_std3 vkax_xform_csg_valid
#assert_std3 vkax_xform_csg_set3_equivariant
#assert_std3 vkax_xform_shell_preserves_watertight_and_cones
#assert_std3 vkax_xform_shell_preserves_stepV3_loops
#assert_std3 vkax_xform_shell_pcurve_mirror_kind

end LeanQbe.T.Examples.BRep.Proofs
