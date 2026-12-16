/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Flint.Ref.Real
public import LeanQbe.T.Examples.BRep.Ref.Set3
public import LeanQbe.T.Examples.BRep.Ref.Geom
public import LeanQbe.T.Examples.BRep.Ref.SuperpowersSet3
public import LeanQbe.T.Examples.BRep.Spec.XformProd
public import LeanQbe.T.Examples.BRep.Proofs.SuperpowersSet3
import LeanQbe.T.Examples.BRep.Proofs.CRealBridge
import LeanQbe.T.Examples.BRep.Proofs.Set3Math
import LeanQbe.T.Examples.Flint.Proofs.RealAlgebra
import Init.Grind.Ring.Field
import Init.Grind.Ordered.Ring
import Init.Grind.Ordered.Field
import Init.Data.Rat.Lemmas
import Init.Grind.Ordered.Rat
import Init.Grind
import Init.Omega
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Native.Std3Guard

/-!
# Exact Linear Algebra, `Set3` Homomorphisms, & Watertight Topology Preservation for `XformProd`
  (`BRep/Proofs/XformProdMath.lean`)

Zero-Mathlib (`<= std3`, `0 sorry`, `0 maxHeartbeats`, `0` ISA imports, `100%` `#assert_std3`)
mathematical foundation for Phase 6 Wave P6-1 (`NativeBRepXformProd`):
1. Exact `i64` overflow-safety bounds for orthogonal checks, determinants, Cayley/Quaternion/
   Householder generators, composition, vertex/plane transforms, and linear-array shifts.
2. Exact `CReal³` linear algebra:
   - `xform_check_ortho_sound`: `XformOrthoOk M` implies `Q = M / s ∈ O(3)` (`Q^T Q = Q Q^T = I`,
     `det Q = ±1`, Euclidean isometry `‖T(p) - T(q)‖² = ‖p - q‖²`).
   - `xform_cayley_rot_z_ortho`: Z-axis Cayley generator always produces `SO(3)` (`det = +s³`)
     fixing center `(cx, cy, cz)`.
   - `xform_cayley_quat_ortho`: 3D Euler-Rodrigues / Cayley quaternion generator always produces
     `SO(3)` (`det = +s³`).
   - `xform_mirror_plane_ortho`: Householder generator always produces `O(3) \ SO(3)`
     (`det = -s³`), matches `householderMat3Gen`, and is an exact involution (`T(T(p)) = p`).
   - `xform_compose_mat_ortho`: exact composition closure, determinant sign product, and
     pointwise `CReal³` action `T_{a∘b}(p) = T_a(T_b(p))`.
3. Exact `CReal³` vertex, plane half-space, & `Set3` homomorphisms:
   - `xform_apply_vert_exact`, `xform_apply_plane_halfspace_exact`, `xform_apply_plane_set3_exact`,
     `xform_rigid_set3_exact`, `xform_mirror_set3_exact`, `xform_linear_array_set3_union`,
     `xform_polar_array_set3_union`, `xform_polar_array_matches_superpowers_set3`.
4. Exact watertight topology preservation **by construction**:
   - `xform_produce_shell_preserves_watertight` (both `det = +1` rigid and `det = -1` reversed-cycle
     mirror!), `xform_linear_array_preserves_watertight`, `xform_polar_array_preserves_watertight`.
   - `BRepRef` / `WatertightSheets` bridges: `xformSheetRef_preserves_watertight`,
     `xformBRepRef_preserves_watertight`, `linearArrayBRepRef_preserves_watertight`,
     `polarArrayBRepRef_preserves_watertight`, and `xformBRepRef_geomBoundary_eq`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.BRep.Proofs

open LeanQbe.T.Examples.Flint.Ref
open LeanQbe.T.Examples.Flint.Proofs
open LeanQbe.T.Examples.BRep.Ref

/-! ## 0. Private `noncomputable` `Lean.Grind.Field CReal` (`0` `CReal.pow` for `audit_axioms`) -/

private noncomputable def xpCRealPowNC (x : CReal) : Nat → CReal
  | 0 => (1 : CReal)
  | n + 1 => x * xpCRealPowNC x n

private noncomputable def xpCRealZPowNC (x : CReal) : Int → CReal
  | .ofNat n => xpCRealPowNC x n
  | .negSucc n => (xpCRealPowNC x (n + 1))⁻¹

private noncomputable local instance : Pow CReal Nat := ⟨xpCRealPowNC⟩
private noncomputable local instance : Pow CReal Int := ⟨xpCRealZPowNC⟩

private theorem xp_inv_one : (1 : CReal)⁻¹ = 1 := by
  have h := CReal.mul_inv_cancel CReal.one_ne_zero
  rwa [CReal.one_mul] at h

private theorem xp_inv_inv (a : CReal) : a⁻¹⁻¹ = a := by
  by_cases ha : a = 0
  · subst ha; rw [CReal.inv_zero, CReal.inv_zero]
  · have hne : a⁻¹ ≠ 0 := fun h0 => by
      have h := CReal.mul_inv_cancel ha
      rw [h0, CReal.mul_zero] at h
      exact CReal.one_ne_zero h.symm
    have h2 := congrArg (a * ·) (CReal.mul_inv_cancel hne)
    rwa [← CReal.mul_assoc, CReal.mul_inv_cancel ha, CReal.one_mul, CReal.mul_one] at h2

private noncomputable local instance : Lean.Grind.Field CReal where
  nsmul := ⟨fun (n : Nat) (a : CReal) => (n : CReal) * a⟩
  zsmul := ⟨fun (i : Int) (a : CReal) => (i : CReal) * a⟩
  add_assoc := CReal.add_assoc
  add_comm := CReal.add_comm
  add_zero := CReal.add_zero
  neg_add_cancel := CReal.neg_add_cancel
  sub_eq_add_neg := CReal.sub_eq_add_neg
  mul_assoc := CReal.mul_assoc
  mul_comm := CReal.mul_comm
  mul_one := CReal.mul_one
  one_mul := CReal.one_mul
  left_distrib := CReal.mul_add
  right_distrib := CReal.add_mul
  zero_mul := CReal.zero_mul
  mul_zero := CReal.mul_zero
  pow_zero _ := rfl
  pow_succ a n := CReal.mul_comm a (xpCRealPowNC a n)
  ofNat_succ n := by
    change CReal.ofRat ((n + 1 : Nat) : Rat) = CReal.ofRat (n : Rat) + CReal.ofRat 1
    rw [Rat.natCast_add, CReal.ofRat_add]; rfl
  intCast_neg i := by
    change CReal.ofRat ((-i : Int) : Rat) = -CReal.ofRat (i : Rat)
    rw [Rat.intCast_neg, CReal.ofRat_neg]
  neg_zsmul i a := by
    change CReal.ofRat ((-i : Int) : Rat) * a = -(CReal.ofRat (i : Rat) * a)
    rw [Rat.intCast_neg, CReal.ofRat_neg, CReal.neg_mul]
  div_eq_mul_inv := CReal.div_eq_mul_inv
  zero_ne_one := CReal.one_ne_zero.symm
  inv_zero := CReal.inv_zero
  mul_inv_cancel := CReal.mul_inv_cancel
  zpow_zero _ := rfl
  zpow_succ a n := by rw [← Int.natCast_add_one]; exact CReal.mul_comm a (xpCRealPowNC a n)
  zpow_neg a n := by
    cases n with
    | ofNat k => cases k with | zero => exact xp_inv_one.symm | succ _ => rfl
    | negSucc j => exact (xp_inv_inv (xpCRealPowNC a (j + 1))).symm

private local instance : Lean.Grind.IsCharP CReal 0 :=
  Lean.Grind.IsCharP.mk' 0 CReal fun x => by
    change CReal.ofRat (x : Rat) = CReal.ofRat 0 ↔ x % 0 = 0
    rw [CReal.ofRat_inj, Nat.mod_zero]
    refine ⟨fun h => Classical.byContradiction fun hne => ?_, fun h => by subst h; rfl⟩
    have hpos : (0 : Rat) < (x : Rat) := Rat.natCast_pos.mpr (Nat.pos_of_ne_zero hne)
    rw [h] at hpos; exact absurd hpos (by decide)

private local instance : Lean.Grind.NoNatZeroDivisors CReal :=
  Lean.Grind.Field.noNatZeroDivisors.ofIsCharPZero

private local instance : Std.IsLinearOrder CReal where
  le_refl := CReal.le_refl
  le_trans _ _ _ := CReal.le_trans
  le_antisymm _ _ := CReal.le_antisymm
  le_total := CReal.le_total

private local instance : Std.LawfulOrderLT CReal where
  lt_iff _ _ := cReal_lt_iff

private local instance : Lean.Grind.OrderedAdd CReal where
  add_le_left_iff {a b} c := ⟨CReal.add_le_add_right c, fun h => by
    have h' := CReal.add_le_add_right (-c) h
    rwa [CReal.add_assoc, CReal.add_neg_cancel, CReal.add_zero,
      CReal.add_assoc, CReal.add_neg_cancel, CReal.add_zero] at h'⟩

private theorem xp_mul_lt_left {a b c : CReal} (h : a < b) (hc : (0 : CReal) < c) :
    c * a < c * b := by
  refine ⟨CReal.mul_le_mul_of_nonneg_left h.1 hc.1, fun heq => ?_⟩
  have h0 : c * (b - a) = 0 := by rw [CReal.mul_sub, heq, CReal.sub_self]
  rcases CReal.mul_eq_zero_iff.mp h0 with hc0 | hba0
  · exact hc.2 hc0.symm
  · exact h.2 (CReal.sub_eq_zero_iff.mp hba0).symm

private local instance : Lean.Grind.OrderedRing CReal where
  zero_lt_one := cReal_zero_lt_one
  mul_lt_mul_of_pos_left := xp_mul_lt_left
  mul_lt_mul_of_pos_right := fun {a b c} h hc => by
    rw [CReal.mul_comm a c, CReal.mul_comm b c]; exact xp_mul_lt_left h hc

attribute [local grind =] CReal.ofRat_add CReal.ofRat_sub CReal.ofRat_neg CReal.ofRat_mul
  CReal.ofRat_le_iff

private theorem ofInt_cast_add (a b : Int) :
    CReal.ofRat ((a + b : Int) : Rat) = CReal.ofRat (a : Rat) + CReal.ofRat (b : Rat) := by
  rw [Rat.intCast_add, CReal.ofRat_add]

private theorem ofInt_cast_sub (a b : Int) :
    CReal.ofRat ((a - b : Int) : Rat) = CReal.ofRat (a : Rat) - CReal.ofRat (b : Rat) := by
  rw [Rat.intCast_sub, CReal.ofRat_sub]

private theorem ofInt_cast_mul (a b : Int) :
    CReal.ofRat ((a * b : Int) : Rat) = CReal.ofRat (a : Rat) * CReal.ofRat (b : Rat) := by
  rw [Rat.intCast_mul, CReal.ofRat_mul]

private theorem ofInt_cast_neg (a : Int) :
    CReal.ofRat ((-a : Int) : Rat) = -CReal.ofRat (a : Rat) := by
  rw [Rat.intCast_neg, CReal.ofRat_neg]

private theorem ofInt_pos_ne_zero {s : Int} (hs : 0 < s) : CReal.ofRat (s : Rat) ≠ (0 : CReal) := by
  intro h0
  have hlt : (0 : CReal) < CReal.ofRat (s : Rat) :=
    (cReal_ofRat_lt_iff (p := (0 : Rat)) (q := (s : Rat))).mpr (Rat.intCast_pos.mpr hs)
  exact hlt.2 h0.symm

private theorem ofInt_pos {s : Int} (hs : 0 < s) : (0 : CReal) < CReal.ofRat (s : Rat) :=
  (cReal_ofRat_lt_iff (p := (0 : Rat)) (q := (s : Rat))).mpr (Rat.intCast_pos.mpr hs)

private theorem xp_mul_pos {a b : CReal} (ha : (0 : CReal) < a) (hb : (0 : CReal) < b) :
    (0 : CReal) < a * b := by
  have := xp_mul_lt_left hb ha; rwa [CReal.mul_zero] at this

private theorem int_sq_nonneg (a : Int) : 0 ≤ a * a := by
  by_cases ha : 0 ≤ a
  · exact Int.mul_nonneg ha ha
  · have := Int.mul_nonneg (a := -a) (b := -a) (by omega) (by omega); grind

private theorem int_sq_ge_one {q : Int} (hq : 1 ≤ q) : 1 ≤ q * q := by
  have h1 : 1 * q ≤ q * q := Int.mul_le_mul_of_nonneg_right hq (by omega)
  omega

private theorem ofInt_zero_eq : CReal.ofRat ((0 : Int) : Rat) = (0 : CReal) := rfl
private theorem ofInt_one_eq : CReal.ofRat ((1 : Int) : Rat) = (1 : CReal) := rfl
private theorem ofInt_two_eq : CReal.ofRat ((2 : Int) : Rat) = (2 : CReal) := rfl

private theorem creal_div_sq_sum {a b c s : CReal} (hs : s ≠ 0)
    (h : a * a + b * b + c * c = s * s) :
    a / s * (a / s) + b / s * (b / s) + c / s * (c / s) = 1 := by grind

private theorem creal_div_dot_zero {a b c d e f s : CReal} (_hs : s ≠ 0)
    (h : a * d + b * e + c * f = 0) :
    a / s * (d / s) + b / s * (e / s) + c / s * (f / s) = 0 := by grind

private theorem creal_div_dot_zero_symm {a b c d e f s : CReal} (_hs : s ≠ 0)
    (h : a * d + b * e + c * f = 0) :
    d / s * (a / s) + e / s * (b / s) + f / s * (c / s) = 0 := by grind

private theorem creal_mul_aff {a b c d x y z s : CReal} (hs : s ≠ 0) :
    s * (a / s * x + b / s * y + c / s * z + d / s) = a * x + b * y + c * z + d := by grind

private theorem creal_plane_xform_alg
    {m00 m01 m02 m10 m11 m12 m20 m21 m22 s tx ty tz a b c d px py pz : CReal}
    (r00 : m00 * m00 + m10 * m10 + m20 * m20 = s * s)
    (r11 : m01 * m01 + m11 * m11 + m21 * m21 = s * s)
    (r22 : m02 * m02 + m12 * m12 + m22 * m22 = s * s)
    (r01 : m00 * m01 + m10 * m11 + m20 * m21 = 0)
    (r02 : m00 * m02 + m10 * m12 + m20 * m22 = 0)
    (r12 : m01 * m02 + m11 * m12 + m21 * m22 = 0) :
    let na := m00 * a + m01 * b + m02 * c
    let nb := m10 * a + m11 * b + m12 * c
    let nc := m20 * a + m21 * b + m22 * c
    na * (m00 * px + m01 * py + m02 * pz + tx) +
    nb * (m10 * px + m11 * py + m12 * pz + ty) +
    nc * (m20 * px + m21 * py + m22 * pz + tz) +
    (s * s * d - (na * tx + nb * ty + nc * tz)) =
    s * s * (a * px + b * py + c * pz + d) := by
  dsimp only
  have hL :
      (m00 * a + m01 * b + m02 * c) * (m00 * px + m01 * py + m02 * pz + tx) +
      (m10 * a + m11 * b + m12 * c) * (m10 * px + m11 * py + m12 * pz + ty) +
      (m20 * a + m21 * b + m22 * c) * (m20 * px + m21 * py + m22 * pz + tz) +
      (s * s * d - ((m00 * a + m01 * b + m02 * c) * tx +
        (m10 * a + m11 * b + m12 * c) * ty + (m20 * a + m21 * b + m22 * c) * tz)) =
      (m00 * m00 + m10 * m10 + m20 * m20) * (a * px) +
      (m01 * m01 + m11 * m11 + m21 * m21) * (b * py) +
      (m02 * m02 + m12 * m12 + m22 * m22) * (c * pz) +
      (m00 * m01 + m10 * m11 + m20 * m21) * (a * py + b * px) +
      (m00 * m02 + m10 * m12 + m20 * m22) * (a * pz + c * px) +
      (m01 * m02 + m11 * m12 + m21 * m22) * (b * pz + c * py) +
      s * s * d := by grind
  rw [hL, r00, r11, r22, r01, r02, r12]; grind

private theorem creal_div_sq_eq {a b c s : CReal} (_hs : s ≠ 0)
    (h : a / s * (a / s) + b / s * (b / s) + c / s * (c / s) = 1) :
    a * a + b * b + c * c = s * s := by grind

private theorem creal_div_dot_eq_zero {a b c d e f s : CReal} (_hs : s ≠ 0)
    (h : a / s * (d / s) + b / s * (e / s) + c / s * (f / s) = 0) :
    a * d + b * e + c * f = 0 := by grind

/-! ## 1. Exact `i64` Overflow-Safety Bounds -/

private theorem abs_mul_le {a b A B : Int} (ha : -A ≤ a ∧ a ≤ A) (hb : -B ≤ b ∧ b ≤ B) :
    -(A * B) ≤ a * b ∧ a * b ≤ A * B := by
  have hA : 0 ≤ A := by omega
  have hB : 0 ≤ B := by omega
  have h1 : 0 ≤ (A - a) * (B - b) := Int.mul_nonneg (by omega) (by omega)
  have h2 : 0 ≤ (A + a) * (B + b) := Int.mul_nonneg (by omega) (by omega)
  have h3 : 0 ≤ (A - a) * (B + b) := Int.mul_nonneg (by omega) (by omega)
  have h4 : 0 ≤ (A + a) * (B - b) := Int.mul_nonneg (by omega) (by omega)
  grind

/-- Exact product bound: `|a|, |b| ≤ 2^18 → |a * b| ≤ 2^36`. -/
public theorem xform_coord_prod_bound {a b : Int}
    (ha : xformInCoordBound a) (hb : xformInCoordBound b) :
    -(68719476736 : Int) ≤ a * b ∧ a * b ≤ 68719476736 := by
  have h := abs_mul_le ha hb
  simpa [xformCoordBound] using h

/-- Exact 3-term dot product bound: `|a_i|, |b_i| ≤ 2^18 → |a·b| ≤ 3·2^36`. -/
public theorem xform_dot3_bound {a0 a1 a2 b0 b1 b2 : Int}
    (ha0 : xformInCoordBound a0) (ha1 : xformInCoordBound a1) (ha2 : xformInCoordBound a2)
    (hb0 : xformInCoordBound b0) (hb1 : xformInCoordBound b1) (hb2 : xformInCoordBound b2) :
    -(206158430208 : Int) ≤ a0 * b0 + a1 * b1 + a2 * b2 ∧
    a0 * b0 + a1 * b1 + a2 * b2 ≤ 206158430208 := by
  have h0 := xform_coord_prod_bound ha0 hb0
  have h1 := xform_coord_prod_bound ha1 hb1
  have h2 := xform_coord_prod_bound ha2 hb2
  omega

/-- Exact determinant & `s³` overflow safety: `M.Bounded → |det(M)|, |s³| < 2^57 << 2^63`. -/
public theorem xform_mat_det_in_i64 {M : XformMat3Model} (hB : M.Bounded) :
    -(2 ^ 62 : Int) ≤ M.detInt ∧ M.detInt < 2 ^ 62 ∧
    -(2 ^ 62 : Int) ≤ M.s * M.s * M.s ∧ M.s * M.s * M.s < 2 ^ 62 := by
  rcases hB with ⟨hs1, hs2, hm00, hm01, hm02, hm10, hm11, hm12, hm20, hm21, hm22, _, _, _⟩
  have hc0a := xform_coord_prod_bound hm11 hm22
  have hc0b := xform_coord_prod_bound hm12 hm21
  have hc1a := xform_coord_prod_bound hm10 hm22
  have hc1b := xform_coord_prod_bound hm12 hm20
  have hc2a := xform_coord_prod_bound hm10 hm21
  have hc2b := xform_coord_prod_bound hm11 hm20
  have ht0 := abs_mul_le hm00 (b := M.m11 * M.m22 - M.m12 * M.m21) (B := 137438953472)
    ⟨by omega, by omega⟩
  have ht1 := abs_mul_le hm01 (b := M.m10 * M.m22 - M.m12 * M.m20) (B := 137438953472)
    ⟨by omega, by omega⟩
  have ht2 := abs_mul_le hm02 (b := M.m10 * M.m21 - M.m11 * M.m20) (B := 137438953472)
    ⟨by omega, by omega⟩
  have hsB : xformInCoordBound M.s := ⟨by unfold xformCoordBound; omega, hs2⟩
  have hs2B := xform_coord_prod_bound hsB hsB
  have hs3B := abs_mul_le hs2B hsB
  unfold XformMat3Model.detInt xformCoordBound at *
  refine ⟨by omega, by omega, by omega, by omega⟩

/-- Exact vertex-transform `i64` range safety (`|x', y', z'| < 2^39 << 2^63`). -/
public theorem xform_applyVert_in_i64 {M : XformMat3Model} {v : XformVertModel}
    (hB : M.Bounded) (hv : XformVertWf v) :
    let v' := xformApplyVert M v;
    -(2 ^ 62 : Int) ≤ v'.x ∧ v'.x < 2 ^ 62 ∧
    -(2 ^ 62 : Int) ≤ v'.y ∧ v'.y < 2 ^ 62 ∧
    -(2 ^ 62 : Int) ≤ v'.z ∧ v'.z < 2 ^ 62 ∧
    -(2 ^ 62 : Int) ≤ v'.w ∧ v'.w < 2 ^ 62 := by
  intro v'
  rcases hB with ⟨hs1, hs2, hm00, hm01, hm02, hm10, hm11, hm12, hm20, hm21, hm22, htx, hty, htz⟩
  rcases hv with ⟨hvx, hvy, hvz, _⟩
  have h0 := xform_dot3_bound hm00 hm01 hm02 hvx hvy hvz
  have h1 := xform_dot3_bound hm10 hm11 hm12 hvx hvy hvz
  have h2 := xform_dot3_bound hm20 hm21 hm22 hvx hvy hvz
  dsimp only [v', xformApplyVert]; unfold xformInCoordBound xformCoordBound at *
  refine ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩

/-- Exact plane-transform `i64` range safety (`|na,nb,nc| < 2^38`, `|nd| < 2^63`). -/
public theorem xform_applyPlane_in_i64 {M : XformMat3Model} {pl : XformPlaneModel}
    (hB : M.Bounded) (hpl : XformPlaneWf (decide (M.s ≠ 1)) pl) (instId mir : Nat) :
    let pl' := xformApplyPlane M instId mir pl;
    -(2 ^ 63 : Int) ≤ pl'.a ∧ pl'.a < 2 ^ 63 ∧
    -(2 ^ 63 : Int) ≤ pl'.b ∧ pl'.b < 2 ^ 63 ∧
    -(2 ^ 63 : Int) ≤ pl'.c ∧ pl'.c < 2 ^ 63 ∧
    -(2 ^ 63 : Int) ≤ pl'.d ∧ pl'.d < 2 ^ 63 ∧
    -(2 ^ 63 : Int) ≤ pl'.scale ∧ pl'.scale < 2 ^ 63 := by
  intro pl'
  rcases hB with ⟨hs1, hs2, hm00, hm01, hm02, hm10, hm11, hm12, hm20, hm21, hm22, htx, hty, htz⟩
  rcases hpl with ⟨hpa, hpb, hpc, _, hpd, _⟩
  have hna := xform_dot3_bound hm00 hm01 hm02 hpa hpb hpc
  have hnb := xform_dot3_bound hm10 hm11 hm12 hpa hpb hpc
  have hnc := xform_dot3_bound hm20 hm21 hm22 hpa hpb hpc
  have hnt0 := abs_mul_le hna htx
  have hnt1 := abs_mul_le hnb hty
  have hnt2 := abs_mul_le hnc htz
  have hsB : xformInCoordBound M.s := ⟨by unfold xformCoordBound; omega, hs2⟩
  have hs2B := xform_coord_prod_bound hsB hsB
  have hs2d : -(4611686018427387904 : Int) ≤ M.s * M.s * pl.d ∧
      M.s * M.s * pl.d ≤ 4611686018427387904 := by
    by_cases hsEq : M.s = 1
    · simp only [hsEq, ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true, ↓reduceIte]
        at hpd
      rw [hsEq]; unfold xformInPlaneD38Bound xformPlaneD38Bound at hpd; omega
    · simp only [hsEq, ne_eq, not_false_eq_true, decide_true, ↓reduceIte] at hpd
      have h := abs_mul_le hs2B hpd
      simpa [xformPlaneD26Bound] using h
  dsimp only [pl', xformApplyPlane]; unfold xformCoordBound at *
  refine ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega,
    by omega, by omega⟩

/-- Exact linear-array shift `i64` safety (`|k * dx| ≤ |(n-1) * dx| ≤ 2^18` for `k < n`). -/
public theorem xform_linear_step_k_bound {dx : Int} {n k : Nat} (hk : k < n)
    (hmax : xformInCoordBound (((n - 1 : Nat) : Int) * dx)) :
    xformInCoordBound ((k : Int) * dx) := by
  have hkLe : (k : Int) ≤ ((n - 1 : Nat) : Int) := by omega
  have h0 : (0 : Int) ≤ (k : Int) := Int.natCast_nonneg k
  rcases hmax with ⟨hlo, hhi⟩
  by_cases hdx : 0 ≤ dx
  · have h1 : 0 ≤ (k : Int) * dx := Int.mul_nonneg h0 hdx
    have h2 : (k : Int) * dx ≤ ((n - 1 : Nat) : Int) * dx := Int.mul_le_mul_of_nonneg_right hkLe hdx
    unfold xformInCoordBound xformCoordBound at *; omega
  · have hdx' : 0 ≤ -dx := by omega
    have h1 : 0 ≤ (k : Int) * (-dx) := Int.mul_nonneg h0 hdx'
    have h2 : (k : Int) * (-dx) ≤ ((n - 1 : Nat) : Int) * (-dx) :=
      Int.mul_le_mul_of_nonneg_right hkLe hdx'
    have he1 : (k : Int) * (-dx) = -((k : Int) * dx) := by grind
    have he2 : ((n - 1 : Nat) : Int) * (-dx) = -(((n - 1 : Nat) : Int) * dx) := by grind
    unfold xformInCoordBound xformCoordBound at *; omega

/-! ## 2. Exact `CReal³` Linear Algebra: Orthogonal, Cayley, Quaternion, Mirror, & Compose -/

/-- Rigid (`det = +s³`) and mirror (`det = -s³`) classifications are mutually exclusive. -/
public theorem xform_ortho_rigid_mirror_disjoint {M : XformMat3Model} :
    ¬ (XformOrthoRigid M ∧ XformOrthoMirror M) := by
  rintro ⟨⟨⟨hs1, _⟩, _, hd1⟩, ⟨_, _, hd2⟩⟩
  have hpos : 0 < M.s * M.s * M.s := Int.mul_pos (Int.mul_pos (by omega) (by omega)) (by omega)
  omega

/-- **Soundness of `brep_xform_check_ortho_mat`:**
Passing `XformOrthoOk M` guarantees `Q = M / s ∈ O(3)` (`Q^T Q = I`, `Q Q^T = I`),
`det Q = +1` (rigid) or `-1` (mirror), and exact Euclidean isometry on `CReal³`. -/
public theorem xform_check_ortho_sound {M : XformMat3Model} (hOk : XformOrthoOk M) :
    let Q := xformMat3ToReal M
    IsOrthogonal3 Q ∧
    mat3Mul Q (mat3Transpose Q) = mat3Id ∧
    (XformOrthoRigid M → mat3Det Q = (1 : CReal)) ∧
    (XformOrthoMirror M → mat3Det Q = (-1 : CReal)) ∧
    (∀ p q : Pt3Real, distSq (xformApplyReal M p) (xformApplyReal M q) = distSq p q) := by
  have ⟨hB, hO⟩ : M.Bounded ∧ M.OrthoCols :=
    hOk.elim (fun h => ⟨h.1, h.2.1⟩) (fun h => ⟨h.1, h.2.1⟩)
  have hsPos : 0 < M.s := by have := hB.1; omega
  have hsNe : CReal.ofRat (M.s : Rat) ≠ (0 : CReal) := ofInt_pos_ne_zero hsPos
  have hOrtho : IsOrthogonal3 (xformMat3ToReal M) := by
    rcases hO with ⟨c00, c11, c22, c01, c02, c12⟩
    have r00 := congrArg (fun z : Int => CReal.ofRat (z : Rat)) c00
    have r11 := congrArg (fun z : Int => CReal.ofRat (z : Rat)) c11
    have r22 := congrArg (fun z : Int => CReal.ofRat (z : Rat)) c22
    have r01 := congrArg (fun z : Int => CReal.ofRat (z : Rat)) c01
    have r02 := congrArg (fun z : Int => CReal.ofRat (z : Rat)) c02
    have r12 := congrArg (fun z : Int => CReal.ofRat (z : Rat)) c12
    simp only [ofInt_cast_add, ofInt_cast_mul, ofInt_zero_eq] at r00 r11 r22 r01 r02 r12
    unfold IsOrthogonal3 mat3Mul mat3Transpose xformMat3ToReal mat3Id
    rw [creal_div_sq_sum hsNe r00, creal_div_dot_zero hsNe r01, creal_div_dot_zero hsNe r02,
      creal_div_dot_zero_symm hsNe r01, creal_div_sq_sum hsNe r11,
      creal_div_dot_zero hsNe r12, creal_div_dot_zero_symm hsNe r02,
      creal_div_dot_zero_symm hsNe r12, creal_div_sq_sum hsNe r22]
  have hMulT := isOrthogonal3_mul_transpose hOrtho
  have hDetR : XformOrthoRigid M → mat3Det (xformMat3ToReal M) = (1 : CReal) := by
    intro hR
    have rd := congrArg (fun z : Int => CReal.ofRat (z : Rat)) hR.2.2
    unfold XformMat3Model.detInt at rd
    simp only [ofInt_cast_add, ofInt_cast_sub, ofInt_cast_mul] at rd
    unfold mat3Det xformMat3ToReal
    grind
  have hDetM : XformOrthoMirror M → mat3Det (xformMat3ToReal M) = (-1 : CReal) := by
    intro hMir
    have rd := congrArg (fun z : Int => CReal.ofRat (z : Rat)) hMir.2.2
    unfold XformMat3Model.detInt at rd
    simp only [ofInt_cast_add, ofInt_cast_sub, ofInt_cast_mul, ofInt_cast_neg] at rd
    unfold mat3Det xformMat3ToReal
    grind
  have hIso : ∀ p q : Pt3Real, distSq (xformApplyReal M p) (xformApplyReal M q) = distSq p q :=
    fun p q => affineApply3_isometry hOrtho (xformTransToReal M) p q
  exact ⟨hOrtho, hMulT, hDetR, hDetM, hIso⟩

/-- **Exact Z-axis Cayley Generator Soundness:**
Always produces `XformOrthoRigid` (`Q ∈ SO(3)`, `det = +s³`) and fixes center `(cx, cy, cz)`. -/
public theorem xform_cayley_rot_z_ortho {p q cx cy cz : Int}
    (hv : XformCayleyRotZValid p q cx cy cz) :
    let M := xformMakeCayleyRotZ p q cx cy cz
    XformOrthoRigid M ∧
    IsProperRotation3 (xformMat3ToReal M) ∧
    xformApplyReal M (CReal.ofRat (cx : Rat), CReal.ofRat (cy : Rat), CReal.ofRat (cz : Rat)) =
      (CReal.ofRat (cx : Rat), CReal.ofRat (cy : Rat), CReal.ofRat (cz : Rat)) := by
  rcases hv with ⟨hp1, hp2, hq1, hq2, _, _, _, htx, hty⟩
  have hpp : 0 ≤ p * p ∧ p * p ≤ 65536 := by
    have := abs_mul_le (A := 256) (B := 256) ⟨hp1, hp2⟩ ⟨hp1, hp2⟩
    exact ⟨int_sq_nonneg p, by omega⟩
  have hqq : 1 ≤ q * q ∧ q * q ≤ 65536 := by
    have := abs_mul_le (A := 256) (B := 256) ⟨by omega, hq2⟩ ⟨by omega, hq2⟩
    exact ⟨int_sq_ge_one hq1, by omega⟩
  have hpq : -(65536 : Int) ≤ p * q ∧ p * q ≤ 65536 :=
    abs_mul_le (A := 256) (B := 256) ⟨hp1, hp2⟩ ⟨by omega, hq2⟩
  have h2pq : -(131072 : Int) ≤ 2 * p * q ∧ 2 * p * q ≤ 131072 := by
    rw [Int.mul_assoc]; omega
  have hRigid : XformOrthoRigid (xformMakeCayleyRotZ p q cx cy cz) := by
    refine ⟨?_, ?_, ?_⟩
    · dsimp only [XformMat3Model.Bounded, xformMakeCayleyRotZ] at *
      unfold xformInCoordBound xformCoordBound at *
      exact ⟨by omega, by omega,
        ⟨by omega, by omega⟩, ⟨by omega, by omega⟩, ⟨by omega, by omega⟩,
        ⟨by omega, by omega⟩, ⟨by omega, by omega⟩, ⟨by omega, by omega⟩,
        ⟨by omega, by omega⟩, ⟨by omega, by omega⟩, ⟨by omega, by omega⟩,
        htx, hty, ⟨by omega, by omega⟩⟩
    · dsimp only [XformMat3Model.OrthoCols, xformMakeCayleyRotZ]
      refine ⟨by grind, by grind, by grind, by grind, by grind, by grind⟩
    · dsimp only [XformMat3Model.detInt, xformMakeCayleyRotZ]; grind
  have hSnd := xform_check_ortho_sound (Or.inl hRigid)
  have hFix : xformApplyReal (xformMakeCayleyRotZ p q cx cy cz)
      (CReal.ofRat (cx : Rat), CReal.ofRat (cy : Rat), CReal.ofRat (cz : Rat)) =
      (CReal.ofRat (cx : Rat), CReal.ofRat (cy : Rat), CReal.ofRat (cz : Rat)) := by
    have hsNe : CReal.ofRat ((p * p + q * q : Int) : Rat) ≠ (0 : CReal) :=
      ofInt_pos_ne_zero (by omega)
    dsimp only [xformApplyReal, affineApply3, pt3Add, mat3MulVec, xformMat3ToReal,
      xformTransToReal, xformMakeCayleyRotZ]
    simp only [ofInt_cast_add, ofInt_cast_sub, ofInt_cast_mul, ofInt_cast_neg,
      ofInt_zero_eq, ofInt_two_eq] at hsNe ⊢
    refine Prod.ext (by grind) (Prod.ext (by grind) (by grind))
  exact ⟨hRigid, ⟨hSnd.1, hSnd.2.2.1 hRigid⟩, hFix⟩

/-- **Exact 3D Quaternion Cayley Generator Soundness:**
Always produces `XformOrthoRigid` (`Q ∈ SO(3)`, `det = +s³`). -/
public theorem xform_cayley_quat_ortho {w x y z : Int}
    (hv : XformCayleyQuatValid w x y z) :
    let M := xformMakeCayleyQuat w x y z
    XformOrthoRigid M ∧ IsProperRotation3 (xformMat3ToReal M) := by
  rcases hv with ⟨hw1, hw2, hx1, hx2, hy1, hy2, hz1, hz2, hsPos⟩
  have hww := abs_mul_le (A := 128) (B := 128) ⟨hw1, hw2⟩ ⟨hw1, hw2⟩
  have hxx := abs_mul_le (A := 128) (B := 128) ⟨hx1, hx2⟩ ⟨hx1, hx2⟩
  have hyy := abs_mul_le (A := 128) (B := 128) ⟨hy1, hy2⟩ ⟨hy1, hy2⟩
  have hzz := abs_mul_le (A := 128) (B := 128) ⟨hz1, hz2⟩ ⟨hz1, hz2⟩
  have hxy := abs_mul_le (A := 128) (B := 128) ⟨hx1, hx2⟩ ⟨hy1, hy2⟩
  have hwz := abs_mul_le (A := 128) (B := 128) ⟨hw1, hw2⟩ ⟨hz1, hz2⟩
  have hxz := abs_mul_le (A := 128) (B := 128) ⟨hx1, hx2⟩ ⟨hz1, hz2⟩
  have hwy := abs_mul_le (A := 128) (B := 128) ⟨hw1, hw2⟩ ⟨hy1, hy2⟩
  have hyz := abs_mul_le (A := 128) (B := 128) ⟨hy1, hy2⟩ ⟨hz1, hz2⟩
  have hwx := abs_mul_le (A := 128) (B := 128) ⟨hw1, hw2⟩ ⟨hx1, hx2⟩
  have hRigid : XformOrthoRigid (xformMakeCayleyQuat w x y z) := by
    refine ⟨?_, ?_, ?_⟩
    · dsimp only [XformMat3Model.Bounded, xformMakeCayleyQuat]
      unfold xformInCoordBound xformCoordBound
      exact ⟨by omega, by omega,
        ⟨by omega, by omega⟩, ⟨by omega, by omega⟩, ⟨by omega, by omega⟩,
        ⟨by omega, by omega⟩, ⟨by omega, by omega⟩, ⟨by omega, by omega⟩,
        ⟨by omega, by omega⟩, ⟨by omega, by omega⟩, ⟨by omega, by omega⟩,
        ⟨by omega, by omega⟩, ⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩
    · dsimp only [XformMat3Model.OrthoCols, xformMakeCayleyQuat]
      refine ⟨by grind, by grind, by grind, by grind, by grind, by grind⟩
    · dsimp only [XformMat3Model.detInt, xformMakeCayleyQuat]; grind
  have hSnd := xform_check_ortho_sound (Or.inl hRigid)
  exact ⟨hRigid, ⟨hSnd.1, hSnd.2.2.1 hRigid⟩⟩

/-- **Exact Householder Mirror Plane Generator Soundness:**
Always produces `XformOrthoMirror` (`det = -s³`), agrees identically with
`SuperpowersSet3.householderMat3Gen` / `mirrorPt3Gen`, and satisfies `Q² = I` & `T(T(p)) = p`! -/
public theorem xform_mirror_plane_ortho {nx ny nz d : Int}
    (hv : XformMirrorPlaneValid nx ny nz d) :
    let M := xformMakeMirrorPlane nx ny nz d
    let nR : Pt3Real := (CReal.ofRat (nx : Rat), CReal.ofRat (ny : Rat), CReal.ofRat (nz : Rat))
    XformOrthoMirror M ∧
    xformMat3ToReal M = householderMat3Gen nR ∧
    xformTransToReal M = pt3Scale (((2 : CReal) * CReal.ofRat (d : Rat)) / pt3NormSq nR) nR ∧
    mat3Mul (xformMat3ToReal M) (xformMat3ToReal M) = mat3Id ∧
    (∀ p : Pt3Real, xformApplyReal M (xformApplyReal M p) = p) := by
  rcases hv with ⟨hnx1, hnx2, hny1, hny2, hnz1, hnz2, hn2Pos, hn2Le, _, htx, hty, htz⟩
  have hxx := abs_mul_le (A := 256) (B := 256) ⟨hnx1, hnx2⟩ ⟨hnx1, hnx2⟩
  have hyy := abs_mul_le (A := 256) (B := 256) ⟨hny1, hny2⟩ ⟨hny1, hny2⟩
  have hzz := abs_mul_le (A := 256) (B := 256) ⟨hnz1, hnz2⟩ ⟨hnz1, hnz2⟩
  have hxy := abs_mul_le (A := 256) (B := 256) ⟨hnx1, hnx2⟩ ⟨hny1, hny2⟩
  have hxz := abs_mul_le (A := 256) (B := 256) ⟨hnx1, hnx2⟩ ⟨hnz1, hnz2⟩
  have hyz := abs_mul_le (A := 256) (B := 256) ⟨hny1, hny2⟩ ⟨hnz1, hnz2⟩
  have h2xx : 0 ≤ 2 * nx * nx ∧ 2 * nx * nx ≤ 131072 := by
    rw [Int.mul_assoc]; have := int_sq_nonneg nx; omega
  have h2yy : 0 ≤ 2 * ny * ny ∧ 2 * ny * ny ≤ 131072 := by
    rw [Int.mul_assoc]; have := int_sq_nonneg ny; omega
  have h2zz : 0 ≤ 2 * nz * nz ∧ 2 * nz * nz ≤ 131072 := by
    rw [Int.mul_assoc]; have := int_sq_nonneg nz; omega
  have h2xy : -(131072 : Int) ≤ 2 * nx * ny ∧ 2 * nx * ny ≤ 131072 := by rw [Int.mul_assoc]; omega
  have h2xz : -(131072 : Int) ≤ 2 * nx * nz ∧ 2 * nx * nz ≤ 131072 := by rw [Int.mul_assoc]; omega
  have h2yx : -(131072 : Int) ≤ 2 * ny * nx ∧ 2 * ny * nx ≤ 131072 := by
    rw [Int.mul_assoc, Int.mul_comm ny nx]; omega
  have h2yz : -(131072 : Int) ≤ 2 * ny * nz ∧ 2 * ny * nz ≤ 131072 := by rw [Int.mul_assoc]; omega
  have h2zx : -(131072 : Int) ≤ 2 * nz * nx ∧ 2 * nz * nx ≤ 131072 := by
    rw [Int.mul_assoc, Int.mul_comm nz nx]; omega
  have h2zy : -(131072 : Int) ≤ 2 * nz * ny ∧ 2 * nz * ny ≤ 131072 := by
    rw [Int.mul_assoc, Int.mul_comm nz ny]; omega
  have hMir : XformOrthoMirror (xformMakeMirrorPlane nx ny nz d) := by
    refine ⟨?_, ?_, ?_⟩
    · dsimp only [XformMat3Model.Bounded, xformMakeMirrorPlane]
      unfold xformInCoordBound xformCoordBound xformMirrorNormSqBound at *
      exact ⟨by omega, by omega,
        ⟨by omega, by omega⟩, ⟨by omega, by omega⟩, ⟨by omega, by omega⟩,
        ⟨by omega, by omega⟩, ⟨by omega, by omega⟩, ⟨by omega, by omega⟩,
        ⟨by omega, by omega⟩, ⟨by omega, by omega⟩, ⟨by omega, by omega⟩,
        htx, hty, htz⟩
    · dsimp only [XformMat3Model.OrthoCols, xformMakeMirrorPlane]
      refine ⟨by grind, by grind, by grind, by grind, by grind, by grind⟩
    · dsimp only [XformMat3Model.detInt, xformMakeMirrorPlane]; grind
  let nR : Pt3Real := (CReal.ofRat (nx : Rat), CReal.ofRat (ny : Rat), CReal.ofRat (nz : Rat))
  have hn2Ne : pt3NormSq nR ≠ (0 : CReal) := by
    have hNe := ofInt_pos_ne_zero hn2Pos
    simp only [ofInt_cast_add, ofInt_cast_mul] at hNe
    simpa [pt3NormSq, pt3Dot, nR] using hNe
  have hMatEq : xformMat3ToReal (xformMakeMirrorPlane nx ny nz d) = householderMat3Gen nR := by
    dsimp only [xformMat3ToReal, xformMakeMirrorPlane, householderMat3Gen, pt3NormSq, pt3Dot, nR]
    simp only [ofInt_cast_add, ofInt_cast_sub, ofInt_cast_mul, ofInt_cast_neg, ofInt_two_eq]
    have hNe := hn2Ne; dsimp only [pt3NormSq, pt3Dot, nR] at hNe
    congr 1 <;> grind
  have hTransEq : xformTransToReal (xformMakeMirrorPlane nx ny nz d) =
      pt3Scale (((2 : CReal) * CReal.ofRat (d : Rat)) / pt3NormSq nR) nR := by
    dsimp only [xformTransToReal, xformMakeMirrorPlane, pt3Scale, pt3NormSq, pt3Dot, nR]
    simp only [ofInt_cast_add, ofInt_cast_mul, ofInt_two_eq]
    have hNe := hn2Ne; dsimp only [pt3NormSq, pt3Dot, nR] at hNe
    refine Prod.ext (by grind) (Prod.ext (by grind) (by grind))
  have hSq : mat3Mul (xformMat3ToReal (xformMakeMirrorPlane nx ny nz d))
      (xformMat3ToReal (xformMakeMirrorPlane nx ny nz d)) = mat3Id := by
    rw [hMatEq]; exact householderMat3Gen_mul_self hn2Ne
  have hInv : ∀ p : Pt3Real,
      xformApplyReal (xformMakeMirrorPlane nx ny nz d)
        (xformApplyReal (xformMakeMirrorPlane nx ny nz d) p) = p := fun p => by
    unfold xformApplyReal; rw [hMatEq, hTransEq]
    exact mirrorPt3Gen_involutive hn2Ne (CReal.ofRat (d : Rat)) p
  exact ⟨hMir, hMatEq, hTransEq, hSq, hInv⟩

/-- **Exact Affine Composition Soundness:**
Composing two validated `XformOrthoOk` matrices preserves orthogonality, multiplies determinant
signs, and satisfies `T_{a∘b}(p) = T_a(T_b(p))` over `CReal³`. -/
public theorem xform_compose_mat_ortho {a b : XformMat3Model} (hv : XformComposeValid a b) :
    (∀ ds : Int,
      ((XformOrthoRigid a ∧ XformOrthoRigid b ∨ XformOrthoMirror a ∧ XformOrthoMirror b) →
        XformOrthoRigid (xformComposeMat a b ds)) ∧
      ((XformOrthoRigid a ∧ XformOrthoMirror b ∨ XformOrthoMirror a ∧ XformOrthoRigid b) →
        XformOrthoMirror (xformComposeMat a b ds)) ∧
      xformMat3ToReal (xformComposeMat a b ds) = mat3Mul (xformMat3ToReal a) (xformMat3ToReal b) ∧
      (∀ p : Pt3Real,
        xformApplyReal (xformComposeMat a b ds) p = xformApplyReal a (xformApplyReal b p))) := by
  rcases hv with ⟨hA, hB, hBd⟩
  have hBA : a.Bounded := hA.elim (·.1) (·.1)
  have hBB : b.Bounded := hB.elim (·.1) (·.1)
  have hsaPos : 0 < a.s := by have := hBA.1; omega
  have hsbPos : 0 < b.s := by have := hBB.1; omega
  have hsaNe : CReal.ofRat (a.s : Rat) ≠ (0 : CReal) := ofInt_pos_ne_zero hsaPos
  have hsbNe : CReal.ofRat (b.s : Rat) ≠ (0 : CReal) := ofInt_pos_ne_zero hsbPos
  intro ds
  have hBdDs : (xformComposeMat a b ds).Bounded := hBd
  have hMatMul : xformMat3ToReal (xformComposeMat a b ds) =
      mat3Mul (xformMat3ToReal a) (xformMat3ToReal b) := by
    unfold xformMat3ToReal xformComposeMat mat3Mul
    simp only [ofInt_cast_add, ofInt_cast_mul]
    congr 1 <;> grind
  have hOrthoA := (xform_check_ortho_sound hA).1
  have hOrthoB := (xform_check_ortho_sound hB).1
  have hOrthoC : IsOrthogonal3 (xformMat3ToReal (xformComposeMat a b ds)) := by
    rw [hMatMul]; exact isOrthogonal3_mul hOrthoA hOrthoB
  have hColsC : (xformComposeMat a b ds).OrthoCols := by
    have hsabNe : CReal.ofRat ((a.s * b.s : Int) : Rat) ≠ (0 : CReal) :=
      ofInt_pos_ne_zero (Int.mul_pos hsaPos hsbPos)
    have hO : mat3Mul (mat3Transpose (xformMat3ToReal (xformComposeMat a b ds)))
        (xformMat3ToReal (xformComposeMat a b ds)) = mat3Id := hOrthoC
    let C := xformComposeMat a b ds
    have hEqInt : ∀ (x y : Int), CReal.ofRat (x : Rat) = CReal.ofRat (y : Rat) → x = y :=
      fun x y h => Rat.intCast_inj.mp (CReal.ofRat_inj.mp h)
    have h00 := congrArg Mat3Real.r00 hO
    have h11 := congrArg Mat3Real.r11 hO
    have h22 := congrArg Mat3Real.r22 hO
    have h01 := congrArg Mat3Real.r01 hO
    have h02 := congrArg Mat3Real.r02 hO
    have h12 := congrArg Mat3Real.r12 hO
    dsimp only [mat3Mul, mat3Transpose, xformMat3ToReal, mat3Id] at h00 h11 h22 h01 h02 h12
    refine ⟨hEqInt _ _ ?_, hEqInt _ _ ?_, hEqInt _ _ ?_,
            hEqInt _ _ ?_, hEqInt _ _ ?_, hEqInt _ _ ?_⟩
    · simp only [ofInt_cast_add, ofInt_cast_mul]; exact creal_div_sq_eq hsabNe h00
    · simp only [ofInt_cast_add, ofInt_cast_mul]; exact creal_div_sq_eq hsabNe h11
    · simp only [ofInt_cast_add, ofInt_cast_mul]; exact creal_div_sq_eq hsabNe h22
    · simp only [ofInt_cast_add, ofInt_cast_mul, ofInt_zero_eq]
      exact creal_div_dot_eq_zero hsabNe h01
    · simp only [ofInt_cast_add, ofInt_cast_mul, ofInt_zero_eq]
      exact creal_div_dot_eq_zero hsabNe h02
    · simp only [ofInt_cast_add, ofInt_cast_mul, ofInt_zero_eq]
      exact creal_div_dot_eq_zero hsabNe h12
  have hDetMul : (xformComposeMat a b ds).detInt = a.detInt * b.detInt := by
    have hd := mat3Det_mul (xformMat3ToReal a) (xformMat3ToReal b)
    rw [← hMatMul] at hd
    have hEqInt : ∀ (x y : Int), CReal.ofRat (x : Rat) = CReal.ofRat (y : Rat) → x = y :=
      fun x y h => Rat.intCast_inj.mp (CReal.ofRat_inj.mp h)
    apply hEqInt
    dsimp only [mat3Det, xformMat3ToReal] at hd
    dsimp only [XformMat3Model.detInt, xformComposeMat] at hd ⊢
    simp only [ofInt_cast_add, ofInt_cast_sub, ofInt_cast_mul] at hd ⊢
    grind
  have hRigid : (XformOrthoRigid a ∧ XformOrthoRigid b ∨ XformOrthoMirror a ∧ XformOrthoMirror b) →
      XformOrthoRigid (xformComposeMat a b ds) := fun h => by
    refine ⟨hBdDs, hColsC, ?_⟩
    rw [hDetMul]
    rcases h with ⟨ha, hb⟩ | ⟨ha, hb⟩
    · rw [ha.2.2, hb.2.2]; dsimp [xformComposeMat]; grind
    · rw [ha.2.2, hb.2.2]; dsimp [xformComposeMat]; grind
  have hMir : (XformOrthoRigid a ∧ XformOrthoMirror b ∨ XformOrthoMirror a ∧ XformOrthoRigid b) →
      XformOrthoMirror (xformComposeMat a b ds) := fun h => by
    refine ⟨hBdDs, hColsC, ?_⟩
    rw [hDetMul]
    rcases h with ⟨ha, hb⟩ | ⟨ha, hb⟩
    · rw [ha.2.2, hb.2.2]; dsimp [xformComposeMat]; grind
    · rw [ha.2.2, hb.2.2]; dsimp [xformComposeMat]; grind
  have hAct : ∀ p : Pt3Real,
      xformApplyReal (xformComposeMat a b ds) p =
        xformApplyReal a (xformApplyReal b p) := fun p => by
    rcases p with ⟨px, py, pz⟩
    unfold xformApplyReal affineApply3 pt3Add mat3MulVec xformMat3ToReal xformTransToReal
      xformComposeMat
    simp only [ofInt_cast_add, ofInt_cast_mul]
    refine Prod.ext (by grind) (Prod.ext (by grind) (by grind))
  exact ⟨hRigid, hMir, hMatMul, hAct⟩

/-! ## 3. Exact `CReal³` Vertex, Plane Half-Space, & `Set3` Homomorphisms -/

/-- Exact vertex homomorphism: `Pt(xformApplyVert M v) = T_M(Pt v)`. -/
public theorem xform_apply_vert_exact {M : XformMat3Model} {v : XformVertModel}
    (hOk : XformOrthoOk M) (hv : XformVertWf v) :
    xformVertToReal (xformApplyVert M v) = xformApplyReal M (xformVertToReal v) := by
  have hsPos : 0 < M.s := by rcases hOk with h | h <;> (have := h.1.1; omega)
  have hsNe : CReal.ofRat (M.s : Rat) ≠ (0 : CReal) := ofInt_pos_ne_zero hsPos
  have hw : v.w = 1 := hv.2.2.2
  unfold xformVertToReal xformApplyVert xformApplyReal affineApply3 pt3Add mat3MulVec
    xformMat3ToReal xformTransToReal
  rw [hw]
  simp only [ofInt_cast_add, ofInt_cast_mul, ofInt_one_eq]
  refine Prod.ext (by grind) (Prod.ext (by grind) (by grind))

/-- **Exact `CReal³` Plane Half-Space Homomorphism (BOTH `det = +1` AND `det = -1`!):**
`evalPlane(M(pl), T_M(p)) = s² · evalPlane(pl, p)` for every validated orthogonal or mirror `M`. -/
public theorem xform_apply_plane_halfspace_exact {M : XformMat3Model} {pl : XformPlaneModel}
    (hOk : XformOrthoOk M) (hsc : pl.scale = 1) (instId mir : Nat) (p : Pt3Real) :
    xformPlaneEvalReal (xformApplyPlane M instId mir pl) (xformApplyReal M p) =
      CReal.ofRat (M.s : Rat) * CReal.ofRat (M.s : Rat) * xformPlaneEvalReal pl p := by
  have ⟨hB, hO⟩ : M.Bounded ∧ M.OrthoCols :=
    hOk.elim (fun h => ⟨h.1, h.2.1⟩) (fun h => ⟨h.1, h.2.1⟩)
  have hsNe : CReal.ofRat (M.s : Rat) ≠ (0 : CReal) := ofInt_pos_ne_zero (by have := hB.1; omega)
  rcases hO with ⟨c00, c11, c22, c01, c02, c12⟩
  have r00 := congrArg (fun z : Int => CReal.ofRat (z : Rat)) c00
  have r11 := congrArg (fun z : Int => CReal.ofRat (z : Rat)) c11
  have r22 := congrArg (fun z : Int => CReal.ofRat (z : Rat)) c22
  have r01 := congrArg (fun z : Int => CReal.ofRat (z : Rat)) c01
  have r02 := congrArg (fun z : Int => CReal.ofRat (z : Rat)) c02
  have r12 := congrArg (fun z : Int => CReal.ofRat (z : Rat)) c12
  simp only [ofInt_cast_add, ofInt_cast_mul, ofInt_zero_eq] at r00 r11 r22 r01 r02 r12
  rcases p with ⟨px, py, pz⟩
  unfold xformPlaneEvalReal xformApplyPlane xformApplyReal affineApply3 pt3Add mat3MulVec
    xformMat3ToReal xformTransToReal
  rw [hsc]
  simp only [ofInt_cast_add, ofInt_cast_sub, ofInt_cast_mul, ofInt_one_eq]
  rw [creal_mul_aff hsNe, creal_mul_aff hsNe, creal_mul_aff hsNe]
  have h1 : (1 : CReal) * px = px := CReal.one_mul px
  have h2 : (1 : CReal) * py = py := CReal.one_mul py
  have h3 : (1 : CReal) * pz = pz := CReal.one_mul pz
  rw [h1, h2, h3]
  exact creal_plane_xform_alg r00 r11 r22 r01 r02 r12

/-- Exact `Set3` half-space image: `HalfSpace(M(pl)) = TransformSet3 Q τ (HalfSpace pl)`. -/
public theorem xform_apply_plane_set3_exact {M : XformMat3Model} {pl : XformPlaneModel}
    (hOk : XformOrthoOk M) (hsc : pl.scale = 1) (instId mir : Nat) :
    SetEq3 (XformHalfSpaceSet3 (xformApplyPlane M instId mir pl))
      (TransformSet3 (xformMat3ToReal M) (xformTransToReal M) (XformHalfSpaceSet3 pl)) := by
  have hsPos : 0 < M.s := by rcases hOk with h | h <;> (have := h.1.1; omega)
  have hsRPos : (0 : CReal) < CReal.ofRat (M.s : Rat) := ofInt_pos hsPos
  have hs2Pos : (0 : CReal) < CReal.ofRat (M.s : Rat) * CReal.ofRat (M.s : Rat) :=
    xp_mul_pos hsRPos hsRPos
  have hOrtho := (xform_check_ortho_sound hOk).1
  intro p
  rw [transformSet3_iff_pullback hOrtho]
  let q := affineInvApply3 (xformMat3ToReal M) (xformTransToReal M) p
  have hpEq : xformApplyReal M q = p := affineApply3_inv_right hOrtho (xformTransToReal M) p
  have hEv := xform_apply_plane_halfspace_exact hOk hsc instId mir q
  rw [hpEq] at hEv
  unfold XformHalfSpaceSet3
  rw [hEv]
  constructor
  · intro hle
    apply Classical.byContradiction; intro hgt
    have hpos : (0 : CReal) < xformPlaneEvalReal pl q := by grind
    have := xp_mul_pos hs2Pos hpos
    grind
  · intro hle
    have := CReal.mul_le_mul_of_nonneg_left hle hs2Pos.1
    grind

/-- Exact linear-shift vertex homomorphism. -/
public theorem xform_shift_vert_exact {v : XformVertModel} (hv : XformVertWf v)
    (sx sy sz : Int) :
    xformVertToReal (xformShiftVert sx sy sz v) =
      affineApply3 mat3Id (CReal.ofRat (sx : Rat), CReal.ofRat (sy : Rat), CReal.ofRat (sz : Rat))
        (xformVertToReal v) := by
  have hw : v.w = 1 := hv.2.2.2
  unfold xformVertToReal xformShiftVert affineApply3 pt3Add mat3MulVec mat3Id
  rw [hw]; simp only [ofInt_cast_add, ofInt_one_eq]
  refine Prod.ext (by grind) (Prod.ext (by grind) (by grind))

/-- Exact linear-shift plane half-space homomorphism. -/
public theorem xform_shift_plane_halfspace_exact {pl : XformPlaneModel} (hsc : pl.scale = 1)
    (sx sy sz : Int) (instId : Nat) (p : Pt3Real) :
    xformPlaneEvalReal (xformShiftPlane sx sy sz instId pl)
      (affineApply3 mat3Id
        (CReal.ofRat (sx : Rat), CReal.ofRat (sy : Rat), CReal.ofRat (sz : Rat)) p) =
      xformPlaneEvalReal pl p := by
  rcases p with ⟨px, py, pz⟩
  unfold xformPlaneEvalReal xformShiftPlane affineApply3 pt3Add mat3MulVec mat3Id
  rw [hsc]; simp only [ofInt_cast_add, ofInt_cast_sub, ofInt_cast_mul, ofInt_one_eq]; grind

/-- **Exact `Set3` Rigid Transform Soundness** (lifting `XformOrthoRigid` via `SuperpowersSet3`). -/
public theorem xform_rigid_set3_exact {M : XformMat3Model} (hR : XformOrthoRigid M)
    {S : Set3} (hReg : IsRegularClosed S) :
    let Q := xformMat3ToReal M
    let τ := xformTransToReal M
    IsProperRotation3 Q ∧
    IsRegularClosed (TransformSet3 Q τ S) ∧
    SetEq3 (Boundary (TransformSet3 Q τ S)) (TransformSet3 Q τ (Boundary S)) ∧
    (∀ (op : BoolOp) (T : Set3),
      SetEq3 (TransformSet3 Q τ (RegOp op S T))
        (RegOp op (TransformSet3 Q τ S) (TransformSet3 Q τ T))) := by
  have hSnd := xform_check_ortho_sound (Or.inl hR)
  exact ⟨⟨hSnd.1, hSnd.2.2.1 hR⟩,
    transformSet3_preserves_regular hSnd.1 (xformTransToReal M) hReg,
    transformSet3_preserves_boundary hSnd.1 (xformTransToReal M) S,
    fun op T => transformSet3_commutes_regOp hSnd.1 (xformTransToReal M) op S T⟩

/-- **Exact `Set3` Mirror Soundness** (bridges `xformMakeMirrorPlane` to `MirrorSet3Gen`!). -/
public theorem xform_mirror_set3_exact {nx ny nz d : Int} (hv : XformMirrorPlaneValid nx ny nz d)
    (S : Set3) :
    let M := xformMakeMirrorPlane nx ny nz d
    let nR : Pt3Real := (CReal.ofRat (nx : Rat), CReal.ofRat (ny : Rat), CReal.ofRat (nz : Rat))
    SetEq3 (TransformSet3 (xformMat3ToReal M) (xformTransToReal M) S)
      (MirrorSet3Gen nR (CReal.ofRat (d : Rat)) S) ∧
    SetEq3 (TransformSet3 (xformMat3ToReal M) (xformTransToReal M)
      (TransformSet3 (xformMat3ToReal M) (xformTransToReal M) S)) S := by
  have hMir := xform_mirror_plane_ortho hv
  let nR : Pt3Real := (CReal.ofRat (nx : Rat), CReal.ofRat (ny : Rat), CReal.ofRat (nz : Rat))
  have hn2Ne : pt3NormSq nR ≠ (0 : CReal) := by
    have hNe := ofInt_pos_ne_zero hv.2.2.2.2.2.2.1
    simp only [ofInt_cast_add, ofInt_cast_mul] at hNe
    simpa [pt3NormSq, pt3Dot, nR] using hNe
  have hEq : SetEq3 (TransformSet3 (xformMat3ToReal (xformMakeMirrorPlane nx ny nz d))
      (xformTransToReal (xformMakeMirrorPlane nx ny nz d)) S)
      (MirrorSet3Gen nR (CReal.ofRat (d : Rat)) S) := fun p => by
    unfold MirrorSet3Gen; rw [hMir.2.1, hMir.2.2.1]
  have hInv : SetEq3
      (TransformSet3 (xformMat3ToReal (xformMakeMirrorPlane nx ny nz d))
        (xformTransToReal (xformMakeMirrorPlane nx ny nz d))
        (TransformSet3 (xformMat3ToReal (xformMakeMirrorPlane nx ny nz d))
          (xformTransToReal (xformMakeMirrorPlane nx ny nz d)) S)) S := by
    intro p
    have h1 := transformSet3_congr (xformMat3ToReal (xformMakeMirrorPlane nx ny nz d))
      (xformTransToReal (xformMakeMirrorPlane nx ny nz d)) hEq p
    have h2 : TransformSet3 (xformMat3ToReal (xformMakeMirrorPlane nx ny nz d))
        (xformTransToReal (xformMakeMirrorPlane nx ny nz d))
        (MirrorSet3Gen nR (CReal.ofRat (d : Rat)) S) p ↔
        MirrorSet3Gen nR (CReal.ofRat (d : Rat))
          (MirrorSet3Gen nR (CReal.ofRat (d : Rat)) S) p := by
      unfold MirrorSet3Gen; rw [hMir.2.1, hMir.2.2.1]
    exact (h1.trans h2).trans (mirrorSet3Gen_involutive hn2Ne (CReal.ofRat (d : Rat)) S p)
  exact ⟨hEq, hInv⟩

private theorem xp_isRegularClosed_union_of_closed {A B : Set3}
    (hA : IsRegularClosed A) (hB : IsRegularClosed B) :
    IsRegularClosed (fun p => A p ∨ B p) := by
  intro p
  have hC : IsClosed3 A ∧ IsClosed3 B := by
    have mkClosed : ∀ {S : Set3}, IsRegularClosed S → IsClosed3 S := fun hS q hq => by
      apply (hS q).mpr; intro r hr
      rcases hq (r / (2 : CReal)) (by grind) with ⟨y, hqy, hy⟩
      rcases (hS y).mp hy (r / (2 : CReal)) (by grind) with ⟨z, hyz, hz⟩
      refine ⟨z, ?_, hz⟩
      unfold Ball distSq at hqy hyz ⊢
      have := CReal.sq_nonneg ((q.1 - y.1) - (y.1 - z.1))
      have := CReal.sq_nonneg ((q.2.1 - y.2.1) - (y.2.1 - z.2.1))
      have := CReal.sq_nonneg ((q.2.2 - y.2.2) - (y.2.2 - z.2.2)); grind
    exact ⟨mkClosed hA, mkClosed hB⟩
  constructor
  · intro hp r hr
    rcases hp with hpa | hpb
    · rcases (hA p).mp hpa r hr with ⟨q, hball, hq⟩
      exact ⟨q, hball, by
        rcases hq with ⟨δ, hδ, hsub⟩; exact ⟨δ, hδ, fun z hz => Or.inl (hsub z hz)⟩⟩
    · rcases (hB p).mp hpb r hr with ⟨q, hball, hq⟩
      exact ⟨q, hball, by
        rcases hq with ⟨δ, hδ, hsub⟩; exact ⟨δ, hδ, fun z hz => Or.inr (hsub z hz)⟩⟩
  · intro hreg
    apply Classical.byContradiction; intro hnot
    have hna : ¬ A p := fun ha => hnot (Or.inl ha)
    have hnb : ¬ B p := fun hb => hnot (Or.inr hb)
    have hca : ¬ Closure A p := fun hc => hna (hC.1 p hc)
    have hcb : ¬ Closure B p := fun hc => hnb (hC.2 p hc)
    have ⟨ra, hra, hmissA⟩ : ∃ ra : CReal, (0 : CReal) < ra ∧ ∀ q, Ball p ra q → ¬ A q := by
      apply Classical.byContradiction; intro h; apply hca; intro r hr
      apply Classical.byContradiction; intro h2; apply h
      exact ⟨r, hr, fun q hq ha => h2 ⟨q, hq, ha⟩⟩
    have ⟨rb, hrb, hmissB⟩ : ∃ rb : CReal, (0 : CReal) < rb ∧ ∀ q, Ball p rb q → ¬ B q := by
      apply Classical.byContradiction; intro h; apply hcb; intro r hr
      apply Classical.byContradiction; intro h2; apply h
      exact ⟨r, hr, fun q hq hb => h2 ⟨q, hq, hb⟩⟩
    have hPick : ∃ r : CReal, (0 : CReal) < r ∧ r ≤ ra ∧ r ≤ rb := by
      rcases CReal.le_total ra rb with hle | hle
      · exact ⟨ra, hra, CReal.le_refl ra, hle⟩
      · exact ⟨rb, hrb, hle, CReal.le_refl rb⟩
    rcases hPick with ⟨r, hrPos, hrLeA, hrLeB⟩
    rcases hreg r hrPos with ⟨q, hball, hqInt⟩
    rcases hqInt with ⟨δ, hδ, hsub⟩
    have hqAB : A q ∨ B q := hsub q (by
      have hsq := xp_mul_pos hδ hδ; unfold Ball distSq; grind)
    have hballA : Ball p ra q := by
      unfold Ball at hball ⊢
      have := CReal.mul_le_mul_of_nonneg_left hrLeA hrPos.1
      have := CReal.mul_le_mul_of_nonneg_right hrLeA (CReal.le_trans hrPos.1 hrLeA); grind
    have hballB : Ball p rb q := by
      unfold Ball at hball ⊢
      have := CReal.mul_le_mul_of_nonneg_left hrLeB hrPos.1
      have := CReal.mul_le_mul_of_nonneg_right hrLeB (CReal.le_trans hrPos.1 hrLeB); grind
    rcases hqAB with hqa | hqb
    · exact hmissA q hballA hqa
    · exact hmissB q hballB hqb

private theorem xp_isRegularClosed_empty : IsRegularClosed (fun _ => False) := by
  intro p; constructor
  · intro h; exact False.elim h
  · intro h
    rcases h 1 cReal_zero_lt_one with ⟨q, _, ⟨δ, hδ, hsub⟩⟩
    exact hsub q (by have := xp_mul_pos hδ hδ; unfold Ball distSq; grind)

/-- **Exact Linear-Array `Set3` Regularity & Inductive Union Theorem:**
Every `nCopies`-fold linear array of a regular-closed solid `S` is regular-closed and equals the
exact finite union of shifted copies `⋃_{k < n} (S + k·step)`. -/
public theorem xform_linear_array_set3_union (step : Pt3Real) {S : Set3}
    (hReg : IsRegularClosed S) :
    ∀ n : Nat, IsRegularClosed (LinearArraySet3 step n S) ∧
      (∀ p : Pt3Real, LinearArraySet3 step (n + 1) S p ↔
        LinearArraySet3 step n S p ∨
        TransformSet3 mat3Id (pt3Scale (CReal.ofRat (Int.ofNat n)) step) S p) := by
  intro n
  have hStep : ∀ m : Nat, ∀ p : Pt3Real, LinearArraySet3 step (m + 1) S p ↔
      LinearArraySet3 step m S p ∨
      TransformSet3 mat3Id (pt3Scale (CReal.ofRat (Int.ofNat m)) step) S p := by
    intro m p; unfold LinearArraySet3; constructor
    · rintro ⟨k, hk, hT⟩
      by_cases hkm : k < m
      · exact Or.inl ⟨k, hkm, hT⟩
      · have heq : k = m := by omega
        subst heq; exact Or.inr hT
    · rintro (⟨k, hk, hT⟩ | hT)
      · exact ⟨k, by omega, hT⟩
      · exact ⟨m, by omega, hT⟩
  have hRegAll : ∀ m : Nat, IsRegularClosed (LinearArraySet3 step m S) := by
    intro m; induction m with
    | zero =>
      have hEmp : SetEq3 (LinearArraySet3 step 0 S) (fun _ => False) := fun p =>
        ⟨fun ⟨k, hk, _⟩ => by omega, False.elim⟩
      exact isRegularClosed_of_eq (setEq3_symm hEmp) xp_isRegularClosed_empty
    | succ k ih =>
      have hT := transformSet3_preserves_regular isOrthogonal3_id
        (pt3Scale (CReal.ofRat (Int.ofNat k)) step) hReg
      exact isRegularClosed_of_eq (setEq3_symm (hStep k))
        (xp_isRegularClosed_union_of_closed ih hT)
  exact ⟨hRegAll n, hStep n⟩

/-- **Exact Polar-Array `Set3` Regularity & Union Theorem:**
Every finite array of validated orthogonal matrices `mats` applied to a regular-closed solid `S`
produces a regular-closed finite union `⋃_{k < mats.length} T_{mats[k]}(S)`. -/
public theorem xform_polar_array_set3_union {mats : List XformMat3Model}
    (hMats : ∀ (k : Nat) (hk : k < mats.length), XformOrthoOk (mats[k]'hk))
    {S : Set3} (hReg : IsRegularClosed S) :
    IsRegularClosed (PolarMatsArraySet3 mats S) := by
  induction mats with
  | nil =>
    have hEmp : SetEq3 (PolarMatsArraySet3 [] S) (fun _ => False) := fun p =>
      ⟨fun ⟨k, hk, _⟩ => by simp at hk, False.elim⟩
    exact isRegularClosed_of_eq (setEq3_symm hEmp) xp_isRegularClosed_empty
  | cons m ms ih =>
    have hM0 : XformOrthoOk m := hMats 0 (by simp)
    have hTail : ∀ (k : Nat) (hk : k < ms.length), XformOrthoOk (ms[k]'hk) := fun k hk =>
      hMats (k + 1) (by simp; omega)
    have hReg0 := transformSet3_preserves_regular (xform_check_ortho_sound hM0).1
      (xformTransToReal m) hReg
    have hRegT := ih hTail
    have hEq : SetEq3 (PolarMatsArraySet3 (m :: ms) S)
        (fun p => TransformSet3 (xformMat3ToReal m) (xformTransToReal m) S p ∨
          PolarMatsArraySet3 ms S p) := by
      intro p; unfold PolarMatsArraySet3; constructor
      · rintro ⟨k, hk, hT⟩
        cases k with
        | zero => exact Or.inl hT
        | succ j => exact Or.inr ⟨j, by simp at hk; omega, hT⟩
      · rintro (hT | ⟨j, hj, hT⟩)
        · exact ⟨0, by simp, hT⟩
        · exact ⟨j + 1, by simp; omega, hT⟩
    exact isRegularClosed_of_eq (setEq3_symm hEq) (xp_isRegularClosed_union_of_closed hReg0 hRegT)

/-- **Bridge to `SuperpowersSet3.PolarArraySet3`:**
When `mats[k]` realize exact powers `Rstep^k` around center `c`, `PolarMatsArraySet3 mats S`
equals `SuperpowersSet3.PolarArraySet3 c mats.length Rstep S` identically! -/
public theorem xform_polar_array_matches_superpowers_set3 (c : Pt3Real) (Rstep : Mat3Real)
    (mats : List XformMat3Model) (S : Set3)
    (hPow : ∀ (k : Nat) (hk : k < mats.length),
      xformMat3ToReal (mats[k]'hk) = mat3Pow Rstep k ∧
      xformTransToReal (mats[k]'hk) = polarStepOffset c Rstep k) :
    SetEq3 (PolarMatsArraySet3 mats S) (PolarArraySet3 c mats.length Rstep S) := by
  intro p
  unfold PolarMatsArraySet3 PolarArraySet3 polarStepSet3
  constructor
  · rintro ⟨k, hk, hT⟩
    rcases hPow k hk with ⟨hR, hO⟩
    rw [hR, hO] at hT
    exact ⟨k, hk, hT⟩
  · rintro ⟨k, hk, hT⟩
    rcases hPow k hk with ⟨hR, hO⟩
    exact ⟨k, hk, by rw [hR, hO]; exact hT⟩

/-! ## 4. Watertight Topology Preservation By Construction (`XformHe` & `BRepRef`) -/

/-- **Single-Shell Watertightness Preservation (BOTH `det = +1` Rigid & `det = -1` Mirror!):**
If the input half-edge table is watertight, BOTH `mirror = false` (rigid) AND `mirror = true`
(`det = -1` reversed-cycle mirror) outputs of `brep_xform_produce_shell` are watertight! -/
public theorem xform_produce_shell_preserves_watertight {hes : List XformHeModel}
    {nV nF nE : Nat} (hW : XformShellWatertight hes nV nF nE) (mirror : Bool) :
    XformShellWatertight (xformEmitHeCopy hes nV nF nE 0 mirror) nV nF nE := by
  rcases hW with ⟨hHePos, hHeMax, hVPos, hVMax, hFPos, hFMax, hEPos, hEMax, hAll⟩
  have hLen : (xformEmitHeCopy hes nV nF nE 0 mirror).length = hes.length := by
    simp [xformEmitHeCopy]
  refine ⟨by rw [hLen]; exact hHePos, by rw [hLen]; exact hHeMax,
    hVPos, hVMax, hFPos, hFMax, hEPos, hEMax, ?_⟩
  intro i hi
  have hi' : i < hes.length := by rwa [hLen] at hi
  rcases hAll i hi' with ⟨hv0, hv1, hvne, hfc, hed, htw, hnx, hpv, htwNe, hnxNe, hpvNe,
    htwTw, htwV0, htwV1, htwEd, hnxPv, hpvNx, hnxV0, hnxFc⟩
  cases mirror with
  | false =>
    simp only [xformEmitHeCopy, List.getElem_map, List.length_map, xformEmitHe,
      Bool.false_eq_true, ↓reduceIte, Nat.zero_mul, Nat.add_zero]
    exact ⟨hv0, hv1, hvne, hfc, hed, htw, hnx, hpv,
      htwNe, hnxNe, hpvNe, htwTw, htwV0, htwV1, htwEd, hnxPv, hpvNx, hnxV0, hnxFc⟩
  | true =>
    rcases hAll (hes[i]'hi').prev hpv with
      ⟨_, _, _, _, _, _, hPvNxLt, _, _, _, _, _, _, _, _, _, _, hPvNxV0, hPvNxFc⟩
    have hPvV1 : (hes[(hes[i]'hi').prev]'hpv).v1 = (hes[i]'hi').v0 := by
      have h1 := hPvNxV0; simp only [hpvNx] at h1; exact h1.symm
    have hPvFc : (hes[(hes[i]'hi').prev]'hpv).face = (hes[i]'hi').face := by
      have h1 := hPvNxFc; simp only [hpvNx] at h1; exact h1.symm
    simp only [xformEmitHeCopy, List.getElem_map, List.length_map, xformEmitHe,
      ↓reduceIte, Nat.zero_mul, Nat.add_zero]
    exact ⟨hv1, hv0, Ne.symm hvne, hfc, hed, htw, hpv, hnx,
      htwNe, hpvNe, hnxNe, htwTw, htwV1, htwV0, htwEd, hpvNx, hnxPv, hPvV1, hPvFc⟩

/-- Length of `xformArrayHes` equals `nCopies * hes.length`. -/
public theorem xformArrayHes_length (hes : List XformHeModel) (nV nF nE : Nat) :
    ∀ nCopies : Nat, (xformArrayHes hes nV nF nE nCopies).length = nCopies * hes.length
  | 0 => by simp [xformArrayHes]
  | k + 1 => by
      simp only [xformArrayHes, List.length_append, xformEmitHeCopy, List.length_map,
        xformArrayHes_length hes nV nF nE k]
      rw [Nat.add_mul, Nat.one_mul]

private theorem xformArrayHes_getElem (hes : List XformHeModel) (nV nF nE : Nat)
    (hPos : 0 < hes.length) :
    ∀ (nCopies i : Nat) (hi : i < (xformArrayHes hes nV nF nE nCopies).length),
      (xformArrayHes hes nV nF nE nCopies)[i]'hi =
        xformEmitHe ((i / hes.length) * nV) ((i / hes.length) * nF)
          ((i / hes.length) * hes.length) ((i / hes.length) * nE) false
          (hes[i % hes.length]'(Nat.mod_lt i hPos))
  | 0, i, hi => by simp [xformArrayHes] at hi
  | k + 1, i, hi => by
      simp only [xformArrayHes] at hi ⊢
      have hPrevLen : (xformArrayHes hes nV nF nE k).length = k * hes.length :=
        xformArrayHes_length hes nV nF nE k
      by_cases hlt : i < k * hes.length
      · rw [List.getElem_append_left (by omega)]
        exact xformArrayHes_getElem hes nV nF nE hPos k i (by omega)
      · rw [List.getElem_append_right (by omega)]
        have hTot : i < (k + 1) * hes.length := by
          have := xformArrayHes_length hes nV nF nE (k + 1)
          simp only [xformArrayHes] at this; omega
        have hSub : i - k * hes.length < hes.length := by
          rw [Nat.add_mul, Nat.one_mul] at hTot; omega
        have hDiv : i / hes.length = k := by
          have h1 : i = (i - k * hes.length) + hes.length * k := by
            rw [Nat.mul_comm hes.length k]; omega
          calc i / hes.length = ((i - k * hes.length) + hes.length * k) / hes.length :=
                congrArg (· / hes.length) h1
            _ = (i - k * hes.length) / hes.length + k := Nat.add_mul_div_left _ _ hPos
            _ = 0 + k := by rw [Nat.div_eq_of_lt hSub]
            _ = k := Nat.zero_add k
        have hMod : i % hes.length = i - k * hes.length := by
          have h1 : i = (i - k * hes.length) + hes.length * k := by
            rw [Nat.mul_comm hes.length k]; omega
          calc i % hes.length = ((i - k * hes.length) + hes.length * k) % hes.length :=
                congrArg (· % hes.length) h1
            _ = (i - k * hes.length) % hes.length := Nat.add_mul_mod_self_left _ _ _
            _ = i - k * hes.length := Nat.mod_eq_of_lt hSub
        simp only [xformEmitHeCopy, List.getElem_map, hPrevLen, hDiv, hMod]

/-- **Shared Disjoint-ID Array Watertightness Theorem (`n_copies` Disconnected Closed Shells):**
By construction, `xformArrayHes` of a watertight shell produces a watertight `nCopies` shell. -/
public theorem xform_array_preserves_watertight {hes : List XformHeModel} {nV nF nE nCopies : Nat}
    (hW : XformShellWatertight hes nV nF nE)
    (hNPos : 1 ≤ nCopies)
    (hVMax : nCopies * nV ≤ xformMaxCount) (hFMax : nCopies * nF ≤ xformMaxCount)
    (hHeMax : nCopies * hes.length ≤ xformMaxCount) (hEMax : nCopies * nE ≤ xformMaxCount) :
    XformShellWatertight (xformArrayHes hes nV nF nE nCopies)
      (nCopies * nV) (nCopies * nF) (nCopies * nE) := by
  rcases hW with ⟨hHePos, _, hVPos, _, hFPos, _, hEPos, _, hAll⟩
  have hLen := xformArrayHes_length hes nV nF nE nCopies
  refine ⟨by rw [hLen]; exact Nat.mul_pos hNPos hHePos, by rw [hLen]; exact hHeMax,
    Nat.mul_pos hNPos hVPos, hVMax, Nat.mul_pos hNPos hFPos, hFMax,
    Nat.mul_pos hNPos hEPos, hEMax, ?_⟩
  intro i hi
  let m := hes.length
  let k := i / m
  let r := i % m
  have hiTot : i < nCopies * m := by rwa [hLen] at hi
  have hrLt : r < m := Nat.mod_lt i hHePos
  have hiEq : k * m + r = i := by
    have hdm := Nat.div_add_mod i m
    change m * k + r = i at hdm
    rw [Nat.mul_comm] at hdm; exact hdm
  have hkLt : k < nCopies := by
    apply Classical.byContradiction; intro hge
    have h1 : nCopies * m ≤ k * m := Nat.mul_le_mul_right m (by omega)
    omega
  rcases hAll r hrLt with ⟨hv0, hv1, hvne, hfc, hed, htw, hnx, hpv, htwNe, hnxNe, hpvNe,
    htwTw, htwV0, htwV1, htwEd, hnxPv, hpvNx, hnxV0, hnxFc⟩
  have hGetI := xformArrayHes_getElem hes nV nF nE hHePos nCopies i hi
  simp only [hGetI, xformEmitHe, Bool.false_eq_true, ↓reduceIte]
  have hBoundMul : ∀ (x a : Nat), x < a → k * a + x < nCopies * a := fun x a hx => by
    have hk1 : (k + 1) * a ≤ nCopies * a := Nat.mul_le_mul_right a (by omega)
    rw [Nat.add_mul, Nat.one_mul] at hk1; omega
  have hDivIdx : ∀ (x : Nat), x < hes.length → (x + k * hes.length) / hes.length = k :=
    fun x hx => by
      rw [Nat.mul_comm k hes.length, Nat.add_mul_div_left _ _ hHePos,
        Nat.div_eq_of_lt hx, Nat.zero_add]
  have hModIdx : ∀ (x : Nat), x < hes.length → (x + k * hes.length) % hes.length = x :=
    fun x hx => by
      rw [Nat.mul_comm k hes.length, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hx]
  have hTwLt : (hes[r]'hrLt).twin + k * m < (xformArrayHes hes nV nF nE nCopies).length := by
    rw [hLen]; rw [Nat.add_comm]; exact hBoundMul _ m htw
  have hNxLt : (hes[r]'hrLt).next + k * m < (xformArrayHes hes nV nF nE nCopies).length := by
    rw [hLen]; rw [Nat.add_comm]; exact hBoundMul _ m hnx
  have hPvLt : (hes[r]'hrLt).prev + k * m < (xformArrayHes hes nV nF nE nCopies).length := by
    rw [hLen]; rw [Nat.add_comm]; exact hBoundMul _ m hpv
  have hGetTw : (xformArrayHes hes nV nF nE nCopies)[(hes[r]'hrLt).twin + k * m]'hTwLt =
      xformEmitHe (k * nV) (k * nF) (k * hes.length) (k * nE) false
        (hes[(hes[r]'hrLt).twin]'htw) := by
    have hg := xformArrayHes_getElem hes nV nF nE hHePos nCopies ((hes[r]'hrLt).twin + k * m) hTwLt
    change _ = xformEmitHe (((hes[r]'hrLt).twin + k * hes.length) / hes.length * nV)
      (((hes[r]'hrLt).twin + k * hes.length) / hes.length * nF)
      (((hes[r]'hrLt).twin + k * hes.length) / hes.length * hes.length)
      (((hes[r]'hrLt).twin + k * hes.length) / hes.length * nE) false
      (hes[((hes[r]'hrLt).twin + k * hes.length) % hes.length]'_) at hg
    simp only [hDivIdx _ htw, hModIdx _ htw] at hg; exact hg
  have hGetNx : (xformArrayHes hes nV nF nE nCopies)[(hes[r]'hrLt).next + k * m]'hNxLt =
      xformEmitHe (k * nV) (k * nF) (k * hes.length) (k * nE) false
        (hes[(hes[r]'hrLt).next]'hnx) := by
    have hg := xformArrayHes_getElem hes nV nF nE hHePos nCopies ((hes[r]'hrLt).next + k * m) hNxLt
    change _ = xformEmitHe (((hes[r]'hrLt).next + k * hes.length) / hes.length * nV)
      (((hes[r]'hrLt).next + k * hes.length) / hes.length * nF)
      (((hes[r]'hrLt).next + k * hes.length) / hes.length * hes.length)
      (((hes[r]'hrLt).next + k * hes.length) / hes.length * nE) false
      (hes[((hes[r]'hrLt).next + k * hes.length) % hes.length]'_) at hg
    simp only [hDivIdx _ hnx, hModIdx _ hnx] at hg; exact hg
  have hGetPv : (xformArrayHes hes nV nF nE nCopies)[(hes[r]'hrLt).prev + k * m]'hPvLt =
      xformEmitHe (k * nV) (k * nF) (k * hes.length) (k * nE) false
        (hes[(hes[r]'hrLt).prev]'hpv) := by
    have hg := xformArrayHes_getElem hes nV nF nE hHePos nCopies ((hes[r]'hrLt).prev + k * m) hPvLt
    change _ = xformEmitHe (((hes[r]'hrLt).prev + k * hes.length) / hes.length * nV)
      (((hes[r]'hrLt).prev + k * hes.length) / hes.length * nF)
      (((hes[r]'hrLt).prev + k * hes.length) / hes.length * hes.length)
      (((hes[r]'hrLt).prev + k * hes.length) / hes.length * nE) false
      (hes[((hes[r]'hrLt).prev + k * hes.length) % hes.length]'_) at hg
    simp only [hDivIdx _ hpv, hModIdx _ hpv] at hg; exact hg
  refine ⟨by rw [Nat.add_comm]; exact hBoundMul _ nV hv0,
    by rw [Nat.add_comm]; exact hBoundMul _ nV hv1,
    fun heq => hvne (Nat.add_right_cancel heq),
    by rw [Nat.add_comm]; exact hBoundMul _ nF hfc,
    by rw [Nat.add_comm]; exact hBoundMul _ nE hed,
    hTwLt, hNxLt, hPvLt,
    fun heq => htwNe (Nat.add_right_cancel (heq.trans (hiEq.symm.trans (Nat.add_comm _ _)))),
    fun heq => hnxNe (Nat.add_right_cancel (heq.trans (hiEq.symm.trans (Nat.add_comm _ _)))),
    fun heq => hpvNe (Nat.add_right_cancel (heq.trans (hiEq.symm.trans (Nat.add_comm _ _)))),
    by rw [hGetTw]; simp only [xformEmitHe, Bool.false_eq_true, ↓reduceIte, htwTw]
       rw [Nat.add_comm]; exact hiEq,
    by rw [hGetTw]; simp only [xformEmitHe, Bool.false_eq_true, ↓reduceIte, htwV0]; rfl,
    by rw [hGetTw]; simp only [xformEmitHe, Bool.false_eq_true, ↓reduceIte, htwV1]; rfl,
    by rw [hGetTw]; simp only [xformEmitHe, Bool.false_eq_true, ↓reduceIte, htwEd]; rfl,
    by rw [hGetNx]; simp only [xformEmitHe, Bool.false_eq_true, ↓reduceIte, hnxPv]
       rw [Nat.add_comm]; exact hiEq,
    by rw [hGetPv]; simp only [xformEmitHe, Bool.false_eq_true, ↓reduceIte, hpvNx]
       rw [Nat.add_comm]; exact hiEq,
    by rw [hGetNx]; simp only [xformEmitHe, Bool.false_eq_true, ↓reduceIte, hnxV0]; rfl,
    by rw [hGetNx]; simp only [xformEmitHe, Bool.false_eq_true, ↓reduceIte, hnxFc]; rfl⟩

/-- **Linear-Array Watertightness Preservation By Construction.** -/
public theorem xform_linear_array_preserves_watertight {hes : List XformHeModel}
    {nV nF nE nCopies : Nat} (hW : XformShellWatertight hes nV nF nE)
    (hNPos : 1 ≤ nCopies)
    (hVMax : nCopies * nV ≤ xformMaxCount) (hFMax : nCopies * nF ≤ xformMaxCount)
    (hHeMax : nCopies * hes.length ≤ xformMaxCount) (hEMax : nCopies * nE ≤ xformMaxCount) :
    XformShellWatertight (xformArrayHes hes nV nF nE nCopies)
      (nCopies * nV) (nCopies * nF) (nCopies * nE) :=
  xform_array_preserves_watertight hW hNPos hVMax hFMax hHeMax hEMax

/-- **Polar-Array Watertightness Preservation By Construction.** -/
public theorem xform_polar_array_preserves_watertight {hes : List XformHeModel}
    {nV nF nE : Nat} {mats : List XformMat3Model}
    (hW : XformShellWatertight hes nV nF nE)
    (hMats : XformPolarMatsValid mats)
    (hVMax : mats.length * nV ≤ xformMaxCount) (hFMax : mats.length * nF ≤ xformMaxCount)
    (hHeMax : mats.length * hes.length ≤ xformMaxCount) (hEMax : mats.length * nE ≤ xformMaxCount) :
    XformShellWatertight (xformArrayHes hes nV nF nE mats.length)
      (mats.length * nV) (mats.length * nF) (mats.length * nE) :=
  xform_array_preserves_watertight hW hMats.1 hVMax hFMax hHeMax hEMax

/-! ## 5. `BRepRef` / `WatertightSheets` & `GeomBoundary` Preservation Bridges -/

private theorem list_filter_map_length {α : Type} (f : α → α) (p : α → Bool)
    (hp : ∀ x, p (f x) = p x) :
    ∀ xs : List α, (xs.map f |>.filter p).length = (xs.filter p).length
  | [] => rfl
  | x :: xs => by
      simp only [List.map_cons, List.filter_cons, hp x]
      cases p x <;> simp [list_filter_map_length f p hp xs]

private theorem list_getD_map {α : Type} (f : α → α) (xs : List α) (d : α) (i : Nat)
    (hi : i < xs.length) :
    (xs.map f).getD i d = f (xs.getD i d) := by
  simp [List.getD_eq_getElem?_getD, hi]

/-- **`SheetRef.IsWatertight` Preservation** under BOTH rigid (`mirror = false`) AND `det = -1`
cycle-reversed mirror (`mirror = true`) transforms (including Euler char & pole edges!). -/
public theorem xformSheetRef_preserves_watertight (R : Mat3Real) (t : Pt3Real) (mirror : Bool)
    {s : SheetRef} (hW : s.IsWatertight) :
    (xformSheetRef R t mirror s).IsWatertight := by
  rcases hW with ⟨hPos, hMax, hVPos, hEPos, hFPos, hFilt, hAll, hChiLe, hChiEven⟩
  have hFLen : (s.faces.map (xformTrimmedFaceRef R t)).length = s.faces.length := List.length_map ..
  have hChi : (xformSheetRef R t mirror s).eulerChar = s.eulerChar := by
    simp [SheetRef.eulerChar, xformSheetRef, hFLen]
  cases mirror with
  | false =>
    refine ⟨hPos, hMax, hVPos, hEPos, by simpa [xformSheetRef] using hFPos, hFilt, ?_,
      by rw [hChi]; exact hChiLe, by rw [hChi]; exact hChiEven⟩
    intro i hi
    simpa [xformSheetRef, hFLen] using hAll i hi
  | true =>
    have hLen : (s.halfEdges.map mirrorHalfEdgeRef).length = s.halfEdges.length :=
      List.length_map ..
    have hFilt' : ((s.halfEdges.map mirrorHalfEdgeRef).filter fun h => !h.isPoleEdge).length =
        2 * s.numTopoEdges := by
      rw [list_filter_map_length mirrorHalfEdgeRef (fun h => !h.isPoleEdge)
        (fun _ => rfl) s.halfEdges]
      exact hFilt
    refine ⟨by simpa [xformSheetRef] using hPos, by simpa [xformSheetRef] using hMax,
      hVPos, hEPos, by simpa [xformSheetRef] using hFPos, hFilt', ?_,
      by rw [hChi]; exact hChiLe, by rw [hChi]; exact hChiEven⟩
    intro i hi
    have hi' : i < s.halfEdges.length := by
      simpa only [xformSheetRef, ↓reduceIte, List.length_map] using hi
    simp only [xformSheetRef, ↓reduceIte, List.length_map, hFLen]
    let d : HalfEdgeRef := ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0, false⟩
    rcases hAll i hi' with ⟨hsV, hdV, hTE, hFI, hNxLt, hPvLt, hNxNe, hPvNe,
      hNxPv, hPvNx, hNxSrc, hNxGS, hNxFc, hPole, hNonPole⟩
    rcases hAll (s.halfEdges.getD i d).prev hPvLt with
      ⟨_, _, _, _, _, _, _, _, _, _, hPvNxSrc, hPvNxGS, hPvNxFc, _, _⟩
    have hPvDst : (s.halfEdges.getD (s.halfEdges.getD i d).prev d).dstVert =
        (s.halfEdges.getD i d).srcVert := by
      rw [← hPvNxSrc, hPvNx]
    have hPvGD : (s.halfEdges.getD (s.halfEdges.getD i d).prev d).geomVertD =
        (s.halfEdges.getD i d).geomVertS := by
      rw [← hPvNxGS, hPvNx]
    have hPvFc : (s.halfEdges.getD (s.halfEdges.getD i d).prev d).faceIdx =
        (s.halfEdges.getD i d).faceIdx := by
      rw [← hPvNxFc, hPvNx]
    rw [list_getD_map _ _ _ i hi']
    dsimp only [mirrorHalfEdgeRef]
    refine ⟨hdV, hsV, hTE, hFI, hPvLt, hNxLt, hPvNe, hNxNe, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [list_getD_map _ _ _ _ hPvLt]; exact hPvNx
    · rw [list_getD_map _ _ _ _ hNxLt]; exact hNxPv
    · rw [list_getD_map _ _ _ _ hPvLt]; exact hPvDst
    · rw [list_getD_map _ _ _ _ hPvLt]; exact hPvGD
    · rw [list_getD_map _ _ _ _ hPvLt]; exact hPvFc
    · intro hp; exact (hPole hp).symm
    · intro hnp
      rcases hNonPole hnp with ⟨hTwLt, hTwNe, hTwNP, hTwTw, hTwS, hTwD, hTwGS, hTwGD,
        hTwTE, hTwGC, hUniq⟩
      refine ⟨hTwLt, hTwNe, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · rw [list_getD_map _ _ _ _ hTwLt]; exact hTwNP
      · rw [list_getD_map _ _ _ _ hTwLt]; exact hTwTw
      · rw [list_getD_map _ _ _ _ hTwLt]; exact hTwD
      · rw [list_getD_map _ _ _ _ hTwLt]; exact hTwS
      · rw [list_getD_map _ _ _ _ hTwLt]; exact hTwGD
      · rw [list_getD_map _ _ _ _ hTwLt]; exact hTwGS
      · rw [list_getD_map _ _ _ _ hTwLt]; exact hTwTE
      · rw [list_getD_map _ _ _ _ hTwLt]; exact hTwGC
      · intro j hj hji hjtw hjnp
        rw [list_getD_map _ _ _ j hj] at hjnp ⊢
        exact hUniq j hj hji hjtw hjnp

/-- **`WatertightSheets` Preservation for Single Rigid/Mirror `BRepRef`.** -/
public theorem xformBRepRef_preserves_watertight (R : Mat3Real) (t : Pt3Real) (mirror : Bool)
    {B : BRepRef} (hW : WatertightSheets B) :
    WatertightSheets (xformBRepRef R t mirror B) := by
  intro s hs
  simp only [xformBRepRef, List.mem_map] at hs
  rcases hs with ⟨s0, hs0, rfl⟩
  exact xformSheetRef_preserves_watertight R t mirror (hW s0 hs0)

/-- `xformArraySheetRef` preserves `SheetRef.IsWatertight`. -/
public theorem xformArraySheetRef_preserves_watertight (R : Mat3Real) (t : Pt3Real) (gvOff : Nat)
    {s : SheetRef} (hW : s.IsWatertight) :
    (xformArraySheetRef R t gvOff s).IsWatertight := by
  rcases hW with ⟨hPos, hMax, hVPos, hEPos, hFPos, hFilt, hAll, hChiLe, hChiEven⟩
  have hLen : (s.halfEdges.map (shiftHalfEdgeRefGeomVert gvOff)).length = s.halfEdges.length :=
    List.length_map ..
  have hFLen : (s.faces.map (xformTrimmedFaceRef R t)).length = s.faces.length := List.length_map ..
  have hChi : (xformArraySheetRef R t gvOff s).eulerChar = s.eulerChar := by
    simp [SheetRef.eulerChar, xformArraySheetRef, hFLen]
  have hFilt' : ((s.halfEdges.map (shiftHalfEdgeRefGeomVert gvOff)).filter
      fun h => !h.isPoleEdge).length = 2 * s.numTopoEdges := by
    rw [list_filter_map_length (shiftHalfEdgeRefGeomVert gvOff) (fun h => !h.isPoleEdge)
      (fun _ => rfl) s.halfEdges]
    exact hFilt
  refine ⟨by simpa [xformArraySheetRef] using hPos, by simpa [xformArraySheetRef] using hMax,
    hVPos, hEPos, by simpa [xformArraySheetRef] using hFPos, hFilt', ?_,
    by rw [hChi]; exact hChiLe, by rw [hChi]; exact hChiEven⟩
  intro i hi
  have hi' : i < s.halfEdges.length := by
    simpa only [xformArraySheetRef, List.length_map] using hi
  simp only [xformArraySheetRef, List.length_map, hFLen]
  let d : HalfEdgeRef := ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0, false⟩
  rcases hAll i hi' with ⟨hsV, hdV, hTE, hFI, hNxLt, hPvLt, hNxNe, hPvNe,
    hNxPv, hPvNx, hNxSrc, hNxGS, hNxFc, hPole, hNonPole⟩
  rw [list_getD_map _ _ _ i hi']
  dsimp only [shiftHalfEdgeRefGeomVert]
  refine ⟨hsV, hdV, hTE, hFI, hNxLt, hPvLt, hNxNe, hPvNe, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [list_getD_map _ _ _ _ hNxLt]; exact hNxPv
  · rw [list_getD_map _ _ _ _ hPvLt]; exact hPvNx
  · rw [list_getD_map _ _ _ _ hNxLt]; exact hNxSrc
  · rw [list_getD_map _ _ _ _ hNxLt]; dsimp [shiftHalfEdgeRefGeomVert]; rw [hNxGS]
  · rw [list_getD_map _ _ _ _ hNxLt]; exact hNxFc
  · intro hp; rw [hPole hp]
  · intro hnp
    rcases hNonPole hnp with ⟨hTwLt, hTwNe, hTwNP, hTwTw, hTwS, hTwD, hTwGS, hTwGD,
      hTwTE, hTwGC, hUniq⟩
    refine ⟨hTwLt, hTwNe, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [list_getD_map _ _ _ _ hTwLt]; exact hTwNP
    · rw [list_getD_map _ _ _ _ hTwLt]; exact hTwTw
    · rw [list_getD_map _ _ _ _ hTwLt]; exact hTwS
    · rw [list_getD_map _ _ _ _ hTwLt]; exact hTwD
    · rw [list_getD_map _ _ _ _ hTwLt]; dsimp [shiftHalfEdgeRefGeomVert]; rw [hTwGS]
    · rw [list_getD_map _ _ _ _ hTwLt]; dsimp [shiftHalfEdgeRefGeomVert]; rw [hTwGD]
    · rw [list_getD_map _ _ _ _ hTwLt]; exact hTwTE
    · rw [list_getD_map _ _ _ _ hTwLt]; exact hTwGC
    · intro j hj hji hjtw hjnp
      rw [list_getD_map _ _ _ j hj] at hjnp ⊢
      exact hUniq j hj hji hjtw hjnp

/-- **`WatertightSheets` Preservation for Linear-Array `BRepRef`.** -/
public theorem linearArrayBRepRef_preserves_watertight (step : Pt3Real) {B : BRepRef}
    (hW : WatertightSheets B) :
    ∀ nCopies : Nat, WatertightSheets (linearArrayBRepRef step B nCopies)
  | 0 => fun _ hs => by simp [linearArrayBRepRef] at hs
  | k + 1 => fun s hs => by
      simp only [linearArrayBRepRef, List.mem_append, List.mem_map] at hs
      rcases hs with hprev | ⟨s0, hs0, rfl⟩
      · exact linearArrayBRepRef_preserves_watertight step hW k s hprev
      · exact xformArraySheetRef_preserves_watertight _ _ _ (hW s0 hs0)

/-- **`WatertightSheets` Preservation for Polar-Array `BRepRef`.** -/
public theorem polarArrayBRepRef_preserves_watertight {B : BRepRef} (hW : WatertightSheets B) :
    ∀ (idx : Nat) (mats : List XformMat3Model),
      WatertightSheets (polarArrayBRepRef B idx mats)
  | _, [] => fun _ hs => by simp [polarArrayBRepRef] at hs
  | idx, m :: ms => fun s hs => by
      simp only [polarArrayBRepRef, List.mem_append, List.mem_map] at hs
      rcases hs with ⟨s0, hs0, rfl⟩ | hrest
      · exact xformArraySheetRef_preserves_watertight _ _ _ (hW s0 hs0)
      · exact polarArrayBRepRef_preserves_watertight hW (idx + 1) ms s hrest

private theorem sumUpTo_linear (f g h k : Nat → CReal) (a b c d : CReal) :
    ∀ n : Nat,
      sumUpTo (fun i => a * f i + b * g i + c * h i + d * k i) n =
      a * sumUpTo f n + b * sumUpTo g n + c * sumUpTo h n + d * sumUpTo k n
  | 0 => rfl
  | n + 1 => by simp only [sumUpTo, sumUpTo_linear f g h k a b c d n]; grind

/-- Affine invariance of rational Bézier patch evaluation: `(xformRatBezierPatch R t P).eval u v =
affineApply3 R t (P.eval u v)` whenever the denominator `P.evalDen u v ≠ 0`. -/
public theorem xformRatBezierPatch_eval (R : Mat3Real) (t : Pt3Real) (P : RatBezierPatch)
    (u v : CReal) (hDen : P.evalDen u v ≠ (0 : CReal)) :
    (xformRatBezierPatch R t P).eval u v = affineApply3 R t (P.eval u v) := by
  have hDenEq : (xformRatBezierPatch R t P).evalDen u v = P.evalDen u v := rfl
  have hRow : ∀ (r0 r1 r2 tr : CReal),
      sumUpTo (fun i =>
        sumUpTo (fun j =>
          bernstein P.degU i u * bernstein P.degV j v * (P.ctrl i j).w *
          (r0 * (P.ctrl i j).x + r1 * (P.ctrl i j).y + r2 * (P.ctrl i j).z + tr)) P.degV) P.degU =
      r0 * P.evalNumX u v + r1 * P.evalNumY u v + r2 * P.evalNumZ u v + tr * P.evalDen u v := by
    intro r0 r1 r2 tr
    have hInner : ∀ i,
        sumUpTo (fun j =>
          bernstein P.degU i u * bernstein P.degV j v * (P.ctrl i j).w *
          (r0 * (P.ctrl i j).x + r1 * (P.ctrl i j).y + r2 * (P.ctrl i j).z + tr)) P.degV =
        r0 * sumUpTo (fun j => bernstein P.degU i u * bernstein P.degV j v *
          (P.ctrl i j).w * (P.ctrl i j).x) P.degV +
        r1 * sumUpTo (fun j => bernstein P.degU i u * bernstein P.degV j v *
          (P.ctrl i j).w * (P.ctrl i j).y) P.degV +
        r2 * sumUpTo (fun j => bernstein P.degU i u * bernstein P.degV j v *
          (P.ctrl i j).w * (P.ctrl i j).z) P.degV +
        tr * sumUpTo (fun j => bernstein P.degU i u * bernstein P.degV j v *
          (P.ctrl i j).w) P.degV := by
      intro i
      rw [← sumUpTo_linear]
      congr 1; funext j; grind
    have hOuter := sumUpTo_linear
      (fun i => sumUpTo (fun j => bernstein P.degU i u * bernstein P.degV j v *
        (P.ctrl i j).w * (P.ctrl i j).x) P.degV)
      (fun i => sumUpTo (fun j => bernstein P.degU i u * bernstein P.degV j v *
        (P.ctrl i j).w * (P.ctrl i j).y) P.degV)
      (fun i => sumUpTo (fun j => bernstein P.degU i u * bernstein P.degV j v *
        (P.ctrl i j).w * (P.ctrl i j).z) P.degV)
      (fun i => sumUpTo (fun j => bernstein P.degU i u * bernstein P.degV j v *
        (P.ctrl i j).w) P.degV) r0 r1 r2 tr P.degU
    unfold RatBezierPatch.evalNumX RatBezierPatch.evalNumY RatBezierPatch.evalNumZ
      RatBezierPatch.evalDen
    rw [← hOuter]
    congr 1; funext i; exact hInner i
  have hx := hRow R.r00 R.r01 R.r02 t.1
  have hy := hRow R.r10 R.r11 R.r12 t.2.1
  have hz := hRow R.r20 R.r21 R.r22 t.2.2
  unfold RatBezierPatch.eval affineApply3 pt3Add mat3MulVec
  rw [hDenEq]
  have hNumX : (xformRatBezierPatch R t P).evalNumX u v =
      R.r00 * P.evalNumX u v + R.r01 * P.evalNumY u v + R.r02 * P.evalNumZ u v +
      t.1 * P.evalDen u v := hx
  have hNumY : (xformRatBezierPatch R t P).evalNumY u v =
      R.r10 * P.evalNumX u v + R.r11 * P.evalNumY u v + R.r12 * P.evalNumZ u v +
      t.2.1 * P.evalDen u v := hy
  have hNumZ : (xformRatBezierPatch R t P).evalNumZ u v =
      R.r20 * P.evalNumX u v + R.r21 * P.evalNumY u v + R.r22 * P.evalNumZ u v +
      t.2.2 * P.evalDen u v := hz
  rw [hNumX, hNumY, hNumZ]
  refine Prod.ext (by grind) (Prod.ext (by grind) (by grind))

/-- **Exact `GeomBoundary` Preservation:**
`GeomBoundary (xformBRepRef R t mirror B) = TransformSet3 R t (GeomBoundary B)` for every
`BRepRef` whose rational Bézier patch denominators are non-vanishing on `[0, 1]²`. -/
public theorem xformBRepRef_geomBoundary_eq (R : Mat3Real) (t : Pt3Real) (mirror : Bool)
    {B : BRepRef}
    (hDen : ∀ s ∈ B.sheets, ∀ f ∈ s.faces, ∀ u v : CReal,
      (0 : CReal) ≤ u → u ≤ 1 → (0 : CReal) ≤ v → v ≤ 1 → f.patch.evalDen u v ≠ (0 : CReal)) :
    SetEq3 (GeomBoundary (xformBRepRef R t mirror B)) (TransformSet3 R t (GeomBoundary B)) := by
  intro p
  unfold GeomBoundary TransformSet3 TrimmedFaceRef.PointSet
  constructor
  · rintro ⟨s', hs', f', hf', u, v, hu0, hu1, hv0, hv1, hdom, hev⟩
    simp only [xformBRepRef, List.mem_map] at hs'
    rcases hs' with ⟨s, hs, rfl⟩
    simp only [xformSheetRef, List.mem_map] at hf'
    rcases hf' with ⟨f, hf, rfl⟩
    dsimp only [xformTrimmedFaceRef] at hdom hev
    rw [xformRatBezierPatch_eval R t f.patch u v (hDen s hs f hf u v hu0 hu1 hv0 hv1)] at hev
    exact ⟨f.patch.eval u v, ⟨s, hs, f, hf, u, v, hu0, hu1, hv0, hv1, hdom, rfl⟩, hev⟩
  · rintro ⟨q, ⟨s, hs, f, hf, u, v, hu0, hu1, hv0, hv1, hdom, rfl⟩, rfl⟩
    refine ⟨xformSheetRef R t mirror s, by simp [xformBRepRef]; exact ⟨s, hs, rfl⟩,
      xformTrimmedFaceRef R t f, by simp [xformSheetRef]; exact ⟨f, hf, rfl⟩,
      u, v, hu0, hu1, hv0, hv1, hdom, ?_⟩
    exact xformRatBezierPatch_eval R t f.patch u v (hDen s hs f hf u v hu0 hu1 hv0 hv1)

/-! ## 6. `<= std3` Compile-Time Axiom Guards (`100%` of Public Decls) -/

#assert_std3 xform_coord_prod_bound
#assert_std3 xform_dot3_bound
#assert_std3 xform_mat_det_in_i64
#assert_std3 xform_applyVert_in_i64
#assert_std3 xform_applyPlane_in_i64
#assert_std3 xform_linear_step_k_bound
#assert_std3 xform_ortho_rigid_mirror_disjoint
#assert_std3 xform_check_ortho_sound
#assert_std3 xform_cayley_rot_z_ortho
#assert_std3 xform_cayley_quat_ortho
#assert_std3 xform_mirror_plane_ortho
#assert_std3 xform_compose_mat_ortho
#assert_std3 xform_apply_vert_exact
#assert_std3 xform_apply_plane_halfspace_exact
#assert_std3 xform_apply_plane_set3_exact
#assert_std3 xform_shift_vert_exact
#assert_std3 xform_shift_plane_halfspace_exact
#assert_std3 xform_rigid_set3_exact
#assert_std3 xform_mirror_set3_exact
#assert_std3 xform_linear_array_set3_union
#assert_std3 xform_polar_array_set3_union
#assert_std3 xform_polar_array_matches_superpowers_set3
#assert_std3 xform_produce_shell_preserves_watertight
#assert_std3 xformArrayHes_length
#assert_std3 xform_array_preserves_watertight
#assert_std3 xform_linear_array_preserves_watertight
#assert_std3 xform_polar_array_preserves_watertight
#assert_std3 xformSheetRef_preserves_watertight
#assert_std3 xformBRepRef_preserves_watertight
#assert_std3 xformArraySheetRef_preserves_watertight
#assert_std3 linearArrayBRepRef_preserves_watertight
#assert_std3 polarArrayBRepRef_preserves_watertight
#assert_std3 xformRatBezierPatch_eval
#assert_std3 xformBRepRef_geomBoundary_eq

end LeanQbe.T.Examples.BRep.Proofs
