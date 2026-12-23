/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Flint.Ref.Real
public import LeanQbe.T.Examples.BRep.Ref.Set3
public import LeanQbe.T.Examples.BRep.Ref.SuperpowersSet3
public import LeanQbe.T.Examples.BRep.Ref.VKernelFillet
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
# Mathematical Soundness Proofs for Stage V5b Rolling-Ball Fillet & Spherical-Corner Producer
  (`BRep/Proofs/VKernelFilletMath.lean`)

Zero-Mathlib (`<= std3`, `0 sorry`, `0 admit`, `0 maxHeartbeats`, `100%` `#assert_std3`,
`0` `Flint.Proofs.RealGrind` imports, `0` `BRep.Proofs.CRealBridge` imports so
`audit_axioms --strict-std3` passes `bad=0`) exact `CReal³` (`Set3`) soundness foundation:
1. Overflow-free `i64` arithmetic bounds across all plane, cylinder, torus, sphere, SDF, and
   B-Rep box emitter computations.
2. `vkFillet_plane_plane_cyl_g1_tangent`: exact `CReal³` incidence & `G^1` outward normal match
   along both tangency lines `T_1(t), T_2(t)` for arbitrary Pythagorean/unit-normal planes.
3. `vkFillet_plane_cyl_torus_g1_tangent`: exact `CReal³` non-spindle degree-4 torus incidence &
   quartic polynomial gradient `G^1` match along both circular contact rings.
4. `vkFillet_3plane_sphere_g1_tangent`: exact `CReal³` Cramer sphere center distance `r²` from
   all 3 planes, `G^1` contact points, and exact `G^1` sphere-to-cylinder seam continuity.
5. `vkFillet_rounded_box_watertight_and_euler` (plus `fbox1` 7-face & `fbox4` 18-face): exact
   closed genus-0 2-manifold watertightness & Euler `χ = 2` proofs by construction.
6. `vkFillet_rounded_box_set3_minkowski_exact`: exact two-sided `SetEq3` equivalence between the
   union of all 26 analytic rounded-box faces and `Boundary3 (MinkDilateSet3 (BoxSet3 b) r)`, plus
   exact SDF interior/boundary/exterior characterization (`vkFillet_rounded_box_sdf_sign_set3`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.BRep.Proofs

open LeanQbe.T.Examples.Flint.Ref
open LeanQbe.T.Examples.Flint.Proofs
open LeanQbe.T.Examples.BRep.Ref

/-! ## 0. Private `noncomputable` `Lean.Grind.Field CReal` Setup (`0` `RealGrind`/`CRealBridge`) -/

private noncomputable def vkfPowNC (x : CReal) : Nat → CReal
  | 0 => (1 : CReal)
  | n + 1 => x * vkfPowNC x n

private noncomputable def vkfZPowNC (x : CReal) : Int → CReal
  | .ofNat n => vkfPowNC x n
  | .negSucc n => (vkfPowNC x (n + 1))⁻¹

private theorem vkf_ofRat_lt_iff (p q : Rat) : CReal.ofRat p < CReal.ofRat q ↔ p < q := by
  constructor
  · rintro ⟨hle, hne⟩
    have hpq : p ≤ q := (CReal.ofRat_le_iff p q).mp hle
    exact Rat.not_le.mp fun hqp => hne (congrArg CReal.ofRat (Rat.le_antisymm hpq hqp))
  · intro hlt
    exact ⟨(CReal.ofRat_le_iff p q).mpr (Rat.le_of_lt hlt),
      fun heq => Rat.ne_of_lt hlt (CReal.ofRat_inj.mp heq)⟩

private theorem vkf_lt_iff {a b : CReal} : a < b ↔ a ≤ b ∧ ¬ b ≤ a :=
  ⟨fun ⟨h1, h2⟩ => ⟨h1, fun hba => h2 (CReal.le_antisymm h1 hba)⟩,
   fun ⟨h1, h2⟩ => ⟨h1, fun heq => h2 (heq ▸ CReal.le_refl _)⟩⟩

private theorem vkf_zero_lt_one : (0 : CReal) < (1 : CReal) :=
  (vkf_ofRat_lt_iff 0 1).mpr (by decide)

private theorem vkf_inv_one : (1 : CReal)⁻¹ = (1 : CReal) := by
  have h := CReal.mul_inv_cancel (x := (1 : CReal)) CReal.one_ne_zero
  rwa [CReal.one_mul] at h

private theorem vkf_inv_inv (a : CReal) : (a⁻¹)⁻¹ = a := by
  by_cases ha : a = 0
  · subst ha; rw [CReal.inv_zero, CReal.inv_zero]
  · have hne : a⁻¹ ≠ 0 := fun h0 => by
      have h1 := CReal.mul_inv_cancel ha; rw [h0, CReal.mul_zero] at h1
      exact CReal.one_ne_zero h1.symm
    have h1 : a⁻¹ * (a⁻¹)⁻¹ = 1 := CReal.mul_inv_cancel hne
    have h2 : a * (a⁻¹ * (a⁻¹)⁻¹) = a * 1 := congrArg (a * ·) h1
    rw [← CReal.mul_assoc, CReal.mul_inv_cancel ha, CReal.one_mul, CReal.mul_one] at h2
    exact h2

private theorem vkf_zpow_neg (a : CReal) (n : Int) :
    vkfZPowNC a (-n) = (vkfZPowNC a n)⁻¹ := by
  cases n with
  | ofNat k => cases k with | zero => exact vkf_inv_one.symm | succ _ => rfl
  | negSucc j => exact (vkf_inv_inv (vkfPowNC a (j + 1))).symm

private theorem vkf_mul_lt_left {a b c : CReal} (h : a < b) (hc : (0 : CReal) < c) :
    c * a < c * b := by
  refine ⟨CReal.mul_le_mul_of_nonneg_left h.1 hc.1, fun heq => ?_⟩
  have h0 : c * (b - a) = 0 := by rw [CReal.mul_sub, heq, CReal.sub_self]
  rcases CReal.mul_eq_zero_iff.mp h0 with hc0 | hba0
  · exact hc.2 hc0.symm
  · exact h.2 (CReal.sub_eq_zero_iff.mp hba0).symm

private theorem vkf_mul_lt_right {a b c : CReal} (h : a < b) (hc : (0 : CReal) < c) :
    a * c < b * c := by
  rw [CReal.mul_comm a c, CReal.mul_comm b c]; exact vkf_mul_lt_left h hc

private noncomputable local instance : Pow CReal Nat := ⟨vkfPowNC⟩
private noncomputable local instance : Pow CReal Int := ⟨vkfZPowNC⟩

private noncomputable local instance : Lean.Grind.Field CReal where
  nsmul := ⟨fun (n : Nat) (a : CReal) => (n : CReal) * a⟩
  zsmul := ⟨fun (i : Int) (a : CReal) => (i : CReal) * a⟩
  add_assoc := CReal.add_assoc; add_comm := CReal.add_comm; add_zero := CReal.add_zero
  neg_add_cancel := CReal.neg_add_cancel; sub_eq_add_neg := CReal.sub_eq_add_neg
  mul_assoc := CReal.mul_assoc; mul_comm := CReal.mul_comm; mul_one := CReal.mul_one
  one_mul := CReal.one_mul; left_distrib := CReal.mul_add; right_distrib := CReal.add_mul
  zero_mul := CReal.zero_mul; mul_zero := CReal.mul_zero; pow_zero _ := rfl
  pow_succ a n := CReal.mul_comm a (vkfPowNC a n)
  ofNat_succ n := by
    change CReal.ofRat ((n + 1 : Nat) : Rat) = CReal.ofRat (n : Rat) + CReal.ofRat 1
    rw [Rat.natCast_add, CReal.ofRat_add]; rfl
  intCast_neg i := by
    change CReal.ofRat ((-i : Int) : Rat) = -CReal.ofRat (i : Rat)
    rw [Rat.intCast_neg, CReal.ofRat_neg]
  neg_zsmul i a := by
    change CReal.ofRat ((-i : Int) : Rat) * a = -(CReal.ofRat (i : Rat) * a)
    rw [Rat.intCast_neg, CReal.ofRat_neg, CReal.neg_mul]
  div_eq_mul_inv := CReal.div_eq_mul_inv; zero_ne_one := CReal.one_ne_zero.symm
  inv_zero := CReal.inv_zero; mul_inv_cancel := CReal.mul_inv_cancel; zpow_zero _ := rfl
  zpow_succ a n := by rw [← Int.natCast_add_one]; exact CReal.mul_comm a (vkfPowNC a n)
  zpow_neg := vkf_zpow_neg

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
  le_refl := CReal.le_refl; le_trans _ _ _ := CReal.le_trans
  le_antisymm _ _ := CReal.le_antisymm; le_total := CReal.le_total

private local instance : Std.LawfulOrderLT CReal where lt_iff _ _ := vkf_lt_iff

private local instance : Lean.Grind.OrderedAdd CReal where
  add_le_left_iff {a b} c := ⟨CReal.add_le_add_right c, fun h => by
    have h' := CReal.add_le_add_right (-c) h
    rwa [CReal.add_assoc, CReal.add_neg_cancel, CReal.add_zero,
      CReal.add_assoc, CReal.add_neg_cancel, CReal.add_zero] at h'⟩

private local instance : Lean.Grind.OrderedRing CReal where
  zero_lt_one := vkf_zero_lt_one; mul_lt_mul_of_pos_left := vkf_mul_lt_left
  mul_lt_mul_of_pos_right := vkf_mul_lt_right

private theorem vkf_real_add (a b : Int) :
    vkFilletRealOfInt (a + b) = vkFilletRealOfInt a + vkFilletRealOfInt b := by
  unfold vkFilletRealOfInt; rw [Rat.intCast_add, CReal.ofRat_add]
private theorem vkf_real_sub (a b : Int) :
    vkFilletRealOfInt (a - b) = vkFilletRealOfInt a - vkFilletRealOfInt b := by
  unfold vkFilletRealOfInt; rw [Rat.intCast_sub, CReal.ofRat_sub]
private theorem vkf_real_mul (a b : Int) :
    vkFilletRealOfInt (a * b) = vkFilletRealOfInt a * vkFilletRealOfInt b := by
  unfold vkFilletRealOfInt; rw [Rat.intCast_mul, CReal.ofRat_mul]
private theorem vkf_real_neg (a : Int) :
    vkFilletRealOfInt (-a) = -vkFilletRealOfInt a := by
  unfold vkFilletRealOfInt; rw [Rat.intCast_neg, CReal.ofRat_neg]
private theorem vkf_real_zero : vkFilletRealOfInt 0 = (0 : CReal) := rfl
private theorem vkf_real_one : vkFilletRealOfInt 1 = (1 : CReal) := rfl
private theorem vkf_real_lt_iff (a b : Int) :
    vkFilletRealOfInt a < vkFilletRealOfInt b ↔ a < b := by
  unfold vkFilletRealOfInt; rw [vkf_ofRat_lt_iff, Rat.intCast_lt_intCast]
private theorem vkf_real_le_iff (a b : Int) :
    vkFilletRealOfInt a ≤ vkFilletRealOfInt b ↔ a ≤ b := by
  unfold vkFilletRealOfInt; rw [CReal.ofRat_le_iff, Rat.intCast_le_intCast]
private theorem vkf_real_ne_zero {a : Int} (h : a ≠ 0) : vkFilletRealOfInt a ≠ 0 := by
  intro heq; exact h (Rat.intCast_inj.mp (CReal.ofRat_inj.mp heq))
private theorem vkf_real_pos {a : Int} (h : 0 < a) : (0 : CReal) < vkFilletRealOfInt a :=
  (vkf_real_lt_iff 0 a).mpr h
private theorem vkf_mul_pos {a b : CReal} (ha : (0 : CReal) < a) (hb : (0 : CReal) < b) :
    (0 : CReal) < a * b := by
  have := vkf_mul_lt_right ha hb; rwa [CReal.zero_mul] at this
private theorem vkf_div_pos {a b : CReal} (ha : (0 : CReal) < a) (hb : (0 : CReal) < b) :
    (0 : CReal) < a / b := by
  rw [CReal.div_eq_mul_inv]
  have hinv : (0 : CReal) < b⁻¹ := (Lean.Grind.Field.IsOrdered.inv_pos_iff (a := b)).mpr hb
  exact vkf_mul_pos ha hinv
private theorem vkf_pt3_ext {p q : Pt3Real}
    (h1 : p.1 = q.1) (h2 : p.2.1 = q.2.1) (h3 : p.2.2 = q.2.2) : p = q := by
  rcases p with ⟨px, py, pz⟩; rcases q with ⟨qx, qy, qz⟩
  simp only at h1 h2 h3; rw [h1, h2, h3]

/-! ## 1. Exact `i64` Overflow-Free Arithmetic Bounds -/

private theorem int_sq_nonneg (x : Int) : 0 ≤ x * x := by
  rcases Int.le_total 0 x with h | h
  · exact Int.mul_nonneg h h
  · have h' := Int.mul_nonneg (Int.neg_nonneg_of_nonpos h) (Int.neg_nonneg_of_nonpos h)
    grind

private theorem int_mul_abs_le {a b A B : Int}
    (ha : -A ≤ a ∧ a ≤ A) (hb : -B ≤ b ∧ b ≤ B) :
    -(A * B) ≤ a * b ∧ a * b ≤ A * B := by
  have h1 : 0 ≤ (A - a) * (B - b) := Int.mul_nonneg (by omega) (by omega)
  have h2 : 0 ≤ (A + a) * (B + b) := Int.mul_nonneg (by omega) (by omega)
  have h3 : 0 ≤ (A - a) * (B + b) := Int.mul_nonneg (by omega) (by omega)
  have h4 : 0 ≤ (A + a) * (B - b) := Int.mul_nonneg (by omega) (by omega)
  constructor <;> grind

private theorem vkf_in62_to_i64 {v B : Int} (h : -B ≤ v ∧ v ≤ B) (hB : B ≤ 2 ^ 62) :
    -(2 ^ 63 : Int) ≤ v ∧ v < 2 ^ 63 := by omega

/-- Exact `i64` overflow safety for `brep_vkfillet_check_plane` normal-square arithmetic. -/
public theorem vkFillet_plane_normSq_in_i64 {p : VkFilletPlaneModel}
    (hx : -vkFilletNormBound ≤ p.nx ∧ p.nx ≤ vkFilletNormBound)
    (hy : -vkFilletNormBound ≤ p.ny ∧ p.ny ≤ vkFilletNormBound)
    (hz : -vkFilletNormBound ≤ p.nz ∧ p.nz ≤ vkFilletNormBound)
    (hs : 1 ≤ p.normS ∧ p.normS ≤ vkFilletNormBound) :
    0 ≤ p.nx * p.nx ∧ p.nx * p.nx ≤ 16384 ∧
    0 ≤ p.ny * p.ny ∧ p.ny * p.ny ≤ 16384 ∧
    0 ≤ p.nz * p.nz ∧ p.nz * p.nz ≤ 16384 ∧
    0 ≤ p.nx * p.nx + p.ny * p.ny + p.nz * p.nz ∧
    p.nx * p.nx + p.ny * p.ny + p.nz * p.nz ≤ 49152 ∧
    1 ≤ p.normS * p.normS ∧ p.normS * p.normS ≤ 16384 := by
  have hx2 := int_mul_abs_le hx hx; have hy2 := int_mul_abs_le hy hy
  have hz2 := int_mul_abs_le hz hz
  have hnsB : -128 ≤ p.normS ∧ p.normS ≤ 128 := by unfold vkFilletNormBound at hs; omega
  have hs2 := int_mul_abs_le hnsB hnsB
  have hnnx : 0 ≤ p.nx * p.nx := int_sq_nonneg p.nx
  have hnny : 0 ≤ p.ny * p.ny := int_sq_nonneg p.ny
  have hnnz : 0 ≤ p.nz * p.nz := int_sq_nonneg p.nz
  have hs1 : 1 ≤ p.normS * p.normS := by
    have := Int.mul_le_mul hs.1 hs.1 (by omega) (by omega); omega
  unfold vkFilletNormBound at hx2 hy2 hz2; omega

/-- Exact `i64` overflow safety for `vkFilletComputePlanePlaneCyl`: every output & intermediate
value stays strictly inside `[-2^60, 2^60]`. -/
public theorem vkFillet_planePlaneCyl_in_i64 {p1 p2 : VkFilletPlaneModel} {r convex : Int}
    (h : VkFilletPlanePlaneCylValid p1 p2 r convex) :
    let c := vkFilletComputePlanePlaneCyl p1 p2 r convex
    0 < c.denom ∧ c.denom ≤ 3221225472 ∧
    -(2 ^ 58 : Int) ≤ c.c0x ∧ c.c0x ≤ 2 ^ 58 ∧
    -(2 ^ 58 : Int) ≤ c.c0y ∧ c.c0y ≤ 2 ^ 58 ∧
    -(2 ^ 58 : Int) ≤ c.c0z ∧ c.c0z ≤ 2 ^ 58 ∧
    -(32768 : Int) ≤ c.ax ∧ c.ax ≤ 32768 ∧
    -(32768 : Int) ≤ c.ay ∧ c.ay ≤ 32768 ∧
    -(32768 : Int) ≤ c.az ∧ c.az ≤ 32768 ∧
    -(2 ^ 59 : Int) ≤ c.t1x ∧ c.t1x ≤ 2 ^ 59 ∧
    -(2 ^ 59 : Int) ≤ c.t1y ∧ c.t1y ≤ 2 ^ 59 ∧
    -(2 ^ 59 : Int) ≤ c.t1z ∧ c.t1z ≤ 2 ^ 59 ∧
    0 < c.t1Denom ∧ c.t1Denom ≤ 2 ^ 40 ∧
    -(2 ^ 59 : Int) ≤ c.t2x ∧ c.t2x ≤ 2 ^ 59 ∧
    -(2 ^ 59 : Int) ≤ c.t2y ∧ c.t2y ≤ 2 ^ 59 ∧
    -(2 ^ 59 : Int) ≤ c.t2z ∧ c.t2z ≤ 2 ^ 59 ∧
    0 < c.t2Denom ∧ c.t2Denom ≤ 2 ^ 40 := by
  rcases h with ⟨hp1, hp2, hr, hcvx, hDpos⟩
  rcases hp1 with ⟨h1x1, h1x2, h1y1, h1y2, h1z1, h1z2, h1s1, h1s2, _, h1d1, h1d2⟩
  rcases hp2 with ⟨h2x1, h2x2, h2y1, h2y2, h2z1, h2z2, h2s1, h2s2, _, h2d1, h2d2⟩
  unfold vkFilletNormBound at h1x1 h1x2 h1y1 h1y2 h1z1 h1z2 h1s2
  unfold vkFilletNormBound at h2x1 h2x2 h2y1 h2y2 h2z1 h2z2 h2s2
  unfold vkFilletPlaneDBound at h1d1 h1d2 h2d1 h2d2
  unfold vkFilletValidRadius vkFilletCoordBound at hr
  unfold vkFilletValidSign at hcvx
  dsimp only [vkFilletComputePlanePlaneCyl, vkFilletPlaneCross] at hDpos ⊢
  have h1x : -128 ≤ p1.nx ∧ p1.nx ≤ 128 := ⟨h1x1, h1x2⟩
  have h1y : -128 ≤ p1.ny ∧ p1.ny ≤ 128 := ⟨h1y1, h1y2⟩
  have h1z : -128 ≤ p1.nz ∧ p1.nz ≤ 128 := ⟨h1z1, h1z2⟩
  have h2x : -128 ≤ p2.nx ∧ p2.nx ≤ 128 := ⟨h2x1, h2x2⟩
  have h2y : -128 ≤ p2.ny ∧ p2.ny ≤ 128 := ⟨h2y1, h2y2⟩
  have h2z : -128 ≤ p2.nz ∧ p2.nz ≤ 128 := ⟨h2z1, h2z2⟩
  have hax : -32768 ≤ p1.ny * p2.nz - p1.nz * p2.ny ∧ p1.ny * p2.nz - p1.nz * p2.ny ≤ 32768 := by
    have := int_mul_abs_le h1y h2z; have := int_mul_abs_le h1z h2y; omega
  have hay : -32768 ≤ p1.nz * p2.nx - p1.nx * p2.nz ∧ p1.nz * p2.nx - p1.nx * p2.nz ≤ 32768 := by
    have := int_mul_abs_le h1z h2x; have := int_mul_abs_le h1x h2z; omega
  have haz : -32768 ≤ p1.nx * p2.ny - p1.ny * p2.nx ∧ p1.nx * p2.ny - p1.ny * p2.nx ≤ 32768 := by
    have := int_mul_abs_le h1x h2y; have := int_mul_abs_le h1y h2x; omega
  have hDle : (p1.ny * p2.nz - p1.nz * p2.ny) * (p1.ny * p2.nz - p1.nz * p2.ny) +
      (p1.nz * p2.nx - p1.nx * p2.nz) * (p1.nz * p2.nx - p1.nx * p2.nz) +
      (p1.nx * p2.ny - p1.ny * p2.nx) * (p1.nx * p2.ny - p1.ny * p2.nx) ≤ 3221225472 := by
    have := int_mul_abs_le hax hax; have := int_mul_abs_le hay hay
    have := int_mul_abs_le haz haz; omega
  have hcvxB : -1 ≤ convex ∧ convex ≤ 1 := by rcases hcvx with rfl | rfl <;> omega
  have hrB : -65536 ≤ r ∧ r ≤ 65536 := by omega
  have hcrB := int_mul_abs_le hcvxB hrB
  have h1sB : -128 ≤ p1.normS ∧ p1.normS ≤ 128 := by omega
  have h2sB : -128 ≤ p2.normS ∧ p2.normS ≤ 128 := by omega
  have he1 : -(2 ^ 25 : Int) ≤ p1.d - convex * r * p1.normS ∧
      p1.d - convex * r * p1.normS ≤ 2 ^ 25 := by
    have := int_mul_abs_le hcrB h1sB; omega
  have he2 : -(2 ^ 25 : Int) ≤ p2.d - convex * r * p2.normS ∧
      p2.d - convex * r * p2.normS ≤ 2 ^ 25 := by
    have := int_mul_abs_le hcrB h2sB; omega
  have hux : -(2 ^ 33 : Int) ≤ (p1.d - convex * r * p1.normS) * p2.nx -
      (p2.d - convex * r * p2.normS) * p1.nx ∧
      (p1.d - convex * r * p1.normS) * p2.nx -
      (p2.d - convex * r * p2.normS) * p1.nx ≤ 2 ^ 33 := by
    have := int_mul_abs_le he1 h2x; have := int_mul_abs_le he2 h1x; omega
  have huy : -(2 ^ 33 : Int) ≤ (p1.d - convex * r * p1.normS) * p2.ny -
      (p2.d - convex * r * p2.normS) * p1.ny ∧
      (p1.d - convex * r * p1.normS) * p2.ny -
      (p2.d - convex * r * p2.normS) * p1.ny ≤ 2 ^ 33 := by
    have := int_mul_abs_le he1 h2y; have := int_mul_abs_le he2 h1y; omega
  have huz : -(2 ^ 33 : Int) ≤ (p1.d - convex * r * p1.normS) * p2.nz -
      (p2.d - convex * r * p2.normS) * p1.nz ∧
      (p1.d - convex * r * p1.normS) * p2.nz -
      (p2.d - convex * r * p2.normS) * p1.nz ≤ 2 ^ 33 := by
    have := int_mul_abs_le he1 h2z; have := int_mul_abs_le he2 h1z; omega
  let ax := p1.ny * p2.nz - p1.nz * p2.ny
  let ay := p1.nz * p2.nx - p1.nx * p2.nz
  let az := p1.nx * p2.ny - p1.ny * p2.nx
  let D := ax * ax + ay * ay + az * az
  let ux := (p1.d - convex * r * p1.normS) * p2.nx - (p2.d - convex * r * p2.normS) * p1.nx
  let uy := (p1.d - convex * r * p1.normS) * p2.ny - (p2.d - convex * r * p2.normS) * p1.ny
  let uz := (p1.d - convex * r * p1.normS) * p2.nz - (p2.d - convex * r * p2.normS) * p1.nz
  have hc0x : -(2 ^ 49 : Int) ≤ uy * az - uz * ay ∧ uy * az - uz * ay ≤ 2 ^ 49 := by
    have := int_mul_abs_le (a := uy) (b := az) huy haz
    have := int_mul_abs_le (a := uz) (b := ay) huz hay; omega
  have hc0y : -(2 ^ 49 : Int) ≤ uz * ax - ux * az ∧ uz * ax - ux * az ≤ 2 ^ 49 := by
    have := int_mul_abs_le (a := uz) (b := ax) huz hax
    have := int_mul_abs_le (a := ux) (b := az) hux haz; omega
  have hc0z : -(2 ^ 49 : Int) ≤ ux * ay - uy * ax ∧ ux * ay - uy * ax ≤ 2 ^ 49 := by
    have := int_mul_abs_le (a := ux) (b := ay) hux hay
    have := int_mul_abs_le (a := uy) (b := ax) huy hax; omega
  have hDB : -(3221225472 : Int) ≤ D ∧ D ≤ 3221225472 :=
    ⟨Int.le_trans (by decide) (Int.le_of_lt hDpos), hDle⟩
  have hk1B := int_mul_abs_le hcrB hDB
  have htd1 := int_mul_abs_le hDB h1sB
  have htd2 := int_mul_abs_le hDB h2sB
  have htd1Pos : 0 < D * p1.normS := Int.mul_pos hDpos (by omega)
  have htd2Pos : 0 < D * p2.normS := Int.mul_pos hDpos (by omega)
  have hsc1x := int_mul_abs_le h1sB hc0x; have hkn1x := int_mul_abs_le hk1B h1x
  have hsc1y := int_mul_abs_le h1sB hc0y; have hkn1y := int_mul_abs_le hk1B h1y
  have hsc1z := int_mul_abs_le h1sB hc0z; have hkn1z := int_mul_abs_le hk1B h1z
  have hsc2x := int_mul_abs_le h2sB hc0x; have hkn2x := int_mul_abs_le hk1B h2x
  have hsc2y := int_mul_abs_le h2sB hc0y; have hkn2y := int_mul_abs_le hk1B h2y
  have hsc2z := int_mul_abs_le h2sB hc0z; have hkn2z := int_mul_abs_le hk1B h2z
  change 0 < D ∧ D ≤ 3221225472 ∧
    -(2 ^ 58 : Int) ≤ uy * az - uz * ay ∧ uy * az - uz * ay ≤ 2 ^ 58 ∧
    -(2 ^ 58 : Int) ≤ uz * ax - ux * az ∧ uz * ax - ux * az ≤ 2 ^ 58 ∧
    -(2 ^ 58 : Int) ≤ ux * ay - uy * ax ∧ ux * ay - uy * ax ≤ 2 ^ 58 ∧
    -(32768 : Int) ≤ ax ∧ ax ≤ 32768 ∧ -(32768 : Int) ≤ ay ∧ ay ≤ 32768 ∧
    -(32768 : Int) ≤ az ∧ az ≤ 32768 ∧
    -(2 ^ 59 : Int) ≤ p1.normS * (uy * az - uz * ay) + convex * r * D * p1.nx ∧
    p1.normS * (uy * az - uz * ay) + convex * r * D * p1.nx ≤ 2 ^ 59 ∧
    -(2 ^ 59 : Int) ≤ p1.normS * (uz * ax - ux * az) + convex * r * D * p1.ny ∧
    p1.normS * (uz * ax - ux * az) + convex * r * D * p1.ny ≤ 2 ^ 59 ∧
    -(2 ^ 59 : Int) ≤ p1.normS * (ux * ay - uy * ax) + convex * r * D * p1.nz ∧
    p1.normS * (ux * ay - uy * ax) + convex * r * D * p1.nz ≤ 2 ^ 59 ∧
    0 < D * p1.normS ∧ D * p1.normS ≤ 2 ^ 40 ∧
    -(2 ^ 59 : Int) ≤ p2.normS * (uy * az - uz * ay) + convex * r * D * p2.nx ∧
    p2.normS * (uy * az - uz * ay) + convex * r * D * p2.nx ≤ 2 ^ 59 ∧
    -(2 ^ 59 : Int) ≤ p2.normS * (uz * ax - ux * az) + convex * r * D * p2.ny ∧
    p2.normS * (uz * ax - ux * az) + convex * r * D * p2.ny ≤ 2 ^ 59 ∧
    -(2 ^ 59 : Int) ≤ p2.normS * (ux * ay - uy * ax) + convex * r * D * p2.nz ∧
    p2.normS * (ux * ay - uy * ax) + convex * r * D * p2.nz ≤ 2 ^ 59 ∧
    0 < D * p2.normS ∧ D * p2.normS ≤ 2 ^ 40
  refine ⟨hDpos, hDle, by omega, by omega, by omega, by omega, by omega, by omega,
    hax.1, hax.2, hay.1, hay.2, haz.1, haz.2,
    by omega, by omega, by omega, by omega, by omega, by omega, htd1Pos, by omega,
    by omega, by omega, by omega, by omega, by omega, by omega, htd2Pos, by omega⟩

/-- Exact `i64` overflow safety for `vkFilletComputePlaneCylTorus`. -/
public theorem vkFillet_planeCylTorus_in_i64 {inp : VkFilletTorusInModel}
    (h : VkFilletTorusInValid inp) :
    let t := vkFilletComputePlaneCylTorus inp;
    -(2 ^ 18 : Int) ≤ t.cz ∧ t.cz ≤ 2 ^ 18 ∧
    1 < t.rMaj ∧ t.rMaj ≤ 2 ^ 18 ∧ t.rMin < t.rMaj := by
  rcases h with ⟨hz, _, _, hrc, hr, hpnz, hcout, hcvx, hns⟩
  unfold vkFilletInCoord vkFilletCoordBound at hz
  unfold vkFilletValidRadius vkFilletCoordBound at hrc hr
  unfold vkFilletValidSign at hpnz hcout hcvx
  dsimp only [vkFilletComputePlaneCylTorus]
  rcases hcvx with hcv | hcv <;> rcases hpnz with hp | hp <;> rcases hcout with hc | hc <;>
    (simp only [hcv, hp, hc] at hns ⊢; omega)

/-- Exact `i64` overflow safety for `vkFilletCompute3PlaneSphere` (`< 2^52 << 2^63`). -/
public theorem vkFillet_3planeSphere_in_i64 {p1 p2 p3 : VkFilletPlaneModel} {r convex : Int}
    (h : VkFillet3PlaneSphereValid p1 p2 p3 r convex) :
    let s := vkFilletCompute3PlaneSphere p1 p2 p3 r convex
    0 < s.denom ∧ s.denom ≤ 12582912 ∧
    -(12582912 : Int) ≤ s.detRaw ∧ s.detRaw ≤ 12582912 ∧
    -(2 ^ 44 : Int) ≤ s.cx ∧ s.cx ≤ 2 ^ 44 ∧
    -(2 ^ 44 : Int) ≤ s.cy ∧ s.cy ≤ 2 ^ 44 ∧
    -(2 ^ 44 : Int) ≤ s.cz ∧ s.cz ≤ 2 ^ 44 ∧
    -(2 ^ 52 : Int) ≤ s.p1x ∧ s.p1x ≤ 2 ^ 52 ∧
    -(2 ^ 52 : Int) ≤ s.p1y ∧ s.p1y ≤ 2 ^ 52 ∧
    -(2 ^ 52 : Int) ≤ s.p1z ∧ s.p1z ≤ 2 ^ 52 ∧ 0 < s.p1Denom ∧ s.p1Denom ≤ 2 ^ 32 ∧
    -(2 ^ 52 : Int) ≤ s.p2x ∧ s.p2x ≤ 2 ^ 52 ∧
    -(2 ^ 52 : Int) ≤ s.p2y ∧ s.p2y ≤ 2 ^ 52 ∧
    -(2 ^ 52 : Int) ≤ s.p2z ∧ s.p2z ≤ 2 ^ 52 ∧ 0 < s.p2Denom ∧ s.p2Denom ≤ 2 ^ 32 ∧
    -(2 ^ 52 : Int) ≤ s.p3x ∧ s.p3x ≤ 2 ^ 52 ∧
    -(2 ^ 52 : Int) ≤ s.p3y ∧ s.p3y ≤ 2 ^ 52 ∧
    -(2 ^ 52 : Int) ≤ s.p3z ∧ s.p3z ≤ 2 ^ 52 ∧ 0 < s.p3Denom ∧ s.p3Denom ≤ 2 ^ 32 := by
  rcases h with ⟨hp1, hp2, hp3, hr, hcvx, hdetNe⟩
  rcases hp1 with ⟨h1x1, h1x2, h1y1, h1y2, h1z1, h1z2, h1s1, h1s2, _, h1d1, h1d2⟩
  rcases hp2 with ⟨h2x1, h2x2, h2y1, h2y2, h2z1, h2z2, h2s1, h2s2, _, h2d1, h2d2⟩
  rcases hp3 with ⟨h3x1, h3x2, h3y1, h3y2, h3z1, h3z2, h3s1, h3s2, _, h3d1, h3d2⟩
  unfold vkFilletNormBound at h1x1 h1x2 h1y1 h1y2 h1z1 h1z2 h1s2
  unfold vkFilletNormBound at h2x1 h2x2 h2y1 h2y2 h2z1 h2z2 h2s2
  unfold vkFilletNormBound at h3x1 h3x2 h3y1 h3y2 h3z1 h3z2 h3s2
  unfold vkFilletPlaneDBound at h1d1 h1d2 h2d1 h2d2 h3d1 h3d2
  unfold vkFilletValidRadius vkFilletCoordBound at hr
  unfold vkFilletValidSign at hcvx
  unfold vkFillet3PlaneDet at hdetNe
  dsimp only [vkFilletCompute3PlaneSphere]
  have h1x : -128 ≤ p1.nx ∧ p1.nx ≤ 128 := ⟨h1x1, h1x2⟩
  have h1y : -128 ≤ p1.ny ∧ p1.ny ≤ 128 := ⟨h1y1, h1y2⟩
  have h1z : -128 ≤ p1.nz ∧ p1.nz ≤ 128 := ⟨h1z1, h1z2⟩
  have h2x : -128 ≤ p2.nx ∧ p2.nx ≤ 128 := ⟨h2x1, h2x2⟩
  have h2y : -128 ≤ p2.ny ∧ p2.ny ≤ 128 := ⟨h2y1, h2y2⟩
  have h2z : -128 ≤ p2.nz ∧ p2.nz ≤ 128 := ⟨h2z1, h2z2⟩
  have h3x : -128 ≤ p3.nx ∧ p3.nx ≤ 128 := ⟨h3x1, h3x2⟩
  have h3y : -128 ≤ p3.ny ∧ p3.ny ≤ 128 := ⟨h3y1, h3y2⟩
  have h3z : -128 ≤ p3.nz ∧ p3.nz ≤ 128 := ⟨h3z1, h3z2⟩
  let w1x := p2.ny * p3.nz - p2.nz * p3.ny
  let w1y := p2.nz * p3.nx - p2.nx * p3.nz
  let w1z := p2.nx * p3.ny - p2.ny * p3.nx
  let w2x := p3.ny * p1.nz - p3.nz * p1.ny
  let w2y := p3.nz * p1.nx - p3.nx * p1.nz
  let w2z := p3.nx * p1.ny - p3.ny * p1.nx
  let w3x := p1.ny * p2.nz - p1.nz * p2.ny
  let w3y := p1.nz * p2.nx - p1.nx * p2.nz
  let w3z := p1.nx * p2.ny - p1.ny * p2.nx
  have hw1x : -32768 ≤ w1x ∧ w1x ≤ 32768 := by
    have := int_mul_abs_le h2y h3z; have := int_mul_abs_le h2z h3y; omega
  have hw1y : -32768 ≤ w1y ∧ w1y ≤ 32768 := by
    have := int_mul_abs_le h2z h3x; have := int_mul_abs_le h2x h3z; omega
  have hw1z : -32768 ≤ w1z ∧ w1z ≤ 32768 := by
    have := int_mul_abs_le h2x h3y; have := int_mul_abs_le h2y h3x; omega
  have hw2x : -32768 ≤ w2x ∧ w2x ≤ 32768 := by
    have := int_mul_abs_le h3y h1z; have := int_mul_abs_le h3z h1y; omega
  have hw2y : -32768 ≤ w2y ∧ w2y ≤ 32768 := by
    have := int_mul_abs_le h3z h1x; have := int_mul_abs_le h3x h1z; omega
  have hw2z : -32768 ≤ w2z ∧ w2z ≤ 32768 := by
    have := int_mul_abs_le h3x h1y; have := int_mul_abs_le h3y h1x; omega
  have hw3x : -32768 ≤ w3x ∧ w3x ≤ 32768 := by
    have := int_mul_abs_le h1y h2z; have := int_mul_abs_le h1z h2y; omega
  have hw3y : -32768 ≤ w3y ∧ w3y ≤ 32768 := by
    have := int_mul_abs_le h1z h2x; have := int_mul_abs_le h1x h2z; omega
  have hw3z : -32768 ≤ w3z ∧ w3z ≤ 32768 := by
    have := int_mul_abs_le h1x h2y; have := int_mul_abs_le h1y h2x; omega
  let det := p1.nx * w1x + p1.ny * w1y + p1.nz * w1z
  have hdetB : -12582912 ≤ det ∧ det ≤ 12582912 := by
    have := int_mul_abs_le h1x hw1x; have := int_mul_abs_le h1y hw1y
    have := int_mul_abs_le h1z hw1z; omega
  have hcvxB : -1 ≤ convex ∧ convex ≤ 1 := by rcases hcvx with rfl | rfl <;> omega
  have hrB : -65536 ≤ r ∧ r ≤ 65536 := by omega
  have hcrB := int_mul_abs_le hcvxB hrB
  have h1sB : -128 ≤ p1.normS ∧ p1.normS ≤ 128 := by omega
  have h2sB : -128 ≤ p2.normS ∧ p2.normS ≤ 128 := by omega
  have h3sB : -128 ≤ p3.normS ∧ p3.normS ≤ 128 := by omega
  let e1 := p1.d - convex * r * p1.normS
  let e2 := p2.d - convex * r * p2.normS
  let e3 := p3.d - convex * r * p3.normS
  have he1 : -(2 ^ 25 : Int) ≤ e1 ∧ e1 ≤ 2 ^ 25 := by have := int_mul_abs_le hcrB h1sB; omega
  have he2 : -(2 ^ 25 : Int) ≤ e2 ∧ e2 ≤ 2 ^ 25 := by have := int_mul_abs_le hcrB h2sB; omega
  have he3 : -(2 ^ 25 : Int) ≤ e3 ∧ e3 ≤ 2 ^ 25 := by have := int_mul_abs_le hcrB h3sB; omega
  let rx := e1 * w1x + e2 * w2x + e3 * w3x
  let ry := e1 * w1y + e2 * w2y + e3 * w3y
  let rz := e1 * w1z + e2 * w2z + e3 * w3z
  have hrx : -(2 ^ 42 : Int) ≤ rx ∧ rx ≤ 2 ^ 42 := by
    have := int_mul_abs_le he1 hw1x; have := int_mul_abs_le he2 hw2x
    have := int_mul_abs_le he3 hw3x; omega
  have hry : -(2 ^ 42 : Int) ≤ ry ∧ ry ≤ 2 ^ 42 := by
    have := int_mul_abs_le he1 hw1y; have := int_mul_abs_le he2 hw2y
    have := int_mul_abs_le he3 hw3y; omega
  have hrz : -(2 ^ 42 : Int) ≤ rz ∧ rz ≤ 2 ^ 42 := by
    have := int_mul_abs_le he1 hw1z; have := int_mul_abs_le he2 hw2z
    have := int_mul_abs_le he3 hw3z; omega
  let denom := if det < 0 then -det else det
  let cx := if det < 0 then -rx else rx
  let cy := if det < 0 then -ry else ry
  let cz := if det < 0 then -rz else rz
  have hdenPos : 0 < denom := by
    dsimp only [denom]; split
    · omega
    · have : det ≠ 0 := hdetNe; omega
  have hdenLe : denom ≤ 12582912 := by dsimp [denom]; split <;> omega
  have hdenB : -(12582912 : Int) ≤ denom ∧ denom ≤ 12582912 := by omega
  have hcxB : -(2 ^ 42 : Int) ≤ cx ∧ cx ≤ 2 ^ 42 := by dsimp [cx]; split <;> omega
  have hcyB : -(2 ^ 42 : Int) ≤ cy ∧ cy ≤ 2 ^ 42 := by dsimp [cy]; split <;> omega
  have hczB : -(2 ^ 42 : Int) ≤ cz ∧ cz ≤ 2 ^ 42 := by dsimp [cz]; split <;> omega
  have hkB := int_mul_abs_le hcrB hdenB
  have h1dPos : 0 < denom * p1.normS := Int.mul_pos hdenPos (by omega)
  have h2dPos : 0 < denom * p2.normS := Int.mul_pos hdenPos (by omega)
  have h3dPos : 0 < denom * p3.normS := Int.mul_pos hdenPos (by omega)
  have h1dB := int_mul_abs_le hdenB h1sB
  have h2dB := int_mul_abs_le hdenB h2sB
  have h3dB := int_mul_abs_le hdenB h3sB
  have ha1 := int_mul_abs_le h1sB hcxB; have hb1 := int_mul_abs_le hkB h1x
  have ha2 := int_mul_abs_le h1sB hcyB; have hb2 := int_mul_abs_le hkB h1y
  have ha3 := int_mul_abs_le h1sB hczB; have hb3 := int_mul_abs_le hkB h1z
  have hc1 := int_mul_abs_le h2sB hcxB; have hd1 := int_mul_abs_le hkB h2x
  have hc2 := int_mul_abs_le h2sB hcyB; have hd2 := int_mul_abs_le hkB h2y
  have hc3 := int_mul_abs_le h2sB hczB; have hd3 := int_mul_abs_le hkB h2z
  have he1' := int_mul_abs_le h3sB hcxB; have hf1 := int_mul_abs_le hkB h3x
  have he2' := int_mul_abs_le h3sB hcyB; have hf2 := int_mul_abs_le hkB h3y
  have he3' := int_mul_abs_le h3sB hczB; have hf3 := int_mul_abs_le hkB h3z
  change 0 < denom ∧ denom ≤ 12582912 ∧ -(12582912 : Int) ≤ det ∧ det ≤ 12582912 ∧
    -(2 ^ 44 : Int) ≤ cx ∧ cx ≤ 2 ^ 44 ∧ -(2 ^ 44 : Int) ≤ cy ∧ cy ≤ 2 ^ 44 ∧
    -(2 ^ 44 : Int) ≤ cz ∧ cz ≤ 2 ^ 44 ∧
    -(2 ^ 52 : Int) ≤ p1.normS * cx + convex * r * denom * p1.nx ∧
    p1.normS * cx + convex * r * denom * p1.nx ≤ 2 ^ 52 ∧
    -(2 ^ 52 : Int) ≤ p1.normS * cy + convex * r * denom * p1.ny ∧
    p1.normS * cy + convex * r * denom * p1.ny ≤ 2 ^ 52 ∧
    -(2 ^ 52 : Int) ≤ p1.normS * cz + convex * r * denom * p1.nz ∧
    p1.normS * cz + convex * r * denom * p1.nz ≤ 2 ^ 52 ∧
    0 < denom * p1.normS ∧ denom * p1.normS ≤ 2 ^ 32 ∧
    -(2 ^ 52 : Int) ≤ p2.normS * cx + convex * r * denom * p2.nx ∧
    p2.normS * cx + convex * r * denom * p2.nx ≤ 2 ^ 52 ∧
    -(2 ^ 52 : Int) ≤ p2.normS * cy + convex * r * denom * p2.ny ∧
    p2.normS * cy + convex * r * denom * p2.ny ≤ 2 ^ 52 ∧
    -(2 ^ 52 : Int) ≤ p2.normS * cz + convex * r * denom * p2.nz ∧
    p2.normS * cz + convex * r * denom * p2.nz ≤ 2 ^ 52 ∧
    0 < denom * p2.normS ∧ denom * p2.normS ≤ 2 ^ 32 ∧
    -(2 ^ 52 : Int) ≤ p3.normS * cx + convex * r * denom * p3.nx ∧
    p3.normS * cx + convex * r * denom * p3.nx ≤ 2 ^ 52 ∧
    -(2 ^ 52 : Int) ≤ p3.normS * cy + convex * r * denom * p3.ny ∧
    p3.normS * cy + convex * r * denom * p3.ny ≤ 2 ^ 52 ∧
    -(2 ^ 52 : Int) ≤ p3.normS * cz + convex * r * denom * p3.nz ∧
    p3.normS * cz + convex * r * denom * p3.nz ≤ 2 ^ 52 ∧
    0 < denom * p3.normS ∧ denom * p3.normS ≤ 2 ^ 32
  refine ⟨hdenPos, hdenLe, hdetB.1, hdetB.2,
    by omega, by omega, by omega, by omega, by omega, by omega,
    by omega, by omega, by omega, by omega, by omega, by omega, h1dPos, by omega,
    by omega, by omega, by omega, by omega, by omega, by omega, h2dPos, by omega,
    by omega, by omega, by omega, by omega, by omega, by omega, h3dPos, by omega⟩

/-- Exact `i64` overflow safety for `vkFilletEvalRoundedBoxSdfSign` (`d2 ≤ 3 * 196608² < 2^37`). -/
public theorem vkFillet_sdf_in_i64 {b : VkFilletBoxModel} {px py pz : Int}
    (hb : b.Valid) (hpx : vkFilletInExtCoord px) (hpy : vkFilletInExtCoord py)
    (hpz : vkFilletInExtCoord pz) :
    let qx := vkFilletClampInt px b.x0 b.x1
    let qy := vkFilletClampInt py b.y0 b.y1
    let qz := vkFilletClampInt pz b.z0 b.z1
    let dx := px - qx; let dy := py - qy; let dz := pz - qz
    0 ≤ dx * dx + dy * dy + dz * dz ∧ dx * dx + dy * dy + dz * dz ≤ 2 ^ 38 ∧
    1 ≤ b.r * b.r ∧ b.r * b.r ≤ 2 ^ 32 := by
  rcases hb with ⟨hx0, hx1, hy0, hy1, hz0, hz1, _, _, _, hr, _, _⟩
  unfold vkFilletInCoord vkFilletCoordBound at hx0 hx1 hy0 hy1 hz0 hz1
  unfold vkFilletInExtCoord vkFilletExtCoordBound at hpx hpy hpz
  unfold vkFilletValidRadius vkFilletCoordBound at hr
  dsimp only [vkFilletClampInt]
  have hdx : -196608 ≤ px - (if px < b.x0 then b.x0 else if b.x1 < px then b.x1 else px) ∧
      px - (if px < b.x0 then b.x0 else if b.x1 < px then b.x1 else px) ≤ 196608 := by
    split
    · omega
    · split <;> omega
  have hdy : -196608 ≤ py - (if py < b.y0 then b.y0 else if b.y1 < py then b.y1 else py) ∧
      py - (if py < b.y0 then b.y0 else if b.y1 < py then b.y1 else py) ≤ 196608 := by
    split
    · omega
    · split <;> omega
  have hdz : -196608 ≤ pz - (if pz < b.z0 then b.z0 else if b.z1 < pz then b.z1 else pz) ∧
      pz - (if pz < b.z0 then b.z0 else if b.z1 < pz then b.z1 else pz) ≤ 196608 := by
    split
    · omega
    · split <;> omega
  have hx2 := int_mul_abs_le hdx hdx; have hy2 := int_mul_abs_le hdy hdy
  have hz2 := int_mul_abs_le hdz hdz
  have hnnx := int_sq_nonneg
    (px - (if px < b.x0 then b.x0 else if b.x1 < px then b.x1 else px))
  have hnny := int_sq_nonneg
    (py - (if py < b.y0 then b.y0 else if b.y1 < py then b.y1 else py))
  have hnnz := int_sq_nonneg
    (pz - (if pz < b.z0 then b.z0 else if b.z1 < pz then b.z1 else pz))
  have hrB : -65536 ≤ b.r ∧ b.r ≤ 65536 := by omega
  have hr2 := int_mul_abs_le hrB hrB
  have hr1 : 1 ≤ b.r * b.r := by
    have := Int.mul_le_mul hr.1 hr.1 (by omega) (by omega); omega
  omega

/-! ## 2. Crown Jewel 1: Exact `CReal³` Plane–Plane Cylindrical Fillet `G^1` Tangency -/

private theorem vkf_contact_diff {D s c k n : CReal} (hD : D ≠ 0) (hs : s ≠ 0) :
    (1 : CReal) / (D * s) * (s * c + k * D * n) - (1 : CReal) / D * c = (k / s) * n := by
  have hDs : D * s ≠ 0 := fun h0 => (CReal.mul_eq_zero_iff.mp h0).elim hD hs
  have h1 : (D * s) * ((1 : CReal) / (D * s)) = 1 := by
    rw [CReal.div_eq_mul_inv, CReal.one_mul]; exact CReal.mul_inv_cancel hDs
  have h2 : D * ((1 : CReal) / D) = 1 := by
    rw [CReal.div_eq_mul_inv, CReal.one_mul]; exact CReal.mul_inv_cancel hD
  have h3 : s * (k / s) = k := by
    rw [CReal.div_eq_mul_inv, CReal.mul_comm k s⁻¹, ← CReal.mul_assoc,
      CReal.mul_inv_cancel hs, CReal.one_mul]
  have hmul : (D * s) * ((1 : CReal) / (D * s) * (s * c + k * D * n) - (1 : CReal) / D * c -
      (k / s) * n) = 0 := by
    calc (D * s) * ((1 : CReal) / (D * s) * (s * c + k * D * n) - (1 : CReal) / D * c -
            (k / s) * n)
        = ((D * s) * ((1 : CReal) / (D * s))) * (s * c + k * D * n) -
          s * (D * ((1 : CReal) / D)) * c - D * (s * (k / s)) * n := by grind
      _ = 1 * (s * c + k * D * n) - s * 1 * c - D * k * n := by rw [h1, h2, h3]
      _ = 0 := by grind
  rcases CReal.mul_eq_zero_iff.mp hmul with h0 | h0
  · exact absurd h0 hDs
  · exact CReal.sub_eq_zero_iff.mp h0

private theorem vkf_sphere_plane_contact {nx ny nz sd d cx cy cz r sgn px py pz : CReal}
    (hsq : nx * nx + ny * ny + nz * nz = sd * sd) (hSgn : sgn * sgn = 1)
    (hr : r ≠ 0) (hs : sd ≠ 0)
    (hNc : nx * cx + ny * cy + nz * cz = d - sgn * r * sd)
    (hpx : px - cx = (sgn * r / sd) * nx)
    (hpy : py - cy = (sgn * r / sd) * ny)
    (hpz : pz - cz = (sgn * r / sd) * nz) :
    (nx * cx + ny * cy + nz * cz - d) * (nx * cx + ny * cy + nz * cz - d) =
      r * r * (nx * nx + ny * ny + nz * nz) ∧
    nx * px + ny * py + nz * pz = d ∧
    (px - cx) * (px - cx) + (py - cy) * (py - cy) + (pz - cz) * (pz - cz) = r * r ∧
    (sgn / r * (px - cx), sgn / r * (py - cy), sgn / r * (pz - cz)) =
      (1 / sd * nx, 1 / sd * ny, 1 / sd * nz) := by
  let u := sgn * r / sd
  have hsu : sd * u = sgn * r := by
    dsimp only [u]; rw [CReal.div_eq_mul_inv, CReal.mul_comm (sgn * r) sd⁻¹, ← CReal.mul_assoc,
      CReal.mul_inv_cancel hs, CReal.one_mul]
  have hsInv : sd * ((1 : CReal) / sd) = 1 := by
    rw [CReal.div_eq_mul_inv, CReal.one_mul]; exact CReal.mul_inv_cancel hs
  have hrSgn : r * (sgn / r) = sgn := by
    rw [CReal.div_eq_mul_inv, CReal.mul_comm sgn r⁻¹, ← CReal.mul_assoc,
      CReal.mul_inv_cancel hr, CReal.one_mul]
  have hs2 : sd * sd ≠ 0 := fun h0 => (CReal.mul_eq_zero_iff.mp h0).elim hs hs
  have hsr : sd * r ≠ 0 := fun h0 => (CReal.mul_eq_zero_iff.mp h0).elim hs hr
  have hCancel : ∀ {a x y : CReal}, a ≠ 0 → a * (x - y) = 0 → x = y := fun ha h =>
    (CReal.mul_eq_zero_iff.mp h).elim (fun h0 => absurd h0 ha) CReal.sub_eq_zero_iff.mp
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hNc, hsq]
    calc (d - sgn * r * sd - d) * (d - sgn * r * sd - d)
        = (sgn * sgn) * (r * r * (sd * sd)) := by clear hsu hsInv hrSgn hpx hpy hpz; grind
      _ = 1 * (r * r * (sd * sd)) := by rw [hSgn]
      _ = r * r * (sd * sd) := CReal.one_mul _
  · apply hCancel hs
    have hpx' : px = cx + u * nx := by dsimp [u]; clear hsu hsInv hrSgn hpy hpz hNc hsq; grind
    have hpy' : py = cy + u * ny := by dsimp [u]; clear hsu hsInv hrSgn hpx hpz hNc hsq; grind
    have hpz' : pz = cz + u * nz := by dsimp [u]; clear hsu hsInv hrSgn hpx hpy hNc hsq; grind
    have hP : nx * px + ny * py + nz * pz =
        (nx * cx + ny * cy + nz * cz) + u * (nx * nx + ny * ny + nz * nz) := by
      rw [hpx', hpy', hpz']; clear hsu hsInv hrSgn hpx hpy hpz hpx' hpy' hpz' hNc hsq; grind
    rw [hP, hNc, hsq]
    calc sd * (d - sgn * r * sd + u * (sd * sd) - d)
        = (sd * u) * (sd * sd) - sgn * r * (sd * sd) := by
            clear hsu hsInv hrSgn hpx hpy hpz hpx' hpy' hpz' hP hNc hsq; grind
      _ = (sgn * r) * (sd * sd) - sgn * r * (sd * sd) := by rw [hsu]
      _ = 0 := CReal.sub_self _
  · apply hCancel hs2
    rw [hpx, hpy, hpz]
    calc (sd * sd) * ((u * nx) * (u * nx) + (u * ny) * (u * ny) + (u * nz) * (u * nz) - r * r)
        = (sd * u) * (sd * u) * (nx * nx + ny * ny + nz * nz) - (sd * sd) * (r * r) := by grind
      _ = (sgn * r) * (sgn * r) * (sd * sd) - (sd * sd) * (r * r) := by rw [hsu, hsq]
      _ = (sgn * sgn) * (r * r) * (sd * sd) - (sd * sd) * (r * r) := by grind
      _ = 1 * (r * r) * (sd * sd) - (sd * sd) * (r * r) := by rw [hSgn]
      _ = 0 := by grind
  · have hcomp : ∀ v : CReal, sgn / r * (u * v) = 1 / sd * v := fun v =>
      hCancel hsr (by
        calc (sd * r) * (sgn / r * (u * v) - 1 / sd * v)
            = (r * (sgn / r)) * (sd * u) * v - r * (sd * (1 / sd)) * v := by grind
          _ = sgn * (sgn * r) * v - r * 1 * v := by rw [hrSgn, hsu, hsInv]
          _ = (sgn * sgn) * r * v - r * v := by grind
          _ = 1 * r * v - r * v := by rw [hSgn]
          _ = 0 := by grind)
    apply vkf_pt3_ext <;> dsimp only
    · rw [hpx]; exact hcomp nx
    · rw [hpy]; exact hcomp ny
    · rw [hpz]; exact hcomp nz

/-- **Crown Jewel 1 (`vkFillet_plane_plane_cyl_g1_tangent`)**:
For any certified plane–plane rolling-ball cylinder fillet `VkFilletCylG1CertOk p1 p2 c` and ANY
spine parameter `t : CReal`:
1. The spine line `L(t)` lies at exact squared Euclidean distance `r²` from BOTH planes `H_1, H_2`.
2. Both contact lines `T_1(t), T_2(t)` lie on their respective planes (`n_i · T_i(t) = d_i`)
   AND on the cylinder (`(T_i(t) - L(t)) · axis = 0`, `distSq (T_i(t)) (L(t)) = r²`).
3. The oriented outward cylinder normal along `T_i(t)` equals the unit outward normal `n_i / s_i`
   of plane `H_i` (**exact `G^1` normal continuity** along both seams!). -/
public theorem vkFillet_plane_plane_cyl_g1_tangent {p1 p2 : VkFilletPlaneModel}
    {c : VkFilletCylOutModel} (hCert : VkFilletCylG1CertOk p1 p2 c) (t : CReal) :
    let n1 := vkFilletPlaneNormalReal p1
    let n2 := vkFilletPlaneNormalReal p2
    let u1 := vkFilletPlaneUnitNormalReal p1
    let u2 := vkFilletPlaneUnitNormalReal p2
    let d1 := vkFilletPlaneDReal p1
    let d2 := vkFilletPlaneDReal p2
    let r  := vkFilletRealOfInt c.radius
    let sgn := vkFilletRealOfInt c.orient
    let L  := vkFilletCylSpineLineReal c t
    let T1 := vkFilletCylTangency1LineReal c t
    let T2 := vkFilletCylTangency2LineReal c t
    let a  := vkFilletCylAxisReal c
    (pt3Dot n1 L - d1) * (pt3Dot n1 L - d1) = r * r * pt3NormSq n1 ∧
    (pt3Dot n2 L - d2) * (pt3Dot n2 L - d2) = r * r * pt3NormSq n2 ∧
    pt3Dot n1 T1 = d1 ∧ pt3Dot n2 T2 = d2 ∧
    pt3Dot (pt3Sub T1 L) a = 0 ∧ pt3Dot (pt3Sub T2 L) a = 0 ∧
    distSq T1 L = r * r ∧ distSq T2 L = r * r ∧
    pt3Scale (sgn / r) (pt3Sub T1 L) = u1 ∧
    pt3Scale (sgn / r) (pt3Sub T2 L) = u2 := by
  rcases hCert with ⟨⟨hp1, hp2, hr, hcvx, hDpos⟩, hcEq⟩
  rcases hp1 with ⟨_, _, _, _, _, _, h1s1, _, h1sq, _, _⟩
  rcases hp2 with ⟨_, _, _, _, _, _, h2s1, _, h2sq, _, _⟩
  unfold vkFilletValidRadius at hr; unfold vkFilletValidSign at hcvx
  let rI := c.radius; let cvxI := c.orient
  have h1sqR : vkFilletRealOfInt p1.nx * vkFilletRealOfInt p1.nx +
      vkFilletRealOfInt p1.ny * vkFilletRealOfInt p1.ny +
      vkFilletRealOfInt p1.nz * vkFilletRealOfInt p1.nz =
      vkFilletRealOfInt p1.normS * vkFilletRealOfInt p1.normS := by
    simpa only [vkf_real_add, vkf_real_mul] using congrArg vkFilletRealOfInt h1sq
  have h2sqR : vkFilletRealOfInt p2.nx * vkFilletRealOfInt p2.nx +
      vkFilletRealOfInt p2.ny * vkFilletRealOfInt p2.ny +
      vkFilletRealOfInt p2.nz * vkFilletRealOfInt p2.nz =
      vkFilletRealOfInt p2.normS * vkFilletRealOfInt p2.normS := by
    simpa only [vkf_real_add, vkf_real_mul] using congrArg vkFilletRealOfInt h2sq
  have hSgnSq : vkFilletRealOfInt cvxI * vkFilletRealOfInt cvxI = (1 : CReal) := by
    dsimp only [cvxI]; rcases hcvx with h1 | h1 <;> rw [h1] <;>
      simp only [vkf_real_neg, vkf_real_one] <;> grind
  have hrNe : vkFilletRealOfInt rI ≠ 0 := vkf_real_ne_zero (by omega)
  have hs1Ne : vkFilletRealOfInt p1.normS ≠ 0 := vkf_real_ne_zero (by omega)
  have hs2Ne : vkFilletRealOfInt p2.normS ≠ 0 := vkf_real_ne_zero (by omega)
  have hDne : vkFilletRealOfInt ((p1.ny * p2.nz - p1.nz * p2.ny) * (p1.ny * p2.nz - p1.nz * p2.ny) +
      (p1.nz * p2.nx - p1.nx * p2.nz) * (p1.nz * p2.nx - p1.nx * p2.nz) +
      (p1.nx * p2.ny - p1.ny * p2.nx) * (p1.nx * p2.ny - p1.ny * p2.nx)) ≠ 0 :=
    vkf_real_ne_zero (by omega)
  rw [hcEq]
  dsimp only [vkFilletComputePlanePlaneCyl, vkFilletPlaneNormalReal, vkFilletPlaneUnitNormalReal,
    vkFilletPlaneDReal, vkFilletCylSpineLineReal, vkFilletCylSpinePtReal, vkFilletCylAxisReal,
    vkFilletCylTangency1LineReal, vkFilletCylTangency2LineReal, vkFilletPt3OfInt,
    pt3Add, pt3Sub, pt3Scale, pt3Dot, pt3NormSq, distSq]
  simp only [vkf_real_add, vkf_real_sub, vkf_real_mul] at hDne ⊢
  let n1x := vkFilletRealOfInt p1.nx; let n1y := vkFilletRealOfInt p1.ny
  let n1z := vkFilletRealOfInt p1.nz; let s1 := vkFilletRealOfInt p1.normS
  let d1 := vkFilletRealOfInt p1.d
  let n2x := vkFilletRealOfInt p2.nx; let n2y := vkFilletRealOfInt p2.ny
  let n2z := vkFilletRealOfInt p2.nz; let s2 := vkFilletRealOfInt p2.normS
  let d2 := vkFilletRealOfInt p2.d
  let r := vkFilletRealOfInt rI; let sgn := vkFilletRealOfInt cvxI
  let ax := n1y * n2z - n1z * n2y; let ay := n1z * n2x - n1x * n2z
  let az := n1x * n2y - n1y * n2x
  let D := ax * ax + ay * ay + az * az
  let e1 := d1 - sgn * r * s1; let e2 := d2 - sgn * r * s2
  let ux := e1 * n2x - e2 * n1x; let uy := e1 * n2y - e2 * n1y; let uz := e1 * n2z - e2 * n1z
  let c0x := uy * az - uz * ay; let c0y := uz * ax - ux * az; let c0z := ux * ay - uy * ax
  have hDinv : D * ((1 : CReal) / D) = 1 := by
    rw [CReal.div_eq_mul_inv, CReal.one_mul]; exact CReal.mul_inv_cancel hDne
  have hN1c0 : n1x * c0x + n1y * c0y + n1z * c0z = e1 * D := by
    dsimp only [c0x, c0y, c0z, ux, uy, uz, D, ax, ay, az]; grind
  have hN2c0 : n2x * c0x + n2y * c0y + n2z * c0z = e2 * D := by
    dsimp only [c0x, c0y, c0z, ux, uy, uz, D, ax, ay, az]; grind
  have hN1a : n1x * ax + n1y * ay + n1z * az = 0 := by dsimp only [ax, ay, az]; grind
  have hN2a : n2x * ax + n2y * ay + n2z * az = 0 := by dsimp only [ax, ay, az]; grind
  have hN1L : n1x * (1 / D * c0x + t * ax) + n1y * (1 / D * c0y + t * ay) +
      n1z * (1 / D * c0z + t * az) = e1 := by
    calc n1x * (1 / D * c0x + t * ax) + n1y * (1 / D * c0y + t * ay) +
            n1z * (1 / D * c0z + t * az)
        = (1 / D) * (n1x * c0x + n1y * c0y + n1z * c0z) +
          t * (n1x * ax + n1y * ay + n1z * az) := by grind
      _ = (1 / D) * (e1 * D) + t * 0 := by rw [hN1c0, hN1a]
      _ = e1 * (D * (1 / D)) := by grind
      _ = e1 := by rw [hDinv, CReal.mul_one]
  have hN2L : n2x * (1 / D * c0x + t * ax) + n2y * (1 / D * c0y + t * ay) +
      n2z * (1 / D * c0z + t * az) = e2 := by
    calc n2x * (1 / D * c0x + t * ax) + n2y * (1 / D * c0y + t * ay) +
            n2z * (1 / D * c0z + t * az)
        = (1 / D) * (n2x * c0x + n2y * c0y + n2z * c0z) +
          t * (n2x * ax + n2y * ay + n2z * az) := by grind
      _ = (1 / D) * (e2 * D) + t * 0 := by rw [hN2c0, hN2a]
      _ = e2 * (D * (1 / D)) := by grind
      _ = e2 := by rw [hDinv, CReal.mul_one]
  have hShift : ∀ (a b c : CReal), (a + c) - (b + c) = a - b := fun a b c => by grind
  have hDiff1x : 1 / (D * s1) * (s1 * c0x + sgn * r * D * n1x) + t * ax -
      (1 / D * c0x + t * ax) = (sgn * r / s1) * n1x := by
    rw [hShift]; exact vkf_contact_diff hDne hs1Ne
  have hDiff1y : 1 / (D * s1) * (s1 * c0y + sgn * r * D * n1y) + t * ay -
      (1 / D * c0y + t * ay) = (sgn * r / s1) * n1y := by
    rw [hShift]; exact vkf_contact_diff hDne hs1Ne
  have hDiff1z : 1 / (D * s1) * (s1 * c0z + sgn * r * D * n1z) + t * az -
      (1 / D * c0z + t * az) = (sgn * r / s1) * n1z := by
    rw [hShift]; exact vkf_contact_diff hDne hs1Ne
  have hDiff2x : 1 / (D * s2) * (s2 * c0x + sgn * r * D * n2x) + t * ax -
      (1 / D * c0x + t * ax) = (sgn * r / s2) * n2x := by
    rw [hShift]; exact vkf_contact_diff hDne hs2Ne
  have hDiff2y : 1 / (D * s2) * (s2 * c0y + sgn * r * D * n2y) + t * ay -
      (1 / D * c0y + t * ay) = (sgn * r / s2) * n2y := by
    rw [hShift]; exact vkf_contact_diff hDne hs2Ne
  have hDiff2z : 1 / (D * s2) * (s2 * c0z + sgn * r * D * n2z) + t * az -
      (1 / D * c0z + t * az) = (sgn * r / s2) * n2z := by
    rw [hShift]; exact vkf_contact_diff hDne hs2Ne
  have hC1 := vkf_sphere_plane_contact h1sqR hSgnSq hrNe hs1Ne hN1L hDiff1x hDiff1y hDiff1z
  have hC2 := vkf_sphere_plane_contact h2sqR hSgnSq hrNe hs2Ne hN2L hDiff2x hDiff2y hDiff2z
  have hDotScale : ∀ (k a1 a2 a3 b1 b2 b3 : CReal),
      k * a1 * b1 + k * a2 * b2 + k * a3 * b3 = k * (a1 * b1 + a2 * b2 + a3 * b3) :=
    fun k a1 a2 a3 b1 b2 b3 => by
      rw [CReal.mul_add, CReal.mul_add, CReal.mul_assoc, CReal.mul_assoc, CReal.mul_assoc]
  refine ⟨hC1.1, hC2.1, hC1.2.1, hC2.2.1, ?_, ?_, hC1.2.2.1, hC2.2.2.1, hC1.2.2.2, hC2.2.2.2⟩
  · rw [hDiff1x, hDiff1y, hDiff1z, hDotScale, hN1a, CReal.mul_zero]
  · rw [hDiff2x, hDiff2y, hDiff2z, hDotScale, hN2a, CReal.mul_zero]

/-! ## 3. Crown Jewel 2: Exact `CReal³` Plane–Cylinder Toroidal Fillet `G^1` Tangency -/

/-- **Crown Jewel 2 (`vkFillet_plane_cyl_torus_g1_tangent`)**:
For any certified coaxial plane–cylinder toroidal fillet `VkFilletTorusG1CertOk inp tor`:
1. Strictly non-spindle (`0 < r_min < R_maj`).
2. Every point `p` on Ring 1 (plane ring) satisfies `F_torus(p) = 0` AND its oriented quartic
   polynomial gradient equals a strictly positive multiple `8 r R_maj² > 0` of the plane normal
   `(0, 0, planeNz)` (**exact `G^1` continuity**).
3. Every point `p` on Ring 2 (cylinder ring) satisfies `F_torus(p) = 0` AND its oriented quartic
   polynomial gradient equals a strictly positive multiple `8 r R_maj > 0` of the outward cylinder
   normal `(cylOut * (x - cx), cylOut * (y - cy), 0)` (**exact `G^1` continuity**). -/
public theorem vkFillet_plane_cyl_torus_g1_tangent {inp : VkFilletTorusInModel}
    {tor : VkFilletTorusOutModel} (hCert : VkFilletTorusG1CertOk inp tor) :
    let R := vkFilletRealOfInt tor.rMaj
    let r := vkFilletRealOfInt tor.rMin
    let sgn := vkFilletRealOfInt tor.orient
    (0 : CReal) < r ∧ r < R ∧
    (∀ p : Pt3Real, VkFilletTorusOnRing1 tor p →
      vkFilletTorusPolyReal tor p = 0 ∧
      (0 : CReal) < (8 : CReal) * r * (R * R) ∧
      pt3Scale sgn (vkFilletTorusGradReal tor p) =
        pt3Scale ((8 : CReal) * r * (R * R))
          ((0 : CReal), (0 : CReal), vkFilletRealOfInt tor.planeNz)) ∧
    (∀ p : Pt3Real, VkFilletTorusOnRing2 tor p →
      vkFilletTorusPolyReal tor p = 0 ∧
      (0 : CReal) < (8 : CReal) * r * R ∧
      pt3Scale sgn (vkFilletTorusGradReal tor p) =
        pt3Scale ((8 : CReal) * r * R)
          (vkFilletRealOfInt tor.cylOut * (p.1 - vkFilletRealOfInt tor.cx),
           vkFilletRealOfInt tor.cylOut * (p.2.1 - vkFilletRealOfInt tor.cy), (0 : CReal))) := by
  rcases hCert with ⟨⟨_, _, _, hrc, hr, hpnz, hcout, hcvx, hns⟩,
    _, hor, hcx, hcy, hcz, hrmaj, hrmin, hr1z, hr1rho, hr2z, hr2rho, hpzEq, hcoEq, _⟩
  unfold vkFilletValidRadius at hrc hr; unfold vkFilletValidSign at hpnz hcout hcvx
  have hrPos : (0 : CReal) < vkFilletRealOfInt tor.rMin := by
    rw [hrmin]; exact vkf_real_pos (by omega)
  have hltR : vkFilletRealOfInt tor.rMin < vkFilletRealOfInt tor.rMaj := by
    rw [hrmin, hrmaj]; exact (vkf_real_lt_iff _ _).mpr hns
  have hRPos : (0 : CReal) < vkFilletRealOfInt tor.rMaj := by grind
  have h8 : (0 : CReal) < (8 : CReal) := (vkf_ofRat_lt_iff 0 8).mpr (by decide)
  have h8rR : (0 : CReal) < (8 : CReal) * vkFilletRealOfInt tor.rMin * vkFilletRealOfInt tor.rMaj :=
    vkf_mul_pos (vkf_mul_pos h8 hrPos) hRPos
  have h8rR2 : (0 : CReal) < (8 : CReal) * vkFilletRealOfInt tor.rMin *
      (vkFilletRealOfInt tor.rMaj * vkFilletRealOfInt tor.rMaj) := by
    have := vkf_mul_pos h8rR hRPos; grind
  have hCvxSq : vkFilletRealOfInt inp.convex * vkFilletRealOfInt inp.convex = (1 : CReal) := by
    rcases hcvx with h1 | h1 <;> rw [h1] <;> simp only [vkf_real_neg, vkf_real_one] <;> grind
  have hPnzSq : vkFilletRealOfInt inp.planeNz * vkFilletRealOfInt inp.planeNz = (1 : CReal) := by
    rcases hpnz with h1 | h1 <;> rw [h1] <;> simp only [vkf_real_neg, vkf_real_one] <;> grind
  have hCoutSq : vkFilletRealOfInt inp.cylOut * vkFilletRealOfInt inp.cylOut = (1 : CReal) := by
    rcases hcout with h1 | h1 <;> rw [h1] <;> simp only [vkf_real_neg, vkf_real_one] <;> grind
  have hczR : vkFilletRealOfInt tor.cz =
      vkFilletRealOfInt inp.z0 - vkFilletRealOfInt inp.convex *
        vkFilletRealOfInt inp.planeNz * vkFilletRealOfInt inp.radius := by
    rw [hcz]; simp only [vkf_real_sub, vkf_real_mul]
  have hRmajR : vkFilletRealOfInt tor.rMaj =
      vkFilletRealOfInt inp.rCyl - vkFilletRealOfInt inp.convex *
        vkFilletRealOfInt inp.cylOut * vkFilletRealOfInt inp.radius := by
    rw [hrmaj]; simp only [vkf_real_sub, vkf_real_mul]
  refine ⟨hrPos, hltR, ?_, ?_⟩
  · intro p ⟨hpz, hrho⟩
    dsimp only [vkFilletTorusPolyReal, vkFilletTorusGradReal, pt3Scale]
    rw [hr1z] at hpz; rw [hr1rho] at hrho
    have hdz : p.2.2 - vkFilletRealOfInt tor.cz =
        vkFilletRealOfInt inp.convex * vkFilletRealOfInt inp.planeNz *
          vkFilletRealOfInt tor.rMin := by rw [hpz, hczR, hrmin]; grind
    have hdz2 : (p.2.2 - vkFilletRealOfInt tor.cz) * (p.2.2 - vkFilletRealOfInt tor.cz) =
        vkFilletRealOfInt tor.rMin * vkFilletRealOfInt tor.rMin := by rw [hdz]; grind
    refine ⟨?_, h8rR2, ?_⟩
    · rw [hrho, hdz2]; grind
    · apply vkf_pt3_ext <;> dsimp only
      · rw [hrho, hdz2]; grind
      · rw [hrho, hdz2]; grind
      · rw [hrho, hdz2, hdz, hor, hpzEq]; grind
  · intro p ⟨hpz, hrho⟩
    dsimp only [vkFilletTorusPolyReal, vkFilletTorusGradReal, pt3Scale]
    rw [hr2z] at hpz; rw [hr2rho] at hrho
    have hdz0 : p.2.2 - vkFilletRealOfInt tor.cz = 0 := by rw [hpz]; grind
    have hRcyl : vkFilletRealOfInt inp.rCyl =
        vkFilletRealOfInt tor.rMaj + vkFilletRealOfInt inp.convex *
          vkFilletRealOfInt inp.cylOut * vkFilletRealOfInt tor.rMin := by
      rw [hRmajR, hrmin]; grind
    have hS : (p.1 - vkFilletRealOfInt tor.cx) * (p.1 - vkFilletRealOfInt tor.cx) +
        (p.2.1 - vkFilletRealOfInt tor.cy) * (p.2.1 - vkFilletRealOfInt tor.cy) +
        (p.2.2 - vkFilletRealOfInt tor.cz) * (p.2.2 - vkFilletRealOfInt tor.cz) +
        vkFilletRealOfInt tor.rMaj * vkFilletRealOfInt tor.rMaj -
        vkFilletRealOfInt tor.rMin * vkFilletRealOfInt tor.rMin =
        (2 : CReal) * vkFilletRealOfInt tor.rMaj * vkFilletRealOfInt inp.rCyl := by
      rw [hrho, hdz0, hRcyl]; grind
    refine ⟨?_, h8rR, ?_⟩
    · rw [hS, hrho]; grind
    · apply vkf_pt3_ext <;> dsimp only
      · rw [hS, hRcyl, hor, hcoEq]; grind
      · rw [hS, hRcyl, hor, hcoEq]; grind
      · rw [hdz0]; grind

/-! ## 4. Crown Jewel 3: Exact `CReal³` 3-Plane Corner Spherical Blend `G^1` Tangency -/

private theorem vkf_cramer3_solve (a1 b1 c1 a2 b2 c2 a3 b3 c3 e1 e2 e3 : CReal) :
    let w1x := b2 * c3 - c2 * b3; let w1y := c2 * a3 - a2 * c3; let w1z := a2 * b3 - b2 * a3
    let w2x := b3 * c1 - c3 * b1; let w2y := c3 * a1 - a3 * c1; let w2z := a3 * b1 - b3 * a1
    let w3x := b1 * c2 - c1 * b2; let w3y := c1 * a2 - a1 * c2; let w3z := a1 * b2 - b1 * a2
    let det := a1 * w1x + b1 * w1y + c1 * w1z
    let rx := e1 * w1x + e2 * w2x + e3 * w3x
    let ry := e1 * w1y + e2 * w2y + e3 * w3y
    let rz := e1 * w1z + e2 * w2z + e3 * w3z
    a1 * rx + b1 * ry + c1 * rz = e1 * det ∧
    a2 * rx + b2 * ry + c2 * rz = e2 * det ∧
    a3 * rx + b3 * ry + c3 * rz = e3 * det := by
  dsimp only; refine ⟨by grind, by grind, by grind⟩

private theorem vkf_sphere_cyl_seam {pA pB : VkFilletPlaneModel} {rI cvxI : Int}
    {c : Pt3Real}
    (hpA : pA.Valid) (hpB : pB.Valid) (hr : vkFilletValidRadius rI)
    (hcvx : vkFilletValidSign cvxI)
    (hCrossPos : let (ax, ay, az) := vkFilletPlaneCross pA pB; 0 < ax * ax + ay * ay + az * az)
    (hNAc : pt3Dot (vkFilletPlaneNormalReal pA) c =
      vkFilletPlaneDReal pA - vkFilletRealOfInt cvxI * vkFilletRealOfInt rI *
        vkFilletRealOfInt pA.normS)
    (hNBc : pt3Dot (vkFilletPlaneNormalReal pB) c =
      vkFilletPlaneDReal pB - vkFilletRealOfInt cvxI * vkFilletRealOfInt rI *
        vkFilletRealOfInt pB.normS) :
    let cyl := vkFilletComputePlanePlaneCyl pA pB rI cvxI
    let a := vkFilletCylAxisReal cyl
    let t := pt3Dot c a / pt3NormSq a
    let L := vkFilletCylSpineLineReal cyl t
    let r := vkFilletRealOfInt rI
    let sgn := vkFilletRealOfInt cvxI
    VkFilletCylG1CertOk pA pB cyl ∧
    L = c ∧
    (∀ q : Pt3Real, distSq q c = r * r → pt3Dot (pt3Sub q c) a = 0 →
      pt3Dot (pt3Sub q L) a = 0 ∧
      distSq q L = r * r ∧
      pt3Scale (sgn / r) (pt3Sub q L) = pt3Scale (sgn / r) (pt3Sub q c)) := by
  dsimp only
  have hCert : VkFilletCylG1CertOk pA pB (vkFilletComputePlanePlaneCyl pA pB rI cvxI) := by
    refine ⟨?_, rfl⟩
    exact ⟨hpA, hpB, hr, hcvx, hCrossPos⟩
  have hL : vkFilletCylSpineLineReal (vkFilletComputePlanePlaneCyl pA pB rI cvxI)
      (pt3Dot c (vkFilletCylAxisReal (vkFilletComputePlanePlaneCyl pA pB rI cvxI)) /
        pt3NormSq (vkFilletCylAxisReal (vkFilletComputePlanePlaneCyl pA pB rI cvxI))) = c := by
    have hDenNe : vkFilletRealOfInt (vkFilletComputePlanePlaneCyl pA pB rI cvxI).denom ≠ 0 := by
      simp only [vkFilletComputePlanePlaneCyl, vkFilletPlaneCross] at hCrossPos ⊢
      exact vkf_real_ne_zero (by omega)
    rcases c with ⟨cx, cy, cz⟩
    simp only [vkFilletCylSpineLineReal, vkFilletCylSpinePtReal, vkFilletCylAxisReal,
      vkFilletComputePlanePlaneCyl, vkFilletPlaneNormalReal, vkFilletPlaneDReal,
      vkFilletPt3OfInt, pt3Add, pt3Scale, pt3NormSq, pt3Dot,
      vkf_real_add, vkf_real_sub, vkf_real_mul] at hNAc hNBc hDenNe ⊢
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · grind
    · grind
    · grind
  refine ⟨hCert, hL, fun q hq hperp => ?_⟩
  rw [hL]
  exact ⟨hperp, hq, rfl⟩

private theorem vkf_int_sq_pos_of_ne {x : Int} (hx : x ≠ 0) : 0 < x * x := by
  rcases Int.lt_trichotomy x 0 with h | h | h
  · exact Int.mul_pos_of_neg_of_neg h h
  · exact absurd h hx
  · exact Int.mul_pos h h

private theorem vkf_int_sq_nonneg (x : Int) : 0 ≤ x * x := by
  rcases Int.lt_trichotomy x 0 with h | rfl | h
  · exact Int.le_of_lt (Int.mul_pos_of_neg_of_neg h h)
  · exact Int.le_refl 0
  · exact Int.le_of_lt (Int.mul_pos h h)

private theorem vkf_sum3_sq_zero {a b c : Int} (h : ¬ (0 < a * a + b * b + c * c)) :
    a = 0 ∧ b = 0 ∧ c = 0 := by
  have ha := vkf_int_sq_nonneg a
  have hb := vkf_int_sq_nonneg b
  have hc := vkf_int_sq_nonneg c
  refine ⟨Classical.byContradiction fun hne => ?_,
    Classical.byContradiction fun hne => ?_,
    Classical.byContradiction fun hne => ?_⟩
  · have := vkf_int_sq_pos_of_ne hne; omega
  · have := vkf_int_sq_pos_of_ne hne; omega
  · have := vkf_int_sq_pos_of_ne hne; omega

private theorem vkf_cross_pos_of_det {p1 p2 p3 : VkFilletPlaneModel}
    (hdet : vkFillet3PlaneDet p1 p2 p3 ≠ 0) :
    (let (ax, ay, az) := vkFilletPlaneCross p1 p2; 0 < ax * ax + ay * ay + az * az) ∧
    (let (ax, ay, az) := vkFilletPlaneCross p2 p3; 0 < ax * ax + ay * ay + az * az) ∧
    (let (ax, ay, az) := vkFilletPlaneCross p3 p1; 0 < ax * ax + ay * ay + az * az) := by
  unfold vkFillet3PlaneDet at hdet
  unfold vkFilletPlaneCross
  dsimp only
  refine ⟨Classical.byContradiction fun hle => ?_,
    Classical.byContradiction fun hle => ?_,
    Classical.byContradiction fun hle => ?_⟩
  · rcases vkf_sum3_sq_zero hle with ⟨h1, h2, h3⟩; apply hdet; grind
  · rcases vkf_sum3_sq_zero hle with ⟨h1, h2, h3⟩; apply hdet; grind
  · rcases vkf_sum3_sq_zero hle with ⟨h1, h2, h3⟩; apply hdet; grind

/-- **Crown Jewel 3 (`vkFillet_3plane_sphere_g1_tangent`)**:
For any certified 3-plane rolling-ball corner sphere `VkFilletSphereG1CertOk p1 p2 p3 s`:
1. The sphere center `c_sph` lies at exact squared Euclidean distance `r²` from ALL 3 planes `H_i`.
2. All 3 contact points `P_1, P_2, P_3` lie on both `H_i` AND sphere `(c_sph, r)`, with exact
   `G^1` outward normal match `sgn/r • (P_i - c_sph) = n_i / s_i`.
3. For ALL 3 pairwise cylindrical edge fillets `cyl_{12}, cyl_{23}, cyl_{31}` emitted by
   `vkFilletComputePlanePlaneCyl`: each satisfies `VkFilletCylG1CertOk`, its spine passes through
   `c_sph` at `t = (c_sph · a) / ‖a‖²`, and every arc seam point `q` on the sphere perpendicular
   to `a` lies on the cylinder at `L(t) = c_sph` with identical `G^1` outward unit normal. -/
public theorem vkFillet_3plane_sphere_g1_tangent {p1 p2 p3 : VkFilletPlaneModel}
    {s : VkFilletSphereOutModel} (hCert : VkFilletSphereG1CertOk p1 p2 p3 s) :
    let n1 := vkFilletPlaneNormalReal p1
    let n2 := vkFilletPlaneNormalReal p2
    let n3 := vkFilletPlaneNormalReal p3
    let c  := vkFilletSphereCenterReal s
    let P1 := vkFilletSphereContactPtReal s 1
    let P2 := vkFilletSphereContactPtReal s 2
    let P3 := vkFilletSphereContactPtReal s 3
    let r  := vkFilletRealOfInt s.radius
    let sgn := vkFilletRealOfInt s.orient
    let cyl12 := vkFilletComputePlanePlaneCyl p1 p2 s.radius s.orient
    let cyl23 := vkFilletComputePlanePlaneCyl p2 p3 s.radius s.orient
    let cyl31 := vkFilletComputePlanePlaneCyl p3 p1 s.radius s.orient
    (pt3Dot n1 c - vkFilletPlaneDReal p1) * (pt3Dot n1 c - vkFilletPlaneDReal p1) =
      r * r * pt3NormSq n1 ∧
    (pt3Dot n2 c - vkFilletPlaneDReal p2) * (pt3Dot n2 c - vkFilletPlaneDReal p2) =
      r * r * pt3NormSq n2 ∧
    (pt3Dot n3 c - vkFilletPlaneDReal p3) * (pt3Dot n3 c - vkFilletPlaneDReal p3) =
      r * r * pt3NormSq n3 ∧
    pt3Dot n1 P1 = vkFilletPlaneDReal p1 ∧ distSq P1 c = r * r ∧
    pt3Scale (sgn / r) (pt3Sub P1 c) = vkFilletPlaneUnitNormalReal p1 ∧
    pt3Dot n2 P2 = vkFilletPlaneDReal p2 ∧ distSq P2 c = r * r ∧
    pt3Scale (sgn / r) (pt3Sub P2 c) = vkFilletPlaneUnitNormalReal p2 ∧
    pt3Dot n3 P3 = vkFilletPlaneDReal p3 ∧ distSq P3 c = r * r ∧
    pt3Scale (sgn / r) (pt3Sub P3 c) = vkFilletPlaneUnitNormalReal p3 ∧
    (VkFilletCylG1CertOk p1 p2 cyl12 ∧
      let a := vkFilletCylAxisReal cyl12
      let L := vkFilletCylSpineLineReal cyl12 (pt3Dot c a / pt3NormSq a)
      L = c ∧ ∀ q : Pt3Real, distSq q c = r * r → pt3Dot (pt3Sub q c) a = 0 →
        pt3Dot (pt3Sub q L) a = 0 ∧ distSq q L = r * r ∧
        pt3Scale (sgn / r) (pt3Sub q L) = pt3Scale (sgn / r) (pt3Sub q c)) ∧
    (VkFilletCylG1CertOk p2 p3 cyl23 ∧
      let a := vkFilletCylAxisReal cyl23
      let L := vkFilletCylSpineLineReal cyl23 (pt3Dot c a / pt3NormSq a)
      L = c ∧ ∀ q : Pt3Real, distSq q c = r * r → pt3Dot (pt3Sub q c) a = 0 →
        pt3Dot (pt3Sub q L) a = 0 ∧ distSq q L = r * r ∧
        pt3Scale (sgn / r) (pt3Sub q L) = pt3Scale (sgn / r) (pt3Sub q c)) ∧
    (VkFilletCylG1CertOk p3 p1 cyl31 ∧
      let a := vkFilletCylAxisReal cyl31
      let L := vkFilletCylSpineLineReal cyl31 (pt3Dot c a / pt3NormSq a)
      L = c ∧ ∀ q : Pt3Real, distSq q c = r * r → pt3Dot (pt3Sub q c) a = 0 →
        pt3Dot (pt3Sub q L) a = 0 ∧ distSq q L = r * r ∧
        pt3Scale (sgn / r) (pt3Sub q L) = pt3Scale (sgn / r) (pt3Sub q c)) := by
  have hDetOrig : vkFillet3PlaneDet p1 p2 p3 ≠ 0 := hCert.1.2.2.2.2.2
  have hHp1Orig : p1.Valid := hCert.1.1
  have hHp2Orig : p2.Valid := hCert.1.2.1
  have hHp3Orig : p3.Valid := hCert.1.2.2.1
  have hHrOrig : vkFilletValidRadius s.radius := hCert.1.2.2.2.1
  have hCvxOrig : vkFilletValidSign s.orient := hCert.1.2.2.2.2.1
  rcases hCert with ⟨⟨hp1, hp2, hp3, hr, hcvx, hdetNe⟩,
    _, hdenEq, hdetEq, hcxEq, hcyEq, hczEq,
    hp1x, hp1y, hp1z, hp1d, hp2x, hp2y, hp2z, hp2d, hp3x, hp3y, hp3z, hp3d⟩
  rcases hp1 with ⟨_, _, _, _, _, _, h1s1, _, h1sq, _, _⟩
  rcases hp2 with ⟨_, _, _, _, _, _, h2s1, _, h2sq, _, _⟩
  rcases hp3 with ⟨_, _, _, _, _, _, h3s1, _, h3sq, _, _⟩
  unfold vkFilletValidRadius at hr; unfold vkFilletValidSign at hcvx
  unfold vkFillet3PlaneDet at hdetNe
  let rI := s.radius; let cvxI := s.orient
  have h1sqR : vkFilletRealOfInt p1.nx * vkFilletRealOfInt p1.nx +
      vkFilletRealOfInt p1.ny * vkFilletRealOfInt p1.ny +
      vkFilletRealOfInt p1.nz * vkFilletRealOfInt p1.nz =
      vkFilletRealOfInt p1.normS * vkFilletRealOfInt p1.normS := by
    simpa only [vkf_real_add, vkf_real_mul] using congrArg vkFilletRealOfInt h1sq
  have h2sqR : vkFilletRealOfInt p2.nx * vkFilletRealOfInt p2.nx +
      vkFilletRealOfInt p2.ny * vkFilletRealOfInt p2.ny +
      vkFilletRealOfInt p2.nz * vkFilletRealOfInt p2.nz =
      vkFilletRealOfInt p2.normS * vkFilletRealOfInt p2.normS := by
    simpa only [vkf_real_add, vkf_real_mul] using congrArg vkFilletRealOfInt h2sq
  have h3sqR : vkFilletRealOfInt p3.nx * vkFilletRealOfInt p3.nx +
      vkFilletRealOfInt p3.ny * vkFilletRealOfInt p3.ny +
      vkFilletRealOfInt p3.nz * vkFilletRealOfInt p3.nz =
      vkFilletRealOfInt p3.normS * vkFilletRealOfInt p3.normS := by
    simpa only [vkf_real_add, vkf_real_mul] using congrArg vkFilletRealOfInt h3sq
  have hSgnSq : vkFilletRealOfInt cvxI * vkFilletRealOfInt cvxI = (1 : CReal) := by
    dsimp only [cvxI]; rcases hcvx with h1 | h1 <;> rw [h1] <;>
      simp only [vkf_real_neg, vkf_real_one] <;> grind
  have hrNe : vkFilletRealOfInt rI ≠ 0 := vkf_real_ne_zero (by omega)
  have hs1Ne : vkFilletRealOfInt p1.normS ≠ 0 := vkf_real_ne_zero (by omega)
  have hs2Ne : vkFilletRealOfInt p2.normS ≠ 0 := vkf_real_ne_zero (by omega)
  have hs3Ne : vkFilletRealOfInt p3.normS ≠ 0 := vkf_real_ne_zero (by omega)
  dsimp only [vkFilletCompute3PlaneSphere] at hdenEq hdetEq hcxEq hcyEq hczEq
  dsimp only [vkFilletCompute3PlaneSphere] at hp1x hp1y hp1z hp1d hp2x hp2y hp2z hp2d
  dsimp only [vkFilletCompute3PlaneSphere] at hp3x hp3y hp3z hp3d
  let w1xI := p2.ny * p3.nz - p2.nz * p3.ny
  let w1yI := p2.nz * p3.nx - p2.nx * p3.nz
  let w1zI := p2.nx * p3.ny - p2.ny * p3.nx
  let detI := p1.nx * w1xI + p1.ny * w1yI + p1.nz * w1zI
  have hdenPosI : 0 < s.denom := by rw [hdenEq]; split <;> omega
  have hdenNe : vkFilletRealOfInt s.denom ≠ 0 := vkf_real_ne_zero (by omega)
  have hdetNeR : vkFilletRealOfInt detI ≠ 0 := vkf_real_ne_zero hdetNe
  have hRatio : vkFilletRealOfInt s.cx / vkFilletRealOfInt s.denom =
      vkFilletRealOfInt ((p1.d - cvxI * rI * p1.normS) * w1xI +
        (p2.d - cvxI * rI * p2.normS) * (p3.ny * p1.nz - p3.nz * p1.ny) +
        (p3.d - cvxI * rI * p3.normS) * (p1.ny * p2.nz - p1.nz * p2.ny)) /
      vkFilletRealOfInt detI ∧
      vkFilletRealOfInt s.cy / vkFilletRealOfInt s.denom =
      vkFilletRealOfInt ((p1.d - cvxI * rI * p1.normS) * w1yI +
        (p2.d - cvxI * rI * p2.normS) * (p3.nz * p1.nx - p3.nx * p1.nz) +
        (p3.d - cvxI * rI * p3.normS) * (p1.nz * p2.nx - p1.nx * p2.nz)) /
      vkFilletRealOfInt detI ∧
      vkFilletRealOfInt s.cz / vkFilletRealOfInt s.denom =
      vkFilletRealOfInt ((p1.d - cvxI * rI * p1.normS) * w1zI +
        (p2.d - cvxI * rI * p2.normS) * (p3.nx * p1.ny - p3.ny * p1.nx) +
        (p3.d - cvxI * rI * p3.normS) * (p1.nx * p2.ny - p1.ny * p2.nx)) /
      vkFilletRealOfInt detI := by
    rw [hdenEq, hcxEq, hcyEq, hczEq]
    split
    · refine ⟨?_, ?_, ?_⟩ <;> simp only [vkf_real_neg] <;> grind
    · exact ⟨rfl, rfl, rfl⟩
  dsimp only [vkFilletPlaneNormalReal, vkFilletPlaneUnitNormalReal, vkFilletPlaneDReal,
    vkFilletSphereCenterReal, vkFilletSphereContactPtReal, vkFilletPt3OfInt,
    pt3Sub, pt3Scale, pt3Dot, pt3NormSq, distSq]
  have h1mul : (1 : CReal) / vkFilletRealOfInt s.denom * vkFilletRealOfInt s.cx =
      vkFilletRealOfInt s.cx / vkFilletRealOfInt s.denom := by grind
  have h2mul : (1 : CReal) / vkFilletRealOfInt s.denom * vkFilletRealOfInt s.cy =
      vkFilletRealOfInt s.cy / vkFilletRealOfInt s.denom := by grind
  have h3mul : (1 : CReal) / vkFilletRealOfInt s.denom * vkFilletRealOfInt s.cz =
      vkFilletRealOfInt s.cz / vkFilletRealOfInt s.denom := by grind
  have hCr := vkf_cramer3_solve
    (vkFilletRealOfInt p1.nx) (vkFilletRealOfInt p1.ny) (vkFilletRealOfInt p1.nz)
    (vkFilletRealOfInt p2.nx) (vkFilletRealOfInt p2.ny) (vkFilletRealOfInt p2.nz)
    (vkFilletRealOfInt p3.nx) (vkFilletRealOfInt p3.ny) (vkFilletRealOfInt p3.nz)
    (vkFilletRealOfInt p1.d - vkFilletRealOfInt cvxI * vkFilletRealOfInt rI *
      vkFilletRealOfInt p1.normS)
    (vkFilletRealOfInt p2.d - vkFilletRealOfInt cvxI * vkFilletRealOfInt rI *
      vkFilletRealOfInt p2.normS)
    (vkFilletRealOfInt p3.d - vkFilletRealOfInt cvxI * vkFilletRealOfInt rI *
      vkFilletRealOfInt p3.normS)
  have hDetCast : vkFilletRealOfInt detI =
      vkFilletRealOfInt p1.nx * (vkFilletRealOfInt p2.ny * vkFilletRealOfInt p3.nz -
        vkFilletRealOfInt p2.nz * vkFilletRealOfInt p3.ny) +
      vkFilletRealOfInt p1.ny * (vkFilletRealOfInt p2.nz * vkFilletRealOfInt p3.nx -
        vkFilletRealOfInt p2.nx * vkFilletRealOfInt p3.nz) +
      vkFilletRealOfInt p1.nz * (vkFilletRealOfInt p2.nx * vkFilletRealOfInt p3.ny -
        vkFilletRealOfInt p2.ny * vkFilletRealOfInt p3.nx) := by
    dsimp only [detI, w1xI, w1yI, w1zI]; simp only [vkf_real_add, vkf_real_sub, vkf_real_mul]
  have hDivCancel : ∀ (num e dR : CReal), dR ≠ 0 → num = e * dR → num / dR = e := by
    intro num e dR hd hn; rw [hn, CReal.div_eq_mul_inv, CReal.mul_assoc,
      CReal.mul_inv_cancel hd, CReal.mul_one]
  have hN1c : vkFilletRealOfInt p1.nx * (1 / vkFilletRealOfInt s.denom * vkFilletRealOfInt s.cx) +
      vkFilletRealOfInt p1.ny * (1 / vkFilletRealOfInt s.denom * vkFilletRealOfInt s.cy) +
      vkFilletRealOfInt p1.nz * (1 / vkFilletRealOfInt s.denom * vkFilletRealOfInt s.cz) =
      vkFilletRealOfInt p1.d - vkFilletRealOfInt cvxI * vkFilletRealOfInt rI *
        vkFilletRealOfInt p1.normS := by
    rw [h1mul, h2mul, h3mul, hRatio.1, hRatio.2.1, hRatio.2.2]
    have hpull : ∀ (a b c x y z dd : CReal),
        a * (x / dd) + b * (y / dd) + c * (z / dd) = (a * x + b * y + c * z) / dd := by
      intro a b c x y z dd; grind
    rw [hpull]
    apply hDivCancel _ _ _ hdetNeR
    rw [hDetCast]
    simpa only [w1xI, w1yI, w1zI, vkf_real_add, vkf_real_sub, vkf_real_mul] using hCr.1
  have hN2c : vkFilletRealOfInt p2.nx * (1 / vkFilletRealOfInt s.denom * vkFilletRealOfInt s.cx) +
      vkFilletRealOfInt p2.ny * (1 / vkFilletRealOfInt s.denom * vkFilletRealOfInt s.cy) +
      vkFilletRealOfInt p2.nz * (1 / vkFilletRealOfInt s.denom * vkFilletRealOfInt s.cz) =
      vkFilletRealOfInt p2.d - vkFilletRealOfInt cvxI * vkFilletRealOfInt rI *
        vkFilletRealOfInt p2.normS := by
    rw [h1mul, h2mul, h3mul, hRatio.1, hRatio.2.1, hRatio.2.2]
    have hpull : ∀ (a b c x y z dd : CReal),
        a * (x / dd) + b * (y / dd) + c * (z / dd) = (a * x + b * y + c * z) / dd := by
      intro a b c x y z dd; grind
    rw [hpull]
    apply hDivCancel _ _ _ hdetNeR
    rw [hDetCast]
    simpa only [w1xI, w1yI, w1zI, vkf_real_add, vkf_real_sub, vkf_real_mul] using hCr.2.1
  have hN3c : vkFilletRealOfInt p3.nx * (1 / vkFilletRealOfInt s.denom * vkFilletRealOfInt s.cx) +
      vkFilletRealOfInt p3.ny * (1 / vkFilletRealOfInt s.denom * vkFilletRealOfInt s.cy) +
      vkFilletRealOfInt p3.nz * (1 / vkFilletRealOfInt s.denom * vkFilletRealOfInt s.cz) =
      vkFilletRealOfInt p3.d - vkFilletRealOfInt cvxI * vkFilletRealOfInt rI *
        vkFilletRealOfInt p3.normS := by
    rw [h1mul, h2mul, h3mul, hRatio.1, hRatio.2.1, hRatio.2.2]
    have hpull : ∀ (a b c x y z dd : CReal),
        a * (x / dd) + b * (y / dd) + c * (z / dd) = (a * x + b * y + c * z) / dd := by
      intro a b c x y z dd; grind
    rw [hpull]
    apply hDivCancel _ _ _ hdetNeR
    rw [hDetCast]
    simpa only [w1xI, w1yI, w1zI, vkf_real_add, vkf_real_sub, vkf_real_mul] using hCr.2.2
  have hP1x : 1 / vkFilletRealOfInt s.p1Denom * vkFilletRealOfInt s.p1x -
      1 / vkFilletRealOfInt s.denom * vkFilletRealOfInt s.cx =
      (vkFilletRealOfInt cvxI * vkFilletRealOfInt rI / vkFilletRealOfInt p1.normS) *
        vkFilletRealOfInt p1.nx := by
    rw [hp1x, hp1d, ← hcxEq, ← hdenEq]; simp only [vkf_real_add, vkf_real_mul]
    exact vkf_contact_diff hdenNe hs1Ne
  have hP1y : 1 / vkFilletRealOfInt s.p1Denom * vkFilletRealOfInt s.p1y -
      1 / vkFilletRealOfInt s.denom * vkFilletRealOfInt s.cy =
      (vkFilletRealOfInt cvxI * vkFilletRealOfInt rI / vkFilletRealOfInt p1.normS) *
        vkFilletRealOfInt p1.ny := by
    rw [hp1y, hp1d, ← hcyEq, ← hdenEq]; simp only [vkf_real_add, vkf_real_mul]
    exact vkf_contact_diff hdenNe hs1Ne
  have hP1z : 1 / vkFilletRealOfInt s.p1Denom * vkFilletRealOfInt s.p1z -
      1 / vkFilletRealOfInt s.denom * vkFilletRealOfInt s.cz =
      (vkFilletRealOfInt cvxI * vkFilletRealOfInt rI / vkFilletRealOfInt p1.normS) *
        vkFilletRealOfInt p1.nz := by
    rw [hp1z, hp1d, ← hczEq, ← hdenEq]; simp only [vkf_real_add, vkf_real_mul]
    exact vkf_contact_diff hdenNe hs1Ne
  have hP2x : 1 / vkFilletRealOfInt s.p2Denom * vkFilletRealOfInt s.p2x -
      1 / vkFilletRealOfInt s.denom * vkFilletRealOfInt s.cx =
      (vkFilletRealOfInt cvxI * vkFilletRealOfInt rI / vkFilletRealOfInt p2.normS) *
        vkFilletRealOfInt p2.nx := by
    rw [hp2x, hp2d, ← hcxEq, ← hdenEq]; simp only [vkf_real_add, vkf_real_mul]
    exact vkf_contact_diff hdenNe hs2Ne
  have hP2y : 1 / vkFilletRealOfInt s.p2Denom * vkFilletRealOfInt s.p2y -
      1 / vkFilletRealOfInt s.denom * vkFilletRealOfInt s.cy =
      (vkFilletRealOfInt cvxI * vkFilletRealOfInt rI / vkFilletRealOfInt p2.normS) *
        vkFilletRealOfInt p2.ny := by
    rw [hp2y, hp2d, ← hcyEq, ← hdenEq]; simp only [vkf_real_add, vkf_real_mul]
    exact vkf_contact_diff hdenNe hs2Ne
  have hP2z : 1 / vkFilletRealOfInt s.p2Denom * vkFilletRealOfInt s.p2z -
      1 / vkFilletRealOfInt s.denom * vkFilletRealOfInt s.cz =
      (vkFilletRealOfInt cvxI * vkFilletRealOfInt rI / vkFilletRealOfInt p2.normS) *
        vkFilletRealOfInt p2.nz := by
    rw [hp2z, hp2d, ← hczEq, ← hdenEq]; simp only [vkf_real_add, vkf_real_mul]
    exact vkf_contact_diff hdenNe hs2Ne
  have hP3x : 1 / vkFilletRealOfInt s.p3Denom * vkFilletRealOfInt s.p3x -
      1 / vkFilletRealOfInt s.denom * vkFilletRealOfInt s.cx =
      (vkFilletRealOfInt cvxI * vkFilletRealOfInt rI / vkFilletRealOfInt p3.normS) *
        vkFilletRealOfInt p3.nx := by
    rw [hp3x, hp3d, ← hcxEq, ← hdenEq]; simp only [vkf_real_add, vkf_real_mul]
    exact vkf_contact_diff hdenNe hs3Ne
  have hP3y : 1 / vkFilletRealOfInt s.p3Denom * vkFilletRealOfInt s.p3y -
      1 / vkFilletRealOfInt s.denom * vkFilletRealOfInt s.cy =
      (vkFilletRealOfInt cvxI * vkFilletRealOfInt rI / vkFilletRealOfInt p3.normS) *
        vkFilletRealOfInt p3.ny := by
    rw [hp3y, hp3d, ← hcyEq, ← hdenEq]; simp only [vkf_real_add, vkf_real_mul]
    exact vkf_contact_diff hdenNe hs3Ne
  have hP3z : 1 / vkFilletRealOfInt s.p3Denom * vkFilletRealOfInt s.p3z -
      1 / vkFilletRealOfInt s.denom * vkFilletRealOfInt s.cz =
      (vkFilletRealOfInt cvxI * vkFilletRealOfInt rI / vkFilletRealOfInt p3.normS) *
        vkFilletRealOfInt p3.nz := by
    rw [hp3z, hp3d, ← hczEq, ← hdenEq]; simp only [vkf_real_add, vkf_real_mul]
    exact vkf_contact_diff hdenNe hs3Ne
  have hC1 := vkf_sphere_plane_contact h1sqR hSgnSq hrNe hs1Ne hN1c hP1x hP1y hP1z
  have hC2 := vkf_sphere_plane_contact h2sqR hSgnSq hrNe hs2Ne hN2c hP2x hP2y hP2z
  have hC3 := vkf_sphere_plane_contact h3sqR hSgnSq hrNe hs3Ne hN3c hP3x hP3y hP3z
  have hN1c' : pt3Dot (vkFilletPlaneNormalReal p1) (vkFilletSphereCenterReal s) =
      vkFilletPlaneDReal p1 - vkFilletRealOfInt s.orient * vkFilletRealOfInt s.radius *
        vkFilletRealOfInt p1.normS := by
    simpa only [vkFilletPlaneNormalReal, vkFilletSphereCenterReal, vkFilletPlaneDReal,
      vkFilletPt3OfInt, pt3Dot, pt3Scale] using hN1c
  have hN2c' : pt3Dot (vkFilletPlaneNormalReal p2) (vkFilletSphereCenterReal s) =
      vkFilletPlaneDReal p2 - vkFilletRealOfInt s.orient * vkFilletRealOfInt s.radius *
        vkFilletRealOfInt p2.normS := by
    simpa only [vkFilletPlaneNormalReal, vkFilletSphereCenterReal, vkFilletPlaneDReal,
      vkFilletPt3OfInt, pt3Dot, pt3Scale] using hN2c
  have hN3c' : pt3Dot (vkFilletPlaneNormalReal p3) (vkFilletSphereCenterReal s) =
      vkFilletPlaneDReal p3 - vkFilletRealOfInt s.orient * vkFilletRealOfInt s.radius *
        vkFilletRealOfInt p3.normS := by
    simpa only [vkFilletPlaneNormalReal, vkFilletSphereCenterReal, vkFilletPlaneDReal,
      vkFilletPt3OfInt, pt3Dot, pt3Scale] using hN3c
  rcases vkf_cross_pos_of_det hDetOrig with ⟨hCr12, hCr23, hCr31⟩
  have hS12 := vkf_sphere_cyl_seam hHp1Orig hHp2Orig hHrOrig hCvxOrig hCr12 hN1c' hN2c'
  have hS23 := vkf_sphere_cyl_seam hHp2Orig hHp3Orig hHrOrig hCvxOrig hCr23 hN2c' hN3c'
  have hS31 := vkf_sphere_cyl_seam hHp3Orig hHp1Orig hHrOrig hCvxOrig hCr31 hN3c' hN1c'
  exact ⟨hC1.1, hC2.1, hC3.1,
    hC1.2.1, hC1.2.2.1, hC1.2.2.2,
    hC2.2.1, hC2.2.2.1, hC2.2.2.2,
    hC3.2.1, hC3.2.2.1, hC3.2.2.2,
    hS12, hS23, hS31⟩

/-! ## 5. Crown Jewel 4: Exact Watertightness & Euler `χ = 2` by Construction -/

private def vkFilletShellWatertightBool (faces : List VkFilletFaceModel)
    (hes : List VkFilletHeModel) (cnt : VkFilletCountsModel) : Bool :=
  decide (4 ≤ cnt.nVerts ∧ 4 ≤ cnt.nSurfs ∧ 4 ≤ cnt.nFaces ∧ 6 ≤ cnt.nEdges ∧
    cnt.nFaces = faces.length ∧ cnt.nHes = hes.length ∧ cnt.nHes = 2 * cnt.nEdges ∧
    cnt.nHes ≤ vkFilletMaxHes ∧ cnt.nSurfs ≤ vkFilletMaxHes ∧
    cnt.euler = (cnt.nVerts : Int) - (cnt.nEdges : Int) + (cnt.nFaces : Int) ∧
    cnt.euler = 2 ∧ vkFilletFaceSumHes faces = cnt.nHes) &&
  (List.range faces.length).all (fun f =>
    match faces[f]? with
    | none => false
    | some fc =>
      decide (fc.surfId < cnt.nSurfs ∧ 3 ≤ fc.nHes ∧ fc.firstHe < cnt.nHes ∧
        vkFilletHeWalk hes fc.firstHe fc.nHes = fc.firstHe) &&
      (List.range fc.nHes).all (fun k =>
        let cur := vkFilletHeWalk hes fc.firstHe k
        decide (k = 0 ∨ cur ≠ fc.firstHe) &&
        match hes[cur]? with
        | none => false
        | some e => decide (e.face = f))) &&
  (List.range hes.length).all (fun h =>
    match hes[h]? with
    | none => false
    | some e =>
      decide (e.v0 < cnt.nVerts ∧ e.v1 < cnt.nVerts ∧ e.v0 ≠ e.v1 ∧
        e.twin < hes.length ∧ e.twin ≠ h ∧
        e.next < hes.length ∧ e.prev < hes.length ∧
        e.face < cnt.nFaces ∧ e.edgeId < cnt.nEdges ∧ e.flags ≤ 1) &&
      (match hes[e.twin]?, hes[e.next]?, hes[e.prev]? with
       | some te, some ne, some pe =>
         decide (te.twin = h ∧ te.v0 = e.v1 ∧ te.v1 = e.v0 ∧
           te.edgeId = e.edgeId ∧ te.flags = e.flags ∧ te.face ≠ e.face ∧
           ne.prev = h ∧ ne.v0 = e.v1 ∧ ne.face = e.face ∧
           pe.next = h ∧ pe.face = e.face)
       | _, _, _ => false))

private theorem vkFilletShellWatertight_of_bool {faces : List VkFilletFaceModel}
    {hes : List VkFilletHeModel} {cnt : VkFilletCountsModel}
    (hb : vkFilletShellWatertightBool faces hes cnt = true) :
    VkFilletShellWatertight faces hes cnt := by
  unfold vkFilletShellWatertightBool at hb
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range] at hb
  rcases hb with ⟨⟨⟨h1, h2, h3, h4, h5, h6, h7, h8, h8s, h9, h10, hSum⟩, hF⟩, hH⟩
  refine ⟨h1, h2, h3, h4, h5, h6, h7, h8, h8s, h9, h10, hSum, ?_, ?_⟩
  · intro f hf
    have hfi := hF f hf
    rw [List.getElem?_eq_getElem hf] at hfi
    simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range] at hfi
    rcases hfi with ⟨⟨hSid, hN, hFhe, hWalk⟩, hLoop⟩
    refine ⟨hSid, hN, hFhe, hWalk, fun k hk => ?_⟩
    rcases hLoop k hk with ⟨hPrim, hHe⟩
    refine ⟨fun hkPos => hPrim.resolve_left (by omega), ?_⟩
    by_cases hc : vkFilletHeWalk hes (faces[f]'hf).firstHe k < hes.length
    · rw [List.getElem?_eq_getElem hc, decide_eq_true_eq] at hHe
      exact ⟨hc, hHe⟩
    · rw [List.getElem?_eq_none (Nat.le_of_not_lt hc)] at hHe
      dsimp only at hHe; cases hHe
  · intro h hh
    have hhi := hH h hh
    rw [List.getElem?_eq_getElem hh] at hhi
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hhi
    rcases hhi with ⟨⟨hv0, hv1, hne, htw, htwNe, hnx, hpv, hfc, hed, hfl⟩, hTri⟩
    rw [List.getElem?_eq_getElem htw, List.getElem?_eq_getElem hnx,
      List.getElem?_eq_getElem hpv] at hTri
    simp only [decide_eq_true_eq] at hTri
    rcases hTri with ⟨a1, a2, a3, a4, a5, a6, b1, b2, b3, c1, c2⟩
    exact ⟨hv0, hv1, hne, htw, htwNe, hnx, hpv, hfc, hed, hfl,
      ⟨htw, a1, a2, a3, a4, a5, a6⟩, ⟨hnx, b1, b2, b3⟩, ⟨hpv, c1, c2⟩⟩

/-- **Crown Jewel 4 (`vkFillet_rounded_box_watertight_and_euler`)**:
By construction, `brep_vkfillet_produce_rounded_box` produces a watertight 26-face / 96-half-edge
closed genus-0 2-manifold (`V = 24, E = 48, F = 26, χ = 2`). -/
public theorem vkFillet_rounded_box_watertight_and_euler :
    VkFilletShellWatertight vkFilletRboxFaces vkFilletRboxHes vkFilletRboxCounts :=
  vkFilletShellWatertight_of_bool (by decide +kernel)

/-- By construction, the 7-face single-edge filleted box (`mode = 1`) is a watertight closed
genus-0 2-manifold (`V = 10, E = 15, F = 7, χ = 2`). -/
public theorem vkFillet_fbox1_watertight_and_euler :
    VkFilletShellWatertight vkFilletFbox1Faces vkFilletFbox1Hes vkFilletFbox1Counts :=
  vkFilletShellWatertight_of_bool (by decide +kernel)

/-- By construction, the 18-face 4-top-edge + 4-corner-sphere filleted box (`mode = 2`) is a
watertight closed genus-0 2-manifold (`V = 20, E = 36, F = 18, χ = 2`). -/
public theorem vkFillet_fbox4_watertight_and_euler :
    VkFilletShellWatertight vkFilletFbox4Faces vkFilletFbox4Hes vkFilletFbox4Counts :=
  vkFilletShellWatertight_of_bool (by decide +kernel)

/-! ## 6. Crown Jewel 5: Exact `CReal³` Minkowski Sum `∂(BoxSet3 b ⊕ B_r^2)` Identity -/

private theorem vkf_clamp_in_interval {v lo hi : CReal} (hlo : lo ≤ hi) :
    lo ≤ vkFilletClampReal v lo hi ∧ vkFilletClampReal v lo hi ≤ hi := by
  unfold vkFilletClampReal
  by_cases h1 : v ≤ lo
  · simp only [ite_eq_left_of_eq_true _ _ (eq_true h1)]; exact ⟨CReal.le_refl _, hlo⟩
  · simp only [ite_eq_right_of_eq_false _ _ (eq_false h1)]
    by_cases h2 : hi ≤ v
    · simp only [ite_eq_left_of_eq_true _ _ (eq_true h2)]; exact ⟨hlo, CReal.le_refl _⟩
    · simp only [ite_eq_right_of_eq_false _ _ (eq_false h2)]; grind

private theorem vkf_clamp_nearest {v q lo hi : CReal} (hq1 : lo ≤ q) (hq2 : q ≤ hi) :
    (v - vkFilletClampReal v lo hi) * (v - vkFilletClampReal v lo hi) ≤ (v - q) * (v - q) := by
  unfold vkFilletClampReal
  by_cases h1 : v ≤ lo
  · simp only [ite_eq_left_of_eq_true _ _ (eq_true h1)]
    have hdiff : (v - q) * (v - q) - (v - lo) * (v - lo) = (q - lo) * ((lo - v) + (q - v)) := by
      grind
    have hnn := CReal.mul_nonneg (show 0 ≤ q - lo by grind) (show 0 ≤ (lo - v) + (q - v) by grind)
    grind
  · simp only [ite_eq_right_of_eq_false _ _ (eq_false h1)]
    by_cases h2 : hi ≤ v
    · simp only [ite_eq_left_of_eq_true _ _ (eq_true h2)]
      have hdiff : (v - q) * (v - q) - (v - hi) * (v - hi) = (hi - q) * ((v - hi) + (v - q)) := by
        grind
      have hnn := CReal.mul_nonneg (show 0 ≤ hi - q by grind) (show 0 ≤ (v - hi) + (v - q) by grind)
      grind
    · simp only [ite_eq_right_of_eq_false _ _ (eq_false h2)]
      have := CReal.sq_nonneg (v - q); grind

private theorem vkf_clamp_resid_lipschitz (a b lo hi : CReal) (hlo : lo ≤ hi) :
    ((a - vkFilletClampReal a lo hi) - (b - vkFilletClampReal b lo hi)) *
    ((a - vkFilletClampReal a lo hi) - (b - vkFilletClampReal b lo hi)) ≤ (a - b) * (a - b) := by
  have h1d : ∀ x y : CReal, (0 ≤ x - y ∧ x - y ≤ a - b) ∨ (a - b ≤ x - y ∧ x - y ≤ 0) →
      (x - y) * (x - y) ≤ (a - b) * (a - b) := by
    intro x y h
    rcases h with ⟨h0, hle⟩ | ⟨hle, h0⟩
    · have hnn := CReal.mul_nonneg (show 0 ≤ (a - b) - (x - y) by grind)
        (show 0 ≤ (a - b) + (x - y) by grind)
      grind
    · have hnn := CReal.mul_nonneg (show 0 ≤ (x - y) - (a - b) by grind)
        (show 0 ≤ -((a - b) + (x - y)) by grind)
      grind
  apply h1d
  unfold vkFilletClampReal
  by_cases ha1 : a ≤ lo <;> by_cases ha2 : hi ≤ a <;>
  by_cases hb1 : b ≤ lo <;> by_cases hb2 : hi ≤ b <;>
  simp only [ha1, ha2, hb1, hb2, ↓reduceIte] <;>
  (rcases CReal.le_total a b with hab | hba
   · right; grind
   · left; grind)

/-- Exact nearest-point characterization of `MinkDilateSet3 (BoxSet3 b.toBox3Rat) r` in `CReal³`. -/
public theorem vkFillet_minkDilate_box_iff_nearest {b : VkFilletBoxModel} (hb : b.Valid)
    (p : Pt3Real) :
    MinkDilateSet3 (BoxSet3 b.toBox3Rat) (vkFilletRealOfInt b.r) p ↔
      distSq p (vkFilletBoxNearestReal b p) ≤
        vkFilletRealOfInt b.r * vkFilletRealOfInt b.r := by
  rcases hb with ⟨_, _, _, _, _, _, hx, hy, hz, _, _, _⟩
  have hxR : vkFilletRealOfInt b.x0 ≤ vkFilletRealOfInt b.x1 := (vkf_real_le_iff _ _).mpr (by omega)
  have hyR : vkFilletRealOfInt b.y0 ≤ vkFilletRealOfInt b.y1 := (vkf_real_le_iff _ _).mpr (by omega)
  have hzR : vkFilletRealOfInt b.z0 ≤ vkFilletRealOfInt b.z1 := (vkf_real_le_iff _ _).mpr (by omega)
  constructor
  · rintro ⟨q, hq, hd⟩
    rcases hq with ⟨hqx1, hqx2, hqy1, hqy2, hqz1, hqz2⟩
    dsimp only [VkFilletBoxModel.toBox3Rat] at hqx1 hqx2 hqy1 hqy2 hqz1 hqz2
    have h1 := vkf_clamp_nearest (v := p.1) hqx1 hqx2
    have h2 := vkf_clamp_nearest (v := p.2.1) hqy1 hqy2
    have h3 := vkf_clamp_nearest (v := p.2.2) hqz1 hqz2
    have hsum : distSq p (vkFilletBoxNearestReal b p) ≤ distSq p q := by
      unfold distSq vkFilletBoxNearestReal vkFilletRealOfInt
      exact CReal.le_trans
        (CReal.add_le_add_right _ (CReal.le_trans (CReal.add_le_add_right _ h1)
          (CReal.add_le_add_left _ h2)))
        (CReal.add_le_add_left _ h3)
    exact CReal.le_trans hsum hd
  · intro hd
    refine ⟨vkFilletBoxNearestReal b p, ?_, hd⟩
    have cx := vkf_clamp_in_interval (v := p.1) hxR
    have cy := vkf_clamp_in_interval (v := p.2.1) hyR
    have cz := vkf_clamp_in_interval (v := p.2.2) hzR
    exact ⟨cx.1, cx.2, cy.1, cy.2, cz.1, cz.2⟩

private theorem vkf_distSq_nonneg (p q : Pt3Real) : (0 : CReal) ≤ distSq p q := by
  unfold distSq
  have := CReal.sq_nonneg (p.1 - q.1); have := CReal.sq_nonneg (p.2.1 - q.2.1)
  have := CReal.sq_nonneg (p.2.2 - q.2.2); grind

private theorem vkf_ball_self {p : Pt3Real} {r : CReal} (hr : (0 : CReal) < r) : Ball p r p := by
  unfold Ball distSq
  have := vkf_mul_pos hr hr; grind

private theorem vkf_normSq_add_bound (a b lam : CReal) (hlam : (0 : CReal) < lam) :
    (a + b) * (a + b) ≤ (1 + lam) * (a * a) + (1 + 1 / lam) * (b * b) := by
  have hinv : (0 : CReal) < lam⁻¹ := (Lean.Grind.Field.IsOrdered.inv_pos_iff (a := lam)).mpr hlam
  have hnn := CReal.mul_nonneg (CReal.sq_nonneg (lam * a - b)) hinv.1
  have hcan := CReal.mul_inv_cancel hlam.2.symm
  have hid : (1 + lam) * (a * a) + (1 + 1 / lam) * (b * b) - (a + b) * (a + b) =
      (lam * a - b) * (lam * a - b) * lam⁻¹ := by
    rw [CReal.div_eq_mul_inv, CReal.one_mul]
    calc (1 + lam) * (a * a) + (1 + lam⁻¹) * (b * b) - (a + b) * (a + b)
        = (lam * lam⁻¹) * (lam * (a * a)) - (2 : CReal) * (lam * lam⁻¹) * (a * b) +
            (b * b) * lam⁻¹ := by rw [hcan]; grind
      _ = (lam * a - b) * (lam * a - b) * lam⁻¹ := by grind
  grind

private theorem vkf_open_sublevel {b : VkFilletBoxModel} (hb : b.Valid)
    {p : Pt3Real} {r : CReal} (hr : (0 : CReal) < r)
    (hlt : distSq p (vkFilletBoxNearestReal b p) < r * r) :
    ∃ δ : CReal, (0 : CReal) < δ ∧
      ∀ q : Pt3Real, Ball p δ q → distSq q (vkFilletBoxNearestReal b q) < r * r := by
  rcases hb with ⟨_, _, _, _, _, _, hx, hy, hz, _, _, _⟩
  have hxR : vkFilletRealOfInt b.x0 ≤ vkFilletRealOfInt b.x1 := (vkf_real_le_iff _ _).mpr (by omega)
  have hyR : vkFilletRealOfInt b.y0 ≤ vkFilletRealOfInt b.y1 := (vkf_real_le_iff _ _).mpr (by omega)
  have hzR : vkFilletRealOfInt b.z0 ≤ vkFilletRealOfInt b.z1 := (vkf_real_le_iff _ _).mpr (by omega)
  let d := distSq p (vkFilletBoxNearestReal b p)
  have hdnn : (0 : CReal) ≤ d := vkf_distSq_nonneg _ _
  let gap := r * r - d
  have hgap : (0 : CReal) < gap := by dsimp [gap]; grind
  let lam := gap / ((2 : CReal) * (r * r))
  have h2r2 : (0 : CReal) < (2 : CReal) * (r * r) :=
    vkf_mul_pos ((vkf_ofRat_lt_iff 0 2).mpr (by decide)) (vkf_mul_pos hr hr)
  have hlam : (0 : CReal) < lam := vkf_div_pos hgap h2r2
  let c2 := 1 + 1 / lam
  have hc2 : (0 : CReal) < c2 := by
    have := vkf_div_pos vkf_zero_lt_one hlam; dsimp [c2]; grind
  let K := (gap / (2 : CReal)) / c2
  have hK : (0 : CReal) < K :=
    vkf_div_pos (vkf_div_pos hgap ((vkf_ofRat_lt_iff 0 2).mpr (by decide))) hc2
  obtain ⟨δ, hδpos, hδsq⟩ : ∃ δ : CReal, (0 : CReal) < δ ∧ δ * δ ≤ K := by
    rcases CReal.le_total K 1 with hK1 | h1K
    · refine ⟨K, hK, ?_⟩
      have := CReal.mul_le_mul_of_nonneg_right hK1 hK.1; rwa [CReal.one_mul] at this
    · exact ⟨1, vkf_zero_lt_one, by rwa [CReal.one_mul]⟩
  refine ⟨δ, hδpos, fun q hq => ?_⟩
  unfold Ball at hq
  have hlip1 := vkf_clamp_resid_lipschitz q.1 p.1 _ _ hxR
  have hlip2 := vkf_clamp_resid_lipschitz q.2.1 p.2.1 _ _ hyR
  have hlip3 := vkf_clamp_resid_lipschitz q.2.2 p.2.2 _ _ hzR
  let up1 := p.1 - (vkFilletBoxNearestReal b p).1
  let up2 := p.2.1 - (vkFilletBoxNearestReal b p).2.1
  let up3 := p.2.2 - (vkFilletBoxNearestReal b p).2.2
  let uq1 := q.1 - (vkFilletBoxNearestReal b q).1
  let uq2 := q.2.1 - (vkFilletBoxNearestReal b q).2.1
  let uq3 := q.2.2 - (vkFilletBoxNearestReal b q).2.2
  have hw1 := vkf_normSq_add_bound up1 (uq1 - up1) lam hlam
  have hw2 := vkf_normSq_add_bound up2 (uq2 - up2) lam hlam
  have hw3 := vkf_normSq_add_bound up3 (uq3 - up3) lam hlam
  have hsum : distSq q (vkFilletBoxNearestReal b q) ≤
      (1 + lam) * d + c2 * distSq p q := by
    have hq_le : (uq1 - up1) * (uq1 - up1) + (uq2 - up2) * (uq2 - up2) +
        (uq3 - up3) * (uq3 - up3) ≤ distSq p q := by
      dsimp only [up1, up2, up3, uq1, uq2, uq3, distSq, vkFilletBoxNearestReal] at *
      grind
    have hmul := CReal.mul_le_mul_of_nonneg_left hq_le hc2.1
    dsimp only [d, c2, up1, up2, up3, uq1, uq2, uq3, distSq] at hw1 hw2 hw3 hmul ⊢
    grind
  have hld : lam * d ≤ gap / (2 : CReal) := by
    have h1 := CReal.mul_le_mul_of_nonneg_left hlt.1 hlam.1
    have h2 : lam * (r * r) = gap / (2 : CReal) := by
      dsimp only [lam]; have := CReal.mul_inv_cancel h2r2.2.symm; grind
    grind
  have hc2q : c2 * distSq p q < gap / (2 : CReal) := by
    have h1 := vkf_mul_lt_left (show distSq p q < K by grind) hc2
    have h2 : c2 * K = gap / (2 : CReal) := by
      dsimp only [K]; have := CReal.mul_inv_cancel hc2.2.symm; grind
    grind
  dsimp only [gap] at hld hc2q; grind

private theorem vkf_open_suplevel {b : VkFilletBoxModel} (hb : b.Valid)
    {p : Pt3Real} {r : CReal} (hr : (0 : CReal) < r)
    (hgt : r * r < distSq p (vkFilletBoxNearestReal b p)) :
    ∃ δ : CReal, (0 : CReal) < δ ∧
      ∀ q : Pt3Real, Ball p δ q → r * r < distSq q (vkFilletBoxNearestReal b q) := by
  rcases hb with ⟨_, _, _, _, _, _, hx, hy, hz, _, _, _⟩
  have hxR : vkFilletRealOfInt b.x0 ≤ vkFilletRealOfInt b.x1 := (vkf_real_le_iff _ _).mpr (by omega)
  have hyR : vkFilletRealOfInt b.y0 ≤ vkFilletRealOfInt b.y1 := (vkf_real_le_iff _ _).mpr (by omega)
  have hzR : vkFilletRealOfInt b.z0 ≤ vkFilletRealOfInt b.z1 := (vkf_real_le_iff _ _).mpr (by omega)
  let d := distSq p (vkFilletBoxNearestReal b p)
  have hgap : (0 : CReal) < d - r * r := by dsimp [d]; grind
  let lam := (d - r * r) / ((2 : CReal) * (r * r))
  have h2r2 : (0 : CReal) < (2 : CReal) * (r * r) :=
    vkf_mul_pos ((vkf_ofRat_lt_iff 0 2).mpr (by decide)) (vkf_mul_pos hr hr)
  have hlam : (0 : CReal) < lam := vkf_div_pos hgap h2r2
  let c2 := 1 + 1 / lam
  have hc2 : (0 : CReal) < c2 := by
    have := vkf_div_pos vkf_zero_lt_one hlam; dsimp [c2]; grind
  let K := ((d - r * r) / (2 : CReal)) / c2
  have hK : (0 : CReal) < K :=
    vkf_div_pos (vkf_div_pos hgap ((vkf_ofRat_lt_iff 0 2).mpr (by decide))) hc2
  obtain ⟨δ, hδpos, hδsq⟩ : ∃ δ : CReal, (0 : CReal) < δ ∧ δ * δ ≤ K := by
    rcases CReal.le_total K 1 with hK1 | h1K
    · refine ⟨K, hK, ?_⟩
      have := CReal.mul_le_mul_of_nonneg_right hK1 hK.1; rwa [CReal.one_mul] at this
    · exact ⟨1, vkf_zero_lt_one, by rwa [CReal.one_mul]⟩
  refine ⟨δ, hδpos, fun q hq => ?_⟩
  unfold Ball at hq
  have hlip1 := vkf_clamp_resid_lipschitz p.1 q.1 _ _ hxR
  have hlip2 := vkf_clamp_resid_lipschitz p.2.1 q.2.1 _ _ hyR
  have hlip3 := vkf_clamp_resid_lipschitz p.2.2 q.2.2 _ _ hzR
  let up1 := p.1 - (vkFilletBoxNearestReal b p).1
  let up2 := p.2.1 - (vkFilletBoxNearestReal b p).2.1
  let up3 := p.2.2 - (vkFilletBoxNearestReal b p).2.2
  let uq1 := q.1 - (vkFilletBoxNearestReal b q).1
  let uq2 := q.2.1 - (vkFilletBoxNearestReal b q).2.1
  let uq3 := q.2.2 - (vkFilletBoxNearestReal b q).2.2
  have hw1 := vkf_normSq_add_bound uq1 (up1 - uq1) lam hlam
  have hw2 := vkf_normSq_add_bound uq2 (up2 - uq2) lam hlam
  have hw3 := vkf_normSq_add_bound uq3 (up3 - uq3) lam hlam
  have hsum : d ≤ (1 + lam) * distSq q (vkFilletBoxNearestReal b q) + c2 * distSq p q := by
    have hq_le : (up1 - uq1) * (up1 - uq1) + (up2 - uq2) * (up2 - uq2) +
        (up3 - uq3) * (up3 - uq3) ≤ distSq p q := by
      dsimp only [up1, up2, up3, uq1, uq2, uq3, distSq, vkFilletBoxNearestReal] at *
      grind
    have hmul := CReal.mul_le_mul_of_nonneg_left hq_le hc2.1
    dsimp only [d, c2, up1, up2, up3, uq1, uq2, uq3, distSq] at hw1 hw2 hw3 hmul ⊢
    grind
  have hc2q : c2 * distSq p q < (d - r * r) / (2 : CReal) := by
    have h1 := vkf_mul_lt_left (show distSq p q < K by grind) hc2
    have h2 : c2 * K = (d - r * r) / (2 : CReal) := by
      dsimp only [K]; have := CReal.mul_inv_cancel hc2.2.symm; grind
    grind
  have hlr : lam * (r * r) = (d - r * r) / (2 : CReal) := by
    dsimp only [lam]; have := CReal.mul_inv_cancel h2r2.2.symm; grind
  apply Classical.byContradiction; intro hnot
  have hle : distSq q (vkFilletBoxNearestReal b q) ≤ r * r := by grind
  have hmul := CReal.mul_le_mul_of_nonneg_left hle (show 0 ≤ 1 + lam by grind)
  grind

private theorem vkf_clamp_outward_push {v lo hi t : CReal} (_hlo : lo ≤ hi) (ht : (0 : CReal) < t) :
    vkFilletClampReal (v + t * (v - vkFilletClampReal v lo hi)) lo hi =
      vkFilletClampReal v lo hi := by
  unfold vkFilletClampReal
  by_cases h1 : v ≤ lo
  · rw [ite_eq_left_of_eq_true _ _ (eq_true h1)]
    have hle : v + t * (v - lo) ≤ lo := by
      have := CReal.mul_nonneg ht.1 (show 0 ≤ lo - v by grind); grind
    rw [ite_eq_left_of_eq_true _ _ (eq_true hle)]
  · rw [ite_eq_right_of_eq_false _ _ (eq_false h1)]
    by_cases h2 : hi ≤ v
    · rw [ite_eq_left_of_eq_true _ _ (eq_true h2)]
      have hge : hi ≤ v + t * (v - hi) := by
        have := CReal.mul_nonneg ht.1 (show 0 ≤ v - hi by grind); grind
      have hvge : v ≤ v + t * (v - hi) := by
        have := CReal.mul_nonneg ht.1 (show 0 ≤ v - hi by grind); grind
      have hnot1 : ¬ (v + t * (v - hi) ≤ lo) := by grind
      rw [ite_eq_right_of_eq_false _ _ (eq_false hnot1), ite_eq_left_of_eq_true _ _ (eq_true hge)]
    · rw [ite_eq_right_of_eq_false _ _ (eq_false h2)]
      have h0 : v + t * (v - v) = v := by grind
      rw [h0,
        ite_eq_right_of_eq_false _ _ (eq_false h1), ite_eq_right_of_eq_false _ _ (eq_false h2)]

/-- Exact topological boundary characterization of `BoxSet3 b ⊕ B_r^2` in `CReal³`. -/
public theorem vkFillet_minkDilate_box_boundary_iff {b : VkFilletBoxModel} (hb : b.Valid)
    (p : Pt3Real) :
    Boundary3 (MinkDilateSet3 (BoxSet3 b.toBox3Rat) (vkFilletRealOfInt b.r)) p ↔
      distSq p (vkFilletBoxNearestReal b p) =
        vkFilletRealOfInt b.r * vkFilletRealOfInt b.r := by
  have hr : (0 : CReal) < vkFilletRealOfInt b.r := vkf_real_pos (by exact hb.2.2.2.2.2.2.2.2.2.1.1)
  have hxR : vkFilletRealOfInt b.x0 ≤ vkFilletRealOfInt b.x1 :=
    (vkf_real_le_iff _ _).mpr (by have := hb.2.2.2.2.2.2.1; omega)
  have hyR : vkFilletRealOfInt b.y0 ≤ vkFilletRealOfInt b.y1 :=
    (vkf_real_le_iff _ _).mpr (by have := hb.2.2.2.2.2.2.2.1; omega)
  have hzR : vkFilletRealOfInt b.z0 ≤ vkFilletRealOfInt b.z1 :=
    (vkf_real_le_iff _ _).mpr (by have := hb.2.2.2.2.2.2.2.2.1; omega)
  let r := vkFilletRealOfInt b.r
  let D := MinkDilateSet3 (BoxSet3 b.toBox3Rat) r
  constructor
  · rintro ⟨hclIn, hclOut⟩
    apply Classical.byContradiction; intro hne
    rcases CReal.le_total (distSq p (vkFilletBoxNearestReal b p)) (r * r) with hle | hge
    · have hlt : distSq p (vkFilletBoxNearestReal b p) < r * r := ⟨hle, hne⟩
      obtain ⟨δ, hδ, hsub⟩ := vkf_open_sublevel hb hr hlt
      obtain ⟨q, hq, hnDq⟩ := hclOut δ hδ
      exact hnDq ((vkFillet_minkDilate_box_iff_nearest hb q).mpr (hsub q hq).1)
    · have hgt : r * r < distSq p (vkFilletBoxNearestReal b p) := ⟨hge, fun h => hne h.symm⟩
      obtain ⟨δ, hδ, hsup⟩ := vkf_open_suplevel hb hr hgt
      obtain ⟨q, hq, hDq⟩ := hclIn δ hδ
      have hle := (vkFillet_minkDilate_box_iff_nearest hb q).mp hDq
      have hgtq := hsup q hq; grind
  · intro heq
    constructor
    · intro ε hε
      exact ⟨p, vkf_ball_self hε,
        (vkFillet_minkDilate_box_iff_nearest hb p).mpr (heq ▸ CReal.le_refl _)⟩
    · intro ε hε
      let t := ε / ((2 : CReal) * r)
      have h2r : (0 : CReal) < (2 : CReal) * r :=
        vkf_mul_pos ((vkf_ofRat_lt_iff 0 2).mpr (by decide)) hr
      have ht : (0 : CReal) < t := vkf_div_pos hε h2r
      let n0 := vkFilletBoxNearestReal b p
      let q : Pt3Real := (p.1 + t * (p.1 - n0.1), p.2.1 + t * (p.2.1 - n0.2.1),
        p.2.2 + t * (p.2.2 - n0.2.2))
      refine ⟨q, ?_, ?_⟩
      · unfold Ball distSq
        have hd : (p.1 - q.1) * (p.1 - q.1) + (p.2.1 - q.2.1) * (p.2.1 - q.2.1) +
            (p.2.2 - q.2.2) * (p.2.2 - q.2.2) = t * t * distSq p n0 := by
          dsimp only [q, distSq]; grind
        rw [hd, heq]
        have htr : t * r = ε / (2 : CReal) := by
          dsimp only [t]; have := CReal.mul_inv_cancel h2r.2.symm; grind
        have h4 : (t * r) * (t * r) = ε * ε / (4 : CReal) := by rw [htr]; grind
        have he2 : (0 : CReal) < ε * ε := vkf_mul_pos hε hε
        have : t * t * (r * r) = (t * r) * (t * r) := by grind
        rw [this, h4]; grind
      · intro hDq
        have hle := (vkFillet_minkDilate_box_iff_nearest hb q).mp hDq
        have hnq : vkFilletBoxNearestReal b q = n0 := by
          apply vkf_pt3_ext <;> dsimp only [vkFilletBoxNearestReal, q, n0]
          · exact vkf_clamp_outward_push hxR ht
          · exact vkf_clamp_outward_push hyR ht
          · exact vkf_clamp_outward_push hzR ht
        rw [hnq] at hle
        have hdq : distSq q n0 = (1 + t) * (1 + t) * distSq p n0 := by
          dsimp only [q, distSq]; grind
        rw [hdq, heq] at hle
        have hr2 : (0 : CReal) < r * r := vkf_mul_pos hr hr
        have hgt1 : (1 : CReal) < (1 + t) * (1 + t) := by
          have := vkf_mul_pos ht ht; grind
        have := vkf_mul_lt_right hgt1 hr2; grind

/-- **Exact SDF Sign Soundness (`vkFillet_rounded_box_sdf_sign_set3`)**:
`vkFilletEvalRoundedBoxSdfSign b px py pz` classifies any integer query point `(px, py, pz)`
into exact `Interior3` (`-1`), `Boundary3` (`0`), or exterior (`+1`) of `BoxSet3 b ⊕ B_r^2`. -/
public theorem vkFillet_rounded_box_sdf_sign_set3 {b : VkFilletBoxModel} (hb : b.Valid)
    (px py pz : Int) :
    let p := vkFilletPt3OfInt px py pz
    let D := MinkDilateSet3 (BoxSet3 b.toBox3Rat) (vkFilletRealOfInt b.r)
    let s := vkFilletEvalRoundedBoxSdfSign b px py pz
    (s = -1 ↔ Interior3 D p) ∧
    (s = 0  ↔ Boundary3 D p) ∧
    (s = 1  ↔ ¬ D p) := by
  have hr : (0 : CReal) < vkFilletRealOfInt b.r := vkf_real_pos (by exact hb.2.2.2.2.2.2.2.2.2.1.1)
  have hClampEq : ∀ (v lo hi : Int), lo ≤ hi →
      vkFilletRealOfInt (vkFilletClampInt v lo hi) =
        vkFilletClampReal (vkFilletRealOfInt v) (vkFilletRealOfInt lo) (vkFilletRealOfInt hi) := by
    intro v lo hi hlo; unfold vkFilletClampInt vkFilletClampReal
    split
    · rename_i h1
      have h1r : vkFilletRealOfInt v ≤ vkFilletRealOfInt lo := (vkf_real_le_iff _ _).mpr (by omega)
      split
      · rfl
      · exact absurd h1r ‹_›
    · rename_i h1
      split
      · rename_i h2
        split
        · rename_i h1r; rw [vkf_real_le_iff] at h1r; omega
        · split
          · rfl
          · rename_i h2r; exact absurd ((vkf_real_le_iff _ _).mpr (by omega)) h2r
      · rename_i h2
        split
        · rename_i h1r; rw [vkf_real_le_iff] at h1r; exact congrArg vkFilletRealOfInt (by omega)
        · split
          · rename_i h2r; rw [vkf_real_le_iff] at h2r; exact congrArg vkFilletRealOfInt (by omega)
          · rfl
  have hxLe : b.x0 ≤ b.x1 := by have := hb.2.2.2.2.2.2.1; omega
  have hyLe : b.y0 ≤ b.y1 := by have := hb.2.2.2.2.2.2.2.1; omega
  have hzLe : b.z0 ≤ b.z1 := by have := hb.2.2.2.2.2.2.2.2.1; omega
  have hDistEq : distSq (vkFilletPt3OfInt px py pz)
      (vkFilletBoxNearestReal b (vkFilletPt3OfInt px py pz)) =
      vkFilletRealOfInt
        ((px - vkFilletClampInt px b.x0 b.x1) * (px - vkFilletClampInt px b.x0 b.x1) +
         (py - vkFilletClampInt py b.y0 b.y1) * (py - vkFilletClampInt py b.y0 b.y1) +
         (pz - vkFilletClampInt pz b.z0 b.z1) * (pz - vkFilletClampInt pz b.z0 b.z1)) := by
    unfold distSq vkFilletBoxNearestReal vkFilletPt3OfInt
    simp only [vkf_real_add, vkf_real_sub, vkf_real_mul,
      hClampEq px b.x0 b.x1 hxLe, hClampEq py b.y0 b.y1 hyLe, hClampEq pz b.z0 b.z1 hzLe]
  let d2I := (px - vkFilletClampInt px b.x0 b.x1) * (px - vkFilletClampInt px b.x0 b.x1) +
    (py - vkFilletClampInt py b.y0 b.y1) * (py - vkFilletClampInt py b.y0 b.y1) +
    (pz - vkFilletClampInt pz b.z0 b.z1) * (pz - vkFilletClampInt pz b.z0 b.z1)
  let r2I := b.r * b.r
  have hD_iff := vkFillet_minkDilate_box_iff_nearest hb (vkFilletPt3OfInt px py pz)
  have hB_iff := vkFillet_minkDilate_box_boundary_iff hb (vkFilletPt3OfInt px py pz)
  have hInt_iff : Interior3 (MinkDilateSet3 (BoxSet3 b.toBox3Rat) (vkFilletRealOfInt b.r))
      (vkFilletPt3OfInt px py pz) ↔ d2I < r2I := by
    constructor
    · rintro ⟨δ, hδ, hball⟩
      have hIn := (vkFillet_minkDilate_box_iff_nearest hb _).mp (hball _ (vkf_ball_self hδ))
      rw [hDistEq, ← vkf_real_mul, vkf_real_le_iff] at hIn
      apply Classical.byContradiction; intro hnot
      have heq : d2I = r2I := by omega
      have hBnd : Boundary3 (MinkDilateSet3 (BoxSet3 b.toBox3Rat) (vkFilletRealOfInt b.r))
          (vkFilletPt3OfInt px py pz) :=
        hB_iff.mpr (by rw [hDistEq, ← vkf_real_mul]; exact congrArg vkFilletRealOfInt heq)
      obtain ⟨q, hq, hnD⟩ := hBnd.2 δ hδ
      exact hnD (hball q hq)
    · intro hlt
      have hltR : distSq (vkFilletPt3OfInt px py pz)
          (vkFilletBoxNearestReal b (vkFilletPt3OfInt px py pz)) <
          vkFilletRealOfInt b.r * vkFilletRealOfInt b.r := by
        rw [hDistEq, ← vkf_real_mul, vkf_real_lt_iff]; exact hlt
      obtain ⟨δ, hδ, hsub⟩ := vkf_open_sublevel hb hr hltR
      exact ⟨δ, hδ, fun q hq => (vkFillet_minkDilate_box_iff_nearest hb q).mpr (hsub q hq).1⟩
  dsimp only [vkFilletEvalRoundedBoxSdfSign]
  rw [hInt_iff, hB_iff, hD_iff, hDistEq, ← vkf_real_mul, vkf_real_le_iff]
  have hEqR : vkFilletRealOfInt d2I = vkFilletRealOfInt r2I ↔ d2I = r2I :=
    ⟨fun h => Rat.intCast_inj.mp (CReal.ofRat_inj.mp h), fun h => congrArg vkFilletRealOfInt h⟩
  change ((if d2I < r2I then -1 else if (d2I == r2I) = true then 0 else 1) = -1 ↔ d2I < r2I) ∧
    ((if d2I < r2I then -1 else if (d2I == r2I) = true then 0 else 1) = 0 ↔
      vkFilletRealOfInt d2I = vkFilletRealOfInt r2I) ∧
    ((if d2I < r2I then -1 else if (d2I == r2I) = true then 0 else 1) = 1 ↔ ¬ d2I ≤ r2I)
  rw [hEqR]
  by_cases h1 : d2I < r2I
  · rw [ite_eq_left_of_eq_true _ _ (eq_true h1)]; refine ⟨⟨fun _ => h1, fun _ => rfl⟩,
      ⟨fun h => absurd h (by decide), fun h => by omega⟩,
      ⟨fun h => absurd h (by decide), fun h => by omega⟩⟩
  · by_cases h2 : d2I = r2I
    · have hb2 : (d2I == r2I) = true := beq_iff_eq.mpr h2
      rw [ite_eq_right_of_eq_false _ _ (eq_false h1), ite_eq_left_of_eq_true _ _ (eq_true hb2)]
      refine ⟨⟨fun h => absurd h (by decide), fun h => absurd h h1⟩,
        ⟨fun _ => h2, fun _ => rfl⟩,
        ⟨fun h => absurd h (by decide), fun h => by omega⟩⟩
    · have hb2 : (d2I == r2I) = false := beq_false_of_ne h2
      rw [ite_eq_right_of_eq_false _ _ (eq_false h1),
        ite_eq_right_of_eq_false _ _ (eq_false (by rw [hb2]; decide))]
      refine ⟨⟨fun h => absurd h (by decide), fun h => absurd h h1⟩,
        ⟨fun h => absurd h (by decide), fun h => absurd h h2⟩,
        ⟨fun _ => by omega, fun _ => rfl⟩⟩

private theorem vkf_rbox_patch_iff_distSq {b : VkFilletBoxModel} (hb : b.Valid) (p : Pt3Real) :
    vkFilletRboxBoundarySet3 b p ↔
      distSq p (vkFilletBoxNearestReal b p) =
        vkFilletRealOfInt b.r * vkFilletRealOfInt b.r := by
  have hx : vkFilletRealOfInt b.x0 < vkFilletRealOfInt b.x1 :=
    (vkf_real_lt_iff _ _).mpr hb.2.2.2.2.2.2.1
  have hy : vkFilletRealOfInt b.y0 < vkFilletRealOfInt b.y1 :=
    (vkf_real_lt_iff _ _).mpr hb.2.2.2.2.2.2.2.1
  have hz : vkFilletRealOfInt b.z0 < vkFilletRealOfInt b.z1 :=
    (vkf_real_lt_iff _ _).mpr hb.2.2.2.2.2.2.2.2.1
  have hr : (0 : CReal) < vkFilletRealOfInt b.r := vkf_real_pos hb.2.2.2.2.2.2.2.2.2.1.1
  have hr2 : (0 : CReal) < vkFilletRealOfInt b.r * vkFilletRealOfInt b.r := vkf_mul_pos hr hr
  have hClLe : ∀ {v lo hi : CReal}, v ≤ lo → vkFilletClampReal v lo hi = lo := by
    intro v lo hi h; unfold vkFilletClampReal; rw [ite_eq_left_of_eq_true _ _ (eq_true h)]
  have hClGe : ∀ {v lo hi : CReal}, lo < hi → hi ≤ v → vkFilletClampReal v lo hi = hi := by
    intro v lo hi hlt hge; unfold vkFilletClampReal
    rw [ite_eq_right_of_eq_false _ _ (eq_false (by grind : ¬ v ≤ lo)),
      ite_eq_left_of_eq_true _ _ (eq_true hge)]
  have hClIn : ∀ {v lo hi : CReal}, lo ≤ v → v ≤ hi → vkFilletClampReal v lo hi = v := by
    intro v lo hi h1 h2; unfold vkFilletClampReal
    by_cases ha : v ≤ lo
    · rw [ite_eq_left_of_eq_true _ _ (eq_true ha)]; grind
    · rw [ite_eq_right_of_eq_false _ _ (eq_false ha)]
      by_cases hb' : hi ≤ v
      · rw [ite_eq_left_of_eq_true _ _ (eq_true hb')]; grind
      · rw [ite_eq_right_of_eq_false _ _ (eq_false hb')]
  constructor
  · rintro ⟨f, hf, hpf⟩
    unfold vkFilletRboxFacePatchSet3 at hpf
    unfold distSq vkFilletBoxNearestReal
    match f, hf with
    | 0, _ =>
      rcases hpf with ⟨h1, h2, h3, h4, h5⟩
      rw [hClIn h1 h2, hClIn h3 h4, hClLe (by grind : p.2.2 ≤ vkFilletRealOfInt b.z0)]; grind
    | 1, _ =>
      rcases hpf with ⟨h1, h2, h3, h4, h5⟩
      rw [hClIn h1 h2, hClIn h3 h4, hClGe hz (by grind : vkFilletRealOfInt b.z1 ≤ p.2.2)]; grind
    | 2, _ =>
      rcases hpf with ⟨h1, h2, h3, h4, h5⟩
      rw [hClIn h1 h2, hClLe (by grind : p.2.1 ≤ vkFilletRealOfInt b.y0), hClIn h4 h5]; grind
    | 3, _ =>
      rcases hpf with ⟨h1, h2, h3, h4, h5⟩
      rw [hClIn h1 h2, hClGe hy (by grind : vkFilletRealOfInt b.y1 ≤ p.2.1), hClIn h4 h5]; grind
    | 4, _ =>
      rcases hpf with ⟨h1, h2, h3, h4, h5⟩
      rw [hClLe (by grind : p.1 ≤ vkFilletRealOfInt b.x0), hClIn h2 h3, hClIn h4 h5]; grind
    | 5, _ =>
      rcases hpf with ⟨h1, h2, h3, h4, h5⟩
      rw [hClGe hx (by grind : vkFilletRealOfInt b.x1 ≤ p.1), hClIn h2 h3, hClIn h4 h5]; grind
    | 6, _ =>
      rcases hpf with ⟨h1, h2, h3, h4, h5⟩
      rw [hClLe h1, hClLe h2, hClIn h3 h4]; grind
    | 7, _ =>
      rcases hpf with ⟨h1, h2, h3, h4, h5⟩
      rw [hClGe hx h1, hClLe h2, hClIn h3 h4]; grind
    | 8, _ =>
      rcases hpf with ⟨h1, h2, h3, h4, h5⟩
      rw [hClLe h1, hClGe hy h2, hClIn h3 h4]; grind
    | 9, _ =>
      rcases hpf with ⟨h1, h2, h3, h4, h5⟩
      rw [hClGe hx h1, hClGe hy h2, hClIn h3 h4]; grind
    | 10, _ =>
      rcases hpf with ⟨h1, h2, h3, h4, h5⟩
      rw [hClIn h1 h2, hClLe h3, hClLe h4]; grind
    | 11, _ =>
      rcases hpf with ⟨h1, h2, h3, h4, h5⟩
      rw [hClIn h1 h2, hClGe hy h3, hClLe h4]; grind
    | 12, _ =>
      rcases hpf with ⟨h1, h2, h3, h4, h5⟩
      rw [hClIn h1 h2, hClLe h3, hClGe hz h4]; grind
    | 13, _ =>
      rcases hpf with ⟨h1, h2, h3, h4, h5⟩
      rw [hClIn h1 h2, hClGe hy h3, hClGe hz h4]; grind
    | 14, _ =>
      rcases hpf with ⟨h1, h2, h3, h4, h5⟩
      rw [hClLe h1, hClIn h2 h3, hClLe h4]; grind
    | 15, _ =>
      rcases hpf with ⟨h1, h2, h3, h4, h5⟩
      rw [hClGe hx h1, hClIn h2 h3, hClLe h4]; grind
    | 16, _ =>
      rcases hpf with ⟨h1, h2, h3, h4, h5⟩
      rw [hClLe h1, hClIn h2 h3, hClGe hz h4]; grind
    | 17, _ =>
      rcases hpf with ⟨h1, h2, h3, h4, h5⟩
      rw [hClGe hx h1, hClIn h2 h3, hClGe hz h4]; grind
    | 18, _ =>
      rcases hpf with ⟨h1, h2, h3, h4⟩
      rw [hClLe h1, hClLe h2, hClLe h3]; exact h4
    | 19, _ =>
      rcases hpf with ⟨h1, h2, h3, h4⟩
      rw [hClGe hx h1, hClLe h2, hClLe h3]; exact h4
    | 20, _ =>
      rcases hpf with ⟨h1, h2, h3, h4⟩
      rw [hClLe h1, hClGe hy h2, hClLe h3]; exact h4
    | 21, _ =>
      rcases hpf with ⟨h1, h2, h3, h4⟩
      rw [hClGe hx h1, hClGe hy h2, hClLe h3]; exact h4
    | 22, _ =>
      rcases hpf with ⟨h1, h2, h3, h4⟩
      rw [hClLe h1, hClLe h2, hClGe hz h3]; exact h4
    | 23, _ =>
      rcases hpf with ⟨h1, h2, h3, h4⟩
      rw [hClGe hx h1, hClLe h2, hClGe hz h3]; exact h4
    | 24, _ =>
      rcases hpf with ⟨h1, h2, h3, h4⟩
      rw [hClLe h1, hClGe hy h2, hClGe hz h3]; exact h4
    | 25, _ =>
      rcases hpf with ⟨h1, h2, h3, h4⟩
      rw [hClGe hx h1, hClGe hy h2, hClGe hz h3]; exact h4
  · intro heq
    unfold distSq vkFilletBoxNearestReal at heq
    have hsq_pos : ∀ {a b : CReal}, (0 : CReal) < b → a ≤ 0 → a * a = b * b → a = -b := by
      intro a b hb ha hsq
      have hf : (a - b) * (a + b) = 0 := by grind
      rcases CReal.mul_eq_zero_iff.mp hf with h1 | h2 <;> grind
    have hsq_ge : ∀ {a b : CReal}, (0 : CReal) < b → 0 ≤ a → a * a = b * b → a = b := by
      intro a b hb ha hsq
      have hf : (a - b) * (a + b) = 0 := by grind
      rcases CReal.mul_eq_zero_iff.mp hf with h1 | h2 <;> grind
    by_cases hxL : p.1 ≤ vkFilletRealOfInt b.x0
    · rw [hClLe hxL] at heq
      by_cases hyL : p.2.1 ≤ vkFilletRealOfInt b.y0
      · rw [hClLe hyL] at heq
        by_cases hzL : p.2.2 ≤ vkFilletRealOfInt b.z0
        · rw [hClLe hzL] at heq; exact ⟨18, by decide, ⟨hxL, hyL, hzL, heq⟩⟩
        · by_cases hzH : vkFilletRealOfInt b.z1 ≤ p.2.2
          · rw [hClGe hz hzH] at heq; exact ⟨22, by decide, ⟨hxL, hyL, hzH, heq⟩⟩
          · rw [hClIn (by grind) (by grind)] at heq
            exact ⟨6, by decide, ⟨hxL, hyL, by grind, by grind, by grind⟩⟩
      · by_cases hyH : vkFilletRealOfInt b.y1 ≤ p.2.1
        · rw [hClGe hy hyH] at heq
          by_cases hzL : p.2.2 ≤ vkFilletRealOfInt b.z0
          · rw [hClLe hzL] at heq; exact ⟨20, by decide, ⟨hxL, hyH, hzL, heq⟩⟩
          · by_cases hzH : vkFilletRealOfInt b.z1 ≤ p.2.2
            · rw [hClGe hz hzH] at heq; exact ⟨24, by decide, ⟨hxL, hyH, hzH, heq⟩⟩
            · rw [hClIn (by grind) (by grind)] at heq
              exact ⟨8, by decide, ⟨hxL, hyH, by grind, by grind, by grind⟩⟩
        · rw [hClIn (by grind) (by grind)] at heq
          by_cases hzL : p.2.2 ≤ vkFilletRealOfInt b.z0
          · rw [hClLe hzL] at heq
            exact ⟨14, by decide, ⟨hxL, by grind, by grind, hzL, by grind⟩⟩
          · by_cases hzH : vkFilletRealOfInt b.z1 ≤ p.2.2
            · rw [hClGe hz hzH] at heq
              exact ⟨16, by decide, ⟨hxL, by grind, by grind, hzH, by grind⟩⟩
            · rw [hClIn (by grind) (by grind)] at heq
              have hpx := hsq_pos hr (by grind) (by grind : (p.1 - vkFilletRealOfInt b.x0) * _ = _)
              exact ⟨4, by decide, ⟨by grind, by grind, by grind, by grind, by grind⟩⟩
    · by_cases hxH : vkFilletRealOfInt b.x1 ≤ p.1
      · rw [hClGe hx hxH] at heq
        by_cases hyL : p.2.1 ≤ vkFilletRealOfInt b.y0
        · rw [hClLe hyL] at heq
          by_cases hzL : p.2.2 ≤ vkFilletRealOfInt b.z0
          · rw [hClLe hzL] at heq; exact ⟨19, by decide, ⟨hxH, hyL, hzL, heq⟩⟩
          · by_cases hzH : vkFilletRealOfInt b.z1 ≤ p.2.2
            · rw [hClGe hz hzH] at heq; exact ⟨23, by decide, ⟨hxH, hyL, hzH, heq⟩⟩
            · rw [hClIn (by grind) (by grind)] at heq
              exact ⟨7, by decide, ⟨hxH, hyL, by grind, by grind, by grind⟩⟩
        · by_cases hyH : vkFilletRealOfInt b.y1 ≤ p.2.1
          · rw [hClGe hy hyH] at heq
            by_cases hzL : p.2.2 ≤ vkFilletRealOfInt b.z0
            · rw [hClLe hzL] at heq; exact ⟨21, by decide, ⟨hxH, hyH, hzL, heq⟩⟩
            · by_cases hzH : vkFilletRealOfInt b.z1 ≤ p.2.2
              · rw [hClGe hz hzH] at heq; exact ⟨25, by decide, ⟨hxH, hyH, hzH, heq⟩⟩
              · rw [hClIn (by grind) (by grind)] at heq
                exact ⟨9, by decide, ⟨hxH, hyH, by grind, by grind, by grind⟩⟩
          · rw [hClIn (by grind) (by grind)] at heq
            by_cases hzL : p.2.2 ≤ vkFilletRealOfInt b.z0
            · rw [hClLe hzL] at heq
              exact ⟨15, by decide, ⟨hxH, by grind, by grind, hzL, by grind⟩⟩
            · by_cases hzH : vkFilletRealOfInt b.z1 ≤ p.2.2
              · rw [hClGe hz hzH] at heq
                exact ⟨17, by decide, ⟨hxH, by grind, by grind, hzH, by grind⟩⟩
              · rw [hClIn (by grind) (by grind)] at heq
                have hpx := hsq_ge hr (by grind) (by grind : (p.1 - vkFilletRealOfInt b.x1) * _ = _)
                exact ⟨5, by decide, ⟨by grind, by grind, by grind, by grind, by grind⟩⟩
      · rw [hClIn (by grind) (by grind)] at heq
        by_cases hyL : p.2.1 ≤ vkFilletRealOfInt b.y0
        · rw [hClLe hyL] at heq
          by_cases hzL : p.2.2 ≤ vkFilletRealOfInt b.z0
          · rw [hClLe hzL] at heq
            exact ⟨10, by decide, ⟨by grind, by grind, hyL, hzL, by grind⟩⟩
          · by_cases hzH : vkFilletRealOfInt b.z1 ≤ p.2.2
            · rw [hClGe hz hzH] at heq
              exact ⟨12, by decide, ⟨by grind, by grind, hyL, hzH, by grind⟩⟩
            · rw [hClIn (by grind) (by grind)] at heq
              have hpy := hsq_pos hr (by grind)
                (by grind : (p.2.1 - vkFilletRealOfInt b.y0) * _ = _)
              exact ⟨2, by decide, ⟨by grind, by grind, by grind, by grind, by grind⟩⟩
        · by_cases hyH : vkFilletRealOfInt b.y1 ≤ p.2.1
          · rw [hClGe hy hyH] at heq
            by_cases hzL : p.2.2 ≤ vkFilletRealOfInt b.z0
            · rw [hClLe hzL] at heq
              exact ⟨11, by decide, ⟨by grind, by grind, hyH, hzL, by grind⟩⟩
            · by_cases hzH : vkFilletRealOfInt b.z1 ≤ p.2.2
              · rw [hClGe hz hzH] at heq
                exact ⟨13, by decide, ⟨by grind, by grind, hyH, hzH, by grind⟩⟩
              · rw [hClIn (by grind) (by grind)] at heq
                have hpy := hsq_ge hr (by grind)
                  (by grind : (p.2.1 - vkFilletRealOfInt b.y1) * _ = _)
                exact ⟨3, by decide, ⟨by grind, by grind, by grind, by grind, by grind⟩⟩
          · rw [hClIn (by grind) (by grind)] at heq
            by_cases hzL : p.2.2 ≤ vkFilletRealOfInt b.z0
            · rw [hClLe hzL] at heq
              have hpz := hsq_pos hr (by grind)
                (by grind : (p.2.2 - vkFilletRealOfInt b.z0) * _ = _)
              exact ⟨0, by decide, ⟨by grind, by grind, by grind, by grind, by grind⟩⟩
            · by_cases hzH : vkFilletRealOfInt b.z1 ≤ p.2.2
              · rw [hClGe hz hzH] at heq
                have hpz := hsq_ge hr (by grind)
                  (by grind : (p.2.2 - vkFilletRealOfInt b.z1) * _ = _)
                exact ⟨1, by decide, ⟨by grind, by grind, by grind, by grind, by grind⟩⟩
              · rw [hClIn (by grind) (by grind)] at heq; grind

/-- **Crown Jewel 5 (`vkFillet_rounded_box_set3_minkowski_exact`)**:
EXACT `CReal³` MINKOWSKI SUM BOUNDARY IDENTITY — for any valid box `b` and radius `r > 0`, the
union of all 26 analytic faces emitted by `brep_vkfillet_produce_rounded_box` (`6` shifted planes +
`12` quarter-cylinders + `8` octant-spheres) is `SetEq3`-equal to the exact topological boundary
`∂(BoxSet3 b.toBox3Rat ⊕ B_r^2)` (`MinkDilateSet3` from `BRep/Ref/SuperpowersSet3.lean`). -/
public theorem vkFillet_rounded_box_set3_minkowski_exact {b : VkFilletBoxModel} (hb : b.Valid) :
    SetEq3 (vkFilletRboxBoundarySet3 b)
      (Boundary3 (MinkDilateSet3 (BoxSet3 b.toBox3Rat) (vkFilletRealOfInt b.r))) := fun p =>
  (vkf_rbox_patch_iff_distSq hb p).trans (vkFillet_minkDilate_box_boundary_iff hb p).symm

#assert_std3 vkFillet_plane_normSq_in_i64
#assert_std3 vkFillet_planePlaneCyl_in_i64
#assert_std3 vkFillet_planeCylTorus_in_i64
#assert_std3 vkFillet_3planeSphere_in_i64
#assert_std3 vkFillet_sdf_in_i64
#assert_std3 vkFillet_plane_plane_cyl_g1_tangent
#assert_std3 vkFillet_plane_cyl_torus_g1_tangent
#assert_std3 vkFillet_3plane_sphere_g1_tangent
#assert_std3 vkFillet_rounded_box_watertight_and_euler
#assert_std3 vkFillet_fbox1_watertight_and_euler
#assert_std3 vkFillet_fbox4_watertight_and_euler
#assert_std3 vkFillet_minkDilate_box_iff_nearest
#assert_std3 vkFillet_minkDilate_box_boundary_iff
#assert_std3 vkFillet_rounded_box_sdf_sign_set3
#assert_std3 vkFillet_rounded_box_set3_minkowski_exact

end LeanQbe.T.Examples.BRep.Proofs
