/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Flint.Ref.Real
public import LeanQbe.T.Examples.BRep.Ref.Set3
public import LeanQbe.T.Examples.BRep.Ref.VKernelHlr
public import LeanQbe.T.Examples.BRep.Spec.VKernelHlr
import LeanQbe.T.Examples.Flint.Proofs.RealAlgebra
import LeanQbe.T.Examples.BRep.Proofs.VKernelHlrMath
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
# Curved Analytic HLR v2 Mathematical Soundness & Completeness
  (`BRep/Proofs/VKernelHlrV2Math.lean`)

Zero-Mathlib (`<= std3`, `0 sorry`, `0 maxHeartbeats`, `0 maxRecDepth`, `100% #assert_std3`)
exact `CReal³` theorems for `brep_vkhlr_curved_silhouette` & `brep_vkhlr_ray_quadric_occlude`:
1. `vkhlr_curved_silhouette_ortho`: Every emitted Cylinder, Cone, Sphere, and Torus silhouette
   point satisfies BOTH `vkHlrSurfEvalReal s p = 0` AND `dot(vkHlrSurfGradReal s p, d_view) = 0`
   identically in `CReal³` (plus exact Cone `0/1/2` discriminant characterization).
2. `vkhlr_ray_quadric_occlude_exact`: Exact `CReal` ray-quadric polynomial identity, exact
   axial-slab interval clipping equivalence, and **soundness + completeness (IFF)** of
   `brep_vkhlr_ray_quadric_occlude` (`out.occluded = 1 ↔ ∃ t, 0 < t < t_target ∧ inSlab t ∧
   F_surf(R(t)) = 0`) scoped to all quadrics & planes (`s.kind ≤ vkHlrSurfSphere`: `Plane`,
   `Cylinder`, `Cone`, `Sphere`); `Torus` (`s.kind = 4`) uses outer bounding-cylinder rejection
   plus equatorial `lz = 0` annulus `[R - r, R + r]` crossing in `Ref/VKernelHlr.lean`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.BRep.Proofs

open LeanQbe.T.Examples.Flint.Ref
open LeanQbe.T.Examples.Flint.Proofs
open LeanQbe.T.Examples.BRep.Ref
open LeanQbe.T.Examples.BRep.Spec

/-! ## 0. Private `noncomputable` `Lean.Grind.Field CReal` (`<= std3`) -/

private noncomputable def vk2CRealPowNC (x : CReal) : Nat → CReal
  | 0 => (1 : CReal)
  | n + 1 => x * vk2CRealPowNC x n

private noncomputable def vk2CRealZPowNC (x : CReal) : Int → CReal
  | .ofNat n => vk2CRealPowNC x n
  | .negSucc n => (vk2CRealPowNC x (n + 1))⁻¹

private theorem vk2_inv_one : (1 : CReal)⁻¹ = (1 : CReal) := by
  have h := CReal.mul_inv_cancel CReal.one_ne_zero
  rwa [CReal.one_mul] at h

private theorem vk2_inv_inv (x : CReal) : (x⁻¹)⁻¹ = x := by
  by_cases hx : x = 0
  · subst hx; rw [CReal.inv_zero, CReal.inv_zero]
  · have h1 : x⁻¹ ≠ 0 := fun h0 => by
      have hm := CReal.mul_inv_cancel hx
      rw [h0, CReal.mul_zero] at hm; exact CReal.one_ne_zero hm.symm
    have hmul : (x⁻¹)⁻¹ = (x⁻¹)⁻¹ * (x⁻¹ * x) := by
      rw [CReal.inv_mul_cancel hx, CReal.mul_one]
    rw [hmul, ← CReal.mul_assoc, CReal.inv_mul_cancel h1, CReal.one_mul]

private theorem vk2_creal_lt_iff (x y : CReal) : x < y ↔ x ≤ y ∧ ¬ y ≤ x := by
  constructor
  · intro ⟨hle, hne⟩; exact ⟨hle, fun hge => hne (CReal.le_antisymm hle hge)⟩
  · intro ⟨hle, hnge⟩; exact ⟨hle, fun heq => hnge (heq ▸ CReal.le_refl x)⟩

private theorem vk2_creal_zero_lt_one : (0 : CReal) < (1 : CReal) :=
  ⟨(CReal.ofRat_le_iff 0 1).mpr (by decide), CReal.one_ne_zero.symm⟩

private theorem vk2_mul_lt_of_pos_left {a b c : CReal} (hab : a < b) (hc : (0 : CReal) < c) :
    c * a < c * b := by
  refine ⟨CReal.mul_le_mul_of_nonneg_left hab.1 hc.1, fun hEq => hab.2 ?_⟩
  have h0 : c * (a - b) = 0 := by rw [CReal.mul_sub, hEq, CReal.sub_self]
  rcases CReal.mul_eq_zero_iff.mp h0 with hc0 | hab0
  · exact absurd hc0.symm hc.2
  · exact CReal.sub_eq_zero_iff.mp hab0

private theorem vk2_mul_lt_of_pos_right {a b c : CReal} (hab : a < b) (hc : (0 : CReal) < c) :
    a * c < b * c := by
  rw [CReal.mul_comm a c, CReal.mul_comm b c]; exact vk2_mul_lt_of_pos_left hab hc

private noncomputable local instance : Pow CReal Nat := ⟨vk2CRealPowNC⟩
private noncomputable local instance : Pow CReal Int := ⟨vk2CRealZPowNC⟩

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
  pow_succ a n := CReal.mul_comm a (vk2CRealPowNC a n)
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
  zpow_succ a n := by rw [← Int.natCast_add_one]; exact CReal.mul_comm a (vk2CRealPowNC a n)
  zpow_neg a n := by
    cases n with
    | ofNat k => cases k with | zero => exact vk2_inv_one.symm | succ _ => rfl
    | negSucc j => exact (vk2_inv_inv (vk2CRealPowNC a (j + 1))).symm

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
  lt_iff := vk2_creal_lt_iff

private local instance : Lean.Grind.OrderedAdd CReal where
  add_le_left_iff {a b} c := ⟨CReal.add_le_add_right c, fun h => by
    have h' := CReal.add_le_add_right (-c) h
    rwa [CReal.add_assoc, CReal.add_neg_cancel, CReal.add_zero,
      CReal.add_assoc, CReal.add_neg_cancel, CReal.add_zero] at h'⟩

private local instance : Lean.Grind.OrderedRing CReal where
  zero_lt_one := vk2_creal_zero_lt_one
  mul_lt_mul_of_pos_left := vk2_mul_lt_of_pos_left
  mul_lt_mul_of_pos_right := vk2_mul_lt_of_pos_right

attribute [local grind =] CReal.ofRat_add CReal.ofRat_sub CReal.ofRat_neg CReal.ofRat_mul
  CReal.ofRat_le_iff

private theorem vk2_ofInt_pos {z : Int} (hz : 0 < z) : (0 : CReal) < CReal.ofRat (z : Rat) := by
  have h1 : (0 : Rat) < (z : Rat) := by
    have : ((0 : Int) : Rat) < (z : Rat) := Rat.intCast_lt_intCast.mpr hz
    simpa using this
  rw [vk2_creal_lt_iff]
  exact ⟨(CReal.ofRat_le_iff 0 (z : Rat)).mpr (Rat.le_of_lt h1),
    fun hle => absurd ((CReal.ofRat_le_iff (z : Rat) 0).mp hle) (by grind)⟩

private theorem vk2_ofInt_lt {a b : Int} (hab : a < b) :
    CReal.ofRat (a : Rat) < CReal.ofRat (b : Rat) := by
  have h1 : (a : Rat) < (b : Rat) := Rat.intCast_lt_intCast.mpr hab
  rw [vk2_creal_lt_iff]
  exact ⟨(CReal.ofRat_le_iff _ _).mpr (Rat.le_of_lt h1),
    fun hle => absurd ((CReal.ofRat_le_iff _ _).mp hle) (by grind)⟩

private theorem vk2_ofInt_le {a b : Int} (hab : a ≤ b) :
    CReal.ofRat (a : Rat) ≤ CReal.ofRat (b : Rat) :=
  (CReal.ofRat_le_iff (a : Rat) (b : Rat)).mpr (Rat.intCast_le_intCast.mpr hab)

private theorem vk2_ofInt_eq {a b : Int} (hab : a = b) :
    CReal.ofRat (a : Rat) = CReal.ofRat (b : Rat) := by rw [hab]

private theorem vk2_ofNat_pos {n : Nat} (hn : 0 < n) : (0 : CReal) < CReal.ofRat (n : Rat) := by
  have h := vk2_ofInt_pos (z := (n : Int)) (by omega)
  rwa [Rat.intCast_natCast] at h

private theorem vk2_mul_pos {a b : CReal} (ha : (0 : CReal) < a) (hb : (0 : CReal) < b) :
    (0 : CReal) < a * b := by
  have h := vk2_mul_lt_of_pos_left hb ha
  rwa [CReal.mul_zero] at h

private theorem vk2_mul_nonneg {a b : CReal} (ha : (0 : CReal) ≤ a) (hb : (0 : CReal) ≤ b) :
    (0 : CReal) ≤ a * b := by
  have h := CReal.mul_le_mul_of_nonneg_left hb ha
  rwa [CReal.mul_zero] at h

private theorem vk2_inv_pos {a : CReal} (ha : (0 : CReal) < a) : (0 : CReal) < a⁻¹ := by
  have hne : a ≠ 0 := fun h0 => ha.2 h0.symm
  have hprod : a * a⁻¹ = 1 := CReal.mul_inv_cancel hne
  rcases CReal.le_total (0 : CReal) a⁻¹ with hge | hle
  · refine ⟨hge, fun h0 => ?_⟩
    rw [← h0, CReal.mul_zero] at hprod; exact CReal.one_ne_zero hprod.symm
  · have hneg : a * a⁻¹ ≤ 0 := by
      have hm := CReal.mul_le_mul_of_nonneg_left hle ha.1
      rwa [CReal.mul_zero] at hm
    rw [hprod] at hneg
    exact absurd hneg (fun h1 => vk2_creal_zero_lt_one.2 (CReal.le_antisymm vk2_creal_zero_lt_one.1
      h1))

private theorem vk2_div_lt_iff {a b c : CReal} (hb : (0 : CReal) < b) :
    a / b < c ↔ a < c * b := by
  have hne : b ≠ 0 := fun h0 => hb.2 h0.symm
  constructor
  · intro h
    have hm := vk2_mul_lt_of_pos_right h hb
    have hlhs : a / b * b = a := by rw [CReal.div_eq_mul_inv]; grind
    rwa [hlhs] at hm
  · intro h
    have hm := vk2_mul_lt_of_pos_right h (vk2_inv_pos hb)
    have hrhs : c * b * b⁻¹ = c := by grind
    rwa [← CReal.div_eq_mul_inv, hrhs] at hm

private theorem vk2_lt_div_iff {a b c : CReal} (hc : (0 : CReal) < c) :
    a < b / c ↔ a * c < b := by
  have hne : c ≠ 0 := fun h0 => hc.2 h0.symm
  constructor
  · intro h
    have hm := vk2_mul_lt_of_pos_right h hc
    have hrhs : b / c * c = b := by rw [CReal.div_eq_mul_inv]; grind
    rwa [hrhs] at hm
  · intro h
    have hm := vk2_mul_lt_of_pos_right h (vk2_inv_pos hc)
    have hlhs : a * c * c⁻¹ = a := by grind
    rw [CReal.div_eq_mul_inv]; rwa [hlhs] at hm

private theorem vk2_div_le_iff {a b c : CReal} (hb : (0 : CReal) < b) :
    a / b ≤ c ↔ a ≤ c * b := by
  have hne : b ≠ 0 := fun h0 => hb.2 h0.symm
  constructor
  · intro h
    have hm := CReal.mul_le_mul_of_nonneg_right h hb.1
    have hlhs : a / b * b = a := by rw [CReal.div_eq_mul_inv]; grind
    rwa [hlhs] at hm
  · intro h
    have hm := CReal.mul_le_mul_of_nonneg_right h (vk2_inv_pos hb).1
    have hrhs : c * b * b⁻¹ = c := by grind
    rwa [← CReal.div_eq_mul_inv, hrhs] at hm

private theorem vk2_le_div_iff {a b c : CReal} (hc : (0 : CReal) < c) :
    a ≤ b / c ↔ a * c ≤ b := by
  have hne : c ≠ 0 := fun h0 => hc.2 h0.symm
  constructor
  · intro h
    have hm := CReal.mul_le_mul_of_nonneg_right h hc.1
    have hrhs : b / c * c = b := by rw [CReal.div_eq_mul_inv]; grind
    rwa [hrhs] at hm
  · intro h
    have hm := CReal.mul_le_mul_of_nonneg_right h (vk2_inv_pos hc).1
    have hlhs : a * c * c⁻¹ = a := by grind
    rw [CReal.div_eq_mul_inv]; rwa [hlhs] at hm

private theorem vk2_le_of_not_gt {x y : CReal} (h : ¬ y < x) : x ≤ y := by
  rcases CReal.le_total x y with hxy | hyx
  · exact hxy
  · by_cases heq : y = x
    · rw [heq]; exact CReal.le_refl x
    · exact absurd ⟨hyx, heq⟩ h

private theorem vk2_int_sq_nonneg (x : Int) : 0 ≤ x * x := by
  by_cases hx : 0 ≤ x
  · exact Int.mul_nonneg hx hx
  · have hnx : 0 ≤ -x := by omega
    have h := Int.mul_nonneg hnx hnx
    rwa [Int.neg_mul_neg] at h

private theorem vk2_sq_nonneg (x : CReal) : (0 : CReal) ≤ x * x := by
  rcases CReal.le_total (0 : CReal) x with h | h
  · exact vk2_mul_nonneg h h
  · have hn : (0 : CReal) ≤ -x := by grind
    have hmul := vk2_mul_nonneg hn hn
    have heq : (-x) * (-x) = x * x := by grind
    rwa [heq] at hmul

/-! ## 1. Orthogonal Frame Identities & `vkhlr_curved_silhouette_ortho` -/

private theorem vk2_frame_local_of_lincomb {s : VkHlrSurfModel} (hs : VkHlrSurfV2Valid s)
    (α β γ : CReal) :
    let ofI (v : Int) : CReal := CReal.ofRat (v : Rat)
    let p : Pt3 :=
      ( ofI s.cx + α * ofI s.ux + β * ofI s.vx + γ * ofI s.wx
      , ofI s.cy + α * ofI s.uy + β * ofI s.vy + γ * ofI s.wy
      , ofI s.cz + α * ofI s.uz + β * ofI s.vz + γ * ofI s.wz )
    let s2 := ofI (s.frameScale : Int) * ofI (s.frameScale : Int)
    vkHlrSurfLocalReal s p = (α * s2, β * s2, γ * s2) := by
  rcases hs with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    _, _, _, _, _, _, _, _, _, _, _, _, huu, hvv, hww, huv, huw, hvw, _⟩
  have hUU := vk2_ofInt_eq huu
  have hVV := vk2_ofInt_eq hvv
  have hWW := vk2_ofInt_eq hww
  have hUV := vk2_ofInt_eq huv
  have hUW := vk2_ofInt_eq huw
  have hVW := vk2_ofInt_eq hvw
  simp only [Rat.intCast_add, Rat.intCast_mul, CReal.ofRat_add, CReal.ofRat_mul]
    at hUU hVV hWW hUV hUW hVW
  have hUV0 : CReal.ofRat (s.ux : Rat) * CReal.ofRat (s.vx : Rat) +
      CReal.ofRat (s.uy : Rat) * CReal.ofRat (s.vy : Rat) +
      CReal.ofRat (s.uz : Rat) * CReal.ofRat (s.vz : Rat) = 0 := hUV
  have hUW0 : CReal.ofRat (s.ux : Rat) * CReal.ofRat (s.wx : Rat) +
      CReal.ofRat (s.uy : Rat) * CReal.ofRat (s.wy : Rat) +
      CReal.ofRat (s.uz : Rat) * CReal.ofRat (s.wz : Rat) = 0 := hUW
  have hVW0 : CReal.ofRat (s.vx : Rat) * CReal.ofRat (s.wx : Rat) +
      CReal.ofRat (s.vy : Rat) * CReal.ofRat (s.wy : Rat) +
      CReal.ofRat (s.vz : Rat) * CReal.ofRat (s.wz : Rat) = 0 := hVW
  unfold vkHlrSurfLocalReal
  dsimp only
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · have h1 : (α * CReal.ofRat (s.ux : Rat) + β * CReal.ofRat (s.vx : Rat) +
      γ * CReal.ofRat (s.wx : Rat)) *
        CReal.ofRat (s.ux : Rat) +
      (α * CReal.ofRat (s.uy : Rat) + β * CReal.ofRat (s.vy : Rat) + γ * CReal.ofRat (s.wy : Rat)) *
        CReal.ofRat (s.uy : Rat) +
      (α * CReal.ofRat (s.uz : Rat) + β * CReal.ofRat (s.vz : Rat) + γ * CReal.ofRat (s.wz : Rat)) *
        CReal.ofRat (s.uz : Rat) =
      α * (CReal.ofRat (s.ux : Rat) * CReal.ofRat (s.ux : Rat) +
           CReal.ofRat (s.uy : Rat) * CReal.ofRat (s.uy : Rat) +
           CReal.ofRat (s.uz : Rat) * CReal.ofRat (s.uz : Rat)) +
      β * (CReal.ofRat (s.ux : Rat) * CReal.ofRat (s.vx : Rat) +
           CReal.ofRat (s.uy : Rat) * CReal.ofRat (s.vy : Rat) +
           CReal.ofRat (s.uz : Rat) * CReal.ofRat (s.vz : Rat)) +
      γ * (CReal.ofRat (s.ux : Rat) * CReal.ofRat (s.wx : Rat) +
           CReal.ofRat (s.uy : Rat) * CReal.ofRat (s.wy : Rat) +
           CReal.ofRat (s.uz : Rat) * CReal.ofRat (s.wz : Rat)) := by grind only
    rw [show CReal.ofRat (s.cx : Rat) + α * CReal.ofRat (s.ux : Rat) +
      β * CReal.ofRat (s.vx : Rat) +
          γ * CReal.ofRat (s.wx : Rat) - CReal.ofRat (s.cx : Rat) =
        α * CReal.ofRat (s.ux : Rat) + β * CReal.ofRat (s.vx : Rat) +
          γ * CReal.ofRat (s.wx : Rat) by grind only,
      show CReal.ofRat (s.cy : Rat) + α * CReal.ofRat (s.uy : Rat) + β * CReal.ofRat (s.vy : Rat) +
          γ * CReal.ofRat (s.wy : Rat) - CReal.ofRat (s.cy : Rat) =
        α * CReal.ofRat (s.uy : Rat) + β * CReal.ofRat (s.vy : Rat) +
          γ * CReal.ofRat (s.wy : Rat) by grind only,
      show CReal.ofRat (s.cz : Rat) + α * CReal.ofRat (s.uz : Rat) + β * CReal.ofRat (s.vz : Rat) +
          γ * CReal.ofRat (s.wz : Rat) - CReal.ofRat (s.cz : Rat) =
        α * CReal.ofRat (s.uz : Rat) + β * CReal.ofRat (s.vz : Rat) +
          γ * CReal.ofRat (s.wz : Rat) by grind only]
    rw [h1, hUU, hUV0, hUW0, CReal.mul_zero, CReal.mul_zero, CReal.add_zero, CReal.add_zero]
  · have h1 : (α * CReal.ofRat (s.ux : Rat) + β * CReal.ofRat (s.vx : Rat) +
      γ * CReal.ofRat (s.wx : Rat)) *
        CReal.ofRat (s.vx : Rat) +
      (α * CReal.ofRat (s.uy : Rat) + β * CReal.ofRat (s.vy : Rat) + γ * CReal.ofRat (s.wy : Rat)) *
        CReal.ofRat (s.vy : Rat) +
      (α * CReal.ofRat (s.uz : Rat) + β * CReal.ofRat (s.vz : Rat) + γ * CReal.ofRat (s.wz : Rat)) *
        CReal.ofRat (s.vz : Rat) =
      α * (CReal.ofRat (s.ux : Rat) * CReal.ofRat (s.vx : Rat) +
           CReal.ofRat (s.uy : Rat) * CReal.ofRat (s.vy : Rat) +
           CReal.ofRat (s.uz : Rat) * CReal.ofRat (s.vz : Rat)) +
      β * (CReal.ofRat (s.vx : Rat) * CReal.ofRat (s.vx : Rat) +
           CReal.ofRat (s.vy : Rat) * CReal.ofRat (s.vy : Rat) +
           CReal.ofRat (s.vz : Rat) * CReal.ofRat (s.vz : Rat)) +
      γ * (CReal.ofRat (s.vx : Rat) * CReal.ofRat (s.wx : Rat) +
           CReal.ofRat (s.vy : Rat) * CReal.ofRat (s.wy : Rat) +
           CReal.ofRat (s.vz : Rat) * CReal.ofRat (s.wz : Rat)) := by grind only
    rw [show CReal.ofRat (s.cx : Rat) + α * CReal.ofRat (s.ux : Rat) +
      β * CReal.ofRat (s.vx : Rat) +
          γ * CReal.ofRat (s.wx : Rat) - CReal.ofRat (s.cx : Rat) =
        α * CReal.ofRat (s.ux : Rat) + β * CReal.ofRat (s.vx : Rat) +
          γ * CReal.ofRat (s.wx : Rat) by grind only,
      show CReal.ofRat (s.cy : Rat) + α * CReal.ofRat (s.uy : Rat) + β * CReal.ofRat (s.vy : Rat) +
          γ * CReal.ofRat (s.wy : Rat) - CReal.ofRat (s.cy : Rat) =
        α * CReal.ofRat (s.uy : Rat) + β * CReal.ofRat (s.vy : Rat) +
          γ * CReal.ofRat (s.wy : Rat) by grind only,
      show CReal.ofRat (s.cz : Rat) + α * CReal.ofRat (s.uz : Rat) + β * CReal.ofRat (s.vz : Rat) +
          γ * CReal.ofRat (s.wz : Rat) - CReal.ofRat (s.cz : Rat) =
        α * CReal.ofRat (s.uz : Rat) + β * CReal.ofRat (s.vz : Rat) +
          γ * CReal.ofRat (s.wz : Rat) by grind only]
    rw [h1, hVV, hUV0, hVW0, CReal.mul_zero, CReal.mul_zero, CReal.zero_add, CReal.add_zero]
  · have h1 : (α * CReal.ofRat (s.ux : Rat) + β * CReal.ofRat (s.vx : Rat) +
      γ * CReal.ofRat (s.wx : Rat)) *
        CReal.ofRat (s.wx : Rat) +
      (α * CReal.ofRat (s.uy : Rat) + β * CReal.ofRat (s.vy : Rat) + γ * CReal.ofRat (s.wy : Rat)) *
        CReal.ofRat (s.wy : Rat) +
      (α * CReal.ofRat (s.uz : Rat) + β * CReal.ofRat (s.vz : Rat) + γ * CReal.ofRat (s.wz : Rat)) *
        CReal.ofRat (s.wz : Rat) =
      α * (CReal.ofRat (s.ux : Rat) * CReal.ofRat (s.wx : Rat) +
           CReal.ofRat (s.uy : Rat) * CReal.ofRat (s.wy : Rat) +
           CReal.ofRat (s.uz : Rat) * CReal.ofRat (s.wz : Rat)) +
      β * (CReal.ofRat (s.vx : Rat) * CReal.ofRat (s.wx : Rat) +
           CReal.ofRat (s.vy : Rat) * CReal.ofRat (s.wy : Rat) +
           CReal.ofRat (s.vz : Rat) * CReal.ofRat (s.wz : Rat)) +
      γ * (CReal.ofRat (s.wx : Rat) * CReal.ofRat (s.wx : Rat) +
           CReal.ofRat (s.wy : Rat) * CReal.ofRat (s.wy : Rat) +
           CReal.ofRat (s.wz : Rat) * CReal.ofRat (s.wz : Rat)) := by grind only
    rw [show CReal.ofRat (s.cx : Rat) + α * CReal.ofRat (s.ux : Rat) +
      β * CReal.ofRat (s.vx : Rat) +
          γ * CReal.ofRat (s.wx : Rat) - CReal.ofRat (s.cx : Rat) =
        α * CReal.ofRat (s.ux : Rat) + β * CReal.ofRat (s.vx : Rat) +
          γ * CReal.ofRat (s.wx : Rat) by grind only,
      show CReal.ofRat (s.cy : Rat) + α * CReal.ofRat (s.uy : Rat) + β * CReal.ofRat (s.vy : Rat) +
          γ * CReal.ofRat (s.wy : Rat) - CReal.ofRat (s.cy : Rat) =
        α * CReal.ofRat (s.uy : Rat) + β * CReal.ofRat (s.vy : Rat) +
          γ * CReal.ofRat (s.wy : Rat) by grind only,
      show CReal.ofRat (s.cz : Rat) + α * CReal.ofRat (s.uz : Rat) + β * CReal.ofRat (s.vz : Rat) +
          γ * CReal.ofRat (s.wz : Rat) - CReal.ofRat (s.cz : Rat) =
        α * CReal.ofRat (s.uz : Rat) + β * CReal.ofRat (s.vz : Rat) +
          γ * CReal.ofRat (s.wz : Rat) by grind only]
    rw [h1, hWW, hUW0, hVW0, CReal.mul_zero, CReal.mul_zero, CReal.zero_add, CReal.zero_add]

private theorem vk2_surf_as_cam_ok {s : VkHlrSurfModel} (hs : VkHlrSurfV2Valid s) :
    VkHlrCameraOk
      { ox := s.cx, oy := s.cy, oz := s.cz
        ux := s.ux, uy := s.uy, uz := s.uz
        vx := s.vx, vy := s.vy, vz := s.vz
        dx := s.wx, dy := s.wy, dz := s.wz
        s := (s.frameScale : Int), pad0 := 0, pad1 := 0, pad2 := 0 } := by
  rcases hs with ⟨_, _, hs1, hs2, hcx1, hcx2, hcy1, hcy2, hcz1, hcz2,
    hux1, hux2, huy1, huy2, huz1, huz2, hvx1, hvx2, hvy1, hvy2, hvz1, hvz2,
    hwx1, hwx2, hwy1, hwy2, hwz1, hwz2, _, _, _, _,
    huu, hvv, hww, huv, huw, hvw, hdet, _⟩
  unfold VkHlrCameraOk VkHlrCameraModel.Bounded VkHlrCameraModel.detInt
    vkHlrValidScale vkHlrInCoord
    vkHlrCoordBound vkHlrV2ScaleMax vkHlrV2CoordBound vkHlrV2DirBound at *
  dsimp only
  refine ⟨⟨⟨by omega, by omega⟩,
    ⟨by omega, by omega⟩, ⟨by omega, by omega⟩, ⟨by omega, by omega⟩,
    ⟨by omega, by omega⟩, ⟨by omega, by omega⟩, ⟨by omega, by omega⟩,
    ⟨by omega, by omega⟩, ⟨by omega, by omega⟩, ⟨by omega, by omega⟩,
    ⟨by omega, by omega⟩, ⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩,
    huu, hvv, hww, huv, huw, hvw, hdet⟩

private theorem vk2_frame_normSq_local {s : VkHlrSurfModel} (hs : VkHlrSurfV2Valid s)
    (p : Pt3) :
    let ofI (v : Int) : CReal := CReal.ofRat (v : Rat)
    let (lx, ly, lz) := vkHlrSurfLocalReal s p
    let dx := p.1 - ofI s.cx; let dy := p.2.1 - ofI s.cy; let dz := p.2.2 - ofI s.cz
    let s2 := ofI (s.frameScale : Int) * ofI (s.frameScale : Int)
    lx * lx + ly * ly + lz * lz = s2 * (dx * dx + dy * dy + dz * dz) := by
  have hOrtho := (vkHlr_camera_ortho_sound (vk2_surf_as_cam_ok hs)).2.2.2.1
    (p.1 - CReal.ofRat (s.cx : Rat), p.2.1 - CReal.ofRat (s.cy : Rat), p.2.2 -
      CReal.ofRat (s.cz : Rat))
  have hscNe : CReal.ofRat ((s.frameScale : Int) : Rat) ≠ 0 :=
    fun h0 => (vk2_ofInt_pos (z := (s.frameScale : Int)) (by have := hs.2.2.1; omega)).2 h0.symm
  have hinv := CReal.mul_inv_cancel hscNe
  simp only [vkHlrCamMat3, vkHlrRealOfInt, mat3MulVec, pt3NormSq, pt3Dot,
    vkHlrSurfLocalReal] at hOrtho ⊢
  have hMul := congrArg (· * (CReal.ofRat ((s.frameScale : Int) : Rat) *
    CReal.ofRat ((s.frameScale : Int) : Rat))) hOrtho
  grind

private theorem vk2_frame_dot_local {s : VkHlrSurfModel} (hs : VkHlrSurfV2Valid s)
    (p : Pt3) (d : VkHlrPt3Model) :
    let ofI (v : Int) : CReal := CReal.ofRat (v : Rat)
    let (lx, ly, lz) := vkHlrSurfLocalReal s p
    let du := ofI (d.x * s.ux + d.y * s.uy + d.z * s.uz)
    let dv := ofI (d.x * s.vx + d.y * s.vy + d.z * s.vz)
    let dw := ofI (d.x * s.wx + d.y * s.wy + d.z * s.wz)
    let s2 := ofI (s.frameScale : Int) * ofI (s.frameScale : Int)
    lx * du + ly * dv + lz * dw =
      s2 * ((p.1 - ofI s.cx) * ofI d.x + (p.2.1 - ofI s.cy) * ofI d.y +
            (p.2.2 - ofI s.cz) * ofI d.z) := by
  have hOrtho := (vkHlr_camera_ortho_sound (vk2_surf_as_cam_ok hs)).2.2.1
    (p.1 - CReal.ofRat (s.cx : Rat), p.2.1 - CReal.ofRat (s.cy : Rat), p.2.2 -
      CReal.ofRat (s.cz : Rat))
    (CReal.ofRat (d.x : Rat), CReal.ofRat (d.y : Rat), CReal.ofRat (d.z : Rat))
  have hscNe : CReal.ofRat ((s.frameScale : Int) : Rat) ≠ 0 :=
    fun h0 => (vk2_ofInt_pos (z := (s.frameScale : Int)) (by have := hs.2.2.1; omega)).2 h0.symm
  have hinv := CReal.mul_inv_cancel hscNe
  simp only [vkHlrCamMat3, vkHlrRealOfInt, mat3MulVec, pt3Dot, vkHlrSurfLocalReal,
    Rat.intCast_add, Rat.intCast_mul, CReal.ofRat_add, CReal.ofRat_mul] at hOrtho ⊢
  have hMul := congrArg (· * (CReal.ofRat ((s.frameScale : Int) : Rat) *
    CReal.ofRat ((s.frameScale : Int) : Rat))) hOrtho
  grind

/-- Exact world-space `dot(∇F_surf(p), d_view)` in `CReal`. -/
@[expose] public noncomputable def vkHlrGradDotViewReal (s : VkHlrSurfModel) (p : Pt3) (d :
  VkHlrPt3Model) : CReal :=
  let g := vkHlrSurfGradReal s p
  g.1 * CReal.ofRat (d.x : Rat) + g.2.1 * CReal.ofRat (d.y : Rat) + g.2.2 * CReal.ofRat (d.z : Rat)

/-- **[HEADLINE]** Exact `CReal³` curved silhouette orthogonality (`F_surf(p) = 0 ∧
∇F_surf(p) · d_view = 0`) across ALL 4 curved analytic surface kinds (`Cylinder`, `Cone`,
`Sphere`, `Torus`)! -/
public theorem vkhlr_curved_silhouette_ortho {d : VkHlrPt3Model} {s : VkHlrSurfModel}
    (hOk : VkHlrCurvedSilhOk d s) :
    let out := vkHlrComputeCurvedSilh d s
    let ofI (v : Int) : CReal := CReal.ofRat (v : Rat)
    let sc := ofI (s.frameScale : Int)
    -- 0. Cross tangent g = W x d is identically orthogonal to both d_view and axis W
    (out.gx * d.x + out.gy * d.y + out.gz * d.z = 0 ∧
     out.gx * s.wx + out.gy * s.wy + out.gz * s.wz = 0) ∧
    -- 1. Cylinder: every generator point p(λ) = C ± (R / √ρ_d) * (-dv U + du V)/s + λ W satisfies F
    -- = 0 & ∇F·d = 0
    (s.kind = vkHlrSurfCylinder → out.nGen = 2 →
      ∀ (sgn : CReal) (_hSgn : sgn * sgn = 1) (lam : CReal),
        let invNorm := (cSqrt (ofI (out.rhoDSq : Int)))⁻¹
        let α := sgn * ofI s.r1 * (-ofI out.dv) * invNorm * sc⁻¹
        let β := sgn * ofI s.r1 * ofI out.du * invNorm * sc⁻¹
        let p : Pt3 :=
          ( ofI s.cx + α * ofI s.ux + β * ofI s.vx + lam * ofI s.wx
          , ofI s.cy + α * ofI s.uy + β * ofI s.vy + lam * ofI s.wy
          , ofI s.cz + α * ofI s.uz + β * ofI s.vz + lam * ofI s.wz )
        vkHlrSurfEvalReal s p = 0 ∧ vkHlrGradDotViewReal s p d = 0) ∧
    -- 2. Cone: exact 0/1/2 discriminant + every generator ray satisfies F = 0 & ∇F·d = 0
    (s.kind = vkHlrSurfCone →
      (out.nGen = 2 ↔
        (s.r1 * s.r1) * (out.dw * out.dw) < (s.r2 * s.r2) * (out.du * out.du + out.dv * out.dv)) ∧
      ∀ (cphi sphi lam : CReal),
        cphi * cphi + sphi * sphi = 1 →
        ofI out.du * cphi + ofI out.dv * sphi = (ofI s.r1 / ofI s.r2) * ofI out.dw →
        let α := lam * (ofI s.r1 / ofI s.r2) * cphi
        let β := lam * (ofI s.r1 / ofI s.r2) * sphi
        let p : Pt3 :=
          ( ofI s.cx + α * ofI s.ux + β * ofI s.vx + lam * ofI s.wx
          , ofI s.cy + α * ofI s.uy + β * ofI s.vy + lam * ofI s.wy
          , ofI s.cz + α * ofI s.uz + β * ofI s.vz + lam * ofI s.wz )
        vkHlrSurfEvalReal s p = 0 ∧ vkHlrGradDotViewReal s p d = 0) ∧
    -- 3. Sphere: every point on the emitted great circle (||p-C||^2 = R^2 ∧ (p-C)·d = 0) satisfies
    -- F = 0 & ∇F·d = 0
    (s.kind = vkHlrSurfSphere →
      out.nGen = 1 ∧
      ∀ p : Pt3,
        let dx := p.1 - ofI s.cx; let dy := p.2.1 - ofI s.cy; let dz := p.2.2 - ofI s.cz
        dx * dx + dy * dy + dz * dz = ofI s.r1 * ofI s.r1 →
        dx * ofI out.planeNx + dy * ofI out.planeNy + dz * ofI out.planeNz = 0 →
        vkHlrSurfEvalReal s p = 0 ∧ vkHlrGradDotViewReal s p d = 0) ∧
    -- 4. Torus: exact outer/inner silhouette radii (`rOuter = r1 + r2`, `rInner = r1 - r2`) and,
    -- whenever `out.rhoDSq ≠ 0`, general equatorial silhouette points satisfy `F = 0 ∧ ∇F·d = 0`.
    (s.kind = vkHlrSurfTorus →
      out.rOuter = s.r1 + s.r2 ∧ out.rInner = s.r1 - s.r2 ∧
      (out.rhoDSq ≠ 0 →
        ∀ (sgnRad sgnDir : CReal), sgnRad * sgnRad = 1 → sgnDir * sgnDir = 1 →
          let rad := ofI s.r1 + sgnRad * ofI s.r2
          let invNorm := (cSqrt (ofI (out.rhoDSq : Int)))⁻¹
          let α := sgnDir * rad * (-ofI out.dv) * invNorm * sc⁻¹
          let β := sgnDir * rad * ofI out.du * invNorm * sc⁻¹
          let p : Pt3 :=
            ( ofI s.cx + α * ofI s.ux + β * ofI s.vx
            , ofI s.cy + α * ofI s.uy + β * ofI s.vy
            , ofI s.cz + α * ofI s.uz + β * ofI s.vz )
          vkHlrSurfEvalReal s p = 0 ∧ vkHlrGradDotViewReal s p d = 0)) := by
  intro out ofI sc
  have hs := hOk.1
  have hscPos : (0 : CReal) <
    sc := vk2_ofInt_pos (z := (s.frameScale : Int)) (by have := hs.2.2.1; omega)
  have hscNe : sc ≠ 0 := fun h0 => hscPos.2 h0.symm
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simp only [out, vkHlrComputeCurvedSilh]; constructor <;> grind
  · intro hk hng sgn hSgn lam invNorm α β p
    have hrhoPos : 0 < out.rhoDSq := by
      have hne : out.rhoDSq ≠ 0 := by
        intro h0
        simp only [out, vkHlrComputeCurvedSilh, hk, ↓reduceIte] at hng h0
        rw [h0] at hng; simp at hng
      omega
    have hrhoR : (0 : CReal) < ofI (out.rhoDSq : Int) := vk2_ofInt_pos (by omega)
    have hSq : cSqrt (ofI (out.rhoDSq : Int)) * cSqrt (ofI (out.rhoDSq : Int)) =
        ofI (out.rhoDSq : Int) := cSqrt_mul_self hrhoR.1
    have hSqrtNe : cSqrt (ofI (out.rhoDSq : Int)) ≠ 0 := fun h0 => by
      rw [h0, CReal.mul_zero] at hSq; exact hrhoR.2 hSq
    have hrhoDef : ofI (out.rhoDSq : Int) = ofI out.du * ofI out.du + ofI out.dv * ofI out.dv := by
      have hnn : 0 ≤ out.du * out.du + out.dv * out.dv := by
        have h1 : 0 ≤ out.du * out.du := vk2_int_sq_nonneg out.du
        have h2 : 0 ≤ out.dv * out.dv := vk2_int_sq_nonneg out.dv
        omega
      have hEq : (out.rhoDSq : Int) = out.du * out.du + out.dv * out.dv := by
        change ((out.du * out.du + out.dv * out.dv).toNat : Int) = _
        exact Int.toNat_of_nonneg hnn
      have hR := vk2_ofInt_eq hEq
      simpa only [Rat.intCast_add, Rat.intCast_mul, CReal.ofRat_add, CReal.ofRat_mul] using hR
    have hLoc := vk2_frame_local_of_lincomb hs α β lam
    have hDu : ofI out.du = ofI d.x * ofI s.ux + ofI d.y * ofI s.uy + ofI d.z * ofI s.uz := by
      simp [out, vkHlrComputeCurvedSilh, ofI, Rat.intCast_add, Rat.intCast_mul,
        CReal.ofRat_add, CReal.ofRat_mul]
    have hDv : ofI out.dv = ofI d.x * ofI s.vx + ofI d.y * ofI s.vy + ofI d.z * ofI s.vz := by
      simp [out, vkHlrComputeCurvedSilh, ofI, Rat.intCast_add, Rat.intCast_mul,
        CReal.ofRat_add, CReal.ofRat_mul]
    constructor
    · unfold vkHlrSurfEvalReal
      rw [show vkHlrSurfLocalReal s p = (α * (sc * sc), β * (sc * sc), lam * (sc * sc)) from hLoc]
      simp only [hk, vkHlrSurfCylinder, vkHlrSurfPlane, Nat.reduceEqDiff, ↓reduceIte]
      change (α * (sc * sc)) * (α * (sc * sc)) + (β * (sc * sc)) * (β * (sc * sc)) -
        (sc * ofI s.r1) * (sc * ofI s.r1) = 0
      dsimp only [α, β, invNorm]; grind
    · unfold vkHlrGradDotViewReal vkHlrSurfGradReal
      rw [show vkHlrSurfLocalReal s p = (α * (sc * sc), β * (sc * sc), lam * (sc * sc)) from hLoc]
      simp only [hk, vkHlrSurfCylinder, vkHlrSurfPlane, Nat.reduceEqDiff, ↓reduceIte]
      dsimp only [α, β, invNorm]; grind
  · intro hk
    have hr2Pos : (0 : CReal) < ofI s.r2 := vk2_ofInt_pos (by
      have hT := hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
      have := hT.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hk
      omega)
    have hr2Ne : ofI s.r2 ≠ 0 := fun h0 => hr2Pos.2 h0.symm
    constructor
    · simp only [out, vkHlrComputeCurvedSilh, hk, vkHlrSurfCone,
        vkHlrSurfCylinder, Nat.reduceEqDiff, ↓reduceIte]
      constructor
      · intro h2; split at h2
        · assumption
        · split at h2 <;> simp at h2
      · intro hlt; simp [hlt]
    · intro cphi sphi lam hunit hgraze α β p
      have hLoc := vk2_frame_local_of_lincomb hs α β lam
      have hDu : ofI out.du = ofI d.x * ofI s.ux + ofI d.y * ofI s.uy + ofI d.z * ofI s.uz := by
        simp [out, vkHlrComputeCurvedSilh, ofI, Rat.intCast_add, Rat.intCast_mul,
          CReal.ofRat_add, CReal.ofRat_mul]
      have hDv : ofI out.dv = ofI d.x * ofI s.vx + ofI d.y * ofI s.vy + ofI d.z * ofI s.vz := by
        simp [out, vkHlrComputeCurvedSilh, ofI, Rat.intCast_add, Rat.intCast_mul,
          CReal.ofRat_add, CReal.ofRat_mul]
      have hDw : ofI out.dw = ofI d.x * ofI s.wx + ofI d.y * ofI s.wy + ofI d.z * ofI s.wz := by
        simp [out, vkHlrComputeCurvedSilh, ofI, Rat.intCast_add, Rat.intCast_mul,
          CReal.ofRat_add, CReal.ofRat_mul]
      constructor
      · unfold vkHlrSurfEvalReal
        rw [show vkHlrSurfLocalReal s p = (α * (sc * sc), β * (sc * sc), lam * (sc * sc)) from hLoc]
        simp only [hk, vkHlrSurfCone, vkHlrSurfPlane, vkHlrSurfCylinder, Nat.reduceEqDiff,
          ↓reduceIte]
        dsimp only [α, β]; grind
      · unfold vkHlrGradDotViewReal vkHlrSurfGradReal
        rw [show vkHlrSurfLocalReal s p = (α * (sc * sc), β * (sc * sc), lam * (sc * sc)) from hLoc]
        simp only [hk, vkHlrSurfCone, vkHlrSurfPlane, vkHlrSurfCylinder, Nat.reduceEqDiff,
          ↓reduceIte]
        dsimp only [α, β]; grind
  · intro hk
    refine ⟨by simp [out, vkHlrComputeCurvedSilh, hk, vkHlrSurfSphere,
      vkHlrSurfCylinder, vkHlrSurfCone], fun p hOn hPl => ?_⟩
    have hNorm := vk2_frame_normSq_local hs p
    have hDot := vk2_frame_dot_local hs p d
    have hPnx : out.planeNx = d.x := by
      simp [out, vkHlrComputeCurvedSilh, hk, vkHlrSurfSphere, vkHlrSurfCylinder, vkHlrSurfCone]
    have hPny : out.planeNy = d.y := by
      simp [out, vkHlrComputeCurvedSilh, hk, vkHlrSurfSphere, vkHlrSurfCylinder, vkHlrSurfCone]
    have hPnz : out.planeNz = d.z := by
      simp [out, vkHlrComputeCurvedSilh, hk, vkHlrSurfSphere, vkHlrSurfCylinder, vkHlrSurfCone]
    rw [hPnx, hPny, hPnz] at hPl
    constructor
    · unfold vkHlrSurfEvalReal
      simp only [hk, vkHlrSurfSphere, vkHlrSurfPlane, vkHlrSurfCylinder, vkHlrSurfCone,
        Nat.reduceEqDiff, ↓reduceIte]
      grind
    · unfold vkHlrGradDotViewReal vkHlrSurfGradReal
      simp only [hk, vkHlrSurfSphere, vkHlrSurfPlane, vkHlrSurfCylinder, vkHlrSurfCone,
        Nat.reduceEqDiff, ↓reduceIte]
      simp only [Rat.intCast_add, Rat.intCast_mul, CReal.ofRat_add, CReal.ofRat_mul] at hDot
      grind
  · intro hk
    have hOutEq : out.rOuter = s.r1 + s.r2 ∧ out.rInner = s.r1 - s.r2 := by
      simp only [out, vkHlrComputeCurvedSilh, hk, vkHlrSurfTorus,
        vkHlrSurfCylinder, vkHlrSurfCone, vkHlrSurfSphere, Nat.reduceEqDiff, ↓reduceIte]
      split <;> exact ⟨rfl, rfl⟩
    refine ⟨hOutEq.1, hOutEq.2, fun hrhoNe sgnRad sgnDir hSR hSD => ?_⟩
    dsimp only
    let rad := ofI s.r1 + sgnRad * ofI s.r2
    let invNorm := (cSqrt (ofI (out.rhoDSq : Int)))⁻¹
    let α := sgnDir * rad * (-ofI out.dv) * invNorm * sc⁻¹
    let β := sgnDir * rad * ofI out.du * invNorm * sc⁻¹
    let p : Pt3 :=
      ( ofI s.cx + α * ofI s.ux + β * ofI s.vx
      , ofI s.cy + α * ofI s.uy + β * ofI s.vy
      , ofI s.cz + α * ofI s.uz + β * ofI s.vz )
    have hrhoPos : 0 < out.rhoDSq := Nat.pos_of_ne_zero hrhoNe
    have hrhoR : (0 : CReal) < ofI (out.rhoDSq : Int) := vk2_ofInt_pos (by omega)
    have hSq : cSqrt (ofI (out.rhoDSq : Int)) * cSqrt (ofI (out.rhoDSq : Int)) =
        ofI (out.rhoDSq : Int) := cSqrt_mul_self hrhoR.1
    have hSqrtNe : cSqrt (ofI (out.rhoDSq : Int)) ≠ 0 := fun h0 => by
      rw [h0, CReal.mul_zero] at hSq; exact hrhoR.2 hSq
    have hrhoDef : ofI (out.rhoDSq : Int) = ofI out.du * ofI out.du + ofI out.dv * ofI out.dv := by
      have hnn : 0 ≤ out.du * out.du + out.dv * out.dv := by
        have h1 : 0 ≤ out.du * out.du := vk2_int_sq_nonneg out.du
        have h2 : 0 ≤ out.dv * out.dv := vk2_int_sq_nonneg out.dv
        omega
      have hEq : (out.rhoDSq : Int) = out.du * out.du + out.dv * out.dv := by
        change ((out.du * out.du + out.dv * out.dv).toNat : Int) = _
        exact Int.toNat_of_nonneg hnn
      have hR := vk2_ofInt_eq hEq
      simpa only [Rat.intCast_add, Rat.intCast_mul, CReal.ofRat_add, CReal.ofRat_mul] using hR
    have hLoc0 := vk2_frame_local_of_lincomb hs α β 0
    have hLoc : vkHlrSurfLocalReal s p = (α * (sc * sc), β * (sc * sc), 0) := by
      simpa only [p, CReal.zero_mul, CReal.add_zero] using hLoc0
    have hDu : ofI out.du = ofI d.x * ofI s.ux + ofI d.y * ofI s.uy + ofI d.z * ofI s.uz := by
      simp [out, vkHlrComputeCurvedSilh, ofI, Rat.intCast_add, Rat.intCast_mul,
        CReal.ofRat_add, CReal.ofRat_mul]
    have hDv : ofI out.dv = ofI d.x * ofI s.vx + ofI d.y * ofI s.vy + ofI d.z * ofI s.vz := by
      simp [out, vkHlrComputeCurvedSilh, ofI, Rat.intCast_add, Rat.intCast_mul,
        CReal.ofRat_add, CReal.ofRat_mul]
    have h4 : CReal.ofRat 4 = (4 : CReal) := rfl
    constructor
    · unfold vkHlrSurfEvalReal
      rw [hLoc]
      simp only [hk, vkHlrSurfTorus, vkHlrSurfPlane, vkHlrSurfCylinder, vkHlrSurfCone,
        vkHlrSurfSphere, Nat.reduceEqDiff, ↓reduceIte, h4]
      dsimp only [α, β, invNorm, rad]; grind
    · unfold vkHlrGradDotViewReal vkHlrSurfGradReal
      rw [hLoc]
      simp only [hk, vkHlrSurfTorus, vkHlrSurfPlane, vkHlrSurfCylinder, vkHlrSurfCone,
        vkHlrSurfSphere, Nat.reduceEqDiff, ↓reduceIte]
      dsimp only [α, β, invNorm, rad]; grind

/-! ## 2. Exact `CReal` Ray-Quadric Root Existence, Soundness & Completeness -/

/-- Exact `CReal` polynomial identity along ray `R(t)` for all planes & quadrics (`kind ≤ 3`). -/
public theorem vkhlr_ray_quadric_poly_eq {r : VkHlrRayOccInModel} {s : VkHlrSurfModel}
    (hk : s.kind ≤ vkHlrSurfSphere) (t : CReal) :
    let out := vkHlrComputeRayOcc r s
    vkHlrSurfEvalReal s (vkHlrRayAtReal r t) =
      CReal.ofRat (out.coefA : Rat) * (t * t) +
      CReal.ofRat (out.coefB : Rat) * t +
      CReal.ofRat (out.coefC : Rat) := by
  have hkC : s.kind = 0 ∨ s.kind = 1 ∨ s.kind = 2 ∨ s.kind = 3 := by
    unfold vkHlrSurfSphere at hk; omega
  have h0 : CReal.ofRat ((0 : Int) : Rat) = (0 : CReal) := rfl
  have h2 : CReal.ofRat ((2 : Int) : Rat) = (2 : CReal) := rfl
  rcases hkC with hk0 | hk0 | hk0 | hk0 <;>
    (simp only [vkHlrComputeRayOcc, vkHlrSurfEvalReal, vkHlrSurfLocalReal, vkHlrRayAtReal,
      hk0, vkHlrSurfPlane, vkHlrSurfCylinder, vkHlrSurfCone, vkHlrSurfSphere,
      Nat.reduceEqDiff, ↓reduceIte, Rat.intCast_add, Rat.intCast_sub, Rat.intCast_mul,
      CReal.ofRat_add, CReal.ofRat_sub, CReal.ofRat_mul, h0, h2]; grind)

/-- Exact membership predicate for a clipped rational interval `(pa/qa, pb/qb)` with endpoint flags.
-/
@[expose] public noncomputable def VkHlrInClippedIv (emptyIv : Bool) (pa qa acl pb qb bcl aEqB :
  Nat)
    (t : CReal) : Prop :=
  emptyIv = false ∧
  let a := CReal.ofRat (pa : Rat) / CReal.ofRat (qa : Rat)
  let b := CReal.ofRat (pb : Rat) / CReal.ofRat (qb : Rat)
  (if acl ≠ 0 then a ≤ t else a < t) ∧
  (if bcl ≠ 0 then t ≤ b else t < b) ∧
  (aEqB ≠ 0 → a = b)

/-- Exact equivalence between `VkHlrRayParamInAdmissible` and `VkHlrInClippedIv` (`kind ≤ 3`). -/
private theorem vkhlr_clip_fold {P : CReal → Prop}
    (hNatCrossLt : ∀ (p1 q1 p2 q2 : Nat), 1 ≤ q1 → 1 ≤ q2 →
      (CReal.ofRat (p1 : Rat) / CReal.ofRat (q1 : Rat) <
        CReal.ofRat (p2 : Rat) / CReal.ofRat (q2 : Rat) ↔ p1 * q2 < p2 * q1))
    (hNatCrossEq : ∀ (p1 q1 p2 q2 : Nat), 1 ≤ q1 → 1 ≤ q2 →
      (CReal.ofRat (p1 : Rat) / CReal.ofRat (q1 : Rat) =
        CReal.ofRat (p2 : Rat) / CReal.ofRat (q2 : Rat) ↔ p1 * q2 = p2 * q1))
    (res : Bool × Nat × Nat × Nat × Nat × Nat × Nat)
    (hqa1 : 1 ≤ res.2.2.1) (hqb1 : 1 ≤ res.2.2.2.2.2.1)
    (hacl1 : res.2.2.2.1 ≤ 1) (hbcl1 : res.2.2.2.2.2.2 ≤ 1)
    (hPreIff : ∀ t : CReal, P t ↔
      res.1 = false ∧
      (if res.2.2.2.1 ≠ 0 then CReal.ofRat (res.2.1 : Rat) / CReal.ofRat (res.2.2.1 : Rat) ≤ t
       else CReal.ofRat (res.2.1 : Rat) / CReal.ofRat (res.2.2.1 : Rat) < t) ∧
      (if res.2.2.2.2.2.2 ≠ 0 then
         t ≤ CReal.ofRat (res.2.2.2.2.1 : Rat) / CReal.ofRat (res.2.2.2.2.2.1 : Rat)
       else t < CReal.ofRat (res.2.2.2.2.1 : Rat) / CReal.ofRat (res.2.2.2.2.2.1 : Rat))) :
    let final :=
      if res.1 then (true, res.2.1, res.2.2.1, res.2.2.2.1, res.2.2.2.2.1, res.2.2.2.2.2.1,
        res.2.2.2.2.2.2, 0)
      else if res.2.1 * res.2.2.2.2.2.1 > res.2.2.2.2.1 * res.2.2.1 then
        (true, res.2.1, res.2.2.1, res.2.2.2.1, res.2.2.2.2.1, res.2.2.2.2.2.1,
          res.2.2.2.2.2.2, 0)
      else if res.2.1 * res.2.2.2.2.2.1 = res.2.2.2.2.1 * res.2.2.1 then
        if res.2.2.2.1 ≠ 0 ∧ res.2.2.2.2.2.2 ≠ 0 then
          (false, res.2.1, res.2.2.1, res.2.2.2.1, res.2.2.2.2.1, res.2.2.2.2.2.1,
            res.2.2.2.2.2.2, 1)
        else (true, res.2.1, res.2.2.1, res.2.2.2.1, res.2.2.2.2.1, res.2.2.2.2.2.1,
          res.2.2.2.2.2.2, 0)
      else (false, res.2.1, res.2.2.1, res.2.2.2.1, res.2.2.2.2.1, res.2.2.2.2.2.1,
        res.2.2.2.2.2.2, 0)
    (∀ t : CReal, P t ↔
      VkHlrInClippedIv final.1 final.2.1 final.2.2.1 final.2.2.2.1 final.2.2.2.2.1
        final.2.2.2.2.2.1 final.2.2.2.2.2.2.1 final.2.2.2.2.2.2.2 t) ∧
    (final.1 = false →
      1 ≤ final.2.2.1 ∧ 1 ≤ final.2.2.2.2.2.1 ∧
      final.2.2.2.1 ≤ 1 ∧ final.2.2.2.2.2.2.1 ≤ 1 ∧ final.2.2.2.2.2.2.2 ≤ 1 ∧
      let a := CReal.ofRat (final.2.1 : Rat) / CReal.ofRat (final.2.2.1 : Rat)
      let b := CReal.ofRat (final.2.2.2.2.1 : Rat) / CReal.ofRat (final.2.2.2.2.2.1 : Rat)
      (final.2.2.2.2.2.2.2 ≠ 0 → a = b ∧ final.2.2.2.1 ≠ 0 ∧ final.2.2.2.2.2.2.1 ≠ 0) ∧
      (final.2.2.2.2.2.2.2 = 0 → a < b)) := by
  rcases res with ⟨empty0, pa, qa, acl, pb, qb, bcl⟩
  dsimp only at hqa1 hqb1 hacl1 hbcl1 hPreIff ⊢
  cases empty0
  · simp only [Bool.false_eq_true, ↓reduceIte]
    by_cases hGt : pa * qb > pb * qa
    · have hGtR : CReal.ofRat (pb : Rat) / CReal.ofRat (qb : Rat) <
          CReal.ofRat (pa : Rat) / CReal.ofRat (qa : Rat) :=
        (hNatCrossLt pb qb pa qa hqb1 hqa1).mpr hGt
      simp only [hGt, ↓reduceIte, VkHlrInClippedIv, Bool.true_eq_false, false_and]
      refine ⟨fun t => ?_, fun h => absurd h (by decide)⟩
      rw [hPreIff t]; simp only [true_and, iff_false]
      intro ⟨h1, h2⟩; split at h1 <;> split at h2 <;> grind
    · by_cases hEq : pa * qb = pb * qa
      · have hEqR := (hNatCrossEq pa qa pb qb hqa1 hqb1).mpr hEq
        by_cases hBoth : acl ≠ 0 ∧ bcl ≠ 0
        · rw [ite_eq_right hGt, ite_eq_left hEq, ite_eq_left hBoth]
          dsimp only
          refine ⟨fun t => ?_, fun _ => ⟨hqa1, hqb1, hacl1, hbcl1, by omega,
            fun _ => ⟨hEqR, hBoth.1, hBoth.2⟩, fun h => absurd h (by decide)⟩⟩
          rw [hPreIff t]; simp [VkHlrInClippedIv, hEqR]
        · rw [ite_eq_right hGt, ite_eq_left hEq, ite_eq_right hBoth]
          dsimp only
          refine ⟨fun t => ?_, fun h => absurd h (by decide)⟩
          rw [hPreIff t]; simp only [VkHlrInClippedIv, Bool.true_eq_false, false_and,
            true_and, iff_false]
          intro ⟨h1, h2⟩
          by_cases ha : acl ≠ 0
          · have hb : ¬ bcl ≠ 0 := fun hb => hBoth ⟨ha, hb⟩
            rw [ite_eq_left ha] at h1; rw [ite_eq_right hb] at h2; grind
          · rw [ite_eq_right ha] at h1; split at h2 <;> grind
      · have hLt : pa * qb < pb * qa := by omega
        have hLtR := (hNatCrossLt pa qa pb qb hqa1 hqb1).mpr hLt
        rw [ite_eq_right hGt, ite_eq_right hEq]
        dsimp only
        refine ⟨fun t => ?_, fun _ => ⟨hqa1, hqb1, hacl1, hbcl1, by omega,
          fun h => absurd rfl h, fun _ => hLtR⟩⟩
        rw [hPreIff t]; simp [VkHlrInClippedIv]
  · simp only [↓reduceIte, VkHlrInClippedIv, Bool.true_eq_false, false_and]
    refine ⟨fun t => ?_, fun h => absurd h (by decide)⟩
    rw [hPreIff t]; simp

public theorem vkhlr_clipInterval_iff {r : VkHlrRayOccInModel} {s : VkHlrSurfModel}
    (hOk : VkHlrRayOccOk r s) (_hk : s.kind ≤ vkHlrSurfSphere) :
    let rx := r.ox - s.cx; let ry := r.oy - s.cy; let rz := r.oz - s.cz
    let ozl := rx * s.wx + ry * s.wy + rz * s.wz
    let dzl := r.dx * s.wx + r.dy * s.wy + r.dz * s.wz
    let iv := vkHlrClipInterval ozl dzl r.tNum r.tDen r.hasSlab r.zLo r.zHi
    (∀ t : CReal, VkHlrRayParamInAdmissible r s t ↔
      VkHlrInClippedIv iv.1 iv.2.1 iv.2.2.1 iv.2.2.2.1 iv.2.2.2.2.1 iv.2.2.2.2.2.1
        iv.2.2.2.2.2.2.1 iv.2.2.2.2.2.2.2 t) ∧
    (iv.1 = false →
      1 ≤ iv.2.2.1 ∧ 1 ≤ iv.2.2.2.2.2.1 ∧
      iv.2.2.2.1 ≤ 1 ∧ iv.2.2.2.2.2.2.1 ≤ 1 ∧ iv.2.2.2.2.2.2.2 ≤ 1 ∧
      let a := CReal.ofRat (iv.2.1 : Rat) / CReal.ofRat (iv.2.2.1 : Rat)
      let b := CReal.ofRat (iv.2.2.2.2.1 : Rat) / CReal.ofRat (iv.2.2.2.2.2.1 : Rat)
      (iv.2.2.2.2.2.2.2 ≠ 0 → a = b ∧ iv.2.2.2.1 ≠ 0 ∧ iv.2.2.2.2.2.2.1 ≠ 0) ∧
      (iv.2.2.2.2.2.2.2 = 0 → a < b)) := by
  intro rx ry rz ozl dzl iv
  have htNumPos : 0 < r.tNum := by have := hOk.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1; omega
  have htDenPos : 0 < r.tDen := by have := hOk.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1; omega
  have htDenR : (0 : CReal) < CReal.ofRat (r.tDen : Rat) := vk2_ofNat_pos htDenPos
  have htTgtPos : (0 : CReal) < CReal.ofRat (r.tNum : Rat) / CReal.ofRat (r.tDen : Rat) := by
    rw [vk2_lt_div_iff htDenR, CReal.zero_mul]; exact vk2_ofNat_pos htNumPos
  have hLzEq : ∀ t : CReal, (vkHlrSurfLocalReal s (vkHlrRayAtReal r t)).2.2 =
      CReal.ofRat (ozl : Rat) + t * CReal.ofRat (dzl : Rat) := by
    intro t
    simp only [vkHlrSurfLocalReal, vkHlrRayAtReal, ozl, dzl, rx, ry, rz,
      Rat.intCast_add, Rat.intCast_sub, Rat.intCast_mul,
      CReal.ofRat_add, CReal.ofRat_sub, CReal.ofRat_mul]
    grind
  have hZeroDiv1 : CReal.ofRat ((0 : Nat) : Rat) / CReal.ofRat ((1 : Nat) : Rat) = 0 := by
    change (0 : CReal) / (1 : CReal) = 0
    rw [CReal.div_eq_mul_inv, CReal.zero_mul]
  have hZeroDiv1' : CReal.ofRat 0 / CReal.ofRat 1 = (0 : CReal) := hZeroDiv1
  have hNatCrossLt : ∀ (p1 q1 p2 q2 : Nat), 0 < q1 → 0 < q2 →
      (CReal.ofRat (p1 : Rat) / CReal.ofRat (q1 : Rat) <
       CReal.ofRat (p2 : Rat) / CReal.ofRat (q2 : Rat) ↔ p1 * q2 < p2 * q1) := by
    intro p1 q1 p2 q2 hq1 hq2
    rw [vk2_div_lt_iff (vk2_ofNat_pos hq1),
        show CReal.ofRat (p2 : Rat) / CReal.ofRat (q2 : Rat) * CReal.ofRat (q1 : Rat) =
          (CReal.ofRat (p2 : Rat) * CReal.ofRat (q1 : Rat)) / CReal.ofRat (q2 : Rat) by
          rw [CReal.div_eq_mul_inv, CReal.div_eq_mul_inv]; grind,
        vk2_lt_div_iff (vk2_ofNat_pos hq2)]
    rw [← CReal.ofRat_mul, ← CReal.ofRat_mul, ← Rat.natCast_mul, ← Rat.natCast_mul]
    constructor
    · intro hlt
      apply Classical.byContradiction; intro hge
      have hle : p2 * q1 ≤ p1 * q2 := Nat.le_of_not_lt hge
      have hleR : CReal.ofRat ((p2 * q1 : Nat) : Rat) ≤ CReal.ofRat ((p1 * q2 : Nat) : Rat) :=
        (CReal.ofRat_le_iff _ _).mpr (Rat.natCast_le_natCast.mpr hle)
      exact (vk2_creal_lt_iff _ _).mp hlt |>.2 hleR
    · intro hlt
      have h1 := vk2_ofInt_lt (a := ((p1 * q2 : Nat) : Int)) (b := ((p2 *
        q1 : Nat) : Int)) (by omega)
      rwa [Rat.intCast_natCast, Rat.intCast_natCast] at h1
  have hNatCrossEq : ∀ (p1 q1 p2 q2 : Nat), 0 < q1 → 0 < q2 →
      (CReal.ofRat (p1 : Rat) / CReal.ofRat (q1 : Rat) =
       CReal.ofRat (p2 : Rat) / CReal.ofRat (q2 : Rat) ↔ p1 * q2 = p2 * q1) := by
    intro p1 q1 p2 q2 hq1 hq2
    have hq1Ne : CReal.ofRat (q1 : Rat) ≠ 0 := fun h => (vk2_ofNat_pos hq1).2 h.symm
    have hq2Ne : CReal.ofRat (q2 : Rat) ≠ 0 := fun h => (vk2_ofNat_pos hq2).2 h.symm
    constructor
    · intro h
      have hmul : CReal.ofRat ((p1 * q2 : Nat) : Rat) = CReal.ofRat ((p2 * q1 : Nat) : Rat) := by
        rw [Rat.natCast_mul, Rat.natCast_mul, CReal.ofRat_mul, CReal.ofRat_mul]
        have h1 := congrArg (· * (CReal.ofRat (q1 : Rat) * CReal.ofRat (q2 : Rat))) h
        rw [CReal.div_eq_mul_inv, CReal.div_eq_mul_inv] at h1; grind
      have hrat := CReal.ofRat_inj.mp hmul
      exact Rat.natCast_inj.mp hrat
    · intro h
      have hmul : CReal.ofRat (p1 : Rat) * CReal.ofRat (q2 : Rat) =
          CReal.ofRat (p2 : Rat) * CReal.ofRat (q1 : Rat) := by
        rw [← CReal.ofRat_mul, ← CReal.ofRat_mul, ← Rat.natCast_mul, ← Rat.natCast_mul, h]
      rw [CReal.div_eq_mul_inv, CReal.div_eq_mul_inv]; grind
  by_cases hSl0 : r.hasSlab = 0
  · refine ⟨fun t => ?_, fun _ => ?_⟩
    · simp only [iv, vkHlrClipInterval, hSl0, ↓reduceIte, VkHlrRayParamInAdmissible,
        VkHlrInClippedIv, ne_eq, not_true_eq_false, false_implies, and_true, true_and,
        hZeroDiv1]
    · simp only [iv, vkHlrClipInterval, hSl0, ↓reduceIte, hZeroDiv1]
      exact ⟨by omega, by omega, by omega, by omega, by omega, fun h => absurd rfl h,
        fun _ => htTgtPos⟩
  · have hSlabOk := hOk.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 hSl0
    have hZle : ¬ r.zLo > r.zHi := by omega
    by_cases hDz0 : dzl = 0
    · by_cases hOut : ozl < r.zLo ∨ ozl > r.zHi
      · refine ⟨fun t => ?_, fun hf => ?_⟩
        · simp only [iv, vkHlrClipInterval, hSl0, hZle, hDz0, hOut, ↓reduceIte, decide_true,
            VkHlrRayParamInAdmissible, VkHlrInClippedIv, Bool.true_eq_false, false_and, iff_false]
          intro ⟨_, _, hS⟩
          have hS' := hS hSl0; rw [hLzEq t, hDz0] at hS'
          have h0 : t * CReal.ofRat ((0 : Int) : Rat) = 0 := CReal.mul_zero t
          rw [h0, CReal.add_zero] at hS'
          rcases hOut with hlt | hgt
          · exact (vk2_creal_lt_iff _ _).mp (vk2_ofInt_lt hlt) |>.2 hS'.1
          · exact (vk2_creal_lt_iff _ _).mp (vk2_ofInt_lt hgt) |>.2 hS'.2
        · simp only [iv, vkHlrClipInterval, hSl0, hZle, hDz0, hOut, ↓reduceIte, decide_true,
            Bool.true_eq_false] at hf
      · refine ⟨fun t => ?_, fun _ => ?_⟩
        · simp only [iv, vkHlrClipInterval, hSl0, hZle, hDz0, hOut, ↓reduceIte, decide_false,
            VkHlrRayParamInAdmissible, VkHlrInClippedIv, hZeroDiv1, ne_eq, not_true_eq_false,
            false_implies, and_true, true_and]
          constructor
          · intro ⟨h1, h2, _⟩; exact ⟨h1, h2⟩
          · intro ⟨h1, h2⟩
            refine ⟨h1, h2, fun _ => ?_⟩
            rw [hLzEq t, hDz0, show t * CReal.ofRat ((0 : Int) : Rat) = 0 from CReal.mul_zero t,
                CReal.add_zero]
            exact ⟨vk2_ofInt_le (by omega), vk2_ofInt_le (by omega)⟩
        · simp only [iv, vkHlrClipInterval, hSl0, hZle, hDz0, hOut, ↓reduceIte, decide_false,
            hZeroDiv1]
          exact ⟨by omega, by omega, by omega, by omega, by omega, fun h => absurd rfl h,
            fun _ => htTgtPos⟩
    · -- Nonzero dzl (either dzl > 0 or dzl < 0): clean unified slab-endpoint proof!
      have hDzCases : dzl > 0 ∨ dzl < 0 := by omega
      -- Compute the exact slab-clipped (empty0, pa, qa, acl, pb, qb, bcl)
      have hPre :
          let res :=
            if dzl > 0 then
              let (pa1, qa1, acl1) :=
                if r.zLo > ozl then ((r.zLo - ozl).toNat, dzl.toNat, 1) else (0, 1, 0)
              if r.zHi ≤ ozl then (true, pa1, qa1, acl1, r.tNum, r.tDen, 0)
              else
                let sh := (r.zHi - ozl).toNat
                if sh * r.tDen < r.tNum * dzl.toNat then (false, pa1, qa1, acl1, sh, dzl.toNat, 1)
                else (false, pa1, qa1, acl1, r.tNum, r.tDen, 0)
            else
              let ndz := (-dzl).toNat
              let (pa1, qa1, acl1) :=
                if ozl > r.zHi then ((ozl - r.zHi).toNat, ndz, 1) else (0, 1, 0)
              if ozl ≤ r.zLo then (true, pa1, qa1, acl1, r.tNum, r.tDen, 0)
              else
                let sh := (ozl - r.zLo).toNat
                if sh * r.tDen < r.tNum * ndz then (false, pa1, qa1, acl1, sh, ndz, 1)
                else (false, pa1, qa1, acl1, r.tNum, r.tDen, 0)
          1 ≤ res.2.2.1 ∧ 1 ≤ res.2.2.2.2.2.1 ∧
          res.2.2.2.1 ≤ 1 ∧ res.2.2.2.2.2.2 ≤ 1 ∧
          (∀ t : CReal, VkHlrRayParamInAdmissible r s t ↔
            res.1 = false ∧
            (if res.2.2.2.1 ≠ 0 then
               CReal.ofRat (res.2.1 : Rat) / CReal.ofRat (res.2.2.1 : Rat) ≤ t
             else CReal.ofRat (res.2.1 : Rat) / CReal.ofRat (res.2.2.1 : Rat) < t) ∧
            (if res.2.2.2.2.2.2 ≠ 0 then
               t ≤ CReal.ofRat (res.2.2.2.2.1 : Rat) / CReal.ofRat (res.2.2.2.2.2.1 : Rat)
             else t <
               CReal.ofRat (res.2.2.2.2.1 : Rat) / CReal.ofRat (res.2.2.2.2.2.1 : Rat))) := by
        rcases hDzCases with hDp | hDn
        · have hdzPosR : (0 : CReal) < CReal.ofRat (dzl : Rat) := vk2_ofInt_pos hDp
          have hdzNatEq : CReal.ofRat ((dzl.toNat : Nat) : Rat) = CReal.ofRat (dzl : Rat) := by
            rw [← Rat.intCast_natCast, Int.toNat_of_nonneg (by omega)]
          have hHi : r.zHi ≤ ozl ∨ ozl < r.zHi := by omega
          rcases hHi with hHiLe | hHiGt
          · simp only [hDp, ↓reduceIte, hHiLe]
            refine ⟨by split <;> omega, by omega, by split <;> omega, by omega, fun t => ?_⟩
            simp only [Bool.true_eq_false, false_and, iff_false]
            intro ⟨ht0, _, hS⟩
            have hS' := (hS hSl0).2; rw [hLzEq t] at hS'
            have htd : (0 : CReal) < t * CReal.ofRat (dzl : Rat) := vk2_mul_pos ht0 hdzPosR
            have hle : CReal.ofRat (r.zHi : Rat) ≤ CReal.ofRat (ozl : Rat) := vk2_ofInt_le hHiLe
            grind
          · have hNotLe : ¬ r.zHi ≤ ozl := by omega
            have hshEq : CReal.ofRat (((r.zHi - ozl).toNat : Nat) : Rat) =
                CReal.ofRat (r.zHi : Rat) - CReal.ofRat (ozl : Rat) := by
              rw [← Rat.intCast_natCast, Int.toNat_of_nonneg (by omega), Rat.intCast_sub,
                CReal.ofRat_sub]
            simp only [hDp, ↓reduceIte, hNotLe]
            refine ⟨by by_cases h1 : r.zLo > ozl <;> by_cases h2 : (r.zHi -
              ozl).toNat * r.tDen < r.tNum * dzl.toNat <;> simp [h1, h2] <;> omega,
              by by_cases h1 : r.zLo > ozl <;> by_cases h2 : (r.zHi -
                ozl).toNat * r.tDen < r.tNum * dzl.toNat <;> simp [h1, h2] <;> omega,
              by by_cases h1 : r.zLo > ozl <;> by_cases h2 : (r.zHi -
                ozl).toNat * r.tDen < r.tNum * dzl.toNat <;> simp [h1, h2] <;> omega,
              by by_cases h1 : r.zLo > ozl <;> by_cases h2 : (r.zHi -
                ozl).toNat * r.tDen < r.tNum * dzl.toNat <;> simp [h1, h2] <;> omega,
              fun t => ?_⟩
            have hLoIff : (0 : CReal) < t ∧
              CReal.ofRat (r.zLo : Rat) ≤ CReal.ofRat (ozl : Rat) + t * CReal.ofRat (dzl : Rat) ↔
                (if (if r.zLo > ozl then 1 else 0) ≠ 0 then
                   CReal.ofRat ((if r.zLo > ozl then (r.zLo - ozl).toNat else 0) : Rat) /
                   CReal.ofRat ((if r.zLo > ozl then dzl.toNat else 1) : Rat) ≤ t
                 else
                   CReal.ofRat ((if r.zLo > ozl then (r.zLo - ozl).toNat else 0) : Rat) /
                   CReal.ofRat ((if r.zLo > ozl then dzl.toNat else 1) : Rat) < t) := by
              by_cases hLo : r.zLo > ozl
              · simp only [hLo, ↓reduceIte, ne_eq, Nat.one_ne_zero, not_false_eq_true, hdzNatEq]
                have hNumEq : CReal.ofRat (((r.zLo - ozl).toNat : Nat) : Rat) =
                    CReal.ofRat (r.zLo : Rat) - CReal.ofRat (ozl : Rat) := by
                  rw [← Rat.intCast_natCast, Int.toNat_of_nonneg (by omega), Rat.intCast_sub,
                    CReal.ofRat_sub]
                rw [hNumEq, vk2_div_le_iff hdzPosR]
                have hPosDiff : (0 : CReal) < CReal.ofRat (r.zLo : Rat) -
                  CReal.ofRat (ozl : Rat) := by
                  have := vk2_ofInt_lt hLo; grind
                constructor
                · intro ⟨_, h⟩; grind
                · intro h
                  refine ⟨?_, by grind⟩
                  have htPos : (0 : CReal) < t * CReal.ofRat (dzl : Rat) := by grind
                  apply Classical.byContradiction; intro hle0
                  have htle : t ≤ 0 := vk2_le_of_not_gt hle0
                  have hm : t * CReal.ofRat (dzl : Rat) ≤ 0 := by
                    have := CReal.mul_le_mul_of_nonneg_right htle hdzPosR.1; rwa [CReal.zero_mul] at
                      this
                  exact (vk2_creal_lt_iff _ _).mp htPos |>.2 hm
              · simp only [hLo, ↓reduceIte, ne_eq, not_true_eq_false, hZeroDiv1']
                have hle : CReal.ofRat (r.zLo : Rat) ≤
                  CReal.ofRat (ozl : Rat) := vk2_ofInt_le (by omega)
                constructor
                · intro ⟨h1, _⟩; exact h1
                · intro h1; exact ⟨h1, by have := vk2_mul_pos h1 hdzPosR; grind⟩
            have hHiIff : t < CReal.ofRat (r.tNum : Rat) / CReal.ofRat (r.tDen : Rat) ∧
                CReal.ofRat (ozl : Rat) + t * CReal.ofRat (dzl : Rat) ≤ CReal.ofRat (r.zHi : Rat) ↔
                (if (if (r.zHi - ozl).toNat * r.tDen < r.tNum * dzl.toNat then 1 else 0) ≠ 0 then
                   t ≤ CReal.ofRat ((if (r.zHi -
                     ozl).toNat * r.tDen < r.tNum * dzl.toNat then (r.zHi -
                       ozl).toNat else r.tNum) : Rat) /
                       CReal.ofRat ((if (r.zHi -
                         ozl).toNat * r.tDen < r.tNum * dzl.toNat then dzl.toNat else r.tDen) : Rat)
                 else
                   t < CReal.ofRat ((if (r.zHi -
                     ozl).toNat * r.tDen < r.tNum * dzl.toNat then (r.zHi -
                       ozl).toNat else r.tNum) : Rat) /
                       CReal.ofRat ((if (r.zHi -
                         ozl).toNat * r.tDen < r.tNum *
                           dzl.toNat then dzl.toNat else r.tDen) : Rat)) := by
              have hSlt := hNatCrossLt (r.zHi -
                ozl).toNat dzl.toNat r.tNum r.tDen (by omega) htDenPos
              have hZhiLe : CReal.ofRat (ozl : Rat) +
                t * CReal.ofRat (dzl : Rat) ≤ CReal.ofRat (r.zHi : Rat) ↔
                  t ≤ CReal.ofRat ((r.zHi - ozl).toNat : Rat) / CReal.ofRat (dzl.toNat : Rat) := by
                rw [hshEq, hdzNatEq, vk2_le_div_iff hdzPosR]; constructor <;> intro h <;> grind
              rw [hZhiLe]
              by_cases hC : (r.zHi - ozl).toNat * r.tDen < r.tNum * dzl.toNat
              · have hltR := hSlt.mpr hC
                simp only [hC, ↓reduceIte, ne_eq, Nat.one_ne_zero, not_false_eq_true]
                constructor
                · intro ⟨_, h2⟩; exact h2
                · intro h2; exact ⟨by grind, h2⟩
              · have hgeR : CReal.ofRat (r.tNum : Rat) / CReal.ofRat (r.tDen : Rat) ≤
                    CReal.ofRat ((r.zHi - ozl).toNat : Rat) / CReal.ofRat (dzl.toNat : Rat) :=
                  vk2_le_of_not_gt (fun h => hC (hSlt.mp h))
                simp only [hC, ↓reduceIte, ne_eq, not_true_eq_false]
                constructor
                · intro ⟨h1, _⟩; exact h1
                · intro h1; exact ⟨h1, by grind⟩
            have hMainIff : VkHlrRayParamInAdmissible r s t ↔
                ((0 < t ∧
                  CReal.ofRat (r.zLo : Rat) ≤ CReal.ofRat (ozl : Rat) +
                    t * CReal.ofRat (dzl : Rat)) ∧
                 (t < CReal.ofRat (r.tNum : Rat) / CReal.ofRat (r.tDen : Rat) ∧
                  CReal.ofRat (ozl : Rat) +
                    t * CReal.ofRat (dzl : Rat) ≤ CReal.ofRat (r.zHi : Rat))) := by
              unfold VkHlrRayParamInAdmissible
              constructor
              · intro ⟨h1, h2, hS⟩
                have hS' := hS hSl0; rw [hLzEq t] at hS'
                exact ⟨⟨h1, hS'.1⟩, ⟨h2, hS'.2⟩⟩
              · intro ⟨⟨h1, h3⟩, ⟨h2, h4⟩⟩
                exact ⟨h1, h2, fun _ => by rw [hLzEq t]; exact ⟨h3, h4⟩⟩
            rw [hMainIff, hLoIff, hHiIff]
            by_cases hLo : r.zLo > ozl <;>
              by_cases hC : (r.zHi - ozl).toNat * r.tDen < r.tNum * dzl.toNat <;>
              simp [hLo, hC]
        · -- Mirror case dzl < 0
          have hNotDp : ¬ dzl > 0 := by omega
          have hndzGt0 : 0 < -dzl := Int.neg_pos_of_neg hDn
          have hndzPosR : (0 : CReal) < CReal.ofRat ((-dzl) : Rat) := vk2_ofInt_pos hndzGt0
          have hndzPos : (0 : CReal) < -CReal.ofRat (dzl : Rat) := by
            have hneg : CReal.ofRat ((-dzl : Int) : Rat) = -CReal.ofRat (dzl : Rat) := by
              rw [Rat.intCast_neg]; exact CReal.ofRat_neg _
            exact hneg ▸ hndzPosR
          have hndzNatEq : CReal.ofRat (((-dzl).toNat : Nat) : Rat) = -CReal.ofRat (dzl : Rat) := by
            have h1 : CReal.ofRat ((((-dzl).toNat : Nat) : Int) : Rat) =
              CReal.ofRat ((-dzl : Int) : Rat) := by
              rw [Int.toNat_of_nonneg (Int.le_of_lt hndzGt0)]
            rwa [Rat.intCast_natCast, Rat.intCast_neg, CReal.ofRat_neg] at h1
          have hLo : ozl ≤ r.zLo ∨ r.zLo < ozl := by omega
          rcases hLo with hLoLe | hLoGt
          · simp only [hNotDp, ↓reduceIte, hLoLe]
            refine ⟨by split <;> omega, by omega, by split <;> omega, by omega, fun t => ?_⟩
            simp only [Bool.true_eq_false, false_and, iff_false]
            intro ⟨ht0, _, hS⟩
            have hS' := (hS hSl0).1; rw [hLzEq t] at hS'
            have htd : (0 : CReal) < t * (-CReal.ofRat (dzl : Rat)) := vk2_mul_pos ht0 hndzPos
            have hle : CReal.ofRat (ozl : Rat) ≤ CReal.ofRat (r.zLo : Rat) := vk2_ofInt_le hLoLe
            grind
          · have hNotLe : ¬ ozl ≤ r.zLo := by omega
            have hshEq : CReal.ofRat (((ozl - r.zLo).toNat : Nat) : Rat) =
                CReal.ofRat (ozl : Rat) - CReal.ofRat (r.zLo : Rat) := by
              have h1 : CReal.ofRat ((((ozl - r.zLo).toNat : Nat) : Int) : Rat) =
                  CReal.ofRat ((ozl - r.zLo : Int) : Rat) := by
                rw [Int.toNat_of_nonneg (by omega)]
              rwa [Rat.intCast_natCast, Rat.intCast_sub, CReal.ofRat_sub] at h1
            simp only [hNotDp, ↓reduceIte, hNotLe]
            refine ⟨by by_cases h1 : ozl > r.zHi <;> by_cases h2 : (ozl -
              r.zLo).toNat * r.tDen < r.tNum * (-dzl).toNat <;> simp [h1, h2] <;> omega,
              by by_cases h1 : ozl > r.zHi <;> by_cases h2 : (ozl -
                r.zLo).toNat * r.tDen < r.tNum * (-dzl).toNat <;> simp [h1, h2] <;> omega,
              by by_cases h1 : ozl > r.zHi <;> by_cases h2 : (ozl -
                r.zLo).toNat * r.tDen < r.tNum * (-dzl).toNat <;> simp [h1, h2] <;> omega,
              by by_cases h1 : ozl > r.zHi <;> by_cases h2 : (ozl -
                r.zLo).toNat * r.tDen < r.tNum * (-dzl).toNat <;> simp [h1, h2] <;> omega,
              fun t => ?_⟩
            have hLoIff : (0 : CReal) < t ∧
              CReal.ofRat (ozl : Rat) + t * CReal.ofRat (dzl : Rat) ≤ CReal.ofRat (r.zHi : Rat) ↔
                (if (if ozl > r.zHi then 1 else 0) ≠ 0 then
                   CReal.ofRat ((if ozl > r.zHi then (ozl - r.zHi).toNat else 0) : Rat) /
                   CReal.ofRat ((if ozl > r.zHi then (-dzl).toNat else 1) : Rat) ≤ t
                 else
                   CReal.ofRat ((if ozl > r.zHi then (ozl - r.zHi).toNat else 0) : Rat) /
                   CReal.ofRat ((if ozl > r.zHi then (-dzl).toNat else 1) : Rat) < t) := by
              by_cases hHi : ozl > r.zHi
              · simp only [hHi, ↓reduceIte, ne_eq, Nat.one_ne_zero, not_false_eq_true, hndzNatEq]
                have hNumEq : CReal.ofRat (((ozl - r.zHi).toNat : Nat) : Rat) =
                    CReal.ofRat (ozl : Rat) - CReal.ofRat (r.zHi : Rat) := by
                  rw [← Rat.intCast_natCast, Int.toNat_of_nonneg (by omega), Rat.intCast_sub,
                    CReal.ofRat_sub]
                rw [hNumEq, vk2_div_le_iff hndzPos]
                have hPosDiff : (0 : CReal) < CReal.ofRat (ozl : Rat) -
                  CReal.ofRat (r.zHi : Rat) := by
                  have := vk2_ofInt_lt hHi; grind
                constructor
                · intro ⟨_, h⟩; grind
                · intro h
                  refine ⟨?_, by grind⟩
                  have htPos : (0 : CReal) < t * (-CReal.ofRat (dzl : Rat)) := by grind
                  apply Classical.byContradiction; intro hle0
                  have htle : t ≤ 0 := vk2_le_of_not_gt hle0
                  have hm : t * (-CReal.ofRat (dzl : Rat)) ≤ 0 := by
                    have := CReal.mul_le_mul_of_nonneg_right htle hndzPos.1; rwa [CReal.zero_mul] at
                      this
                  exact (vk2_creal_lt_iff _ _).mp htPos |>.2 hm
              · simp only [hHi, ↓reduceIte, ne_eq, not_true_eq_false, hZeroDiv1']
                have hle : CReal.ofRat (ozl : Rat) ≤
                  CReal.ofRat (r.zHi : Rat) := vk2_ofInt_le (by omega)
                constructor
                · intro ⟨h1, _⟩; exact h1
                · intro h1; exact ⟨h1, by have := vk2_mul_pos h1 hndzPos; grind⟩
            have hHiIff : t < CReal.ofRat (r.tNum : Rat) / CReal.ofRat (r.tDen : Rat) ∧
                CReal.ofRat (r.zLo : Rat) ≤ CReal.ofRat (ozl : Rat) + t * CReal.ofRat (dzl : Rat) ↔
                (if (if (ozl - r.zLo).toNat * r.tDen < r.tNum * (-dzl).toNat then 1 else 0) ≠ 0 then
                   t ≤ CReal.ofRat ((if (ozl -
                     r.zLo).toNat * r.tDen < r.tNum * (-dzl).toNat then (ozl -
                       r.zLo).toNat else r.tNum) : Rat) /
                       CReal.ofRat ((if (ozl -
                         r.zLo).toNat * r.tDen < r.tNum *
                           (-dzl).toNat then (-dzl).toNat else r.tDen) : Rat)
                 else
                   t < CReal.ofRat ((if (ozl -
                     r.zLo).toNat * r.tDen < r.tNum * (-dzl).toNat then (ozl -
                       r.zLo).toNat else r.tNum) : Rat) /
                       CReal.ofRat ((if (ozl -
                         r.zLo).toNat * r.tDen < r.tNum *
                           (-dzl).toNat then (-dzl).toNat else r.tDen) : Rat)) := by
              have hSlt := hNatCrossLt (ozl -
                r.zLo).toNat (-dzl).toNat r.tNum r.tDen (by omega) htDenPos
              have hZloLe : CReal.ofRat (r.zLo : Rat) ≤ CReal.ofRat (ozl : Rat) +
                t * CReal.ofRat (dzl : Rat) ↔
                  t ≤ CReal.ofRat ((ozl -
                    r.zLo).toNat : Rat) / CReal.ofRat ((-dzl).toNat : Rat) := by
                rw [hshEq, hndzNatEq, vk2_le_div_iff hndzPos]; constructor <;> intro h <;> grind
              rw [hZloLe]
              by_cases hC : (ozl - r.zLo).toNat * r.tDen < r.tNum * (-dzl).toNat
              · have hltR := hSlt.mpr hC
                simp only [hC, ↓reduceIte, ne_eq, Nat.one_ne_zero, not_false_eq_true]
                constructor
                · intro ⟨_, h2⟩; exact h2
                · intro h2; exact ⟨by grind, h2⟩
              · have hgeR : CReal.ofRat (r.tNum : Rat) / CReal.ofRat (r.tDen : Rat) ≤
                    CReal.ofRat ((ozl - r.zLo).toNat : Rat) / CReal.ofRat ((-dzl).toNat : Rat) :=
                  vk2_le_of_not_gt (fun h => hC (hSlt.mp h))
                simp only [hC, ↓reduceIte, ne_eq, not_true_eq_false]
                constructor
                · intro ⟨h1, _⟩; exact h1
                · intro h1; exact ⟨h1, by grind⟩
            have hMainIff : VkHlrRayParamInAdmissible r s t ↔
                ((0 < t ∧
                  CReal.ofRat (ozl : Rat) +
                    t * CReal.ofRat (dzl : Rat) ≤ CReal.ofRat (r.zHi : Rat)) ∧
                 (t < CReal.ofRat (r.tNum : Rat) / CReal.ofRat (r.tDen : Rat) ∧
                  CReal.ofRat (r.zLo : Rat) ≤ CReal.ofRat (ozl : Rat) +
                    t * CReal.ofRat (dzl : Rat))) := by
              unfold VkHlrRayParamInAdmissible
              constructor
              · intro ⟨h1, h2, hS⟩
                have hS' := hS hSl0; rw [hLzEq t] at hS'
                exact ⟨⟨h1, hS'.2⟩, ⟨h2, hS'.1⟩⟩
              · intro ⟨⟨h1, h4⟩, ⟨h2, h3⟩⟩
                exact ⟨h1, h2, fun _ => by rw [hLzEq t]; exact ⟨h3, h4⟩⟩
            rw [hMainIff, hLoIff, hHiIff]
            by_cases hHi : ozl > r.zHi <;>
              by_cases hC : (ozl - r.zLo).toNat * r.tDen < r.tNum * (-dzl).toNat <;>
              simp [hHi, hC]
      -- Now fold the final pa/qa vs pb/qb comparison in vkHlrClipInterval!
      dsimp only [iv, vkHlrClipInterval]
      simp only [hSl0, hZle, hDz0, ↓reduceIte]
      exact vkhlr_clip_fold hNatCrossLt hNatCrossEq _
        hPre.1 hPre.2.1 hPre.2.2.1 hPre.2.2.2.1 hPre.2.2.2.2

/-- Compact 9-case root-existence iff for `vkHlrQuadRootCount` on `a < b` (zero heartbeat bloat). -/
private theorem vk2_quad_root_count_pos_iff {sa sb vaN vbN acl bcl dzN : Nat}
    {a b tv r1 r2 : CReal}
    (habLt : a < b) (hr12 : r1 ≤ r2) (hMid : r1 + r2 = 2 * tv)
    (hsaC : sa = 0 ∨ sa = 1 ∨ sa = 2) (hsbC : sb = 0 ∨ sb = 1 ∨ sb = 2)
    (hsa0 : sa = 0 → r1 < a ∧ a < r2) (hsa1 : sa = 1 → a = r1 ∨ a = r2)
    (hsa2 : sa = 2 → a < r1 ∨ r2 < a)
    (hsb0 : sb = 0 → r1 < b ∧ b < r2) (hsb1 : sb = 1 → b = r1 ∨ b = r2)
    (hsb2 : sb = 2 → b < r1 ∨ r2 < b)
    (hvaIff : vaN ≠ 0 ↔ a < tv) (hvbIff : vbN ≠ 0 ↔ tv < b) :
    let c0 : Nat :=
      if sa = 0 ∧ sb = 2 then 1
      else if sa = 2 ∧ sb = 0 then 1
      else if sa = 1 ∧ sb = 2 ∧ vaN ≠ 0 then 1
      else if sa = 2 ∧ sb = 1 ∧ vbN ≠ 0 then 1
      else if sa = 2 ∧ sb = 2 ∧ vaN ≠ 0 ∧ vbN ≠ 0 then (if dzN ≠ 0 then 1 else 2)
      else 0
    let c1 := if acl ≠ 0 ∧ sa = 1 then c0 + 1 else c0
    let c2 := if bcl ≠ 0 ∧ sb = 1 then c1 + 1 else c1
    ((if c2 > 2 then 2 else c2) > 0 ↔
      ((if acl ≠ 0 then a ≤ r1 else a < r1) ∧ (if bcl ≠ 0 then r1 ≤ b else r1 < b)) ∨
      ((if acl ≠ 0 then a ≤ r2 else a < r2) ∧ (if bcl ≠ 0 then r2 ≤ b else r2 < b))) := by
  intro c0 c1 c2
  have hCapPos : ∀ n : Nat, (if n > 2 then 2 else n) > 0 ↔ n > 0 := fun n => by split <;> omega
  rw [hCapPos]
  rcases hsaC with rfl | rfl | rfl <;> rcases hsbC with rfl | rfl | rfl
  · have haN := hsa0 rfl; have hbN := hsb0 rfl
    have hc2 : c2 = 0 := by simp [c2, c1, c0]
    rw [hc2]; simp only [gt_iff_lt, Nat.lt_irrefl, false_iff, not_or]
    constructor <;> (intro ⟨h1, h2⟩; split at h1 <;> split at h2 <;> grind)
  · have haN := hsa0 rfl; have hbZ := hsb1 rfl
    have hbEq : b = r2 := by rcases hbZ with h | h <;> grind
    by_cases hbcl : bcl ≠ 0
    · have hc2 : c2 = 1 := by simp [c2, c1, c0, hbcl]
      rw [hc2]; simp only [gt_iff_lt, Nat.zero_lt_one, true_iff]
      right; exact ⟨by split <;> grind, by rw [ite_eq_left hbcl, ← hbEq]; exact CReal.le_refl _⟩
    · have hc2 : c2 = 0 := by simp [c2, c1, c0, hbcl]
      rw [hc2]; simp only [gt_iff_lt, Nat.lt_irrefl, false_iff, not_or]
      constructor <;> (intro ⟨h1, h2⟩; rw [ite_eq_right hbcl] at h2; split at h1 <;> grind)
  · have haN := hsa0 rfl; have hbP := hsb2 rfl
    have hr2Lt : r2 < b := by rcases hbP with h | h <;> grind
    have hc2 : c2 = 1 := by simp [c2, c1, c0]
    rw [hc2]; simp only [gt_iff_lt, Nat.zero_lt_one, true_iff]
    right; constructor <;> (split <;> grind)
  · have haZ := hsa1 rfl; have hbN := hsb0 rfl
    have haEq : a = r1 := by rcases haZ with h | h <;> grind
    by_cases hacl : acl ≠ 0
    · have hc2 : c2 = 1 := by simp [c2, c1, c0, hacl]
      rw [hc2]; simp only [gt_iff_lt, Nat.zero_lt_one, true_iff]
      left; exact ⟨by rw [ite_eq_left hacl, ← haEq]; exact CReal.le_refl _, by split <;> grind⟩
    · have hc2 : c2 = 0 := by simp [c2, c1, c0, hacl]
      rw [hc2]; simp only [gt_iff_lt, Nat.lt_irrefl, false_iff, not_or]
      constructor <;> (intro ⟨h1, h2⟩; rw [ite_eq_right hacl] at h1; split at h2 <;> grind)
  · have haZ := hsa1 rfl; have hbZ := hsb1 rfl
    have haEq : a = r1 := by rcases haZ with h | h <;> grind
    have hbEq : b = r2 := by rcases hbZ with h | h <;> grind
    by_cases hacl : acl ≠ 0
    · have hc2 : c2 > 0 := by dsimp only [c2, c1, c0]; simp [hacl]; split <;> omega
      simp only [hc2, true_iff]
      left; exact ⟨by rw [ite_eq_left hacl, ← haEq]; exact CReal.le_refl _, by split <;> grind⟩
    · by_cases hbcl : bcl ≠ 0
      · have hc2 : c2 = 1 := by simp [c2, c1, c0, hacl, hbcl]
        rw [hc2]; simp only [gt_iff_lt, Nat.zero_lt_one, true_iff]
        right
        exact ⟨by rw [ite_eq_right hacl]; grind, by
          rw [ite_eq_left hbcl, ← hbEq]; exact CReal.le_refl _⟩
      · have hc2 : c2 = 0 := by simp [c2, c1, c0, hacl, hbcl]
        rw [hc2]; simp only [gt_iff_lt, Nat.lt_irrefl, false_iff, not_or]
        constructor <;>
          (intro ⟨h1, h2⟩; rw [ite_eq_right hacl] at h1; rw [ite_eq_right hbcl] at h2; grind)
  · have haZ := hsa1 rfl; have hbP := hsb2 rfl
    have hbGt : r2 < b := by rcases haZ with h1 | h1 <;> rcases hbP with h2 | h2 <;> grind
    by_cases hva : vaN ≠ 0
    · have hatv := hvaIff.mp hva
      have haEq : a = r1 := by rcases haZ with h | h <;> grind
      have hr2Gt : a < r2 := by grind
      have hc2 : c2 > 0 := by dsimp only [c2, c1, c0]; simp [hva]; split <;> omega
      simp only [hc2, true_iff]
      right; constructor <;> (split <;> grind)
    · have hge : tv ≤ a := vk2_le_of_not_gt (fun h => hva (hvaIff.mpr h))
      have haEq : a = r2 := by rcases haZ with h | h <;> grind
      by_cases hacl : acl ≠ 0
      · have hc2 : c2 = 1 := by simp [c2, c1, c0, hva, hacl]
        rw [hc2]; simp only [gt_iff_lt, Nat.zero_lt_one, true_iff]
        right; exact ⟨by rw [ite_eq_left hacl, ← haEq]; exact CReal.le_refl _, by split <;> grind⟩
      · have hc2 : c2 = 0 := by simp [c2, c1, c0, hva, hacl]
        rw [hc2]; simp only [gt_iff_lt, Nat.lt_irrefl, false_iff, not_or]
        constructor <;> (intro ⟨h1, h2⟩; rw [ite_eq_right hacl] at h1; grind)
  · have haP := hsa2 rfl; have hbN := hsb0 rfl
    have hr1Gt : a < r1 := by rcases haP with h | h <;> grind
    have hc2 : c2 = 1 := by simp [c2, c1, c0]
    rw [hc2]; simp only [gt_iff_lt, Nat.zero_lt_one, true_iff]
    left; constructor <;> (split <;> grind)
  · have haP := hsa2 rfl; have hbZ := hsb1 rfl
    have haLt : a < r1 := by rcases haP with h1 | h1 <;> rcases hbZ with h2 | h2 <;> grind
    by_cases hvb : vbN ≠ 0
    · have htvb := hvbIff.mp hvb
      have hbEq : b = r2 := by rcases hbZ with h | h <;> grind
      have hr1Lt : r1 < b := by grind
      have hc2 : c2 > 0 := by dsimp only [c2, c1, c0]; simp [hvb]; split <;> omega
      simp only [hc2, true_iff]
      left; constructor <;> (split <;> grind)
    · have hle : b ≤ tv := vk2_le_of_not_gt (fun h => hvb (hvbIff.mpr h))
      have hbEq : b = r1 := by rcases hbZ with h | h <;> grind
      by_cases hbcl : bcl ≠ 0
      · have hc2 : c2 = 1 := by simp [c2, c1, c0, hvb, hbcl]
        rw [hc2]; simp only [gt_iff_lt, Nat.zero_lt_one, true_iff]
        left; exact ⟨by split <;> grind, by rw [ite_eq_left hbcl, ← hbEq]; exact CReal.le_refl _⟩
      · have hc2 : c2 = 0 := by simp [c2, c1, c0, hvb, hbcl]
        rw [hc2]; simp only [gt_iff_lt, Nat.lt_irrefl, false_iff, not_or]
        constructor <;> (intro ⟨h1, h2⟩; rw [ite_eq_right hbcl] at h2; grind)
  · have haP := hsa2 rfl; have hbP := hsb2 rfl
    by_cases hva : vaN ≠ 0
    · by_cases hvb : vbN ≠ 0
      · have hatv := hvaIff.mp hva; have htvb := hvbIff.mp hvb
        have haLt : a < r1 := by rcases haP with h | h <;> grind
        have hbGt : r2 < b := by rcases hbP with h | h <;> grind
        have hc2 : c2 > 0 := by dsimp only [c2, c1, c0]; simp [hva, hvb]; split <;> omega
        simp only [hc2, true_iff]
        left; constructor <;> (split <;> grind)
      · have hle : b ≤ tv := vk2_le_of_not_gt (fun h => hvb (hvbIff.mpr h))
        have hlt1 : b < r1 := by rcases hbP with h | h <;> grind
        have hc2 : c2 = 0 := by simp [c2, c1, c0, hva, hvb]
        rw [hc2]; simp only [gt_iff_lt, Nat.lt_irrefl, false_iff, not_or]
        constructor <;> (intro ⟨h1, h2⟩; split at h2 <;> grind)
    · have hge : tv ≤ a := vk2_le_of_not_gt (fun h => hva (hvaIff.mpr h))
      have hgt2 : r2 < a := by rcases haP with h | h <;> grind
      have hc2 : c2 = 0 := by simp [c2, c1, c0, hva]
      rw [hc2]; simp only [gt_iff_lt, Nat.lt_irrefl, false_iff, not_or]
      constructor <;> (intro ⟨h1, h2⟩; split at h1 <;> grind)

/-- Exact `CReal` soundness & completeness of `vkHlrUpwardQuadRoots` for `ap > 0`! -/
public theorem vkhlr_upwardQuadRoots_exact {ap bp cp : Int} {pa qa acl pb qb bcl aEqB : Nat}
    (hap : 0 < ap) (hqa : 1 ≤ qa) (hqb : 1 ≤ qb)
    (hacl1 : acl ≤ 1) (hbcl1 : bcl ≤ 1) (haeq1 : aEqB ≤ 1)
    (hIvEq : aEqB ≠ 0 →
      CReal.ofRat (pa : Rat) / CReal.ofRat (qa : Rat) =
        CReal.ofRat (pb : Rat) / CReal.ofRat (qb : Rat) ∧ acl ≠ 0 ∧ bcl ≠ 0)
    (hIvLt : aEqB = 0 →
      CReal.ofRat (pa : Rat) / CReal.ofRat (qa : Rat) <
        CReal.ofRat (pb : Rat) / CReal.ofRat (qb : Rat)) :
    let res := vkHlrUpwardQuadRoots ap bp cp pa qa acl pb qb bcl aEqB
    (res.2 > 0 ↔
      ∃ t : CReal,
        VkHlrInClippedIv false pa qa acl pb qb bcl aEqB t ∧
        CReal.ofRat (ap : Rat) * (t * t) + CReal.ofRat (bp : Rat) * t +
          CReal.ofRat (cp : Rat) = 0) := by
  intro res
  let ofI (v : Int) : CReal := CReal.ofRat (v : Rat)
  let A := ofI ap; let B := ofI bp; let C := ofI cp
  let a := CReal.ofRat (pa : Rat) / CReal.ofRat (qa : Rat)
  let b := CReal.ofRat (pb : Rat) / CReal.ofRat (qb : Rat)
  let Q (t : CReal) : CReal := A * (t * t) + B * t + C
  have hApos : (0 : CReal) < A := vk2_ofInt_pos hap
  have hAne : A ≠ 0 := fun h0 => hApos.2 h0.symm
  have hqaPos : (0 : CReal) < CReal.ofRat (qa : Rat) := vk2_ofNat_pos hqa
  have hqbPos : (0 : CReal) < CReal.ofRat (qb : Rat) := vk2_ofNat_pos hqb
  have hDiscDef : ofI (bp * bp - 4 * ap * cp) = B * B - (4 : CReal) * A * C := by
    simp only [ofI, A, B, C, Rat.intCast_sub, Rat.intCast_mul, CReal.ofRat_sub, CReal.ofRat_mul]
    rfl
  have hSignQ : ∀ (p q : Nat), 1 ≤ q →
      let x := CReal.ofRat (p : Rat) / CReal.ofRat (q : Rat)
      (vkHlrSignQuadRat ap bp cp p q = 0 ↔ Q x < 0) ∧
      (vkHlrSignQuadRat ap bp cp p q = 1 ↔ Q x = 0) ∧
      (vkHlrSignQuadRat ap bp cp p q = 2 ↔ 0 < Q x) := by
    intro p q hq x
    have hqPos : (0 : CReal) < CReal.ofRat (q : Rat) := vk2_ofNat_pos hq
    have hq2Pos : (0 : CReal) < CReal.ofRat (q : Rat) *
      CReal.ofRat (q : Rat) := vk2_mul_pos hqPos hqPos
    have hqNe : CReal.ofRat (q : Rat) ≠ 0 := fun h => hqPos.2 h.symm
    let v : Int := ap * ((p : Int) * (p : Int)) + bp * ((p : Int) * (q : Int)) +
      cp * ((q : Int) * (q : Int))
    have hvEq : ofI v = Q x * (CReal.ofRat (q : Rat) * CReal.ofRat (q : Rat)) := by
      simp only [v, ofI, Q, A, B, C, x, Rat.intCast_add, Rat.intCast_mul, Rat.intCast_natCast,
        CReal.ofRat_add, CReal.ofRat_mul, CReal.div_eq_mul_inv]
      grind
    have hLtIff : v < 0 ↔ Q x < 0 := by
      constructor
      · intro hlt
        have hltR : ofI v < (0 : CReal) := vk2_ofInt_lt hlt
        rw [hvEq] at hltR
        apply Classical.byContradiction; intro hge
        have hge0 : 0 ≤ Q x := vk2_le_of_not_gt hge
        exact (vk2_creal_lt_iff _ _).mp hltR |>.2 (vk2_mul_nonneg hge0 hq2Pos.1)
      · intro hlt
        have hm := vk2_mul_lt_of_pos_right hlt hq2Pos
        rw [CReal.zero_mul, ← hvEq] at hm
        apply Classical.byContradiction; intro hge
        have hge0 : 0 ≤ ofI v := vk2_ofInt_le (Int.not_lt.mp hge)
        exact (vk2_creal_lt_iff _ _).mp hm |>.2 hge0
    have hEqIff : v = 0 ↔ Q x = 0 := by
      constructor
      · intro h0
        have h0R : ofI v = 0 := by rw [h0]; rfl
        rw [hvEq] at h0R
        exact (CReal.mul_eq_zero_iff.mp h0R).resolve_right (fun h => hq2Pos.2 h.symm)
      · intro h0
        rw [h0, CReal.zero_mul] at hvEq
        exact Rat.intCast_inj.mp (CReal.ofRat_inj.mp hvEq)
    unfold vkHlrSignQuadRat
    refine ⟨?_, ?_, ?_⟩
    · by_cases h1 : v < 0
      · simp [v, h1, hLtIff.mp h1]
      · by_cases h2 : v = 0 <;> simp [v, h1, h2, mt hLtIff.mpr h1]
    · by_cases h1 : v < 0
      · have hL := hLtIff.mp h1
        have hNe0 : ¬ Q x = 0
          := fun h0 => (vk2_creal_lt_iff _ _).mp hL |>.2 (by rw [h0]; exact CReal.le_refl _)
        simp [v, h1, hNe0]
      · by_cases h2 : v = 0
        · simp [v, h2, hEqIff.mp h2]
        · simp [v, h1, h2, mt hEqIff.mpr h2]
    · by_cases h1 : v < 0
      · have hL := hLtIff.mp h1
        have hNotGt : ¬ (0 : CReal) < Q x := fun hgt => (vk2_creal_lt_iff _ _).mp hL |>.2 hgt.1
        rw [ite_eq_left h1]; simp [hNotGt]
      · by_cases h2 : v = 0
        · have hE := hEqIff.mp h2
          have hNotGt : ¬ (0 : CReal) < Q x
            := fun hgt => (vk2_creal_lt_iff _ _).mp hgt |>.2 (by rw [hE]; exact CReal.le_refl _)
          rw [ite_eq_right h1, ite_eq_left h2]; simp [hNotGt]
        · have hgt : 0 < v := by have hge := Int.not_lt.mp h1; omega
          have hgtR : (0 : CReal) < ofI v := vk2_ofInt_pos hgt
          rw [hvEq] at hgtR
          have hQgt : 0 < Q x := by
            apply Classical.byContradiction; intro hle
            have hle0 : Q x ≤ 0 := vk2_le_of_not_gt hle
            have hm : Q x * (CReal.ofRat (q : Rat) * CReal.ofRat (q : Rat)) ≤ 0 := by
              have := CReal.mul_le_mul_of_nonneg_right hle0 hq2Pos.1; rwa [CReal.zero_mul] at this
            exact (vk2_creal_lt_iff _ _).mp hgtR |>.2 hm
          rw [ite_eq_right h1, ite_eq_right h2]; simp [hQgt]
  -- Case 1: Discriminant strictly negative (`bp^2 < 4*ap*cp`)!
  by_cases hDneg : cp > 0 ∧ bp * bp < 4 * ap * cp
  · have hRes0 : res.2 = 0 := by simp [res, vkHlrUpwardQuadRoots, hDneg]
    rw [hRes0]; simp only [gt_iff_lt, Nat.lt_irrefl, false_iff, not_exists]
    intro t ⟨_, hQt⟩
    have h4AC : B * B < (4 : CReal) * A * C := by
      have h := vk2_ofInt_lt hDneg.2
      have h4 : CReal.ofRat ((4 : Int) : Rat) = (4 : CReal) := rfl
      simpa only [A, B, C, ofI, Rat.intCast_mul, CReal.ofRat_mul, h4] using h
    have hComp : (4 : CReal) * A * Q t = (2 * A * t + B) * (2 * A * t + B) +
      ((4 : CReal) * A * C - B * B) := by
      dsimp only [Q]; grind
    have hSq0 := vk2_sq_nonneg (2 * A * t + B)
    have hQ0 : (4 : CReal) * A * Q t = 0 := by rw [show Q t = 0 from hQt, CReal.mul_zero]
    grind
  · -- Discriminant non-negative (`Δ = B^2 - 4*A*C ≥ 0`): exact roots r1 ≤ r2!
    have hDnnInt : 0 ≤ bp * bp - 4 * ap * cp := by
      by_cases hc : cp > 0
      · have : ¬ bp * bp < 4 * ap * cp := fun h => hDneg ⟨hc, h⟩
        omega
      · have h1 : 0 ≤ bp * bp := vk2_int_sq_nonneg bp
        have h2 : 4 * ap * cp ≤ 0 := by
          have : 0 ≤ -cp := by omega
          have : 0 ≤ (4 * ap) * (-cp) := Int.mul_nonneg (by omega) this
          rw [Int.mul_neg] at this; omega
        omega
    let Δ : CReal := B * B - (4 : CReal) * A * C
    have hΔ0 : (0 : CReal) ≤ Δ := by
      have h1 : (0 : CReal) ≤ ofI (bp * bp - 4 * ap * cp) := vk2_ofInt_le hDnnInt
      rwa [hDiscDef] at h1
    let sd : CReal := cSqrt Δ
    have hsd0 : (0 : CReal) ≤ sd := cSqrt_nonneg Δ
    have hsdSq : sd * sd = Δ := cSqrt_mul_self hΔ0
    let tv : CReal := -B / (2 * A)
    let r1 : CReal := (-B - sd) / (2 * A)
    let r2 : CReal := (-B + sd) / (2 * A)
    have h2Apos : (0 : CReal) < 2 * A := by
      have : (0 : CReal) < (2 : CReal) := vk2_ofInt_pos (by decide)
      exact vk2_mul_pos this hApos
    have h2Ane : (2 : CReal) * A ≠ 0 := fun h => h2Apos.2 h.symm
    have hFactor : ∀ t : CReal, Q t = A * (t - r1) * (t - r2) := by
      intro t
      simp only [Q, r1, r2, CReal.div_eq_mul_inv]
      have hsd' : sd * sd = B * B - (4 : CReal) * A * C := hsdSq
      grind
    have hr12 : r1 ≤ r2 := by
      have h : (-B - sd) ≤ (-B + sd) := by grind
      have := CReal.mul_le_mul_of_nonneg_right h (vk2_inv_pos h2Apos).1
      simpa only [r1, r2, CReal.div_eq_mul_inv] using this
    have hMid : r1 + r2 = 2 * tv := by
      simp only [r1, r2, tv, CReal.div_eq_mul_inv]; grind
    have hRootIff : ∀ t : CReal, Q t = 0 ↔ t = r1 ∨ t = r2 := by
      intro t; rw [hFactor t]
      constructor
      · intro h0
        rcases CReal.mul_eq_zero_iff.mp h0 with h1 | h2
        · rcases CReal.mul_eq_zero_iff.mp h1 with hA0 | hr10
          · exact absurd hA0 hAne
          · exact Or.inl (CReal.sub_eq_zero_iff.mp hr10)
        · exact Or.inr (CReal.sub_eq_zero_iff.mp h2)
      · intro h; rcases h with rfl | rfl <;> grind
    have hNegIff : ∀ t : CReal, Q t < 0 ↔ r1 < t ∧ t < r2 := by
      intro t; rw [hFactor t]
      constructor
      · intro hlt
        constructor
        · apply Classical.byContradiction; intro hle
          have h1 : t ≤ r1 := vk2_le_of_not_gt hle
          have hnn : 0 ≤ A * (t - r1) * (t - r2) := by
            have hn1 : 0 ≤ -(t - r1) := by grind
            have hn2 : 0 ≤ -(t - r2) := by grind
            have hm := vk2_mul_nonneg hApos.1 (vk2_mul_nonneg hn1 hn2)
            grind
          exact (vk2_creal_lt_iff _ _).mp hlt |>.2 hnn
        · apply Classical.byContradiction; intro hge
          have h2 : r2 ≤ t := vk2_le_of_not_gt hge
          have hnn : 0 ≤ A * (t - r1) * (t - r2) := by
            have hp1 : 0 ≤ t - r1 := by grind
            have hp2 : 0 ≤ t - r2 := by grind
            have hm := vk2_mul_nonneg hApos.1 (vk2_mul_nonneg hp1 hp2)
            grind
          exact (vk2_creal_lt_iff _ _).mp hlt |>.2 hnn
      · intro ⟨h1, h2⟩
        have hp1 : 0 < t - r1 := by grind
        have hp2 : 0 < r2 - t := by grind
        have hm := vk2_mul_pos hApos (vk2_mul_pos hp1 hp2)
        have heq : A * (t - r1) * (t - r2) = -(A * ((t - r1) * (r2 - t))) := by grind
        rw [heq]; grind
    have hPosIff : ∀ t : CReal, 0 < Q t ↔ t < r1 ∨ r2 < t := by
      intro t
      constructor
      · intro hgt
        apply Classical.byContradiction; intro hnor
        have h1 : r1 ≤ t := vk2_le_of_not_gt (fun h => hnor (Or.inl h))
        have h2 : t ≤ r2 := vk2_le_of_not_gt (fun h => hnor (Or.inr h))
        have hle : Q t ≤ 0 := by
          rw [hFactor t]
          have hm := vk2_mul_nonneg hApos.1 (vk2_mul_nonneg (show 0 ≤ t -
            r1 by grind) (show 0 ≤ r2 - t by grind))
          have heq : A * (t - r1) * (t - r2) = -(A * ((t - r1) * (r2 - t))) := by grind
          grind
        exact (vk2_creal_lt_iff _ _).mp hgt |>.2 hle
      · intro h
        rw [hFactor t]
        rcases h with hlt | hgt
        · have hm := vk2_mul_pos hApos (vk2_mul_pos (show 0 < r1 - t by grind) (show 0 < r2 -
            t by grind))
          have heq : A * (t - r1) * (t - r2) = A * ((r1 - t) * (r2 - t)) := by grind
          rwa [heq]
        · have hm := vk2_mul_pos hApos (vk2_mul_pos (show 0 < t - r1 by grind) (show 0 < t -
            r2 by grind))
          have heq : A * (t - r1) * (t - r2) = A * ((t - r1) * (t - r2)) := by grind
          rwa [heq]
    -- Vertex comparisons `va ↔ a < tv`, `vb ↔ tv < b`
    have h2aNat : CReal.ofRat ((2 * ap.toNat : Nat) : Rat) = 2 * A := by
      have hapEq : ((2 * ap.toNat : Nat) : Int) = 2 * ap := by omega
      have h1 : CReal.ofRat (((2 * ap.toNat : Nat) : Int) : Rat) = CReal.ofRat ((2 *
        ap : Int) : Rat) := by
        rw [hapEq]
      rw [Rat.intCast_natCast, Rat.intCast_mul, CReal.ofRat_mul] at h1
      exact h1
    have hVaIff : (bp < 0 ∧ pa * (2 * ap.toNat) < (-bp).toNat * qa) ↔ a < tv := by
      constructor
      · intro ⟨hbn, hlt⟩
        have hnbEq : (((-bp).toNat : Nat) : Int) = -bp := by omega
        have hltR := vk2_ofInt_lt (a := ((pa * (2 * ap.toNat) : Nat) : Int))
          (b := (((-bp).toNat * qa : Nat) : Int)) (by omega)
        rw [Rat.intCast_natCast, Rat.intCast_natCast, Rat.natCast_mul pa (2 * ap.toNat),
          Rat.natCast_mul (-bp).toNat qa, CReal.ofRat_mul, CReal.ofRat_mul, h2aNat] at hltR
        have hnbR : CReal.ofRat (((-bp).toNat : Nat) : Rat) = -B := by
          have h1 : CReal.ofRat ((((-bp).toNat : Nat) : Int) : Rat) =
            CReal.ofRat ((-bp : Int) : Rat) := by
            rw [hnbEq]
          rwa [Rat.intCast_natCast, Rat.intCast_neg, CReal.ofRat_neg] at h1
        rw [hnbR] at hltR
        dsimp only [a, tv]; rw [vk2_lt_div_iff h2Apos,
          show CReal.ofRat (pa : Rat) / CReal.ofRat (qa : Rat) * (2 * A) =
            (CReal.ofRat (pa : Rat) * (2 * A)) / CReal.ofRat (qa : Rat) by
            rw [CReal.div_eq_mul_inv, CReal.div_eq_mul_inv]; grind,
          vk2_div_lt_iff hqaPos]
        exact hltR
      · intro hlt
        have ha0 : (0 : CReal) ≤ a := by
          have h0 : (0 : CReal) ≤ CReal.ofRat (pa : Rat) := by
            have h1 := vk2_ofInt_le (a := (0 : Int)) (b := (pa : Int)) (Int.natCast_nonneg pa)
            rwa [Rat.intCast_natCast] at h1
          dsimp only [a]; rw [vk2_le_div_iff hqaPos, CReal.zero_mul]; exact h0
        have htvPos : (0 : CReal) < tv := by grind
        have hBn : bp < 0 := by
          apply Classical.byContradiction; intro hge
          have hB0 : 0 ≤ B := vk2_ofInt_le (Int.not_lt.mp hge)
          have htvLe : tv ≤ 0 := by
            dsimp only [tv]; rw [vk2_div_le_iff h2Apos, CReal.zero_mul]; grind
          exact (vk2_creal_lt_iff _ _).mp htvPos |>.2 htvLe
        refine ⟨hBn, ?_⟩
        dsimp only [a, tv] at hlt
        rw [vk2_lt_div_iff h2Apos,
          show CReal.ofRat (pa : Rat) / CReal.ofRat (qa : Rat) * (2 * A) =
            (CReal.ofRat (pa : Rat) * (2 * A)) / CReal.ofRat (qa : Rat) by
            rw [CReal.div_eq_mul_inv, CReal.div_eq_mul_inv]; grind,
          vk2_div_lt_iff hqaPos] at hlt
        have hnbR : -B = CReal.ofRat (((-bp).toNat : Nat) : Rat) := by
          have h1 : CReal.ofRat ((((-bp).toNat : Nat) : Int) : Rat) =
            CReal.ofRat ((-bp : Int) : Rat) := by
            rw [Int.toNat_of_nonneg (Int.le_of_lt (Int.neg_pos_of_neg hBn))]
          rw [Rat.intCast_natCast, Rat.intCast_neg, CReal.ofRat_neg] at h1; exact h1.symm
        rw [hnbR, ← h2aNat, ← CReal.ofRat_mul, ← CReal.ofRat_mul,
          ← Rat.natCast_mul, ← Rat.natCast_mul] at hlt
        apply Classical.byContradiction; intro hge
        have hle := Nat.le_of_not_lt hge
        exact (vk2_creal_lt_iff _ _).mp hlt |>.2
          ((CReal.ofRat_le_iff _ _).mpr (Rat.natCast_le_natCast.mpr hle))
    have hVbIff : (if bp < 0 then (-bp).toNat * qb < pb * (2 * ap.toNat)
                   else pb > 0 ∨ bp > 0) ↔ tv < b := by
      by_cases hbn : bp < 0
      · simp only [hbn, ↓reduceIte]
        have hnbR : -B = CReal.ofRat (((-bp).toNat : Nat) : Rat) := by
          have h1 : CReal.ofRat ((((-bp).toNat : Nat) : Int) : Rat) =
            CReal.ofRat ((-bp : Int) : Rat) := by
            rw [Int.toNat_of_nonneg (Int.le_of_lt (Int.neg_pos_of_neg hbn))]
          rw [Rat.intCast_natCast, Rat.intCast_neg, CReal.ofRat_neg] at h1; exact h1.symm
        dsimp only [tv, b]
        rw [vk2_div_lt_iff h2Apos,
          show CReal.ofRat (pb : Rat) / CReal.ofRat (qb : Rat) * (2 * A) =
            (CReal.ofRat (pb : Rat) * (2 * A)) / CReal.ofRat (qb : Rat) by
            rw [CReal.div_eq_mul_inv, CReal.div_eq_mul_inv]; grind,
          vk2_lt_div_iff hqbPos, hnbR, ← h2aNat, ← CReal.ofRat_mul, ← CReal.ofRat_mul,
          ← Rat.natCast_mul, ← Rat.natCast_mul]
        constructor
        · intro hlt
          have h := vk2_ofInt_lt (a := (((-bp).toNat * qb : Nat) : Int))
            (b := ((pb * (2 * ap.toNat) : Nat) : Int)) (by omega)
          rwa [Rat.intCast_natCast, Rat.intCast_natCast] at h
        · intro hlt; apply Classical.byContradiction; intro hge
          exact (vk2_creal_lt_iff _ _).mp hlt |>.2
            ((CReal.ofRat_le_iff _ _).mpr (Rat.natCast_le_natCast.mpr (Nat.le_of_not_lt hge)))
      · simp only [hbn, ↓reduceIte]
        dsimp only [tv, b]
        rw [vk2_div_lt_iff h2Apos,
          show CReal.ofRat (pb : Rat) / CReal.ofRat (qb : Rat) * (2 * A) =
            (CReal.ofRat (pb : Rat) * (2 * A)) / CReal.ofRat (qb : Rat) by
            rw [CReal.div_eq_mul_inv, CReal.div_eq_mul_inv]; grind,
          vk2_lt_div_iff hqbPos]
        constructor
        · intro h
          rcases h with hpb | hbp
          · have h1 : (0 : CReal) < CReal.ofRat (pb : Rat) * (2 * A) :=
              vk2_mul_pos (vk2_ofNat_pos hpb) h2Apos
            have h2 : -B * CReal.ofRat (qb : Rat) ≤ 0 := by
              have hB0 : 0 ≤ B := vk2_ofInt_le (Int.not_lt.mp hbn)
              have hm := CReal.mul_le_mul_of_nonneg_right (show -B ≤ 0 by grind) hqbPos.1
              rwa [CReal.zero_mul] at hm
            grind
          · have h1 : (0 : CReal) ≤ CReal.ofRat (pb : Rat) * (2 * A) :=
              vk2_mul_nonneg (by
                have h0 := vk2_ofInt_le (a := (0 : Int)) (b := (pb : Int)) (Int.natCast_nonneg pb)
                rwa [Rat.intCast_natCast] at h0) h2Apos.1
            have h2 : -B * CReal.ofRat (qb : Rat) < 0 := by
              have hBpos : 0 < B := vk2_ofInt_pos hbp
              have hm := vk2_mul_lt_of_pos_right (show -B < 0 by grind) hqbPos
              rwa [CReal.zero_mul] at hm
            grind
        · intro hlt; apply Classical.byContradiction; intro hnor
          have hpb0 : pb = 0 := by omega
          have hbp0 : bp = 0 := by omega
          have hB0 : B = 0 := by simp [B, ofI, hbp0]; rfl
          have hP0 : CReal.ofRat (pb : Rat) = 0 := by simp [hpb0]; rfl
          rw [hB0, hP0, CReal.neg_zero, CReal.zero_mul, CReal.zero_mul] at hlt
          exact (vk2_creal_lt_iff _ _).mp hlt |>.2 (CReal.le_refl _)
    -- Finally, verify the 8-case root count table against `∃ t ∈ I, Q t = 0`!
    have hSa := hSignQ pa qa hqa
    have hSb := hSignQ pb qb hqb
    have hResDef : res.2 =
        vkHlrQuadRootCount (vkHlrSignQuadRat ap bp cp pa qa) (vkHlrSignQuadRat ap bp cp pb qb)
          ((if bp < 0 ∧ pa * (2 * ap.toNat) < (-bp).toNat * qa then 1 else 0) |||
           ((if bp < 0 then (if (-bp).toNat * qb < pb * (2 * ap.toNat) then 1 else 0)
             else (if pb > 0 ∨ bp > 0 then 1 else 0)) <<< 1))
          (acl ||| (bcl <<< 1) ||| (aEqB <<< 2))
          (if (cp > 0 ∧ bp * bp = 4 * ap * cp) ∨ (cp = 0 ∧ bp = 0) then 1 else 0) := by
      simp [res, vkHlrUpwardQuadRoots, hDneg]
    rw [hResDef]
    have hBitUnpack : ∀ (x y z : Nat), x ≤ 1 → y ≤ 1 → z ≤ 1 →
        ((x ||| (y <<< 1) ||| (z <<< 2)) &&& 1 = x) ∧
        (((x ||| (y <<< 1) ||| (z <<< 2)) >>> 1) &&& 1 = y) ∧
        ((x ||| (y <<< 1) ||| (z <<< 2)) &&& 4 = if z = 1 then 4 else 0) := by
      intro x y z hx hy hz
      rcases (show x = 0 ∨ x = 1 by omega) with rfl | rfl <;>
        rcases (show y = 0 ∨ y = 1 by omega) with rfl | rfl <;>
        rcases (show z = 0 ∨ z = 1 by omega) with rfl | rfl <;> decide
    have hBitUnpack2 : ∀ (x y : Nat), x ≤ 1 → y ≤ 1 →
        ((x ||| (y <<< 1)) &&& 1 = x) ∧ (((x ||| (y <<< 1)) >>> 1) &&& 1 = y) := by
      intro x y hx hy
      rcases (show x = 0 ∨ x = 1 by omega) with rfl | rfl <;>
        rcases (show y = 0 ∨ y = 1 by omega) with rfl | rfl <;> decide
    let vaN := if bp < 0 ∧ pa * (2 * ap.toNat) < (-bp).toNat * qa then 1 else 0
    let vbN := if bp < 0 then (if (-bp).toNat * qb < pb * (2 * ap.toNat) then 1 else 0)
               else (if pb > 0 ∨ bp > 0 then 1 else 0)
    let dzN := if (cp > 0 ∧ bp * bp = 4 * ap * cp) ∨ (cp = 0 ∧ bp = 0) then 1 else 0
    have hvaB : vaN ≤ 1 := by dsimp only [vaN]; split <;> omega
    have hvbB : vbN ≤ 1 := by dsimp only [vbN]; split <;> (split <;> omega)
    have hU2 := hBitUnpack2 vaN vbN hvaB hvbB
    have hU3 := hBitUnpack acl bcl aEqB hacl1 hbcl1 haeq1
    have hvaIff : vaN ≠ 0 ↔ a < tv := by
      dsimp only [vaN]; rw [← hVaIff]; by_cases h : bp < 0 ∧
        pa * (2 * ap.toNat) < (-bp).toNat * qa <;> simp [h]
    have hvbIff : vbN ≠ 0 ↔ tv < b := by
      dsimp only [vbN]; rw [← hVbIff]
      by_cases h1 : bp < 0
      · simp only [h1, ↓reduceIte]; by_cases h2 : (-bp).toNat * qb < pb * (2 *
          ap.toNat) <;> simp [h2]
      · simp only [h1, ↓reduceIte]; by_cases h2 : pb > 0 ∨ bp > 0 <;> simp [h2]
    rcases (show aEqB = 0 ∨ aEqB = 1 by omega) with hEq0 | hEq1
    · -- General case a < b (`aEqB = 0`)
      have habLt : a < b := hIvLt hEq0
      unfold vkHlrQuadRootCount
      rw [hU3.2.2, show (if aEqB = 1 then 4 else 0) =
        0 by simp [hEq0], hU2.1, hU2.2, hU3.1, hU3.2.1]
      simp only [ne_eq, not_true_eq_false, ↓reduceIte]
      have hSaC : vkHlrSignQuadRat ap bp cp pa qa = 0 ∨
                  vkHlrSignQuadRat ap bp cp pa qa = 1 ∨
                  vkHlrSignQuadRat ap bp cp pa qa = 2 := by
        unfold vkHlrSignQuadRat
        by_cases h1 : ap * (↑pa * ↑pa) + bp * (↑pa * ↑qa) + cp * (↑qa * ↑qa) < 0
        · simp [h1]
        · by_cases h2 : ap * (↑pa * ↑pa) + bp * (↑pa * ↑qa) + cp * (↑qa * ↑qa) = 0 <;> simp [h1, h2]
      have hSbC : vkHlrSignQuadRat ap bp cp pb qb = 0 ∨
                  vkHlrSignQuadRat ap bp cp pb qb = 1 ∨
                  vkHlrSignQuadRat ap bp cp pb qb = 2 := by
        unfold vkHlrSignQuadRat
        by_cases h1 : ap * (↑pb * ↑pb) + bp * (↑pb * ↑qb) + cp * (↑qb * ↑qb) < 0
        · simp [h1]
        · by_cases h2 : ap * (↑pb * ↑pb) + bp * (↑pb * ↑qb) + cp * (↑qb * ↑qb) = 0 <;> simp [h1, h2]
      have hRootInIv : (∃ t : CReal, VkHlrInClippedIv false pa qa acl pb qb bcl aEqB t ∧ Q t = 0) ↔
          (VkHlrInClippedIv false pa qa acl pb qb bcl aEqB r1 ∨
           VkHlrInClippedIv false pa qa acl pb qb bcl aEqB r2) := by
        constructor
        · intro ⟨t, ht, hQt⟩
          rcases (hRootIff t).mp hQt with rfl | rfl
          · exact Or.inl ht
          · exact Or.inr ht
        · intro h
          rcases h with h1 | h2
          · exact ⟨r1, h1, (hRootIff r1).mpr (Or.inl rfl)⟩
          · exact ⟨r2, h2, (hRootIff r2).mpr (Or.inr rfl)⟩
      rw [show (∃ t : CReal, VkHlrInClippedIv false pa qa acl pb qb bcl aEqB t ∧
            CReal.ofRat (ap : Rat) * (t * t) + CReal.ofRat (bp : Rat) * t +
              CReal.ofRat (cp : Rat) = 0) ↔
          (((if acl ≠ 0 then a ≤ r1 else a < r1) ∧ (if bcl ≠ 0 then r1 ≤ b else r1 < b)) ∨
           ((if acl ≠ 0 then a ≤ r2 else a < r2) ∧ (if bcl ≠ 0 then r2 ≤ b else r2 < b))) by
        rw [hRootInIv]
        simp only [VkHlrInClippedIv, hEq0, ne_eq, not_true_eq_false, false_implies, and_true,
          true_and, a, b]]
      exact vk2_quad_root_count_pos_iff habLt hr12 hMid hSaC hSbC
        (fun h => (hNegIff a).mp (hSa.1.mp h))
        (fun h => (hRootIff a).mp (hSa.2.1.mp h))
        (fun h => (hPosIff a).mp (hSa.2.2.mp h))
        (fun h => (hNegIff b).mp (hSb.1.mp h))
        (fun h => (hRootIff b).mp (hSb.2.1.mp h))
        (fun h => (hPosIff b).mp (hSb.2.2.mp h))
        hvaIff hvbIff
    · -- Degenerate single-point slab (`aEqB = 1`, `a = b`, `acl = 1`, `bcl = 1`)
      obtain ⟨hAB, hAcl, hBcl⟩ := hIvEq (by omega)
      unfold vkHlrQuadRootCount
      rw [hU3.2.2, show (if aEqB = 1 then 4 else 0) = 4 by simp [hEq1]]
      have h4ne : (4 : Nat) ≠ 0 := by decide
      rw [ite_eq_left h4ne]
      by_cases h1 : vkHlrSignQuadRat ap bp cp pa qa = 1
      · simp only [h1, ↓reduceIte, gt_iff_lt, Nat.zero_lt_one, true_iff]
        exact ⟨a, ⟨rfl, by rw [ite_eq_left hAcl]; exact CReal.le_refl _,
          by rw [ite_eq_left hBcl, ← hAB]; exact CReal.le_refl _, fun _ => hAB⟩, hSa.2.1.mp h1⟩
      · simp only [h1, ↓reduceIte, gt_iff_lt, Nat.lt_irrefl, false_iff, not_exists]
        intro t ⟨⟨_, h1t, h2t, _⟩, hQt⟩
        rw [ite_eq_left hAcl] at h1t
        rw [ite_eq_left hBcl, ← hAB] at h2t
        have htEq : t = a := CReal.le_antisymm h2t h1t
        rw [htEq] at hQt
        exact h1 (hSa.2.1.mpr hQt)

/-- **[HEADLINE]** Exact `CReal` ray-quadric occlusion **Soundness & Completeness (IFF)** for
all planes & quadrics (`Plane`, `Cylinder`, `Cone`, `Sphere`, with optional axial slab
`[z_lo, z_hi]` and target depth `0 < t_hit < t_target`)! -/
public theorem vkhlr_ray_quadric_occlude_exact {r : VkHlrRayOccInModel} {s : VkHlrSurfModel}
    (hOk : VkHlrRayOccOk r s) (hk : s.kind ≤ vkHlrSurfSphere) :
    let out := vkHlrComputeRayOcc r s
    (out.occluded = 1 ↔
      ∃ t : CReal, VkHlrRayParamInAdmissible r s t ∧
        vkHlrSurfEvalReal s (vkHlrRayAtReal r t) = 0) := by
  intro out
  have hClip := vkhlr_clipInterval_iff hOk hk
  have hPoly := vkhlr_ray_quadric_poly_eq (r := r) hk
  have hNotTorus : s.kind ≠ vkHlrSurfTorus := by
    unfold vkHlrSurfSphere vkHlrSurfTorus at *; omega
  let rx := r.ox - s.cx; let ry := r.oy - s.cy; let rz := r.oz - s.cz
  let ozl := rx * s.wx + ry * s.wy + rz * s.wz
  let dzl := r.dx * s.wx + r.dy * s.wy + r.dz * s.wz
  let iv := vkHlrClipInterval ozl dzl r.tNum r.tDen r.hasSlab r.zLo r.zHi
  have hIvEq : ∀ t : CReal,
      (VkHlrRayParamInAdmissible r s t ∧ vkHlrSurfEvalReal s (vkHlrRayAtReal r t) = 0) ↔
      (VkHlrInClippedIv iv.1 iv.2.1 iv.2.2.1 iv.2.2.2.1 iv.2.2.2.2.1 iv.2.2.2.2.2.1
          iv.2.2.2.2.2.2.1 iv.2.2.2.2.2.2.2 t ∧
        CReal.ofRat (out.coefA : Rat) * (t * t) +
        CReal.ofRat (out.coefB : Rat) * t + CReal.ofRat (out.coefC : Rat) = 0) := by
    intro t; rw [hClip.1 t, hPoly t]
  rw [show (∃ t, VkHlrRayParamInAdmissible r s t ∧ vkHlrSurfEvalReal s (vkHlrRayAtReal r t) = 0) ↔
      (∃ t, VkHlrInClippedIv iv.1 iv.2.1 iv.2.2.1 iv.2.2.2.1 iv.2.2.2.2.1 iv.2.2.2.2.2.1
          iv.2.2.2.2.2.2.1 iv.2.2.2.2.2.2.2 t ∧
        CReal.ofRat (out.coefA : Rat) * (t * t) +
        CReal.ofRat (out.coefB : Rat) * t + CReal.ofRat (out.coefC : Rat) = 0) from
    exists_congr hIvEq]
  have hOutDef :
      out.occluded =
        if iv.1 then 0
        else if out.coefA = 0 then
          if out.coefB = 0 then (if out.coefC = 0 then 1 else 0)
          else
            let (num, den) := if out.coefB <
              0 then (out.coefC, -out.coefB) else (-out.coefC, out.coefB)
            if 0 ≤ num then
              let pr := num.toNat; let qr := den.toNat
              let ok1 := iv.2.1 * qr < pr * iv.2.2.1 ∨ (iv.2.2.2.1 ≠ 0 ∧
                iv.2.1 * qr = pr * iv.2.2.1)
              let ok2 := pr * iv.2.2.2.2.2.1 < iv.2.2.2.2.1 * qr ∨
                (iv.2.2.2.2.2.2.1 ≠ 0 ∧ pr * iv.2.2.2.2.2.1 = iv.2.2.2.2.1 * qr)
              if ok1 ∧ ok2 then 1 else 0
            else 0
        else
          let (ap, bp, cp) := if out.coefA < 0 then (-out.coefA, -out.coefB, -out.coefC)
                              else (out.coefA, out.coefB, out.coefC)
          let (_, nr) := vkHlrUpwardQuadRoots ap bp cp iv.2.1 iv.2.2.1 iv.2.2.2.1
            iv.2.2.2.2.1 iv.2.2.2.2.2.1 iv.2.2.2.2.2.2.1 iv.2.2.2.2.2.2.2
          if nr > 0 then 1 else 0 := by
    dsimp only [out, vkHlrComputeRayOcc]
    simp only [hNotTorus, ↓reduceIte]
    cases iv.1
    · simp only [Bool.false_eq_true, ↓reduceIte]
      have hMain : ∀ (ca cb cc : Int),
          (if ca = 0 then
            if cb = 0 then (if cc = 0 then (1, 0, 1) else (0, 0, 0))
            else
              let (num, den) := if cb < 0 then (cc, -cb) else (-cc, cb)
              if 0 ≤ num then
                let pr := num.toNat; let qr := den.toNat
                let ok1 := iv.2.1 * qr < pr * iv.2.2.1 ∨ (iv.2.2.2.1 ≠ 0 ∧
                  iv.2.1 * qr = pr * iv.2.2.1)
                let ok2 := pr * iv.2.2.2.2.2.1 < iv.2.2.2.2.1 * qr ∨
                  (iv.2.2.2.2.2.2.1 ≠ 0 ∧ pr * iv.2.2.2.2.2.1 = iv.2.2.2.2.1 * qr)
                if ok1 ∧ ok2 then (1, 0, 1) else (0, 0, 0)
              else (0, 0, 0)
          else
            let (ap, bp, cp) := if ca < 0 then (-ca, -cb, -cc) else (ca, cb, cc)
            let (dn, nr) := vkHlrUpwardQuadRoots ap bp cp iv.2.1 iv.2.2.1 iv.2.2.2.1
              iv.2.2.2.2.1 iv.2.2.2.2.2.1 iv.2.2.2.2.2.2.1 iv.2.2.2.2.2.2.2
            (if nr > 0 then 1 else 0, dn, nr)).1 =
          if ca = 0 then
            if cb = 0 then (if cc = 0 then 1 else 0)
            else
              let (num, den) := if cb < 0 then (cc, -cb) else (-cc, cb)
              if 0 ≤ num then
                let pr := num.toNat; let qr := den.toNat
                let ok1 := iv.2.1 * qr < pr * iv.2.2.1 ∨ (iv.2.2.2.1 ≠ 0 ∧
                  iv.2.1 * qr = pr * iv.2.2.1)
                let ok2 := pr * iv.2.2.2.2.2.1 < iv.2.2.2.2.1 * qr ∨
                  (iv.2.2.2.2.2.2.1 ≠ 0 ∧ pr * iv.2.2.2.2.2.1 = iv.2.2.2.2.1 * qr)
                if ok1 ∧ ok2 then 1 else 0
              else 0
          else
            let (ap, bp, cp) := if ca < 0 then (-ca, -cb, -cc) else (ca, cb, cc)
            let (_, nr) := vkHlrUpwardQuadRoots ap bp cp iv.2.1 iv.2.2.1 iv.2.2.2.1
              iv.2.2.2.2.1 iv.2.2.2.2.2.1 iv.2.2.2.2.2.2.1 iv.2.2.2.2.2.2.2
            if nr > 0 then 1 else 0 := by
        intro ca cb cc
        by_cases hca : ca = 0
        · simp only [hca, ↓reduceIte]
          by_cases hcb : cb = 0
          · simp only [hcb, ↓reduceIte]; split <;> rfl
          · simp only [hcb, ↓reduceIte]
            by_cases hcn : cb < 0
            · simp only [hcn, ↓reduceIte]; split <;> (try rfl) <;> (try (split <;> rfl))
            · simp only [hcn, ↓reduceIte]; split <;> (try rfl) <;> (try (split <;> rfl))
        · simp only [hca, ↓reduceIte]
      exact hMain _ _ _
    · simp only [↓reduceIte]
  rw [hOutDef]
  cases hEmp : iv.1
  · simp only [Bool.false_eq_true, ↓reduceIte]
    obtain ⟨hqa1, hqb1, hacl1, hbcl1, haeq1, hIvE, hIvL⟩ := hClip.2 hEmp
    by_cases hA0 : out.coefA = 0
    · rw [ite_eq_left hA0]
      have hA0R : CReal.ofRat (out.coefA : Rat) = 0 := by rw [hA0]; rfl
      by_cases hB0 : out.coefB = 0
      · rw [ite_eq_left hB0]
        have hB0R : CReal.ofRat (out.coefB : Rat) = 0 := by rw [hB0]; rfl
        by_cases hC0 : out.coefC = 0
        · rw [ite_eq_left hC0]
          simp only [true_iff]
          have hC0R : CReal.ofRat (out.coefC : Rat) = 0 := by rw [hC0]; rfl
          have haeq1' : iv.2.2.2.2.2.2.2 ≤ 1 := haeq1
          rcases (show iv.2.2.2.2.2.2.2 = 0 ∨ iv.2.2.2.2.2.2.2 = 1 by omega) with hE0 | hE1
          · have hlt := hIvL hE0
            let a := CReal.ofRat (iv.2.1 : Rat) / CReal.ofRat (iv.2.2.1 : Rat)
            let b := CReal.ofRat (iv.2.2.2.2.1 : Rat) / CReal.ofRat (iv.2.2.2.2.2.1 : Rat)
            let mid := (a + b) / (2 : CReal)
            have h2Pos : (0 : CReal) < (2 : CReal) := vk2_ofInt_pos (by decide)
            have haMid : a < mid := by
              dsimp only [mid]; rw [vk2_lt_div_iff h2Pos]; grind
            have hMidB : mid < b := by
              dsimp only [mid]; rw [vk2_div_lt_iff h2Pos]; grind
            refine ⟨mid, ⟨rfl, ?_, ?_, fun h => absurd hE0 h⟩, by rw [hA0R, hB0R, hC0R]; grind⟩
            · split <;> grind
            · split <;> grind
          · obtain ⟨hAB, hAcl, hBcl⟩ := hIvE (by rw [hE1]; decide)
            let a := CReal.ofRat (iv.2.1 : Rat) / CReal.ofRat (iv.2.2.1 : Rat)
            exact ⟨a, ⟨rfl, by rw [ite_eq_left hAcl]; exact CReal.le_refl _,
              by rw [ite_eq_left hBcl, ← hAB]; exact CReal.le_refl _, fun _ => hAB⟩,
              by rw [hA0R, hB0R, hC0R]; grind⟩
        · rw [ite_eq_right hC0]
          simp only [Nat.zero_ne_one, false_iff, not_exists]
          intro t ⟨_, hEq⟩
          rw [hA0R, hB0R, CReal.zero_mul, CReal.zero_mul, CReal.add_zero, CReal.zero_add] at hEq
          exact hC0 (Rat.intCast_inj.mp (CReal.ofRat_inj.mp hEq))
      · rw [ite_eq_right hB0]
        have hBne : CReal.ofRat (out.coefB : Rat) ≠ 0 := fun h0 =>
          hB0 (Rat.intCast_inj.mp (CReal.ofRat_inj.mp h0))
        let tStar : CReal := -CReal.ofRat (out.coefC : Rat) / CReal.ofRat (out.coefB : Rat)
        have hLinIff : ∀ t : CReal,
            CReal.ofRat (out.coefA : Rat) * (t * t) + CReal.ofRat (out.coefB : Rat) * t +
              CReal.ofRat (out.coefC : Rat) = 0 ↔ t = tStar := by
          intro t; rw [hA0R, CReal.zero_mul, CReal.zero_add]
          constructor
          · intro h0; dsimp only [tStar]; rw [CReal.div_eq_mul_inv]; grind
          · intro hEq; rw [hEq]; dsimp only [tStar]; rw [CReal.div_eq_mul_inv]; grind
        rw [show (∃ t, VkHlrInClippedIv false iv.2.1 iv.2.2.1 iv.2.2.2.1 iv.2.2.2.2.1 iv.2.2.2.2.2.1
              iv.2.2.2.2.2.2.1 iv.2.2.2.2.2.2.2 t ∧
              CReal.ofRat (out.coefA : Rat) * (t * t) + CReal.ofRat (out.coefB : Rat) * t +
                CReal.ofRat (out.coefC : Rat) = 0) ↔
            VkHlrInClippedIv false iv.2.1 iv.2.2.1 iv.2.2.2.1 iv.2.2.2.2.1 iv.2.2.2.2.2.1
              iv.2.2.2.2.2.2.1 iv.2.2.2.2.2.2.2 tStar from
          ⟨fun ⟨t, ht, h0⟩ => (hLinIff t).mp h0 ▸ ht,
           fun h => ⟨tStar, h, (hLinIff tStar).mpr rfl⟩⟩]
        let num : Int := if out.coefB < 0 then out.coefC else -out.coefC
        let den : Int := if out.coefB < 0 then -out.coefB else out.coefB
        have hDenPos : 0 < den := by dsimp only [den]; split <;> omega
        have hTstarEq : tStar = CReal.ofRat (num : Rat) / CReal.ofRat (den : Rat) := by
          dsimp only [tStar, num, den]
          split <;> (simp only [Rat.intCast_neg, CReal.ofRat_neg, CReal.div_eq_mul_inv]; try grind)
        by_cases hNum0 : 0 ≤ num
        · have hPrEq : CReal.ofRat ((num.toNat : Nat) : Rat) = CReal.ofRat (num : Rat) := by
            rw [← Rat.intCast_natCast, Int.toNat_of_nonneg hNum0]
          have hQrEq : CReal.ofRat ((den.toNat : Nat) : Rat) = CReal.ofRat (den : Rat) := by
            rw [← Rat.intCast_natCast, Int.toNat_of_nonneg (by omega)]
          have hTnat : tStar = CReal.ofRat (num.toNat : Rat) / CReal.ofRat (den.toNat : Rat) := by
            rw [hTstarEq, hPrEq, hQrEq]
          have hqrPos : 0 < den.toNat := by omega
          have hC1 : (iv.2.1 * den.toNat < num.toNat * iv.2.2.1 ∨
              (iv.2.2.2.1 ≠ 0 ∧ iv.2.1 * den.toNat = num.toNat * iv.2.2.1)) ↔
              (if iv.2.2.2.1 ≠ 0 then CReal.ofRat (iv.2.1 : Rat) / CReal.ofRat (iv.2.2.1 : Rat) ≤
                tStar
               else CReal.ofRat (iv.2.1 : Rat) / CReal.ofRat (iv.2.2.1 : Rat) < tStar) := by
            rw [hTnat]
            have hq1P := vk2_ofNat_pos hqa1; have hq2P := vk2_ofNat_pos hqrPos
            have hq1Ne : CReal.ofRat (iv.2.2.1 : Rat) ≠ 0 := fun h => hq1P.2 h.symm
            have hq2Ne : CReal.ofRat (den.toNat : Rat) ≠ 0 := fun h => hq2P.2 h.symm
            have hLt : iv.2.1 * den.toNat < num.toNat * iv.2.2.1 ↔
                CReal.ofRat (iv.2.1 : Rat) / CReal.ofRat (iv.2.2.1 : Rat) <
                CReal.ofRat (num.toNat : Rat) / CReal.ofRat (den.toNat : Rat) := by
              rw [vk2_div_lt_iff hq1P,
                show CReal.ofRat (num.toNat : Rat) / CReal.ofRat (den.toNat : Rat) *
                  CReal.ofRat (iv.2.2.1 : Rat) =
                  (CReal.ofRat (num.toNat : Rat) *
                    CReal.ofRat (iv.2.2.1 : Rat)) / CReal.ofRat (den.toNat : Rat) by
                  rw [CReal.div_eq_mul_inv, CReal.div_eq_mul_inv]; grind,
                vk2_lt_div_iff hq2P, ← CReal.ofRat_mul, ← CReal.ofRat_mul,
                ← Rat.natCast_mul, ← Rat.natCast_mul]
              constructor
              · intro h; have h1 := vk2_ofInt_lt (a := ((iv.2.1 * den.toNat : Nat) : Int))
                  (b := ((num.toNat * iv.2.2.1 : Nat) : Int)) (by omega)
                rwa [Rat.intCast_natCast, Rat.intCast_natCast] at h1
              · intro h; apply Classical.byContradiction; intro hge
                exact (vk2_creal_lt_iff _ _).mp h |>.2
                  ((CReal.ofRat_le_iff _ _).mpr (Rat.natCast_le_natCast.mpr (Nat.le_of_not_lt hge)))
            have hLe : iv.2.1 * den.toNat ≤ num.toNat * iv.2.2.1 ↔
                CReal.ofRat (iv.2.1 : Rat) / CReal.ofRat (iv.2.2.1 : Rat) ≤
                CReal.ofRat (num.toNat : Rat) / CReal.ofRat (den.toNat : Rat) := by
              rw [vk2_div_le_iff hq1P,
                show CReal.ofRat (num.toNat : Rat) / CReal.ofRat (den.toNat : Rat) *
                  CReal.ofRat (iv.2.2.1 : Rat) =
                  (CReal.ofRat (num.toNat : Rat) *
                    CReal.ofRat (iv.2.2.1 : Rat)) / CReal.ofRat (den.toNat : Rat) by
                  rw [CReal.div_eq_mul_inv, CReal.div_eq_mul_inv]; grind,
                vk2_le_div_iff hq2P, ← CReal.ofRat_mul, ← CReal.ofRat_mul,
                ← Rat.natCast_mul, ← Rat.natCast_mul, CReal.ofRat_le_iff, Rat.natCast_le_natCast]
            by_cases ha : iv.2.2.2.1 ≠ 0
            · rw [ite_eq_left ha, ← hLe]; constructor <;> intro h <;> (try rcases h with h | ⟨_,
                h⟩) <;> omega
            · rw [ite_eq_right ha, ← hLt]
              constructor
              · intro h; rcases h with h | ⟨h', _⟩
                · exact h
                · exact absurd h' ha
              · exact Or.inl
          have hC2 : (num.toNat * iv.2.2.2.2.2.1 < iv.2.2.2.2.1 * den.toNat ∨
              (iv.2.2.2.2.2.2.1 ≠ 0 ∧ num.toNat * iv.2.2.2.2.2.1 = iv.2.2.2.2.1 * den.toNat)) ↔
              (if iv.2.2.2.2.2.2.1 ≠ 0 then
                 tStar ≤ CReal.ofRat (iv.2.2.2.2.1 : Rat) / CReal.ofRat (iv.2.2.2.2.2.1 : Rat)
               else tStar <
                 CReal.ofRat (iv.2.2.2.2.1 : Rat) / CReal.ofRat (iv.2.2.2.2.2.1 : Rat)) := by
            rw [hTnat]
            have hq1P := vk2_ofNat_pos hqrPos; have hq2P := vk2_ofNat_pos hqb1
            have hq1Ne : CReal.ofRat (den.toNat : Rat) ≠ 0 := fun h => hq1P.2 h.symm
            have hq2Ne : CReal.ofRat (iv.2.2.2.2.2.1 : Rat) ≠ 0 := fun h => hq2P.2 h.symm
            have hLt : num.toNat * iv.2.2.2.2.2.1 < iv.2.2.2.2.1 * den.toNat ↔
                CReal.ofRat (num.toNat : Rat) / CReal.ofRat (den.toNat : Rat) <
                CReal.ofRat (iv.2.2.2.2.1 : Rat) / CReal.ofRat (iv.2.2.2.2.2.1 : Rat) := by
              rw [vk2_div_lt_iff hq1P,
                show CReal.ofRat (iv.2.2.2.2.1 : Rat) / CReal.ofRat (iv.2.2.2.2.2.1 : Rat) *
                  CReal.ofRat (den.toNat : Rat) =
                  (CReal.ofRat (iv.2.2.2.2.1 : Rat) *
                    CReal.ofRat (den.toNat : Rat)) / CReal.ofRat (iv.2.2.2.2.2.1 : Rat) by
                  rw [CReal.div_eq_mul_inv, CReal.div_eq_mul_inv]; grind,
                vk2_lt_div_iff hq2P, ← CReal.ofRat_mul, ← CReal.ofRat_mul,
                ← Rat.natCast_mul, ← Rat.natCast_mul]
              constructor
              · intro h; have h1 := vk2_ofInt_lt (a := ((num.toNat * iv.2.2.2.2.2.1 : Nat) : Int))
                  (b := ((iv.2.2.2.2.1 * den.toNat : Nat) : Int)) (by omega)
                rwa [Rat.intCast_natCast, Rat.intCast_natCast] at h1
              · intro h; apply Classical.byContradiction; intro hge
                exact (vk2_creal_lt_iff _ _).mp h |>.2
                  ((CReal.ofRat_le_iff _ _).mpr (Rat.natCast_le_natCast.mpr (Nat.le_of_not_lt hge)))
            have hLe : num.toNat * iv.2.2.2.2.2.1 ≤ iv.2.2.2.2.1 * den.toNat ↔
                CReal.ofRat (num.toNat : Rat) / CReal.ofRat (den.toNat : Rat) ≤
                CReal.ofRat (iv.2.2.2.2.1 : Rat) / CReal.ofRat (iv.2.2.2.2.2.1 : Rat) := by
              rw [vk2_div_le_iff hq1P,
                show CReal.ofRat (iv.2.2.2.2.1 : Rat) / CReal.ofRat (iv.2.2.2.2.2.1 : Rat) *
                  CReal.ofRat (den.toNat : Rat) =
                  (CReal.ofRat (iv.2.2.2.2.1 : Rat) *
                    CReal.ofRat (den.toNat : Rat)) / CReal.ofRat (iv.2.2.2.2.2.1 : Rat) by
                  rw [CReal.div_eq_mul_inv, CReal.div_eq_mul_inv]; grind,
                vk2_le_div_iff hq2P, ← CReal.ofRat_mul, ← CReal.ofRat_mul,
                ← Rat.natCast_mul, ← Rat.natCast_mul, CReal.ofRat_le_iff, Rat.natCast_le_natCast]
            by_cases hb : iv.2.2.2.2.2.2.1 ≠ 0
            · rw [ite_eq_left hb, ← hLe]; constructor <;> intro h <;> (try rcases h with h | ⟨_,
                h⟩) <;> omega
            · rw [ite_eq_right hb, ← hLt]
              constructor
              · intro h; rcases h with h | ⟨h', _⟩
                · exact h
                · exact absurd h' hb
              · exact Or.inl
          simp only [show (if out.coefB <
            0 then (out.coefC, -out.coefB) else (-out.coefC, out.coefB)) = (num, den) by
              dsimp only [num, den]; split <;> rfl, hNum0, ↓reduceIte, VkHlrInClippedIv, true_and]
          by_cases hBoth :
              (iv.2.1 * den.toNat < num.toNat * iv.2.2.1 ∨
                (iv.2.2.2.1 ≠ 0 ∧ iv.2.1 * den.toNat = num.toNat * iv.2.2.1)) ∧
              (num.toNat * iv.2.2.2.2.2.1 < iv.2.2.2.2.1 * den.toNat ∨
                (iv.2.2.2.2.2.2.1 ≠ 0 ∧ num.toNat * iv.2.2.2.2.2.1 = iv.2.2.2.2.1 * den.toNat))
          · rw [ite_eq_left hBoth]; simp only [true_iff]
            exact ⟨hC1.mp hBoth.1, hC2.mp hBoth.2, fun h => (hIvE h).1⟩
          · rw [ite_eq_right hBoth]; simp only [Nat.zero_ne_one, false_iff]
            intro ⟨h1, h2, _⟩; exact hBoth ⟨hC1.mpr h1, hC2.mpr h2⟩
        · have hTneg : tStar < 0 := by
            rw [hTstarEq, vk2_div_lt_iff (vk2_ofInt_pos hDenPos), CReal.zero_mul]
            exact vk2_ofInt_lt (by omega)
          have ha0 : (0 : CReal) ≤ CReal.ofRat (iv.2.1 : Rat) / CReal.ofRat (iv.2.2.1 : Rat) := by
            rw [vk2_le_div_iff (vk2_ofNat_pos hqa1), CReal.zero_mul]
            have h := vk2_ofInt_le (a := (0 : Int)) (b := (iv.2.1 : Int)) (by omega)
            rwa [Rat.intCast_natCast] at h
          simp only [show (if out.coefB <
            0 then (out.coefC, -out.coefB) else (-out.coefC, out.coefB)) = (num, den) by
              dsimp only [num, den]; split <;> rfl, hNum0, ↓reduceIte, Nat.zero_ne_one, false_iff,
            VkHlrInClippedIv]
          intro ⟨_, h1, _, _⟩; split at h1 <;> grind
    · simp only [hA0, ↓reduceIte]
      let ap := if out.coefA < 0 then -out.coefA else out.coefA
      let bp := if out.coefA < 0 then -out.coefB else out.coefB
      let cp := if out.coefA < 0 then -out.coefC else out.coefC
      have hap : 0 < ap := by dsimp only [ap]; split <;> omega
      have hQuadIff := vkhlr_upwardQuadRoots_exact (ap := ap) (bp := bp) (cp := cp)
        hap hqa1 hqb1 hacl1 hbcl1 haeq1 hIvE hIvL
      have hSignEq : ∀ t : CReal,
          (CReal.ofRat (out.coefA : Rat) * (t * t) + CReal.ofRat (out.coefB : Rat) * t +
            CReal.ofRat (out.coefC : Rat) = 0) ↔
          (CReal.ofRat (ap : Rat) * (t * t) + CReal.ofRat (bp : Rat) * t +
            CReal.ofRat (cp : Rat) = 0) := by
        intro t; dsimp only [ap, bp, cp]
        by_cases hneg : out.coefA < 0
        · simp only [hneg, ↓reduceIte, Rat.intCast_neg, CReal.ofRat_neg]
          constructor <;> intro h <;> grind
        · simp only [hneg, ↓reduceIte]
      have hPairEq : (if out.coefA < 0 then (-out.coefA, -out.coefB, -out.coefC)
                      else (out.coefA, out.coefB, out.coefC)) = (ap, bp, cp) := by
        dsimp only [ap, bp, cp]; split <;> rfl
      rw [hPairEq]
      have hNrPos : ((if (vkHlrUpwardQuadRoots ap bp cp iv.2.1 iv.2.2.1 iv.2.2.2.1
            iv.2.2.2.2.1 iv.2.2.2.2.2.1 iv.2.2.2.2.2.2.1 iv.2.2.2.2.2.2.2).2 > 0
          then 1 else 0) = 1) ↔
          (vkHlrUpwardQuadRoots ap bp cp iv.2.1 iv.2.2.1 iv.2.2.2.1
            iv.2.2.2.2.1 iv.2.2.2.2.2.1 iv.2.2.2.2.2.2.1 iv.2.2.2.2.2.2.2).2 > 0 := by
        split <;> simp [*]
      dsimp only at hQuadIff
      rw [hNrPos, hQuadIff]
      exact exists_congr fun t => and_congr_right fun _ => (hSignEq t).symm
  · simp only [↓reduceIte, Nat.zero_ne_one, false_iff, not_exists, VkHlrInClippedIv,
      Bool.true_eq_false, false_and]
    intro _ h; exact h

/-! ## 3. `<= std3` Compile-Time Axiom Guards (`100%` of Public Declarations) -/

#assert_std3 vkHlrGradDotViewReal
#assert_std3 vkhlr_curved_silhouette_ortho
#assert_std3 vkhlr_ray_quadric_poly_eq
#assert_std3 VkHlrInClippedIv
#assert_std3 vkhlr_clipInterval_iff
#assert_std3 vkhlr_upwardQuadRoots_exact
#assert_std3 vkhlr_ray_quadric_occlude_exact

end LeanQbe.T.Examples.BRep.Proofs
