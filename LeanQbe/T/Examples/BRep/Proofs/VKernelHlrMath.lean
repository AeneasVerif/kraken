/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Flint.Ref.Real
public import LeanQbe.T.Examples.BRep.Ref.Set3
public import LeanQbe.T.Examples.BRep.Ref.SuperpowersSet3
public import LeanQbe.T.Examples.BRep.Ref.VKernelHlr
public import LeanQbe.T.Examples.BRep.Spec.VKernelHlr
import LeanQbe.T.Examples.Flint.Proofs.RealAlgebra
import LeanQbe.T.Examples.BRep.Proofs.SuperpowersSet3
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
# Exact 2D Analytical HLR, Silhouette Grazing, Ray-Triangle Occlusion, & `i64` Overflow Safety
  (`BRep/Proofs/VKernelHlrMath.lean`)

Zero-Mathlib (`<= std3`, `0 sorry`, `0 maxHeartbeats`, `0` ISA imports, `0` `RealGrind` /
`CRealBridge` imports, private `noncomputable` `Lean.Grind.Field CReal`, `100%` `#assert_std3`)
mathematical foundation for Stage V5a (`NativeBRepVKernelHlr`):
1. `vkHlr_camera_ortho_sound`: `VkHlrCameraOk` guarantees genuine `SO(3)` camera basis preserving
   `CReal^3` dot products, norms, and `orient2d(proj(T)) = s * ((P1-P0) x (P2-P0)) . d`.
2. `vkHlr_cyl_silh_exact_grazing` & `vkHlr_sphere_silh_exact_grazing`: every emitted cylinder or
   sphere silhouette point lies on the carrier surface AND satisfies exact grazing
   `grad F(p) . view_d = 0`. `vkHlr_cone_silh_disc_sound`: exact Lagrange discriminant
   classification (`0`, `1`, or `2` silhouette generators) for a right circular cone.
3. `vkHlr_ray_hits_tri_front_sound` & `vkHlr_ray_hits_tri_occludes_set3`: whenever
   `vkHlrRayHitsTriFront` returns `true`, the 3D viewing ray from the edge point strictly
   intersects the occluder triangle at `tHit > 0` (`depth_occ > depth_edge`), directly discharging
   the occlusion hypothesis of `SuperpowersSet3.hlr_witness_hit_implies_occluded`.
4. `vkHlr_visible_no_front_occluder` & `vkHlr_visible_implies_hlrVisible2D`: visible sub-segments
   have zero front-facing occluder intersections along the forward ray, discharging
   `SuperpowersSet3.HlrVisible2D`.
5. `vkHlr_split_order_monotone`, `vkHlr_interiorWitness_strict_between`,
   `vkHlr_splitsCoverUnit_of_ratEquiv`: exact rational split ordering `0 = t_0 < ... < t_m = 1`
   over `CReal`.
6. Exact `128`-bit `u64` limb-split multiply correctness & `i64` overflow-safety bounds for all
   `17` C0 functions.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.BRep.Proofs

open LeanQbe.T.Examples.Flint.Ref
open LeanQbe.T.Examples.Flint.Proofs
open LeanQbe.T.Examples.BRep.Ref
open LeanQbe.T.Examples.BRep.Spec

/-! ## 0. Private `noncomputable` `Lean.Grind.Field CReal` (`0` `CReal.pow` for `audit_axioms`) -/

private noncomputable def vkCRealPowNC (x : CReal) : Nat → CReal
  | 0 => (1 : CReal)
  | n + 1 => x * vkCRealPowNC x n

private noncomputable def vkCRealZPowNC (x : CReal) : Int → CReal
  | .ofNat n => vkCRealPowNC x n
  | .negSucc n => (vkCRealPowNC x (n + 1))⁻¹

private theorem vk_inv_one : (1 : CReal)⁻¹ = (1 : CReal) := by
  have h := CReal.mul_inv_cancel CReal.one_ne_zero
  rwa [CReal.one_mul] at h

private theorem vk_inv_inv (x : CReal) : (x⁻¹)⁻¹ = x := by
  by_cases hx : x = 0
  · subst hx; rw [CReal.inv_zero, CReal.inv_zero]
  · have h1 : x⁻¹ ≠ 0 := fun h0 => by
      have hm := CReal.mul_inv_cancel hx
      rw [h0, CReal.mul_zero] at hm; exact CReal.one_ne_zero hm.symm
    have hmul : (x⁻¹)⁻¹ = (x⁻¹)⁻¹ * (x⁻¹ * x) := by
      rw [CReal.inv_mul_cancel hx, CReal.mul_one]
    rw [hmul, ← CReal.mul_assoc, CReal.inv_mul_cancel h1, CReal.one_mul]

private theorem vk_creal_lt_iff (x y : CReal) : x < y ↔ x ≤ y ∧ ¬ y ≤ x := by
  constructor
  · intro ⟨hle, hne⟩; exact ⟨hle, fun hge => hne (CReal.le_antisymm hle hge)⟩
  · intro ⟨hle, hnge⟩; exact ⟨hle, fun heq => hnge (heq ▸ CReal.le_refl x)⟩

private theorem vk_creal_zero_lt_one : (0 : CReal) < (1 : CReal) :=
  ⟨(CReal.ofRat_le_iff 0 1).mpr (by decide), CReal.one_ne_zero.symm⟩

private theorem vk_mul_lt_of_pos_left {a b c : CReal} (hab : a < b) (hc : (0 : CReal) < c) :
    c * a < c * b := by
  refine ⟨CReal.mul_le_mul_of_nonneg_left hab.1 hc.1, fun hEq => hab.2 ?_⟩
  have h0 : c * (a - b) = 0 := by rw [CReal.mul_sub, hEq, CReal.sub_self]
  rcases CReal.mul_eq_zero_iff.mp h0 with hc0 | hab0
  · exact absurd hc0.symm hc.2
  · exact CReal.sub_eq_zero_iff.mp hab0

private theorem vk_mul_lt_of_pos_right {a b c : CReal} (hab : a < b) (hc : (0 : CReal) < c) :
    a * c < b * c := by
  rw [CReal.mul_comm a c, CReal.mul_comm b c]; exact vk_mul_lt_of_pos_left hab hc

private noncomputable local instance : Pow CReal Nat := ⟨vkCRealPowNC⟩
private noncomputable local instance : Pow CReal Int := ⟨vkCRealZPowNC⟩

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
  pow_succ a n := CReal.mul_comm a (vkCRealPowNC a n)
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
  zpow_succ a n := by rw [← Int.natCast_add_one]; exact CReal.mul_comm a (vkCRealPowNC a n)
  zpow_neg a n := by
    cases n with
    | ofNat k => cases k with | zero => exact vk_inv_one.symm | succ _ => rfl
    | negSucc j => exact (vk_inv_inv (vkCRealPowNC a (j + 1))).symm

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
  lt_iff := vk_creal_lt_iff

private local instance : Lean.Grind.OrderedAdd CReal where
  add_le_left_iff {a b} c := ⟨CReal.add_le_add_right c, fun h => by
    have h' := CReal.add_le_add_right (-c) h
    rwa [CReal.add_assoc, CReal.add_neg_cancel, CReal.add_zero,
      CReal.add_assoc, CReal.add_neg_cancel, CReal.add_zero] at h'⟩

private local instance : Lean.Grind.OrderedRing CReal where
  zero_lt_one := vk_creal_zero_lt_one
  mul_lt_mul_of_pos_left := vk_mul_lt_of_pos_left
  mul_lt_mul_of_pos_right := vk_mul_lt_of_pos_right

attribute [local grind =] CReal.ofRat_add CReal.ofRat_sub CReal.ofRat_neg CReal.ofRat_mul
  CReal.ofRat_le_iff

private theorem vk_ofRat_lt_iff (p q : Rat) : CReal.ofRat p < CReal.ofRat q ↔ p < q := by
  rw [vk_creal_lt_iff, CReal.ofRat_le_iff, CReal.ofRat_le_iff]; grind

private theorem vk_ofRat_inv (q : Rat) : CReal.ofRat q⁻¹ = (CReal.ofRat q)⁻¹ := by
  by_cases hq : q = 0
  · subst hq; rw [Rat.inv_zero, CReal.ofRat_zero, CReal.inv_zero]
  · have hcr : CReal.ofRat q ≠ 0 := fun h => hq (CReal.ofRat_inj.mp h)
    have hm : CReal.ofRat q * CReal.ofRat q⁻¹ = 1 := by
      rw [← CReal.ofRat_mul, Rat.mul_inv_cancel q hq]; rfl
    have h1 := congrArg (fun z => (CReal.ofRat q)⁻¹ * z) hm
    rwa [← CReal.mul_assoc, CReal.inv_mul_cancel hcr, CReal.one_mul, CReal.mul_one] at h1

private theorem vk_ofRat_div (p q : Rat) : CReal.ofRat (p / q) = CReal.ofRat p / CReal.ofRat q := by
  rw [Rat.div_def, CReal.ofRat_mul, vk_ofRat_inv, CReal.div_eq_mul_inv]

private theorem vk_real_add (a b : Int) :
    vkHlrRealOfInt (a + b) = vkHlrRealOfInt a + vkHlrRealOfInt b := by
  unfold vkHlrRealOfInt; rw [Rat.intCast_add, CReal.ofRat_add]

private theorem vk_real_sub (a b : Int) :
    vkHlrRealOfInt (a - b) = vkHlrRealOfInt a - vkHlrRealOfInt b := by
  unfold vkHlrRealOfInt; rw [Rat.intCast_sub, CReal.ofRat_sub]

private theorem vk_real_mul (a b : Int) :
    vkHlrRealOfInt (a * b) = vkHlrRealOfInt a * vkHlrRealOfInt b := by
  unfold vkHlrRealOfInt; rw [Rat.intCast_mul, CReal.ofRat_mul]

private theorem vk_real_neg (a : Int) :
    vkHlrRealOfInt (-a) = -vkHlrRealOfInt a := by
  unfold vkHlrRealOfInt; rw [Rat.intCast_neg, CReal.ofRat_neg]

private theorem vk_real_zero : vkHlrRealOfInt 0 = (0 : CReal) := rfl

private theorem vk_real_pos_of_pos {a : Int} (h : 0 < a) : (0 : CReal) < vkHlrRealOfInt a :=
  (vk_ofRat_lt_iff 0 (a : Rat)).mpr (Rat.intCast_pos.mpr h)

private theorem vk_real_nonneg_of_nonneg {a : Int} (h : 0 ≤ a) :
    (0 : CReal) ≤ vkHlrRealOfInt a :=
  (CReal.ofRat_le_iff 0 (a : Rat)).mpr (Rat.intCast_nonneg.mpr h)

private theorem vk_real_lt_of_lt {a b : Int} (h : a < b) :
    vkHlrRealOfInt a < vkHlrRealOfInt b :=
  (vk_ofRat_lt_iff (a : Rat) (b : Rat)).mpr (Rat.intCast_lt_intCast.mpr h)

private theorem vk_real_eq_of_eq {a b : Int} (h : a = b) :
    vkHlrRealOfInt a = vkHlrRealOfInt b := by rw [h]

private theorem vk_creal_mul_pos {a b : CReal} (ha : (0 : CReal) < a) (hb : (0 : CReal) < b) :
    (0 : CReal) < a * b := by
  have h := vk_mul_lt_of_pos_left hb ha; rwa [CReal.mul_zero] at h

private theorem vk_creal_inv_pos {a : CReal} (ha : (0 : CReal) < a) : (0 : CReal) < a⁻¹ := by
  have hne : a ≠ 0 := ha.2.symm
  have h1 : a * a⁻¹ = 1 := CReal.mul_inv_cancel hne
  rcases CReal.le_total a⁻¹ 0 with hle | hge
  · have hm := CReal.mul_le_mul_of_nonneg_left hle ha.1
    rw [CReal.mul_zero, h1] at hm
    exact absurd hm (by grind)
  · exact ⟨hge, fun h0 => by rw [← h0, CReal.mul_zero] at h1; exact CReal.one_ne_zero h1.symm⟩

private theorem vk_creal_div_pos {a b : CReal} (ha : (0 : CReal) < a) (hb : (0 : CReal) < b) :
    (0 : CReal) < a / b := by
  rw [CReal.div_eq_mul_inv]; exact vk_creal_mul_pos ha (vk_creal_inv_pos hb)

private theorem vk_creal_div_nonneg {a b : CReal} (ha : (0 : CReal) ≤ a) (hb : (0 : CReal) < b) :
    (0 : CReal) ≤ a / b := by
  rw [CReal.div_eq_mul_inv]; exact CReal.mul_nonneg ha (vk_creal_inv_pos hb).1

private theorem vk_creal_half_pos {a : CReal} (ha : (0 : CReal) < a) :
    (0 : CReal) < a / (2 : CReal) :=
  vk_creal_div_pos ha (by grind)

private theorem vk_creal_min_pos {a b : CReal} (ha : (0 : CReal) < a) (hb : (0 : CReal) < b) :
    ∃ c : CReal, (0 : CReal) < c ∧ c < a ∧ c < b := by
  rcases CReal.le_total a b with hle | hge
  · exact ⟨a / (2 : CReal), vk_creal_half_pos ha, by grind, by grind⟩
  · exact ⟨b / (2 : CReal), vk_creal_half_pos hb, by grind, by grind⟩

private theorem vk_pt3_ext {p q : Pt3Real}
    (h1 : p.1 = q.1) (h2 : p.2.1 = q.2.1) (h3 : p.2.2 = q.2.2) : p = q := by
  rcases p with ⟨px, py, pz⟩; rcases q with ⟨qx, qy, qz⟩
  simp only at h1 h2 h3; rw [h1, h2, h3]

private theorem vk_mat3_ext {A B : Mat3Real}
    (h00 : A.r00 = B.r00) (h01 : A.r01 = B.r01) (h02 : A.r02 = B.r02)
    (h10 : A.r10 = B.r10) (h11 : A.r11 = B.r11) (h12 : A.r12 = B.r12)
    (h20 : A.r20 = B.r20) (h21 : A.r21 = B.r21) (h22 : A.r22 = B.r22) : A = B := by
  cases A; cases B
  simp only at h00 h01 h02 h10 h11 h12 h20 h21 h22
  subst h00 h01 h02 h10 h11 h12 h20 h21 h22; rfl

private theorem vk_det_scale_id (a00 a01 a02 a10 a11 a12 a20 a21 a22 invS : CReal) :
    (a00 * invS) * ((a11 * invS) * (a22 * invS) - (a12 * invS) * (a21 * invS)) -
    (a01 * invS) * ((a10 * invS) * (a22 * invS) - (a12 * invS) * (a20 * invS)) +
    (a02 * invS) * ((a10 * invS) * (a21 * invS) - (a11 * invS) * (a20 * invS)) =
    (a00 * (a11 * a22 - a12 * a21) - a01 * (a10 * a22 - a12 * a20) +
      a02 * (a10 * a21 - a11 * a20)) * (invS * invS * invS) := by grind

private theorem vk_adj_sq_id (r00 r01 r02 r10 r11 r12 : CReal) :
    let c0 := r01 * r12 - r02 * r11
    let c1 := r02 * r10 - r00 * r12
    let c2 := r00 * r11 - r01 * r10
    c0 * c0 + c1 * c1 + c2 * c2 =
      (r00 * r00 + r01 * r01 + r02 * r02) * (r10 * r10 + r11 * r11 + r12 * r12) -
      (r00 * r10 + r01 * r11 + r02 * r12) * (r00 * r10 + r01 * r11 + r02 * r12) := by
  dsimp only; grind

private theorem vk_adj_dot_id (r00 r01 r02 r10 r11 r12 r20 r21 r22 : CReal) :
    let c0 := r01 * r12 - r02 * r11
    let c1 := r02 * r10 - r00 * r12
    let c2 := r00 * r11 - r01 * r10
    c0 * r20 + c1 * r21 + c2 * r22 =
      r00 * (r11 * r22 - r12 * r21) - r01 * (r10 * r22 - r12 * r20) +
      r02 * (r10 * r21 - r11 * r20) := by
  dsimp only; grind

private theorem vk_inv3 (s invS : CReal) (hinv : s * invS = 1) :
    (s * s * s) * (invS * invS * invS) = 1 := by grind

private theorem vk_sum3_nonneg_eq_zero {a b c : CReal}
    (ha : (0 : CReal) ≤ a) (hb : (0 : CReal) ≤ b) (hc : (0 : CReal) ≤ c) (h : a + b + c = 0) :
    a = 0 ∧ b = 0 ∧ c = 0 := ⟨by grind, by grind, by grind⟩

private theorem vk_dot_lin_zero (lam k a1 a2 a3 t1 t2 t3 : CReal)
    (hta : t1 * a1 + t2 * a2 + t3 * a3 = 0) :
    (lam * a1 + k * t1) * a1 + (lam * a2 + k * t2) * a2 + (lam * a3 + k * t3) * a3 =
      lam * (a1 * a1 + a2 * a2 + a3 * a3) := by grind

private theorem vk_reconstruct_entry (x y invS : CReal) :
    (x * invS) * (y * invS) = y * (invS * invS) * x := by grind

private theorem vk_cancel_invS (p q r t w s invS : CReal) (hinv : s * invS = 1)
    (h : (p * invS) * (q * invS) - (r * invS) * (t * invS) = w * invS) :
    p * q - r * t = s * w := by
  have hm := congrArg (fun z => z * (s * s)) h
  have hL : ((p * invS) * (q * invS) - (r * invS) * (t * invS)) * (s * s) =
      (p * q - r * t) * ((s * invS) * (s * invS)) := by grind
  have hR : (w * invS) * (s * s) = (s * w) * (s * invS) := by grind
  rw [hL, hR, hinv, CReal.mul_one, CReal.mul_one, CReal.mul_one] at hm; exact hm

private theorem vk_bary_combine (w0 w1 w2 a b c u0 u1 area2 aW bW qInv aInv : CReal)
    (hWU : w0 * a + w1 * b + w2 * c = area2 * (aW * u0 + bW * u1))
    (haInv : area2 * aInv = 1) :
    (w0 * (qInv * aInv)) * a + (w1 * (qInv * aInv)) * b + (w2 * (qInv * aInv)) * c -
      (aW * qInv * u0 + bW * qInv * u1) = 0 := by
  have hL : (w0 * (qInv * aInv)) * a + (w1 * (qInv * aInv)) * b + (w2 * (qInv * aInv)) * c =
      (w0 * a + w1 * b + w2 * c) * (qInv * aInv) := by grind
  rw [hL, hWU]
  have h1 : area2 * (aW * u0 + bW * u1) * (qInv * aInv) =
      (area2 * aInv) * (aW * qInv * u0 + bW * qInv * u1) := by grind
  rw [h1, haInv, CReal.one_mul, CReal.sub_self]

private theorem vk_bary_depth_combine (w0 w1 w2 za zb zc z0 z1 area2 aW bW d0 d1 qInv aInv : CReal)
    (hWZ : w0 * za + w1 * zb + w2 * zc - area2 * (aW * z0 + bW * z1) = aW * d0 + bW * d1)
    (haInv : area2 * aInv = 1) :
    (w0 * (qInv * aInv)) * za + (w1 * (qInv * aInv)) * zb + (w2 * (qInv * aInv)) * zc -
      (aW * qInv * z0 + bW * qInv * z1) = (aW * d0 + bW * d1) * (qInv * aInv) := by
  have h1 : (w0 * (qInv * aInv)) * za + (w1 * (qInv * aInv)) * zb + (w2 * (qInv * aInv)) * zc -
      (aW * qInv * z0 + bW * qInv * z1) =
      (w0 * za + w1 * zb + w2 * zc) * (qInv * aInv) -
        (area2 * aInv) * (aW * qInv * z0 + bW * qInv * z1) := by
    rw [haInv, CReal.one_mul]; grind
  rw [h1]
  have h2 : (w0 * za + w1 * zb + w2 * zc) * (qInv * aInv) -
      (area2 * aInv) * (aW * qInv * z0 + bW * qInv * z1) =
      (w0 * za + w1 * zb + w2 * zc - area2 * (aW * z0 + bW * z1)) * (qInv * aInv) := by grind
  rw [h2, hWZ]

private theorem vk_complete_weight (l0 l1 l2 ua va ub vb uc vc u0 v0 u1 v1 aW bW qDen : CReal)
    (hSum : l0 + l1 + l2 = 1) (hAB : aW + bW = qDen)
    (hU : qDen * (l0 * ua + l1 * ub + l2 * uc) = aW * u0 + bW * u1)
    (hV : qDen * (l0 * va + l1 * vb + l2 * vc) = aW * v0 + bW * v1) :
    aW * ((uc - ub) * (v0 - vb) - (vc - vb) * (u0 - ub)) +
    bW * ((uc - ub) * (v1 - vb) - (vc - vb) * (u1 - ub)) =
      l0 * qDen * ((ub - ua) * (vc - va) - (vb - va) * (uc - ua)) := by
  have hL : aW * ((uc - ub) * (v0 - vb) - (vc - vb) * (u0 - ub)) +
      bW * ((uc - ub) * (v1 - vb) - (vc - vb) * (u1 - ub)) =
      (uc - ub) * ((aW * v0 + bW * v1) - (aW + bW) * vb) -
      (vc - vb) * ((aW * u0 + bW * u1) - (aW + bW) * ub) := by grind
  rw [hL, hAB, ← hU, ← hV]
  have h1 : (uc - ub) * (qDen * (l0 * va + l1 * vb + l2 * vc) - qDen * vb) -
      (vc - vb) * (qDen * (l0 * ua + l1 * ub + l2 * uc) - qDen * ub) =
      qDen * ((uc - ub) * (l0 * va + l1 * vb + l2 * vc - (l0 + l1 + l2) * vb) -
              (vc - vb) * (l0 * ua + l1 * ub + l2 * uc - (l0 + l1 + l2) * ub)) := by
    rw [hSum, CReal.one_mul]; grind
  rw [h1]; grind

private theorem vk_complete_depth (l0 l1 l2 za zb zc z0 z1 aW bW qDen area2 tHit s2 : CReal)
    (hD : qDen * (l0 * za + l1 * zb + l2 * zc) = aW * z0 + bW * z1 + qDen * (tHit * s2)) :
    l0 * qDen * area2 * za + l1 * qDen * area2 * zb + l2 * qDen * area2 * zc -
      area2 * (aW * z0 + bW * z1) = tHit * s2 * qDen * area2 := by
  have hL : l0 * qDen * area2 * za + l1 * qDen * area2 * zb + l2 * qDen * area2 * zc =
      area2 * (qDen * (l0 * za + l1 * zb + l2 * zc)) := by grind
  rw [hL, hD]; grind

/-! ## 1. Camera Orthogonality (`SO(3)`) & Projection Theorems -/

/-- **`vkHlr_camera_ortho_sound`:** A validated `VkHlrCameraOk` frame defines a genuine `SO(3)`
rotation matrix `R = vkHlrCamMat3 cam` (`R^T R = R R^T = I`, `det R = +1`), preserving `CReal^3`
dot products, squared norms, and exact orthographic projection coordinates. -/
public theorem vkHlr_camera_ortho_sound {cam : VkHlrCameraModel} (hCam : VkHlrCameraOk cam) :
    let R := vkHlrCamMat3 cam
    IsProperRotation3 R ∧
    mat3Mul R (mat3Transpose R) = mat3Id ∧
    (∀ u v : Pt3Real, pt3Dot (mat3MulVec R u) (mat3MulVec R v) = pt3Dot u v) ∧
    (∀ u : Pt3Real, pt3NormSq (mat3MulVec R u) = pt3NormSq u) ∧
    (∀ x y z : Int,
      let pp := vkHlrProjectPt cam x y z
      let s := vkHlrRealOfInt cam.s
      mat3MulVec R (pt3Sub (vkHlrPt3Real x y z) (vkHlrCamOriginReal cam)) =
        (vkHlrRealOfInt pp.u / s, vkHlrRealOfInt pp.v / s, vkHlrRealOfInt pp.depth / s)) := by
  rcases hCam with ⟨hB, huu, hvv, hdd, huv, hud, hvd, hdet⟩
  have hsPos : (0 : CReal) < vkHlrRealOfInt cam.s := vk_real_pos_of_pos (by have := hB.1.1; omega)
  have hsNe : vkHlrRealOfInt cam.s ≠ 0 := hsPos.2.symm
  have hinv : vkHlrRealOfInt cam.s * (vkHlrRealOfInt cam.s)⁻¹ = 1 := CReal.mul_inv_cancel hsNe
  have huuR := vk_real_eq_of_eq huu; simp only [vk_real_add, vk_real_mul] at huuR
  have hvvR := vk_real_eq_of_eq hvv; simp only [vk_real_add, vk_real_mul] at hvvR
  have hddR := vk_real_eq_of_eq hdd; simp only [vk_real_add, vk_real_mul] at hddR
  have huvR := vk_real_eq_of_eq huv; simp only [vk_real_add, vk_real_mul, vk_real_zero] at huvR
  have hudR := vk_real_eq_of_eq hud; simp only [vk_real_add, vk_real_mul, vk_real_zero] at hudR
  have hvdR := vk_real_eq_of_eq hvd; simp only [vk_real_add, vk_real_mul, vk_real_zero] at hvdR
  have hdetR := vk_real_eq_of_eq hdet
  simp only [VkHlrCameraModel.detInt, vk_real_add, vk_real_sub, vk_real_mul] at hdetR
  have hRRt : mat3Mul (vkHlrCamMat3 cam) (mat3Transpose (vkHlrCamMat3 cam)) = mat3Id := by
    let invS := (vkHlrRealOfInt cam.s)⁻¹
    have hinv2 : (vkHlrRealOfInt cam.s * vkHlrRealOfInt cam.s) * (invS * invS) = 1 := by
      have h1 : (vkHlrRealOfInt cam.s * vkHlrRealOfInt cam.s) * (invS * invS) =
          (vkHlrRealOfInt cam.s * invS) * (vkHlrRealOfInt cam.s * invS) := by grind only
      rw [h1]; dsimp only [invS]; rw [hinv, CReal.mul_one]
    have hdotScale : ∀ a1 a2 a3 b1 b2 b3 : CReal,
        (a1 * invS) * (b1 * invS) + (a2 * invS) * (b2 * invS) + (a3 * invS) * (b3 * invS) =
        (a1 * b1 + a2 * b2 + a3 * b3) * (invS * invS) := fun _ _ _ _ _ _ => by grind
    apply vk_mat3_ext <;>
      dsimp only [mat3Mul, mat3Transpose, vkHlrCamMat3, mat3Id] <;>
      rw [hdotScale]
    · rw [huuR, hinv2]
    · rw [huvR, CReal.zero_mul]
    · rw [hudR, CReal.zero_mul]
    · rw [show vkHlrRealOfInt cam.vx * vkHlrRealOfInt cam.ux +
          vkHlrRealOfInt cam.vy * vkHlrRealOfInt cam.uy +
          vkHlrRealOfInt cam.vz * vkHlrRealOfInt cam.uz = 0 by grind, CReal.zero_mul]
    · rw [hvvR, hinv2]
    · rw [hvdR, CReal.zero_mul]
    · rw [show vkHlrRealOfInt cam.dx * vkHlrRealOfInt cam.ux +
          vkHlrRealOfInt cam.dy * vkHlrRealOfInt cam.uy +
          vkHlrRealOfInt cam.dz * vkHlrRealOfInt cam.uz = 0 by grind, CReal.zero_mul]
    · rw [show vkHlrRealOfInt cam.dx * vkHlrRealOfInt cam.vx +
          vkHlrRealOfInt cam.dy * vkHlrRealOfInt cam.vy +
          vkHlrRealOfInt cam.dz * vkHlrRealOfInt cam.vz = 0 by grind, CReal.zero_mul]
    · rw [hddR, hinv2]
  have hOrthoT : IsOrthogonal3 (mat3Transpose (vkHlrCamMat3 cam)) := by
    unfold IsOrthogonal3
    have hTT : mat3Transpose (mat3Transpose (vkHlrCamMat3 cam)) = vkHlrCamMat3 cam := rfl
    rw [hTT]; exact hRRt
  have hOrtho : IsOrthogonal3 (vkHlrCamMat3 cam) := by
    have h := isOrthogonal3_transpose hOrthoT
    have hTT : mat3Transpose (mat3Transpose (vkHlrCamMat3 cam)) = vkHlrCamMat3 cam := rfl
    rwa [hTT] at h
  have hDet : mat3Det (vkHlrCamMat3 cam) = (1 : CReal) := by
    dsimp only [mat3Det, vkHlrCamMat3]
    rw [vk_det_scale_id, hdetR]
    exact vk_inv3 _ _ hinv
  refine ⟨⟨hOrtho, hDet⟩, hRRt, isOrthogonal3_preserves_dot hOrtho,
    isOrthogonal3_preserves_normSq hOrtho, fun x y z => ?_⟩
  apply vk_pt3_ext <;>
    simp only [mat3MulVec, vkHlrCamMat3, pt3Sub, vkHlrPt3Real, vkHlrCamOriginReal,
      vkHlrProjectPt, vk_real_add, vk_real_sub, vk_real_mul, CReal.div_eq_mul_inv] <;> grind

/-- Exact right-handed cross-product identity `u × v = s • d` for any `VkHlrCameraOk` frame. -/
public theorem vkHlr_camera_cross_uv {cam : VkHlrCameraModel} (hCam : VkHlrCameraOk cam) :
    cam.uy * cam.vz - cam.uz * cam.vy = cam.s * cam.dx ∧
    cam.uz * cam.vx - cam.ux * cam.vz = cam.s * cam.dy ∧
    cam.ux * cam.vy - cam.uy * cam.vx = cam.s * cam.dz := by
  have hS := vkHlr_camera_ortho_sound hCam
  have hDet1 := hS.1.2
  have hOrtho := hS.1.1
  have hR_adj : ∀ A : Mat3Real, IsProperRotation3 A →
      A.r01 * A.r12 - A.r02 * A.r11 = A.r20 ∧
      A.r02 * A.r10 - A.r00 * A.r12 = A.r21 ∧
      A.r00 * A.r11 - A.r01 * A.r10 = A.r22 := by
    intro A ⟨hO, hD⟩
    have hMul : mat3Mul A (mat3Transpose A) = mat3Id := isOrthogonal3_mul_transpose hO
    have h00 := congrArg Mat3Real.r00 hMul
    have h11 := congrArg Mat3Real.r11 hMul
    have h22 := congrArg Mat3Real.r22 hMul
    have h01 := congrArg Mat3Real.r01 hMul
    have h02 := congrArg Mat3Real.r02 hMul
    have h12 := congrArg Mat3Real.r12 hMul
    dsimp only [mat3Mul, mat3Transpose, mat3Id] at h00 h11 h22 h01 h02 h12
    dsimp only [mat3Det] at hD
    have hsq : (A.r01 * A.r12 - A.r02 * A.r11 - A.r20) * (A.r01 * A.r12 - A.r02 * A.r11 - A.r20) +
        (A.r02 * A.r10 - A.r00 * A.r12 - A.r21) * (A.r02 * A.r10 - A.r00 * A.r12 - A.r21) +
        (A.r00 * A.r11 - A.r01 * A.r10 - A.r22) * (A.r00 * A.r11 - A.r01 * A.r10 - A.r22) = 0 := by
      let c0 := A.r01 * A.r12 - A.r02 * A.r11
      let c1 := A.r02 * A.r10 - A.r00 * A.r12
      let c2 := A.r00 * A.r11 - A.r01 * A.r10
      have hExp : (c0 - A.r20) * (c0 - A.r20) + (c1 - A.r21) * (c1 - A.r21) +
          (c2 - A.r22) * (c2 - A.r22) =
          (c0 * c0 + c1 * c1 + c2 * c2) - (2 : CReal) * (c0 * A.r20 + c1 * A.r21 + c2 * A.r22) +
          (A.r20 * A.r20 + A.r21 * A.r21 + A.r22 * A.r22) := by grind
      have hLag := vk_adj_sq_id A.r00 A.r01 A.r02 A.r10 A.r11 A.r12
      have hDot := vk_adj_dot_id A.r00 A.r01 A.r02 A.r10 A.r11 A.r12 A.r20 A.r21 A.r22
      change (c0 - A.r20) * (c0 - A.r20) + (c1 - A.r21) * (c1 - A.r21) +
        (c2 - A.r22) * (c2 - A.r22) = 0
      rw [hExp, hLag, hDot, h00, h11, h22, h01, hD]; grind only
    have hnn1 := CReal.sq_nonneg (A.r01 * A.r12 - A.r02 * A.r11 - A.r20)
    have hnn2 := CReal.sq_nonneg (A.r02 * A.r10 - A.r00 * A.r12 - A.r21)
    have hnn3 := CReal.sq_nonneg (A.r00 * A.r11 - A.r01 * A.r10 - A.r22)
    have ⟨hz1, hz2, hz3⟩ := vk_sum3_nonneg_eq_zero hnn1 hnn2 hnn3 hsq
    have sq0 : ∀ x : CReal, x * x = 0 → x = 0 := fun x hx =>
      (CReal.mul_eq_zero_iff.mp hx).elim id id
    exact ⟨CReal.sub_eq_zero_iff.mp (sq0 _ hz1),
           CReal.sub_eq_zero_iff.mp (sq0 _ hz2),
           CReal.sub_eq_zero_iff.mp (sq0 _ hz3)⟩
  have ⟨hx, hy, hz⟩ := hR_adj (vkHlrCamMat3 cam) ⟨hOrtho, hDet1⟩
  dsimp only [vkHlrCamMat3] at hx hy hz
  have hsPos : (0 : CReal) < vkHlrRealOfInt cam.s :=
    vk_real_pos_of_pos (by have := hCam.1.1.1; omega)
  have hinv : vkHlrRealOfInt cam.s * (vkHlrRealOfInt cam.s)⁻¹ = 1 :=
    CReal.mul_inv_cancel hsPos.2.symm
  have back : ∀ a b : Int, vkHlrRealOfInt a = vkHlrRealOfInt b → a = b := fun a b h =>
    Rat.intCast_inj.mp (CReal.ofRat_inj.mp h)
  refine ⟨back _ _ ?_, back _ _ ?_, back _ _ ?_⟩
  · simp only [vk_real_sub, vk_real_mul]; exact vk_cancel_invS _ _ _ _ _ _ _ hinv hx
  · simp only [vk_real_sub, vk_real_mul]; exact vk_cancel_invS _ _ _ _ _ _ _ hinv hy
  · simp only [vk_real_sub, vk_real_mul]; exact vk_cancel_invS _ _ _ _ _ _ _ hinv hz

/-- Exact triangle front-facing correspondence: `area2 = orient2d(proj(T))` equals
`s * ((P1 - P0) × (P2 - P0)) · view_d`, so `area2 > 0 ↔ N · d > 0`! -/
public theorem vkHlr_projectTri_area2_eq_normal_dot {cam : VkHlrCameraModel}
    (hCam : VkHlrCameraOk cam) (t : VkHlrTri3Model) :
    let e1x := t.x1 - t.x0; let e1y := t.y1 - t.y0; let e1z := t.z1 - t.z0
    let e2x := t.x2 - t.x0; let e2y := t.y2 - t.y0; let e2z := t.z2 - t.z0
    let nx := e1y * e2z - e1z * e2y
    let ny := e1z * e2x - e1x * e2z
    let nz := e1x * e2y - e1y * e2x
    (vkHlrProjectTri cam t).area2 = cam.s * (nx * cam.dx + ny * cam.dy + nz * cam.dz) := by
  have ⟨cx, cy, cz⟩ := vkHlr_camera_cross_uv hCam
  dsimp only [vkHlrProjectTri, vkHlrProjectPt, vkHlrOrient2d]
  have hid :
      ((cam.ux * (t.x1 - cam.ox) + cam.uy * (t.y1 - cam.oy) + cam.uz * (t.z1 - cam.oz)) -
        (cam.ux * (t.x0 - cam.ox) + cam.uy * (t.y0 - cam.oy) + cam.uz * (t.z0 - cam.oz))) *
      ((cam.vx * (t.x2 - cam.ox) + cam.vy * (t.y2 - cam.oy) + cam.vz * (t.z2 - cam.oz)) -
        (cam.vx * (t.x0 - cam.ox) + cam.vy * (t.y0 - cam.oy) + cam.vz * (t.z0 - cam.oz))) -
      ((cam.vx * (t.x1 - cam.ox) + cam.vy * (t.y1 - cam.oy) + cam.vz * (t.z1 - cam.oz)) -
        (cam.vx * (t.x0 - cam.ox) + cam.vy * (t.y0 - cam.oy) + cam.vz * (t.z0 - cam.oz))) *
      ((cam.ux * (t.x2 - cam.ox) + cam.uy * (t.y2 - cam.oy) + cam.uz * (t.z2 - cam.oz)) -
        (cam.ux * (t.x0 - cam.ox) + cam.uy * (t.y0 - cam.oy) + cam.uz * (t.z0 - cam.oz))) =
      ((t.y1 - t.y0) * (t.z2 - t.z0) - (t.z1 - t.z0) * (t.y2 - t.y0)) *
        (cam.uy * cam.vz - cam.uz * cam.vy) +
      ((t.z1 - t.z0) * (t.x2 - t.x0) - (t.x1 - t.x0) * (t.z2 - t.z0)) *
        (cam.uz * cam.vx - cam.ux * cam.vz) +
      ((t.x1 - t.x0) * (t.y2 - t.y0) - (t.y1 - t.y0) * (t.x2 - t.x0)) *
        (cam.ux * cam.vy - cam.uy * cam.vx) := by grind
  rw [hid, cx, cy, cz]; grind

/-! ## 2. Exact Silhouette Grazing Proofs (Cylinder, Sphere, Cone) -/

/-- **`vkHlr_cyl_silh_exact_grazing`:** Every emitted cylinder silhouette generator point lies
strictly on the cylinder surface (`vkHlrCylImplicit = 0`) AND satisfies exact grazing
`∇F_cyl(p) · view_d = 0`, with `t · d = 0` and `t · a = 0` identically. -/
public theorem vkHlr_cyl_silh_exact_grazing {cam : VkHlrCameraModel} {cyl : VkHlrCylInModel}
    (_hCam : VkHlrCameraOk cam) (hCyl : VkHlrCylInWf cyl) :
    let out := vkHlrEmitCylSilh cam cyl
    let c := vkHlrPt3Real cyl.cx cyl.cy cyl.cz
    let a := vkHlrPt3Real cyl.ax cyl.ay cyl.az
    let t := vkHlrPt3Real out.tx out.ty out.tz
    let r := vkHlrRealOfInt cyl.radius
    out.tx * cam.dx + out.ty * cam.dy + out.tz * cam.dz = 0 ∧
    out.tx * cyl.ax + out.ty * cyl.ay + out.tz * cyl.az = 0 ∧
    (out.hasSilh = 1 →
      (0 : CReal) < pt3NormSq t ∧
      ∀ (len lam sgn : CReal), len * len = pt3NormSq t → (0 : CReal) < len → sgn * sgn = 1 →
        let p := pt3Add (pt3Add c (pt3Scale lam a)) (pt3Scale (sgn * r / len) t)
        vkHlrCylImplicit c a r p = 0 ∧
        pt3Dot (vkHlrCylGrad c a p) (vkHlrCamViewDirReal cam) = 0) := by
  dsimp only [vkHlrEmitCylSilh]
  refine ⟨by grind, by grind, fun hHas => ?_⟩
  have htNe : cyl.ay * cam.dz - cyl.az * cam.dy ≠ 0 ∨
      cyl.az * cam.dx - cyl.ax * cam.dz ≠ 0 ∨
      cyl.ax * cam.dy - cyl.ay * cam.dx ≠ 0 :=
    Classical.byContradiction fun hall => by
      have h0 : cyl.ay * cam.dz - cyl.az * cam.dy = 0 ∧
          cyl.az * cam.dx - cyl.ax * cam.dz = 0 ∧
          cyl.ax * cam.dy - cyl.ay * cam.dx = 0 := by grind
      simp [h0] at hHas
  have htPos : (0 : CReal) < pt3NormSq
      (vkHlrPt3Real (cyl.ay * cam.dz - cyl.az * cam.dy)
        (cyl.az * cam.dx - cyl.ax * cam.dz) (cyl.ax * cam.dy - cyl.ay * cam.dx)) := by
    unfold pt3NormSq pt3Dot vkHlrPt3Real
    rcases htNe with h | h | h
    · have hp : (0 : Int) < (cyl.ay * cam.dz - cyl.az * cam.dy) *
          (cyl.ay * cam.dz - cyl.az * cam.dy) := by
        rcases Int.lt_or_gt_of_ne h with hlt | hgt
        · exact Int.mul_pos_of_neg_of_neg hlt hlt
        · exact Int.mul_pos hgt hgt
      have h1 := vk_real_pos_of_pos hp; rw [vk_real_mul] at h1
      have := CReal.sq_nonneg (vkHlrRealOfInt (cyl.az * cam.dx - cyl.ax * cam.dz))
      have := CReal.sq_nonneg (vkHlrRealOfInt (cyl.ax * cam.dy - cyl.ay * cam.dx)); grind
    · have hp : (0 : Int) < (cyl.az * cam.dx - cyl.ax * cam.dz) *
          (cyl.az * cam.dx - cyl.ax * cam.dz) := by
        rcases Int.lt_or_gt_of_ne h with hlt | hgt
        · exact Int.mul_pos_of_neg_of_neg hlt hlt
        · exact Int.mul_pos hgt hgt
      have h1 := vk_real_pos_of_pos hp; rw [vk_real_mul] at h1
      have := CReal.sq_nonneg (vkHlrRealOfInt (cyl.ay * cam.dz - cyl.az * cam.dy))
      have := CReal.sq_nonneg (vkHlrRealOfInt (cyl.ax * cam.dy - cyl.ay * cam.dx)); grind
    · have hp : (0 : Int) < (cyl.ax * cam.dy - cyl.ay * cam.dx) *
          (cyl.ax * cam.dy - cyl.ay * cam.dx) := by
        rcases Int.lt_or_gt_of_ne h with hlt | hgt
        · exact Int.mul_pos_of_neg_of_neg hlt hlt
        · exact Int.mul_pos hgt hgt
      have h1 := vk_real_pos_of_pos hp; rw [vk_real_mul] at h1
      have := CReal.sq_nonneg (vkHlrRealOfInt (cyl.ay * cam.dz - cyl.az * cam.dy))
      have := CReal.sq_nonneg (vkHlrRealOfInt (cyl.az * cam.dx - cyl.ax * cam.dz)); grind
  refine ⟨htPos, fun len lam sgn hLenSq hLenPos hSgn => ?_⟩
  have haNz : cyl.ax ≠ 0 ∨ cyl.ay ≠ 0 ∨ cyl.az ≠ 0 := hCyl.2.2.2.1.2.2.2
  have ha2Pos : (0 : CReal) < pt3NormSq (vkHlrPt3Real cyl.ax cyl.ay cyl.az) := by
    unfold pt3NormSq pt3Dot vkHlrPt3Real
    rcases haNz with h | h | h
    · have hp : (0 : Int) < cyl.ax * cyl.ax := by
        rcases Int.lt_or_gt_of_ne h with hlt | hgt
        · exact Int.mul_pos_of_neg_of_neg hlt hlt
        · exact Int.mul_pos hgt hgt
      have h1 := vk_real_pos_of_pos hp; rw [vk_real_mul] at h1
      have := CReal.sq_nonneg (vkHlrRealOfInt cyl.ay)
      have := CReal.sq_nonneg (vkHlrRealOfInt cyl.az); grind
    · have hp : (0 : Int) < cyl.ay * cyl.ay := by
        rcases Int.lt_or_gt_of_ne h with hlt | hgt
        · exact Int.mul_pos_of_neg_of_neg hlt hlt
        · exact Int.mul_pos hgt hgt
      have h1 := vk_real_pos_of_pos hp; rw [vk_real_mul] at h1
      have := CReal.sq_nonneg (vkHlrRealOfInt cyl.ax)
      have := CReal.sq_nonneg (vkHlrRealOfInt cyl.az); grind
    · have hp : (0 : Int) < cyl.az * cyl.az := by
        rcases Int.lt_or_gt_of_ne h with hlt | hgt
        · exact Int.mul_pos_of_neg_of_neg hlt hlt
        · exact Int.mul_pos hgt hgt
      have h1 := vk_real_pos_of_pos hp; rw [vk_real_mul] at h1
      have := CReal.sq_nonneg (vkHlrRealOfInt cyl.ax)
      have := CReal.sq_nonneg (vkHlrRealOfInt cyl.ay); grind
  have ha2Inv := CReal.mul_inv_cancel ha2Pos.2.symm
  have hLenInv := CReal.mul_inv_cancel hLenPos.2.symm
  let tR := vkHlrPt3Real (cyl.ay * cam.dz - cyl.az * cam.dy)
    (cyl.az * cam.dx - cyl.ax * cam.dz) (cyl.ax * cam.dy - cyl.ay * cam.dx)
  let aR := vkHlrPt3Real cyl.ax cyl.ay cyl.az
  have hta : pt3Dot tR aR = 0 := by
    dsimp only [pt3Dot, tR, aR, vkHlrPt3Real]
    simp only [vk_real_sub, vk_real_mul]; grind
  have htd : pt3Dot tR (vkHlrCamViewDirReal cam) = 0 := by
    dsimp only [pt3Dot, tR, vkHlrCamViewDirReal, vkHlrPt3Real]
    simp only [vk_real_sub, vk_real_mul]; grind
  have hRad :
      let w := pt3Sub (pt3Add (pt3Add (vkHlrPt3Real cyl.cx cyl.cy cyl.cz) (pt3Scale lam aR))
        (pt3Scale (sgn * vkHlrRealOfInt cyl.radius / len) tR)) (vkHlrPt3Real cyl.cx cyl.cy cyl.cz)
      pt3Sub w (pt3Scale (pt3Dot w aR / pt3NormSq aR) aR) =
        pt3Scale (sgn * vkHlrRealOfInt cyl.radius / len) tR := by
    dsimp only
    have hw : pt3Sub (pt3Add (pt3Add (vkHlrPt3Real cyl.cx cyl.cy cyl.cz) (pt3Scale lam aR))
          (pt3Scale (sgn * vkHlrRealOfInt cyl.radius / len) tR))
          (vkHlrPt3Real cyl.cx cyl.cy cyl.cz) =
        pt3Add (pt3Scale lam aR) (pt3Scale (sgn * vkHlrRealOfInt cyl.radius / len) tR) := by
      apply vk_pt3_ext <;> simp only [pt3Sub, pt3Add, pt3Scale] <;> grind
    rw [hw]
    have hdotW : pt3Dot (pt3Add (pt3Scale lam aR)
        (pt3Scale (sgn * vkHlrRealOfInt cyl.radius / len) tR)) aR = lam * pt3NormSq aR := by
      unfold pt3Dot at hta
      unfold pt3Dot pt3Add pt3Scale pt3NormSq
      exact vk_dot_lin_zero lam _ aR.1 aR.2.1 aR.2.2 tR.1 tR.2.1 tR.2.2 hta
    have hdivA : lam * pt3NormSq aR / pt3NormSq aR = lam := by
      rw [CReal.div_eq_mul_inv, CReal.mul_assoc]
      have ha2Inv' : pt3NormSq aR * (pt3NormSq aR)⁻¹ = 1 := ha2Inv
      rw [ha2Inv', CReal.mul_one]
    rw [hdotW, hdivA]
    apply vk_pt3_ext <;> simp only [pt3Sub, pt3Add, pt3Scale] <;> grind only
  constructor
  · unfold vkHlrCylImplicit
    dsimp only
    change pt3NormSq (pt3Sub _ (pt3Scale _ aR)) -
      vkHlrRealOfInt cyl.radius * vkHlrRealOfInt cyl.radius = 0
    rw [hRad]
    have hLenSq' : len * len = tR.1 * tR.1 + tR.2.1 * tR.2.1 + tR.2.2 * tR.2.2 := hLenSq
    unfold pt3NormSq pt3Dot pt3Scale
    rw [CReal.div_eq_mul_inv]
    have h1 : (sgn * vkHlrRealOfInt cyl.radius * len⁻¹) *
          (sgn * vkHlrRealOfInt cyl.radius * len⁻¹) *
        (tR.1 * tR.1 + tR.2.1 * tR.2.1 + tR.2.2 * tR.2.2) =
        (sgn * sgn) * (vkHlrRealOfInt cyl.radius * vkHlrRealOfInt cyl.radius) *
          ((len * len⁻¹) * (len * len⁻¹)) := by
      rw [← hLenSq']; grind only
    have hnorm : (sgn * vkHlrRealOfInt cyl.radius * len⁻¹ * tR.1) *
          (sgn * vkHlrRealOfInt cyl.radius * len⁻¹ * tR.1) +
        (sgn * vkHlrRealOfInt cyl.radius * len⁻¹ * tR.2.1) *
          (sgn * vkHlrRealOfInt cyl.radius * len⁻¹ * tR.2.1) +
        (sgn * vkHlrRealOfInt cyl.radius * len⁻¹ * tR.2.2) *
          (sgn * vkHlrRealOfInt cyl.radius * len⁻¹ * tR.2.2) =
        (sgn * vkHlrRealOfInt cyl.radius * len⁻¹) * (sgn * vkHlrRealOfInt cyl.radius * len⁻¹) *
          (tR.1 * tR.1 + tR.2.1 * tR.2.1 + tR.2.2 * tR.2.2) := by grind only
    rw [hnorm, h1, hSgn, hLenInv]; grind only
  · unfold vkHlrCylGrad
    dsimp only
    change pt3Dot (pt3Scale 2 (pt3Sub _ (pt3Scale _ aR))) (vkHlrCamViewDirReal cam) = 0
    rw [hRad]
    unfold pt3Dot at htd
    unfold pt3Dot pt3Scale; grind

/-- **`vkHlr_sphere_silh_exact_grazing`:** Every emitted sphere silhouette circle point lies on the
sphere surface (`vkHlrSphereImplicit = 0`), satisfies exact grazing `∇F_sph(p) · view_d = 0`, and
projects to the exact circle of center `(cu, cv)` and scaled radius `s * R`. -/
public theorem vkHlr_sphere_silh_exact_grazing {cam : VkHlrCameraModel} {sph : VkHlrSphereInModel}
    (hCam : VkHlrCameraOk cam) (_hSph : VkHlrSphereInWf sph) (ct st : CReal)
    (hUnit : ct * ct + st * st = 1) :
    let out := vkHlrEmitSphereSilh cam sph
    let c := vkHlrPt3Real sph.cx sph.cy sph.cz
    let s := vkHlrRealOfInt cam.s
    let r := vkHlrRealOfInt sph.radius
    let u := vkHlrPt3Real cam.ux cam.uy cam.uz
    let v := vkHlrPt3Real cam.vx cam.vy cam.vz
    let p := pt3Add c (pt3Add (pt3Scale (r * ct / s) u) (pt3Scale (r * st / s) v))
    vkHlrSphereImplicit c r p = 0 ∧
    pt3Dot (vkHlrSphereGrad c p) (vkHlrCamViewDirReal cam) = 0 ∧
    mat3MulVec (vkHlrCamMat3 cam) (pt3Sub p (vkHlrCamOriginReal cam)) =
      ((vkHlrRealOfInt out.cu + vkHlrRealOfInt out.rScaled * ct) / s,
       (vkHlrRealOfInt out.cv + vkHlrRealOfInt out.rScaled * st) / s,
       vkHlrRealOfInt out.cz / s) := by
  rcases hCam with ⟨hB, huu, hvv, _, huv, hud, hvd, _⟩
  have hsPos : (0 : CReal) < vkHlrRealOfInt cam.s := vk_real_pos_of_pos (by have := hB.1.1; omega)
  have hinv := CReal.mul_inv_cancel hsPos.2.symm
  have huuR := vk_real_eq_of_eq huu; simp only [vk_real_add, vk_real_mul] at huuR
  have hvvR := vk_real_eq_of_eq hvv; simp only [vk_real_add, vk_real_mul] at hvvR
  have huvR := vk_real_eq_of_eq huv; simp only [vk_real_add, vk_real_mul, vk_real_zero] at huvR
  have hudR := vk_real_eq_of_eq hud; simp only [vk_real_add, vk_real_mul, vk_real_zero] at hudR
  have hvdR := vk_real_eq_of_eq hvd; simp only [vk_real_add, vk_real_mul, vk_real_zero] at hvdR
  refine ⟨?_, ?_, ?_⟩
  · unfold vkHlrSphereImplicit pt3NormSq pt3Dot pt3Sub pt3Add pt3Scale vkHlrPt3Real
    rw [CReal.div_eq_mul_inv, CReal.div_eq_mul_inv]; grind
  · unfold vkHlrSphereGrad pt3Dot pt3Scale pt3Sub pt3Add vkHlrCamViewDirReal vkHlrPt3Real
    rw [CReal.div_eq_mul_inv, CReal.div_eq_mul_inv]; grind
  · apply vk_pt3_ext <;>
      simp only [mat3MulVec, vkHlrCamMat3, vkHlrEmitSphereSilh, vkHlrProjectPt,
        pt3Sub, pt3Add, pt3Scale, vkHlrCamOriginReal, vkHlrPt3Real,
        vk_real_add, vk_real_sub, vk_real_mul, CReal.div_eq_mul_inv] <;> grind

/-- **`vkHlr_cone_silh_disc_sound`:** Exact Lagrange discriminant equivalence for
`brep_vkhlr_emit_cone_silh`: `nGen = 2 ↔ (d · a)^2 < cos^2(α) * ‖d‖^2 * ‖a‖^2`, and
`nGen = 0 ↔ cos^2(α) * ‖d‖^2 * ‖a‖^2 < (d · a)^2` (with `cos^2(α) = h^2 / (r^2 + h^2)`). -/
public theorem vkHlr_cone_silh_disc_sound {cam : VkHlrCameraModel} {cone : VkHlrConeInModel}
    (_hCam : VkHlrCameraOk cam) (hCone : VkHlrConeInWf cam cone) :
    let out := vkHlrEmitConeSilh cam cone
    let a := vkHlrPt3Real cone.ax cone.ay cone.az
    let d := vkHlrCamViewDirReal cam
    let r := vkHlrRealOfInt cone.rBase
    let h := vkHlrRealOfInt cone.hCone
    let cosSq := (h * h) / (r * r + h * h)
    (out.nGen = 2 ↔ pt3Dot d a * pt3Dot d a < cosSq * pt3NormSq d * pt3NormSq a) ∧
    (out.nGen = 1 ↔ pt3Dot d a * pt3Dot d a = cosSq * pt3NormSq d * pt3NormSq a) ∧
    (out.nGen = 0 ↔ cosSq * pt3NormSq d * pt3NormSq a < pt3Dot d a * pt3Dot d a) := by
  have hrPos : 0 < cone.rBase := hCone.2.2.2.2.2.2.2.2.1.1
  have hhPos : 0 < cone.hCone := hCone.2.2.2.2.2.2.2.2.2.1
  have hr2Pos : (0 : CReal) < vkHlrRealOfInt cone.rBase * vkHlrRealOfInt cone.rBase :=
    vk_creal_mul_pos (vk_real_pos_of_pos hrPos) (vk_real_pos_of_pos hrPos)
  have hh2Pos : (0 : CReal) < vkHlrRealOfInt cone.hCone * vkHlrRealOfInt cone.hCone :=
    vk_creal_mul_pos (vk_real_pos_of_pos hhPos) (vk_real_pos_of_pos hhPos)
  have hdenPos : (0 : CReal) < vkHlrRealOfInt cone.rBase * vkHlrRealOfInt cone.rBase +
      vkHlrRealOfInt cone.hCone * vkHlrRealOfInt cone.hCone := by grind
  have hdenInv := CReal.mul_inv_cancel hdenPos.2.symm
  let tx := cone.ay * cam.dz - cone.az * cam.dy
  let ty := cone.az * cam.dx - cone.ax * cam.dz
  let tz := cone.ax * cam.dy - cone.ay * cam.dx
  let da := cone.ax * cam.dx + cone.ay * cam.dy + cone.az * cam.dz
  have hLagInt : (cone.ax * cone.ax + cone.ay * cone.ay + cone.az * cone.az) *
      (cam.dx * cam.dx + cam.dy * cam.dy + cam.dz * cam.dz) =
      da * da + (tx * tx + ty * ty + tz * tz) := by dsimp only [da, tx, ty, tz]; grind
  have hLagR := vk_real_eq_of_eq hLagInt
  have hDiffR :
      let a := vkHlrPt3Real cone.ax cone.ay cone.az
      let d := vkHlrCamViewDirReal cam
      let r := vkHlrRealOfInt cone.rBase
      let h := vkHlrRealOfInt cone.hCone
      ((h * h) / (r * r + h * h) * pt3NormSq d * pt3NormSq a - pt3Dot d a * pt3Dot d a) *
        (r * r + h * h) =
      h * h * vkHlrRealOfInt (tx * tx + ty * ty + tz * tz) -
        r * r * vkHlrRealOfInt (da * da) := by
    dsimp only [pt3NormSq, pt3Dot, vkHlrPt3Real, vkHlrCamViewDirReal]
    let rr := vkHlrRealOfInt cone.rBase * vkHlrRealOfInt cone.rBase
    let hh := vkHlrRealOfInt cone.hCone * vkHlrRealOfInt cone.hCone
    let aa := vkHlrRealOfInt cone.ax * vkHlrRealOfInt cone.ax +
      vkHlrRealOfInt cone.ay * vkHlrRealOfInt cone.ay +
      vkHlrRealOfInt cone.az * vkHlrRealOfInt cone.az
    let dd := vkHlrRealOfInt cam.dx * vkHlrRealOfInt cam.dx +
      vkHlrRealOfInt cam.dy * vkHlrRealOfInt cam.dy +
      vkHlrRealOfInt cam.dz * vkHlrRealOfInt cam.dz
    let daR := vkHlrRealOfInt da
    let crR := vkHlrRealOfInt (tx * tx + ty * ty + tz * tz)
    have hdaEq : vkHlrRealOfInt cam.dx * vkHlrRealOfInt cone.ax +
        vkHlrRealOfInt cam.dy * vkHlrRealOfInt cone.ay +
        vkHlrRealOfInt cam.dz * vkHlrRealOfInt cone.az = daR := by
      dsimp only [daR, da]; simp only [vk_real_add, vk_real_mul]; grind only
    have hLag2 : aa * dd = daR * daR + crR := by
      have h := hLagR
      rw [vk_real_mul] at h
      have hR : vkHlrRealOfInt (da * da + (tx * tx + ty * ty + tz * tz)) = daR * daR + crR := by
        dsimp only [daR, crR]; rw [vk_real_add, vk_real_mul]
      have hA : vkHlrRealOfInt
          (cone.ax * cone.ax + cone.ay * cone.ay + cone.az * cone.az) = aa := by
        dsimp only [aa]; simp only [vk_real_add, vk_real_mul]
      have hD : vkHlrRealOfInt (cam.dx * cam.dx + cam.dy * cam.dy + cam.dz * cam.dz) = dd := by
        dsimp only [dd]; simp only [vk_real_add, vk_real_mul]
      rw [hA, hD, hR] at h; exact h
    have hcr : vkHlrRealOfInt (da * da) = daR * daR := by
      dsimp only [daR]; rw [vk_real_mul]
    rw [hdaEq, hcr]
    change (hh / (rr + hh) * dd * aa - daR * daR) * (rr + hh) = hh * crR - rr * (daR * daR)
    have hcancel : (hh / (rr + hh) * dd * aa) * (rr + hh) = hh * (aa * dd) := by
      rw [CReal.div_eq_mul_inv]
      have hdi : (rr + hh) * (rr + hh)⁻¹ = 1 := hdenInv
      calc hh * (rr + hh)⁻¹ * dd * aa * (rr + hh)
          = hh * (aa * dd) * ((rr + hh) * (rr + hh)⁻¹) := by grind only
        _ = hh * (aa * dd) := by rw [hdi, CReal.mul_one]
    calc (hh / (rr + hh) * dd * aa - daR * daR) * (rr + hh)
        = (hh / (rr + hh) * dd * aa) * (rr + hh) - (daR * daR) * (rr + hh) := by grind only
      _ = hh * (aa * dd) - (daR * daR) * (rr + hh) := by rw [hcancel]
      _ = hh * (daR * daR + crR) - (daR * daR) * (rr + hh) := by rw [hLag2]
      _ = hh * crR - rr * (daR * daR) := by grind only
  have hNonneg : ∀ v : Int, 0 ≤ v * v := fun v => by
    rcases Int.le_total 0 v with h | h
    · exact Int.mul_nonneg h h
    · have := Int.mul_nonneg (Int.neg_nonneg_of_nonpos h) (Int.neg_nonneg_of_nonpos h); grind
  have hCrossNn : 0 ≤ tx * tx + ty * ty + tz * tz := by
    have := hNonneg tx; have := hNonneg ty; have := hNonneg tz; omega
  have hR2Nn : 0 ≤ cone.rBase * cone.rBase := hNonneg cone.rBase
  have hH2Nn : 0 ≤ cone.hCone * cone.hCone := hNonneg cone.hCone
  have hDa2Nn : 0 ≤ da * da := hNonneg da
  have hLhsInt : (((cone.rBase * cone.rBase).toNat * (da * da).toNat : Nat) : Int) =
      (cone.rBase * cone.rBase) * (da * da) := by
    rw [Int.natCast_mul, Int.toNat_of_nonneg hR2Nn, Int.toNat_of_nonneg hDa2Nn]
  have hRhsInt : (((cone.hCone * cone.hCone).toNat *
      (tx * tx + ty * ty + tz * tz).toNat : Nat) : Int) =
      (cone.hCone * cone.hCone) * (tx * tx + ty * ty + tz * tz) := by
    rw [Int.natCast_mul, Int.toNat_of_nonneg hH2Nn, Int.toNat_of_nonneg hCrossNn]
  have hLtIff :
      (cone.rBase * cone.rBase).toNat * (da * da).toNat <
        (cone.hCone * cone.hCone).toNat * (tx * tx + ty * ty + tz * tz).toNat ↔
      pt3Dot (vkHlrCamViewDirReal cam) (vkHlrPt3Real cone.ax cone.ay cone.az) *
          pt3Dot (vkHlrCamViewDirReal cam) (vkHlrPt3Real cone.ax cone.ay cone.az) <
        (vkHlrRealOfInt cone.hCone * vkHlrRealOfInt cone.hCone) /
          (vkHlrRealOfInt cone.rBase * vkHlrRealOfInt cone.rBase +
            vkHlrRealOfInt cone.hCone * vkHlrRealOfInt cone.hCone) *
          pt3NormSq (vkHlrCamViewDirReal cam) *
          pt3NormSq (vkHlrPt3Real cone.ax cone.ay cone.az) := by
    constructor
    · intro hlt
      have hint : (cone.rBase * cone.rBase) * (da * da) <
          (cone.hCone * cone.hCone) * (tx * tx + ty * ty + tz * tz) := by
        rw [← hLhsInt, ← hRhsInt]; exact Int.ofNat_lt.mpr hlt
      have hcr := vk_real_lt_of_lt hint; simp only [vk_real_mul] at hcr
      have hposDiff : (0 : CReal) <
          vkHlrRealOfInt cone.hCone * vkHlrRealOfInt cone.hCone *
            vkHlrRealOfInt (tx * tx + ty * ty + tz * tz) -
          vkHlrRealOfInt cone.rBase * vkHlrRealOfInt cone.rBase *
            vkHlrRealOfInt (da * da) := by
        have hsub : vkHlrRealOfInt cone.rBase * vkHlrRealOfInt cone.rBase *
            vkHlrRealOfInt (da * da) <
            vkHlrRealOfInt cone.hCone * vkHlrRealOfInt cone.hCone *
            vkHlrRealOfInt (tx * tx + ty * ty + tz * tz) := by
          simpa [vk_real_mul] using hcr
        exact ⟨CReal.sub_nonneg_iff.mpr hsub.1,
          fun h0 => hsub.2 (CReal.sub_eq_zero_iff.mp h0.symm).symm⟩
      have hp : (0 : CReal) <
          ((vkHlrRealOfInt cone.hCone * vkHlrRealOfInt cone.hCone) /
            (vkHlrRealOfInt cone.rBase * vkHlrRealOfInt cone.rBase +
              vkHlrRealOfInt cone.hCone * vkHlrRealOfInt cone.hCone) *
            pt3NormSq (vkHlrCamViewDirReal cam) *
            pt3NormSq (vkHlrPt3Real cone.ax cone.ay cone.az) -
          pt3Dot (vkHlrCamViewDirReal cam) (vkHlrPt3Real cone.ax cone.ay cone.az) *
            pt3Dot (vkHlrCamViewDirReal cam) (vkHlrPt3Real cone.ax cone.ay cone.az)) *
          (vkHlrRealOfInt cone.rBase * vkHlrRealOfInt cone.rBase +
            vkHlrRealOfInt cone.hCone * vkHlrRealOfInt cone.hCone) := by rw [hDiffR]; exact hposDiff
      have hinvPos := vk_creal_inv_pos hdenPos
      have hm := vk_mul_lt_of_pos_right hp hinvPos
      rw [CReal.zero_mul, CReal.mul_assoc, hdenInv, CReal.mul_one] at hm
      exact ⟨CReal.sub_nonneg_iff.mp hm.1,
        fun h0 => hm.2 (Eq.symm (by rw [h0, CReal.sub_self]))⟩
    · intro hlt
      have hpos0 : (0 : CReal) <
          (vkHlrRealOfInt cone.hCone * vkHlrRealOfInt cone.hCone) /
            (vkHlrRealOfInt cone.rBase * vkHlrRealOfInt cone.rBase +
              vkHlrRealOfInt cone.hCone * vkHlrRealOfInt cone.hCone) *
            pt3NormSq (vkHlrCamViewDirReal cam) *
            pt3NormSq (vkHlrPt3Real cone.ax cone.ay cone.az) -
          pt3Dot (vkHlrCamViewDirReal cam) (vkHlrPt3Real cone.ax cone.ay cone.az) *
            pt3Dot (vkHlrCamViewDirReal cam) (vkHlrPt3Real cone.ax cone.ay cone.az) :=
        ⟨CReal.sub_nonneg_iff.mpr hlt.1, fun h0 => hlt.2 (CReal.sub_eq_zero_iff.mp h0.symm).symm⟩
      have hm := vk_mul_lt_of_pos_right hpos0 hdenPos
      rw [CReal.zero_mul, hDiffR] at hm
      have hcr : vkHlrRealOfInt ((cone.rBase * cone.rBase) * (da * da)) <
          vkHlrRealOfInt ((cone.hCone * cone.hCone) * (tx * tx + ty * ty + tz * tz)) := by
        have hL1 : vkHlrRealOfInt ((cone.rBase * cone.rBase) * (da * da)) =
            vkHlrRealOfInt cone.rBase * vkHlrRealOfInt cone.rBase * vkHlrRealOfInt (da * da) := by
          rw [vk_real_mul, vk_real_mul]
        have hR1 : vkHlrRealOfInt ((cone.hCone * cone.hCone) * (tx * tx + ty * ty + tz * tz)) =
            vkHlrRealOfInt cone.hCone * vkHlrRealOfInt cone.hCone *
              vkHlrRealOfInt (tx * tx + ty * ty + tz * tz) := by
          rw [vk_real_mul, vk_real_mul]
        rw [hL1, hR1]
        exact ⟨CReal.sub_nonneg_iff.mp hm.1,
          fun h0 => hm.2 (Eq.symm (by rw [h0, CReal.sub_self]))⟩
      have hint := Rat.intCast_lt_intCast.mp ((vk_ofRat_lt_iff _ _).mp hcr)
      rw [← hLhsInt, ← hRhsInt] at hint; exact Int.ofNat_lt.mp hint
  have hEqIff :
      (cone.rBase * cone.rBase).toNat * (da * da).toNat =
        (cone.hCone * cone.hCone).toNat * (tx * tx + ty * ty + tz * tz).toNat ↔
      pt3Dot (vkHlrCamViewDirReal cam) (vkHlrPt3Real cone.ax cone.ay cone.az) *
          pt3Dot (vkHlrCamViewDirReal cam) (vkHlrPt3Real cone.ax cone.ay cone.az) =
        (vkHlrRealOfInt cone.hCone * vkHlrRealOfInt cone.hCone) /
          (vkHlrRealOfInt cone.rBase * vkHlrRealOfInt cone.rBase +
            vkHlrRealOfInt cone.hCone * vkHlrRealOfInt cone.hCone) *
          pt3NormSq (vkHlrCamViewDirReal cam) *
          pt3NormSq (vkHlrPt3Real cone.ax cone.ay cone.az) := by
    constructor
    · intro heq
      have hint : (cone.rBase * cone.rBase) * (da * da) =
          (cone.hCone * cone.hCone) * (tx * tx + ty * ty + tz * tz) := by
        rw [← hLhsInt, ← hRhsInt]; exact congrArg Int.ofNat heq
      have hcr := vk_real_eq_of_eq hint
      have hL1 : vkHlrRealOfInt ((cone.rBase * cone.rBase) * (da * da)) =
          vkHlrRealOfInt cone.rBase * vkHlrRealOfInt cone.rBase * vkHlrRealOfInt (da * da) := by
        rw [vk_real_mul, vk_real_mul]
      have hR1 : vkHlrRealOfInt ((cone.hCone * cone.hCone) * (tx * tx + ty * ty + tz * tz)) =
          vkHlrRealOfInt cone.hCone * vkHlrRealOfInt cone.hCone *
            vkHlrRealOfInt (tx * tx + ty * ty + tz * tz) := by
        rw [vk_real_mul, vk_real_mul]
      rw [hL1, hR1] at hcr
      have h0 :
          ((vkHlrRealOfInt cone.hCone * vkHlrRealOfInt cone.hCone) /
            (vkHlrRealOfInt cone.rBase * vkHlrRealOfInt cone.rBase +
              vkHlrRealOfInt cone.hCone * vkHlrRealOfInt cone.hCone) *
            pt3NormSq (vkHlrCamViewDirReal cam) *
            pt3NormSq (vkHlrPt3Real cone.ax cone.ay cone.az) -
          pt3Dot (vkHlrCamViewDirReal cam) (vkHlrPt3Real cone.ax cone.ay cone.az) *
            pt3Dot (vkHlrCamViewDirReal cam) (vkHlrPt3Real cone.ax cone.ay cone.az)) *
          (vkHlrRealOfInt cone.rBase * vkHlrRealOfInt cone.rBase +
            vkHlrRealOfInt cone.hCone * vkHlrRealOfInt cone.hCone) = 0 := by
        rw [hDiffR, hcr, CReal.sub_self]
      rcases CReal.mul_eq_zero_iff.mp h0 with hz | hz
      · exact (CReal.sub_eq_zero_iff.mp hz).symm
      · exact absurd hz hdenPos.2.symm
    · intro heq
      have h0 : vkHlrRealOfInt cone.hCone * vkHlrRealOfInt cone.hCone *
            vkHlrRealOfInt (tx * tx + ty * ty + tz * tz) -
          vkHlrRealOfInt cone.rBase * vkHlrRealOfInt cone.rBase *
            vkHlrRealOfInt (da * da) = 0 := by
        have h := hDiffR; dsimp only at h; rw [heq, CReal.sub_self, CReal.zero_mul] at h
        exact h.symm
      have hcr : vkHlrRealOfInt ((cone.rBase * cone.rBase) * (da * da)) =
          vkHlrRealOfInt ((cone.hCone * cone.hCone) * (tx * tx + ty * ty + tz * tz)) := by
        rw [vk_real_mul, vk_real_mul, vk_real_mul, vk_real_mul]
        have hsub := (CReal.sub_eq_zero_iff.mp h0).symm
        simpa [vk_real_mul] using hsub
      have hint := Rat.intCast_inj.mp (CReal.ofRat_inj.mp hcr)
      rw [← hLhsInt, ← hRhsInt] at hint; exact Int.ofNat.inj hint
  dsimp only [vkHlrEmitConeSilh]
  let L := (cone.rBase * cone.rBase).toNat * (da * da).toNat
  let R := (cone.hCone * cone.hCone).toNat * (tx * tx + ty * ty + tz * tz).toNat
  have hGtIff : R < L ↔
      (vkHlrRealOfInt cone.hCone * vkHlrRealOfInt cone.hCone) /
        (vkHlrRealOfInt cone.rBase * vkHlrRealOfInt cone.rBase +
          vkHlrRealOfInt cone.hCone * vkHlrRealOfInt cone.hCone) *
        pt3NormSq (vkHlrCamViewDirReal cam) *
        pt3NormSq (vkHlrPt3Real cone.ax cone.ay cone.az) <
      pt3Dot (vkHlrCamViewDirReal cam) (vkHlrPt3Real cone.ax cone.ay cone.az) *
        pt3Dot (vkHlrCamViewDirReal cam) (vkHlrPt3Real cone.ax cone.ay cone.az) := by
    constructor
    · intro hgt
      have hnl : ¬ (L < R) := by omega
      have hne : L ≠ R := by omega
      have h1 := mt hLtIff.mpr hnl
      have h2 := mt hEqIff.mpr hne
      grind
    · intro hgt
      have h1 : ¬ (L < R) := fun h => by have := hLtIff.mp h; grind
      have h2 : L ≠ R := fun h => by have := hEqIff.mp h; grind
      omega
  refine ⟨?_, ?_, ?_⟩
  · change (if L < R then 2 else if L = R then 1 else 0) = 2 ↔ _
    by_cases h1 : L < R
    · simp only [h1, ite_true]; exact ⟨fun _ => hLtIff.mp h1, fun _ => trivial⟩
    · simp only [h1, ite_false]
      by_cases h2 : L = R
      · simp only [h2, ite_true]
        exact ⟨fun hc => absurd hc (by decide), fun h => absurd (hLtIff.mpr h) h1⟩
      · simp only [h2, ite_false]
        exact ⟨fun hc => absurd hc (by decide), fun h => absurd (hLtIff.mpr h) h1⟩
  · change (if L < R then 2 else if L = R then 1 else 0) = 1 ↔ _
    by_cases h1 : L < R
    · simp only [h1, ite_true]
      exact ⟨fun hc => absurd hc (by decide), fun h => absurd (hEqIff.mpr h) (by omega)⟩
    · simp only [h1, ite_false]
      by_cases h2 : L = R
      · simp only [h2, ite_true]; exact ⟨fun _ => hEqIff.mp h2, fun _ => trivial⟩
      · simp only [h2, ite_false]
        exact ⟨fun hc => absurd hc (by decide), fun h => absurd (hEqIff.mpr h) h2⟩
  · change (if L < R then 2 else if L = R then 1 else 0) = 0 ↔ _
    by_cases h1 : L < R
    · simp only [h1, ite_true]
      exact ⟨fun hc => absurd hc (by decide), fun h => absurd (hGtIff.mpr h) (by omega)⟩
    · simp only [h1, ite_false]
      by_cases h2 : L = R
      · simp only [h2, ite_true]
        exact ⟨fun hc => absurd hc (by decide), fun h => absurd (hGtIff.mpr h) (by omega)⟩
      · simp only [h2, ite_false]; exact ⟨fun _ => hGtIff.mp (by omega), fun _ => trivial⟩

/-! ## 3. Exact Midpoint Ray-Triangle Occlusion Soundness & `SuperpowersSet3` Bridge -/

private theorem vk_signLin2_eq2_iff {a : Nat} {x : Int} {b : Nat} {y : Int} :
    vkHlrSignLin2 a x b y = 2 ↔ 0 < (a : Int) * x + (b : Int) * y := by
  unfold vkHlrSignLin2; dsimp only; split
  · rename_i h; exact ⟨fun _ => h, fun _ => rfl⟩
  · split <;> constructor <;> intro h <;> omega

private theorem vk_signLin2_ne0_iff {a : Nat} {x : Int} {b : Nat} {y : Int} :
    vkHlrSignLin2 a x b y ≠ 0 ↔ 0 ≤ (a : Int) * x + (b : Int) * y := by
  unfold vkHlrSignLin2; dsimp only; split
  · rename_i h; exact ⟨fun _ => Int.le_of_lt h, fun _ => by decide⟩
  · split
    · rename_i _ h; exact ⟨fun hc => absurd rfl hc, fun hge => by omega⟩
    · rename_i h1 h2; exact ⟨fun _ => by omega, fun _ => by decide⟩

private theorem vk_proj_reconstruct {cam : VkHlrCameraModel} (hCam : VkHlrCameraOk cam)
    (w : Pt3Real) :
    let u := vkHlrPt3Real cam.ux cam.uy cam.uz
    let v := vkHlrPt3Real cam.vx cam.vy cam.vz
    let d := vkHlrCamViewDirReal cam
    let s := vkHlrRealOfInt cam.s
    pt3Dot u w = 0 → pt3Dot v w = 0 →
      w = pt3Scale (pt3Dot d w / (s * s)) d := by
  intro u v d s hu hv
  have hS := vkHlr_camera_ortho_sound hCam
  have hR := hS.1.1
  have hsPos : (0 : CReal) < s := vk_real_pos_of_pos (by have := hCam.1.1.1; omega)
  have hinv := CReal.mul_inv_cancel hsPos.2.symm
  have hRw : mat3MulVec (vkHlrCamMat3 cam) w = (0, 0, pt3Dot d w * s⁻¹) := by
    apply vk_pt3_ext
    · dsimp only [mat3MulVec, vkHlrCamMat3]; dsimp only [pt3Dot, u, vkHlrPt3Real] at hu; grind
    · dsimp only [mat3MulVec, vkHlrCamMat3]; dsimp only [pt3Dot, v, vkHlrPt3Real] at hv; grind
    · dsimp only [mat3MulVec, vkHlrCamMat3, pt3Dot, d, vkHlrCamViewDirReal, vkHlrPt3Real]; grind
  have hBack : mat3MulVec (mat3Transpose (vkHlrCamMat3 cam))
      (mat3MulVec (vkHlrCamMat3 cam) w) = w := by
    have hId : mat3Mul (mat3Transpose (vkHlrCamMat3 cam)) (vkHlrCamMat3 cam) = mat3Id := hR
    have hmul : ∀ (A B : Mat3Real) (p : Pt3Real),
        mat3MulVec (mat3Mul A B) p = mat3MulVec A (mat3MulVec B p) := fun A B p => by
      apply vk_pt3_ext <;> simp only [mat3MulVec, mat3Mul] <;> grind
    have hid : ∀ p : Pt3Real, mat3MulVec mat3Id p = p := fun p => by
      apply vk_pt3_ext <;> simp only [mat3MulVec, mat3Id] <;> grind
    rw [← hmul, hId, hid]
  have hS2Inv : (s * s)⁻¹ = s⁻¹ * s⁻¹ := by
    have hne : s * s ≠ 0 := (vk_creal_mul_pos hsPos hsPos).2.symm
    have hm : (s * s) * (s⁻¹ * s⁻¹) = 1 := by
      have : (s * s) * (s⁻¹ * s⁻¹) = (s * s⁻¹) * (s * s⁻¹) := by grind only
      rw [this, hinv, CReal.mul_one]
    have h1 := congrArg (fun z => (s * s)⁻¹ * z) hm
    rw [← CReal.mul_assoc, CReal.inv_mul_cancel hne, CReal.one_mul, CReal.mul_one] at h1
    exact h1.symm
  conv => lhs; rw [← hBack, hRw]
  apply vk_pt3_ext <;>
    simp only [mat3MulVec, mat3Transpose, vkHlrCamMat3, pt3Scale, CReal.div_eq_mul_inv, hS2Inv,
      CReal.mul_zero, CReal.zero_add] <;>
    dsimp only [d, s, vkHlrCamViewDirReal, vkHlrPt3Real] <;>
    exact vk_reconstruct_entry _ _ _

/-- **`vkHlr_ray_hits_tri_front_sound`:** Whenever `brep_vkhlr_ray_hits_tri_front` returns `1`
(`vkHlrRayHitsTriFront = true`) on a projected 3D edge `(E0, E1)` and projected front-facing 3D
triangle `(A3, B3, C3)`, the 3D forward viewing ray from `pEdge = lerp(E0, E1, pNum/qDen)`
strictly intersects `conv(A3, B3, C3)` at a strictly positive `tHit > 0` (`depth_occ > depth_edge`).
-/
public theorem vkHlr_ray_hits_tri_front_sound {cam : VkHlrCameraModel}
    (hCam : VkHlrCameraOk cam)
    (e0x e0y e0z e1x e1y e1z : Int) (edgeKind srcId : Nat)
    (t3 : VkHlrTri3Model) (pNum qDen : Nat)
    (hParam : VkHlrRayParamWf pNum qDen)
    (hAreaPos : 0 < (vkHlrProjectTri cam t3).area2)
    (hHit : vkHlrRayHitsTriFront
      { u0 := (vkHlrProjectPt cam e0x e0y e0z).u
        v0 := (vkHlrProjectPt cam e0x e0y e0z).v
        z0 := (vkHlrProjectPt cam e0x e0y e0z).depth
        u1 := (vkHlrProjectPt cam e1x e1y e1z).u
        v1 := (vkHlrProjectPt cam e1x e1y e1z).v
        z1 := (vkHlrProjectPt cam e1x e1y e1z).depth
        edgeKind := edgeKind, srcEdgeId := srcId }
      pNum qDen (vkHlrProjectTri cam t3) = true) :
    let t := CReal.ofRat ((pNum : Rat) / (qDen : Rat))
    let pEdge := vkHlrLerpPt3 (vkHlrPt3Real e0x e0y e0z) (vkHlrPt3Real e1x e1y e1z) t
    let a3 := vkHlrPt3Real t3.x0 t3.y0 t3.z0
    let b3 := vkHlrPt3Real t3.x1 t3.y1 t3.z1
    let c3 := vkHlrPt3Real t3.x2 t3.y2 t3.z2
    let d := vkHlrCamViewDirReal cam
    ∃ (pOcc : Pt3Real) (tHit : CReal),
      (0 : CReal) < tHit ∧
      VkHlrInTri3Real a3 b3 c3 pOcc ∧
      rayPoint3 pEdge d tHit = pOcc ∧
      pt3Dot d (pt3Sub pEdge (vkHlrCamOriginReal cam)) <
        pt3Dot d (pt3Sub pOcc (vkHlrCamOriginReal cam)) := by
  let pe0 := vkHlrProjectPt cam e0x e0y e0z
  let pe1 := vkHlrProjectPt cam e1x e1y e1z
  let pt := vkHlrProjectTri cam t3
  let aW := qDen - pNum
  let bW := pNum
  let w00 := vkHlrOrient2d pt.ub pt.vb pt.uc pt.vc pe0.u pe0.v
  let w01 := vkHlrOrient2d pt.ub pt.vb pt.uc pt.vc pe1.u pe1.v
  let w10 := vkHlrOrient2d pt.uc pt.vc pt.ua pt.va pe0.u pe0.v
  let w11 := vkHlrOrient2d pt.uc pt.vc pt.ua pt.va pe1.u pe1.v
  let w20 := vkHlrOrient2d pt.ua pt.va pt.ub pt.vb pe0.u pe0.v
  let w21 := vkHlrOrient2d pt.ua pt.va pt.ub pt.vb pe1.u pe1.v
  let d0 := w00 * (pt.za - pe0.depth) + w10 * (pt.zb - pe0.depth) + w20 * (pt.zc - pe0.depth)
  let d1 := w01 * (pt.za - pe1.depth) + w11 * (pt.zb - pe1.depth) + w21 * (pt.zc - pe1.depth)
  dsimp only [vkHlrRayHitsTriFront] at hHit
  change (if vkHlrSignLin2 aW w00 bW w01 = 0 ∨ vkHlrSignLin2 aW w10 bW w11 = 0 ∨
      vkHlrSignLin2 aW w20 bW w21 = 0 then false
    else (vkHlrSignLin2 aW d0 bW d1 == 2)) = true at hHit
  have hCond : ¬ (vkHlrSignLin2 aW w00 bW w01 = 0 ∨ vkHlrSignLin2 aW w10 bW w11 = 0 ∨
      vkHlrSignLin2 aW w20 bW w21 = 0) := by
    intro hBad; simp only [hBad, ite_true] at hHit; exact absurd hHit (by decide)
  simp only [hCond, ite_false] at hHit
  have hS0 : 0 ≤ (aW : Int) * w00 + (bW : Int) * w01 :=
    vk_signLin2_ne0_iff.mp (fun h => hCond (Or.inl h))
  have hS1 : 0 ≤ (aW : Int) * w10 + (bW : Int) * w11 :=
    vk_signLin2_ne0_iff.mp (fun h => hCond (Or.inr (Or.inl h)))
  have hS2 : 0 ≤ (aW : Int) * w20 + (bW : Int) * w21 :=
    vk_signLin2_ne0_iff.mp (fun h => hCond (Or.inr (Or.inr h)))
  have hSd : 0 < (aW : Int) * d0 + (bW : Int) * d1 :=
    vk_signLin2_eq2_iff.mp (beq_iff_eq.mp hHit)
  let W0 := (aW : Int) * w00 + (bW : Int) * w01
  let W1 := (aW : Int) * w10 + (bW : Int) * w11
  let W2 := (aW : Int) * w20 + (bW : Int) * w21
  have hSum0 : w00 + w10 + w20 = pt.area2 := by
    dsimp only [w00, w10, w20, pt, vkHlrProjectTri, vkHlrOrient2d]; grind
  have hSum1 : w01 + w11 + w21 = pt.area2 := by
    dsimp only [w01, w11, w21, pt, vkHlrProjectTri, vkHlrOrient2d]; grind
  have hAB : (aW : Int) + (bW : Int) = (qDen : Int) := by
    dsimp only [aW, bW]; have := hParam.2.2; omega
  have hWSum : W0 + W1 + W2 = (qDen : Int) * pt.area2 := by
    dsimp only [W0, W1, W2]
    calc (aW : Int) * w00 + (bW : Int) * w01 + ((aW : Int) * w10 + (bW : Int) * w11) +
          ((aW : Int) * w20 + (bW : Int) * w21)
        = (aW : Int) * (w00 + w10 + w20) + (bW : Int) * (w01 + w11 + w21) := by grind
      _ = ((aW : Int) + (bW : Int)) * pt.area2 := by rw [hSum0, hSum1]; grind
      _ = (qDen : Int) * pt.area2 := by rw [hAB]
  have hU0 : w00 * pt.ua + w10 * pt.ub + w20 * pt.uc = pt.area2 * pe0.u := by
    dsimp only [w00, w10, w20, pt, vkHlrProjectTri, vkHlrOrient2d]; grind
  have hU1 : w01 * pt.ua + w11 * pt.ub + w21 * pt.uc = pt.area2 * pe1.u := by
    dsimp only [w01, w11, w21, pt, vkHlrProjectTri, vkHlrOrient2d]; grind
  have hV0 : w00 * pt.va + w10 * pt.vb + w20 * pt.vc = pt.area2 * pe0.v := by
    dsimp only [w00, w10, w20, pt, vkHlrProjectTri, vkHlrOrient2d]; grind
  have hV1 : w01 * pt.va + w11 * pt.vb + w21 * pt.vc = pt.area2 * pe1.v := by
    dsimp only [w01, w11, w21, pt, vkHlrProjectTri, vkHlrOrient2d]; grind
  have hWU : W0 * pt.ua + W1 * pt.ub + W2 * pt.uc =
      pt.area2 * ((aW : Int) * pe0.u + (bW : Int) * pe1.u) := by
    dsimp only [W0, W1, W2]
    calc ((aW : Int) * w00 + (bW : Int) * w01) * pt.ua +
          ((aW : Int) * w10 + (bW : Int) * w11) * pt.ub +
          ((aW : Int) * w20 + (bW : Int) * w21) * pt.uc
        = (aW : Int) * (w00 * pt.ua + w10 * pt.ub + w20 * pt.uc) +
          (bW : Int) * (w01 * pt.ua + w11 * pt.ub + w21 * pt.uc) := by grind
      _ = pt.area2 * ((aW : Int) * pe0.u + (bW : Int) * pe1.u) := by rw [hU0, hU1]; grind
  have hWV : W0 * pt.va + W1 * pt.vb + W2 * pt.vc =
      pt.area2 * ((aW : Int) * pe0.v + (bW : Int) * pe1.v) := by
    dsimp only [W0, W1, W2]
    calc ((aW : Int) * w00 + (bW : Int) * w01) * pt.va +
          ((aW : Int) * w10 + (bW : Int) * w11) * pt.vb +
          ((aW : Int) * w20 + (bW : Int) * w21) * pt.vc
        = (aW : Int) * (w00 * pt.va + w10 * pt.vb + w20 * pt.vc) +
          (bW : Int) * (w01 * pt.va + w11 * pt.vb + w21 * pt.vc) := by grind
      _ = pt.area2 * ((aW : Int) * pe0.v + (bW : Int) * pe1.v) := by rw [hV0, hV1]; grind
  have hWZ : W0 * pt.za + W1 * pt.zb + W2 * pt.zc -
      pt.area2 * ((aW : Int) * pe0.depth + (bW : Int) * pe1.depth) =
      (aW : Int) * d0 + (bW : Int) * d1 := by
    dsimp only [W0, W1, W2, d0, d1]
    calc ((aW : Int) * w00 + (bW : Int) * w01) * pt.za +
          ((aW : Int) * w10 + (bW : Int) * w11) * pt.zb +
          ((aW : Int) * w20 + (bW : Int) * w21) * pt.zc -
          pt.area2 * ((aW : Int) * pe0.depth + (bW : Int) * pe1.depth)
        = (aW : Int) * (w00 * pt.za + w10 * pt.zb + w20 * pt.zc - (w00 + w10 + w20) * pe0.depth) +
          (bW : Int) * (w01 * pt.za + w11 * pt.zb + w21 * pt.zc -
            (w01 + w11 + w21) * pe1.depth) := by
          rw [hSum0, hSum1]; grind
      _ = (aW : Int) * (w00 * (pt.za - pe0.depth) + w10 * (pt.zb - pe0.depth) +
            w20 * (pt.zc - pe0.depth)) +
          (bW : Int) * (w01 * (pt.za - pe1.depth) + w11 * (pt.zb - pe1.depth) +
            w21 * (pt.zc - pe1.depth)) := by grind
  have hQPos : (0 : CReal) < vkHlrRealOfInt (qDen : Int) :=
    vk_real_pos_of_pos (by have := hParam.1; omega)
  have hAPos : (0 : CReal) < vkHlrRealOfInt pt.area2 := vk_real_pos_of_pos hAreaPos
  have hDenPos : (0 : CReal) < vkHlrRealOfInt (qDen : Int) * vkHlrRealOfInt pt.area2 :=
    vk_creal_mul_pos hQPos hAPos
  have hQInv := CReal.mul_inv_cancel hQPos.2.symm
  have hAInv := CReal.mul_inv_cancel hAPos.2.symm
  have hDenInv := CReal.mul_inv_cancel hDenPos.2.symm
  let den := vkHlrRealOfInt (qDen : Int) * vkHlrRealOfInt pt.area2
  let l0 : CReal := vkHlrRealOfInt W0 / den
  let l1 : CReal := vkHlrRealOfInt W1 / den
  let l2 : CReal := vkHlrRealOfInt W2 / den
  have hl0 : (0 : CReal) ≤ l0 := vk_creal_div_nonneg (vk_real_nonneg_of_nonneg hS0) hDenPos
  have hl1 : (0 : CReal) ≤ l1 := vk_creal_div_nonneg (vk_real_nonneg_of_nonneg hS1) hDenPos
  have hl2 : (0 : CReal) ≤ l2 := vk_creal_div_nonneg (vk_real_nonneg_of_nonneg hS2) hDenPos
  have hWSumR := vk_real_eq_of_eq hWSum; simp only [vk_real_add, vk_real_mul] at hWSumR
  have hlSum : l0 + l1 + l2 = (1 : CReal) := by
    dsimp only [l0, l1, l2, den]; rw [CReal.div_eq_mul_inv, CReal.div_eq_mul_inv,
      CReal.div_eq_mul_inv]
    have : vkHlrRealOfInt W0 * (vkHlrRealOfInt (qDen : Int) * vkHlrRealOfInt pt.area2)⁻¹ +
        vkHlrRealOfInt W1 * (vkHlrRealOfInt (qDen : Int) * vkHlrRealOfInt pt.area2)⁻¹ +
        vkHlrRealOfInt W2 * (vkHlrRealOfInt (qDen : Int) * vkHlrRealOfInt pt.area2)⁻¹ =
        (vkHlrRealOfInt W0 + vkHlrRealOfInt W1 + vkHlrRealOfInt W2) *
          (vkHlrRealOfInt (qDen : Int) * vkHlrRealOfInt pt.area2)⁻¹ := by grind
    rw [this, hWSumR, hDenInv]
  let a3 := vkHlrPt3Real t3.x0 t3.y0 t3.z0
  let b3 := vkHlrPt3Real t3.x1 t3.y1 t3.z1
  let c3 := vkHlrPt3Real t3.x2 t3.y2 t3.z2
  let pOcc := pt3Add (pt3Add (pt3Scale l0 a3) (pt3Scale l1 b3)) (pt3Scale l2 c3)
  let tR := CReal.ofRat ((pNum : Rat) / (qDen : Rat))
  let pEdge := vkHlrLerpPt3 (vkHlrPt3Real e0x e0y e0z) (vkHlrPt3Real e1x e1y e1z) tR
  have htR : tR = vkHlrRealOfInt (bW : Int) * (vkHlrRealOfInt (qDen : Int))⁻¹ := by
    dsimp only [tR, bW, vkHlrRealOfInt]; rw [vk_ofRat_div, CReal.div_eq_mul_inv]; rfl
  have h1mT : (1 : CReal) - tR = vkHlrRealOfInt (aW : Int) * (vkHlrRealOfInt (qDen : Int))⁻¹ := by
    have hABR := vk_real_eq_of_eq hAB; rw [vk_real_add] at hABR
    rw [htR]; grind
  have hDotLin : ∀ (v : Pt3Real),
      pt3Dot v (pt3Sub pOcc pEdge) =
        l0 * pt3Dot v (pt3Sub a3 (vkHlrCamOriginReal cam)) +
        l1 * pt3Dot v (pt3Sub b3 (vkHlrCamOriginReal cam)) +
        l2 * pt3Dot v (pt3Sub c3 (vkHlrCamOriginReal cam)) -
        ((1 - tR) * pt3Dot v (pt3Sub (vkHlrPt3Real e0x e0y e0z) (vkHlrCamOriginReal cam)) +
         tR * pt3Dot v (pt3Sub (vkHlrPt3Real e1x e1y e1z) (vkHlrCamOriginReal cam))) := fun v => by
    dsimp only [pOcc, pEdge, vkHlrLerpPt3, pt3Dot, pt3Sub, pt3Add, pt3Scale]
    have hl := hlSum; grind
  have hDotProjU : ∀ x y z : Int,
      pt3Dot (vkHlrPt3Real cam.ux cam.uy cam.uz)
        (pt3Sub (vkHlrPt3Real x y z) (vkHlrCamOriginReal cam)) =
      vkHlrRealOfInt (vkHlrProjectPt cam x y z).u := fun x y z => by
    simp only [pt3Dot, pt3Sub, vkHlrPt3Real, vkHlrCamOriginReal, vkHlrProjectPt,
      vk_real_add, vk_real_sub, vk_real_mul]
  have hDotProjV : ∀ x y z : Int,
      pt3Dot (vkHlrPt3Real cam.vx cam.vy cam.vz)
        (pt3Sub (vkHlrPt3Real x y z) (vkHlrCamOriginReal cam)) =
      vkHlrRealOfInt (vkHlrProjectPt cam x y z).v := fun x y z => by
    simp only [pt3Dot, pt3Sub, vkHlrPt3Real, vkHlrCamOriginReal, vkHlrProjectPt,
      vk_real_add, vk_real_sub, vk_real_mul]
  have hDotProjD : ∀ x y z : Int,
      pt3Dot (vkHlrCamViewDirReal cam)
        (pt3Sub (vkHlrPt3Real x y z) (vkHlrCamOriginReal cam)) =
      vkHlrRealOfInt (vkHlrProjectPt cam x y z).depth := fun x y z => by
    simp only [pt3Dot, pt3Sub, vkHlrCamViewDirReal, vkHlrPt3Real, vkHlrCamOriginReal,
      vkHlrProjectPt, vk_real_add, vk_real_sub, vk_real_mul]
  have hWUR := vk_real_eq_of_eq hWU; simp only [vk_real_add, vk_real_mul] at hWUR
  have hWVR := vk_real_eq_of_eq hWV; simp only [vk_real_add, vk_real_mul] at hWVR
  have hWZR := vk_real_eq_of_eq hWZ; simp only [vk_real_add, vk_real_sub, vk_real_mul] at hWZR
  have hInvMul : den⁻¹ = (vkHlrRealOfInt (qDen : Int))⁻¹ * (vkHlrRealOfInt pt.area2)⁻¹ := by
    have hm : den * ((vkHlrRealOfInt (qDen : Int))⁻¹ * (vkHlrRealOfInt pt.area2)⁻¹) = 1 := by
      dsimp only [den]
      have : (vkHlrRealOfInt (qDen : Int) * vkHlrRealOfInt pt.area2) *
          ((vkHlrRealOfInt (qDen : Int))⁻¹ * (vkHlrRealOfInt pt.area2)⁻¹) =
          (vkHlrRealOfInt (qDen : Int) * (vkHlrRealOfInt (qDen : Int))⁻¹) *
          (vkHlrRealOfInt pt.area2 * (vkHlrRealOfInt pt.area2)⁻¹) := by grind only
      rw [this, hQInv, hAInv, CReal.mul_one]
    have h1 := congrArg (fun z => den⁻¹ * z) hm
    rw [← CReal.mul_assoc, CReal.inv_mul_cancel hDenPos.2.symm, CReal.one_mul, CReal.mul_one] at h1
    exact h1.symm
  have hUZero : pt3Dot (vkHlrPt3Real cam.ux cam.uy cam.uz) (pt3Sub pOcc pEdge) = 0 := by
    rw [hDotLin, hDotProjU, hDotProjU, hDotProjU, hDotProjU, hDotProjU, h1mT, htR]
    dsimp only [l0, l1, l2]; rw [CReal.div_eq_mul_inv, CReal.div_eq_mul_inv, CReal.div_eq_mul_inv,
      hInvMul]
    exact vk_bary_combine _ _ _ _ _ _ _ _ _ _ _ _ _ hWUR hAInv
  have hVZero : pt3Dot (vkHlrPt3Real cam.vx cam.vy cam.vz) (pt3Sub pOcc pEdge) = 0 := by
    rw [hDotLin, hDotProjV, hDotProjV, hDotProjV, hDotProjV, hDotProjV, h1mT, htR]
    dsimp only [l0, l1, l2]; rw [CReal.div_eq_mul_inv, CReal.div_eq_mul_inv, CReal.div_eq_mul_inv,
      hInvMul]
    exact vk_bary_combine _ _ _ _ _ _ _ _ _ _ _ _ _ hWVR hAInv
  have hDepthDiff : pt3Dot (vkHlrCamViewDirReal cam) (pt3Sub pOcc pEdge) =
      vkHlrRealOfInt ((aW : Int) * d0 + (bW : Int) * d1) / den := by
    rw [hDotLin, hDotProjD, hDotProjD, hDotProjD, hDotProjD, hDotProjD, h1mT, htR]
    dsimp only [l0, l1, l2]
    simp only [CReal.div_eq_mul_inv, hInvMul, vk_real_add, vk_real_mul]
    exact vk_bary_depth_combine _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hWZR hAInv
  have hDiffPos : (0 : CReal) < pt3Dot (vkHlrCamViewDirReal cam) (pt3Sub pOcc pEdge) := by
    rw [hDepthDiff]; exact vk_creal_div_pos (vk_real_pos_of_pos hSd) hDenPos
  have hS2Pos : (0 : CReal) < vkHlrRealOfInt cam.s * vkHlrRealOfInt cam.s :=
    vk_creal_mul_pos (vk_real_pos_of_pos (by have := hCam.1.1.1; omega))
      (vk_real_pos_of_pos (by have := hCam.1.1.1; omega))
  let tHit := pt3Dot (vkHlrCamViewDirReal cam) (pt3Sub pOcc pEdge) /
    (vkHlrRealOfInt cam.s * vkHlrRealOfInt cam.s)
  have htHitPos : (0 : CReal) < tHit := vk_creal_div_pos hDiffPos hS2Pos
  have hSubEq := vk_proj_reconstruct hCam (pt3Sub pOcc pEdge) hUZero hVZero
  have hRayEq : rayPoint3 pEdge (vkHlrCamViewDirReal cam) tHit = pOcc := by
    unfold rayPoint3; rw [← hSubEq]
    apply vk_pt3_ext <;> simp only [pt3Add, pt3Sub] <;> grind
  have hDepthLt :
      pt3Dot (vkHlrCamViewDirReal cam) (pt3Sub pEdge (vkHlrCamOriginReal cam)) <
        pt3Dot (vkHlrCamViewDirReal cam) (pt3Sub pOcc (vkHlrCamOriginReal cam)) := by
    have hlin : pt3Dot (vkHlrCamViewDirReal cam) (pt3Sub pOcc (vkHlrCamOriginReal cam)) -
        pt3Dot (vkHlrCamViewDirReal cam) (pt3Sub pEdge (vkHlrCamOriginReal cam)) =
        pt3Dot (vkHlrCamViewDirReal cam) (pt3Sub pOcc pEdge) := by
      unfold pt3Dot pt3Sub; grind
    grind
  exact ⟨pOcc, tHit, htHitPos, ⟨l0, l1, l2, hl0, hl1, hl2, hlSum, rfl⟩, hRayEq, hDepthLt⟩

/-- **`vkHlr_ray_hits_tri_occludes_set3`:** Direct bridge discharging the `htPos`/`hHit`
hypotheses of `SuperpowersSet3.hlr_witness_hit_implies_occluded`! For ANY solid `S : Set3` bounded
on the front side by `T3` (so points just behind `T3` along `-d` lie in `Interior3 S`),
`vkHlrRayHitsTriFront = true` proves **`¬ HlrVisible2D S view_d pEdge`**. -/
public theorem vkHlr_ray_hits_tri_occludes_set3 {cam : VkHlrCameraModel}
    (hCam : VkHlrCameraOk cam)
    (e0x e0y e0z e1x e1y e1z : Int) (edgeKind srcId : Nat)
    (t3 : VkHlrTri3Model) (pNum qDen : Nat) (S : Set3)
    (hParam : VkHlrRayParamWf pNum qDen)
    (hAreaPos : 0 < (vkHlrProjectTri cam t3).area2)
    (hHit : vkHlrRayHitsTriFront
      { u0 := (vkHlrProjectPt cam e0x e0y e0z).u
        v0 := (vkHlrProjectPt cam e0x e0y e0z).v
        z0 := (vkHlrProjectPt cam e0x e0y e0z).depth
        u1 := (vkHlrProjectPt cam e1x e1y e1z).u
        v1 := (vkHlrProjectPt cam e1x e1y e1z).v
        z1 := (vkHlrProjectPt cam e1x e1y e1z).depth
        edgeKind := edgeKind, srcEdgeId := srcId }
      pNum qDen (vkHlrProjectTri cam t3) = true)
    (hSolidBehind : ∀ q : Pt3Real,
      VkHlrInTri3Real (vkHlrPt3Real t3.x0 t3.y0 t3.z0)
        (vkHlrPt3Real t3.x1 t3.y1 t3.z1) (vkHlrPt3Real t3.x2 t3.y2 t3.z2) q →
      ∃ δ : CReal, (0 : CReal) < δ ∧ ∀ ε : CReal, (0 : CReal) < ε → ε < δ →
        Interior3 S (pt3Sub q (pt3Scale ε (vkHlrCamViewDirReal cam)))) :
    let t := CReal.ofRat ((pNum : Rat) / (qDen : Rat))
    let pEdge := vkHlrLerpPt3 (vkHlrPt3Real e0x e0y e0z) (vkHlrPt3Real e1x e1y e1z) t
    ¬ HlrVisible2D S (vkHlrCamViewDirReal cam) pEdge := by
  obtain ⟨pOcc, tHit, htHitPos, hInTri, hRayEq, _⟩ :=
    vkHlr_ray_hits_tri_front_sound hCam e0x e0y e0z e1x e1y e1z edgeKind srcId t3 pNum qDen
      hParam hAreaPos hHit
  obtain ⟨δ, hδPos, hInt⟩ := hSolidBehind pOcc hInTri
  obtain ⟨ε, hεPos, hεT, hεδ⟩ := vk_creal_min_pos htHitPos hδPos
  have ht'Pos : (0 : CReal) < tHit - ε := by grind
  have hRayShift :
      rayPoint3 (vkHlrLerpPt3 (vkHlrPt3Real e0x e0y e0z) (vkHlrPt3Real e1x e1y e1z)
        (CReal.ofRat ((pNum : Rat) / (qDen : Rat)))) (vkHlrCamViewDirReal cam) (tHit - ε) =
      pt3Sub pOcc (pt3Scale ε (vkHlrCamViewDirReal cam)) := by
    rw [← hRayEq]; unfold rayPoint3
    apply vk_pt3_ext <;> simp only [pt3Add, pt3Sub, pt3Scale] <;> grind
  exact hlr_witness_hit_implies_occluded S (vkHlrCamViewDirReal cam) _ (tHit - ε) ht'Pos
    (hRayShift ▸ hInt ε hεPos hεδ)

/-- Converse completeness of `vkHlrRayHitsTriFront`: if the open forward ray from `pEdge`
intersects the 3D triangle `T3` at some `tHit > 0`, then `vkHlrRayHitsTriFront` returns `true`! -/
public theorem vkHlr_ray_hits_tri_front_complete {cam : VkHlrCameraModel}
    (hCam : VkHlrCameraOk cam)
    (e0x e0y e0z e1x e1y e1z : Int) (edgeKind srcId : Nat)
    (t3 : VkHlrTri3Model) (pNum qDen : Nat)
    (hParam : VkHlrRayParamWf pNum qDen)
    (hAreaPos : 0 < (vkHlrProjectTri cam t3).area2)
    (pOcc : Pt3Real) (tHit : CReal) (htHitPos : (0 : CReal) < tHit)
    (hInTri : VkHlrInTri3Real (vkHlrPt3Real t3.x0 t3.y0 t3.z0)
      (vkHlrPt3Real t3.x1 t3.y1 t3.z1) (vkHlrPt3Real t3.x2 t3.y2 t3.z2) pOcc)
    (hRay : rayPoint3 (vkHlrLerpPt3 (vkHlrPt3Real e0x e0y e0z) (vkHlrPt3Real e1x e1y e1z)
      (CReal.ofRat ((pNum : Rat) / (qDen : Rat)))) (vkHlrCamViewDirReal cam) tHit = pOcc) :
    vkHlrRayHitsTriFront
      { u0 := (vkHlrProjectPt cam e0x e0y e0z).u
        v0 := (vkHlrProjectPt cam e0x e0y e0z).v
        z0 := (vkHlrProjectPt cam e0x e0y e0z).depth
        u1 := (vkHlrProjectPt cam e1x e1y e1z).u
        v1 := (vkHlrProjectPt cam e1x e1y e1z).v
        z1 := (vkHlrProjectPt cam e1x e1y e1z).depth
        edgeKind := edgeKind, srcEdgeId := srcId }
      pNum qDen (vkHlrProjectTri cam t3) = true := by
  obtain ⟨l0, l1, l2, hl0, hl1, hl2, hlSum, hOccEq⟩ := hInTri
  let pe0 := vkHlrProjectPt cam e0x e0y e0z
  let pe1 := vkHlrProjectPt cam e1x e1y e1z
  let pt := vkHlrProjectTri cam t3
  let aW := qDen - pNum
  let bW := pNum
  have hAB : (aW : Int) + (bW : Int) = (qDen : Int) := by
    dsimp only [aW, bW]; have := hParam.2.2; omega
  have hQPos : (0 : CReal) < vkHlrRealOfInt (qDen : Int) :=
    vk_real_pos_of_pos (by have := hParam.1; omega)
  have hQInv := CReal.mul_inv_cancel hQPos.2.symm
  have hAPos : (0 : CReal) < vkHlrRealOfInt pt.area2 := vk_real_pos_of_pos hAreaPos
  rcases hCam with ⟨hCamB, _, _, hdd, _, hud, hvd, _⟩
  have hS2Pos : (0 : CReal) < vkHlrRealOfInt cam.s * vkHlrRealOfInt cam.s :=
    vk_creal_mul_pos (vk_real_pos_of_pos (by have := hCamB.1.1; omega))
      (vk_real_pos_of_pos (by have := hCamB.1.1; omega))
  have hudR := vk_real_eq_of_eq hud; simp only [vk_real_add, vk_real_mul, vk_real_zero] at hudR
  have hvdR := vk_real_eq_of_eq hvd; simp only [vk_real_add, vk_real_mul, vk_real_zero] at hvdR
  have hddR := vk_real_eq_of_eq hdd; simp only [vk_real_add, vk_real_mul] at hddR
  let tR := CReal.ofRat ((pNum : Rat) / (qDen : Rat))
  have htR : tR = vkHlrRealOfInt (bW : Int) * (vkHlrRealOfInt (qDen : Int))⁻¹ := by
    dsimp only [tR, bW, vkHlrRealOfInt]; rw [vk_ofRat_div, CReal.div_eq_mul_inv]; rfl
  have h1mT : (1 : CReal) - tR = vkHlrRealOfInt (aW : Int) * (vkHlrRealOfInt (qDen : Int))⁻¹ := by
    have hABR := vk_real_eq_of_eq hAB; rw [vk_real_add] at hABR
    rw [htR, ← hQInv, ← hABR]; grind only
  have hProjEq : ∀ (v : Pt3Real),
      pt3Dot v (pt3Sub pOcc (vkHlrCamOriginReal cam)) =
        l0 * pt3Dot v (pt3Sub (vkHlrPt3Real t3.x0 t3.y0 t3.z0) (vkHlrCamOriginReal cam)) +
        l1 * pt3Dot v (pt3Sub (vkHlrPt3Real t3.x1 t3.y1 t3.z1) (vkHlrCamOriginReal cam)) +
        l2 * pt3Dot v (pt3Sub (vkHlrPt3Real t3.x2 t3.y2 t3.z2) (vkHlrCamOriginReal cam)) := by
    intro v; rw [← hOccEq]; unfold pt3Dot pt3Sub pt3Add pt3Scale; grind
  have hRayDot : ∀ (v : Pt3Real),
      pt3Dot v (pt3Sub pOcc (vkHlrCamOriginReal cam)) =
        (1 - tR) * pt3Dot v (pt3Sub (vkHlrPt3Real e0x e0y e0z) (vkHlrCamOriginReal cam)) +
        tR * pt3Dot v (pt3Sub (vkHlrPt3Real e1x e1y e1z) (vkHlrCamOriginReal cam)) +
        tHit * pt3Dot v (vkHlrCamViewDirReal cam) := by
    intro v; rw [← hRay]; unfold rayPoint3 vkHlrLerpPt3 pt3Dot pt3Sub pt3Add pt3Scale; grind
  have hDotU : ∀ x y z : Int,
      pt3Dot (vkHlrPt3Real cam.ux cam.uy cam.uz)
        (pt3Sub (vkHlrPt3Real x y z) (vkHlrCamOriginReal cam)) =
      vkHlrRealOfInt (vkHlrProjectPt cam x y z).u := fun x y z => by
    simp only [pt3Dot, pt3Sub, vkHlrPt3Real, vkHlrCamOriginReal, vkHlrProjectPt,
      vk_real_add, vk_real_sub, vk_real_mul]
  have hDotV : ∀ x y z : Int,
      pt3Dot (vkHlrPt3Real cam.vx cam.vy cam.vz)
        (pt3Sub (vkHlrPt3Real x y z) (vkHlrCamOriginReal cam)) =
      vkHlrRealOfInt (vkHlrProjectPt cam x y z).v := fun x y z => by
    simp only [pt3Dot, pt3Sub, vkHlrPt3Real, vkHlrCamOriginReal, vkHlrProjectPt,
      vk_real_add, vk_real_sub, vk_real_mul]
  have hDotD : ∀ x y z : Int,
      pt3Dot (vkHlrCamViewDirReal cam)
        (pt3Sub (vkHlrPt3Real x y z) (vkHlrCamOriginReal cam)) =
      vkHlrRealOfInt (vkHlrProjectPt cam x y z).depth := fun x y z => by
    simp only [pt3Dot, pt3Sub, vkHlrCamViewDirReal, vkHlrPt3Real, vkHlrCamOriginReal,
      vkHlrProjectPt, vk_real_add, vk_real_sub, vk_real_mul]
  have hUEq : l0 * vkHlrRealOfInt pt.ua + l1 * vkHlrRealOfInt pt.ub + l2 * vkHlrRealOfInt pt.uc =
      (1 - tR) * vkHlrRealOfInt pe0.u + tR * vkHlrRealOfInt pe1.u := by
    have h1 := hProjEq (vkHlrPt3Real cam.ux cam.uy cam.uz)
    have h2 := hRayDot (vkHlrPt3Real cam.ux cam.uy cam.uz)
    simp only [hDotU] at h1 h2
    have h0 : pt3Dot (vkHlrPt3Real cam.ux cam.uy cam.uz) (vkHlrCamViewDirReal cam) = 0 := by
      unfold pt3Dot vkHlrCamViewDirReal vkHlrPt3Real; exact hudR
    rw [h0, CReal.mul_zero, CReal.add_zero] at h2
    exact h1.symm.trans h2
  have hVEq : l0 * vkHlrRealOfInt pt.va + l1 * vkHlrRealOfInt pt.vb + l2 * vkHlrRealOfInt pt.vc =
      (1 - tR) * vkHlrRealOfInt pe0.v + tR * vkHlrRealOfInt pe1.v := by
    have h1 := hProjEq (vkHlrPt3Real cam.vx cam.vy cam.vz)
    have h2 := hRayDot (vkHlrPt3Real cam.vx cam.vy cam.vz)
    simp only [hDotV] at h1 h2
    have h0 : pt3Dot (vkHlrPt3Real cam.vx cam.vy cam.vz) (vkHlrCamViewDirReal cam) = 0 := by
      unfold pt3Dot vkHlrCamViewDirReal vkHlrPt3Real; exact hvdR
    rw [h0, CReal.mul_zero, CReal.add_zero] at h2
    exact h1.symm.trans h2
  have hDEq : l0 * vkHlrRealOfInt pt.za + l1 * vkHlrRealOfInt pt.zb + l2 * vkHlrRealOfInt pt.zc =
      (1 - tR) * vkHlrRealOfInt pe0.depth + tR * vkHlrRealOfInt pe1.depth +
        tHit * (vkHlrRealOfInt cam.s * vkHlrRealOfInt cam.s) := by
    have h1 := hProjEq (vkHlrCamViewDirReal cam)
    have h2 := hRayDot (vkHlrCamViewDirReal cam)
    simp only [hDotD] at h1 h2
    have hd2 : pt3Dot (vkHlrCamViewDirReal cam) (vkHlrCamViewDirReal cam) =
        vkHlrRealOfInt cam.s * vkHlrRealOfInt cam.s := by
      unfold pt3Dot vkHlrCamViewDirReal vkHlrPt3Real; exact hddR
    rw [hd2] at h2; exact h1.symm.trans h2
  let w00 := vkHlrOrient2d pt.ub pt.vb pt.uc pt.vc pe0.u pe0.v
  let w01 := vkHlrOrient2d pt.ub pt.vb pt.uc pt.vc pe1.u pe1.v
  let w10 := vkHlrOrient2d pt.uc pt.vc pt.ua pt.va pe0.u pe0.v
  let w11 := vkHlrOrient2d pt.uc pt.vc pt.ua pt.va pe1.u pe1.v
  let w20 := vkHlrOrient2d pt.ua pt.va pt.ub pt.vb pe0.u pe0.v
  let w21 := vkHlrOrient2d pt.ua pt.va pt.ub pt.vb pe1.u pe1.v
  let d0 := w00 * (pt.za - pe0.depth) + w10 * (pt.zb - pe0.depth) + w20 * (pt.zc - pe0.depth)
  let d1 := w01 * (pt.za - pe1.depth) + w11 * (pt.zb - pe1.depth) + w21 * (pt.zc - pe1.depth)
  have hABR : vkHlrRealOfInt (aW : Int) + vkHlrRealOfInt (bW : Int) =
      vkHlrRealOfInt (qDen : Int) := by
    have h := vk_real_eq_of_eq hAB; rwa [vk_real_add] at h
  have hScaleQ : ∀ (x y : CReal), vkHlrRealOfInt (qDen : Int) *
      (vkHlrRealOfInt (aW : Int) * (vkHlrRealOfInt (qDen : Int))⁻¹ * x +
       vkHlrRealOfInt (bW : Int) * (vkHlrRealOfInt (qDen : Int))⁻¹ * y) =
      vkHlrRealOfInt (aW : Int) * x + vkHlrRealOfInt (bW : Int) * y := fun x y => by
    have h1 : vkHlrRealOfInt (qDen : Int) *
        (vkHlrRealOfInt (aW : Int) * (vkHlrRealOfInt (qDen : Int))⁻¹ * x +
         vkHlrRealOfInt (bW : Int) * (vkHlrRealOfInt (qDen : Int))⁻¹ * y) =
        (vkHlrRealOfInt (qDen : Int) * (vkHlrRealOfInt (qDen : Int))⁻¹) *
        (vkHlrRealOfInt (aW : Int) * x + vkHlrRealOfInt (bW : Int) * y) := by grind only
    rw [h1, hQInv, CReal.one_mul]
  have huQ : vkHlrRealOfInt (qDen : Int) * (l0 * vkHlrRealOfInt pt.ua +
      l1 * vkHlrRealOfInt pt.ub + l2 * vkHlrRealOfInt pt.uc) =
      vkHlrRealOfInt (aW : Int) * vkHlrRealOfInt pe0.u +
      vkHlrRealOfInt (bW : Int) * vkHlrRealOfInt pe1.u := by
    rw [hUEq, h1mT, htR]; exact hScaleQ _ _
  have hvQ : vkHlrRealOfInt (qDen : Int) * (l0 * vkHlrRealOfInt pt.va +
      l1 * vkHlrRealOfInt pt.vb + l2 * vkHlrRealOfInt pt.vc) =
      vkHlrRealOfInt (aW : Int) * vkHlrRealOfInt pe0.v +
      vkHlrRealOfInt (bW : Int) * vkHlrRealOfInt pe1.v := by
    rw [hVEq, h1mT, htR]; exact hScaleQ _ _
  have hdQ : vkHlrRealOfInt (qDen : Int) *
      (l0 * vkHlrRealOfInt pt.za + l1 * vkHlrRealOfInt pt.zb + l2 * vkHlrRealOfInt pt.zc) =
      vkHlrRealOfInt (aW : Int) * vkHlrRealOfInt pe0.depth +
      vkHlrRealOfInt (bW : Int) * vkHlrRealOfInt pe1.depth +
      vkHlrRealOfInt (qDen : Int) * (tHit * (vkHlrRealOfInt cam.s * vkHlrRealOfInt cam.s)) := by
    rw [hDEq, h1mT, htR, CReal.mul_add, hScaleQ]
  have hW0Eq : vkHlrRealOfInt ((aW : Int) * w00 + (bW : Int) * w01) =
      l0 * vkHlrRealOfInt (qDen : Int) * vkHlrRealOfInt pt.area2 := by
    simp only [w00, w01, pt, vkHlrProjectTri, vkHlrOrient2d, vk_real_add, vk_real_sub, vk_real_mul]
    exact vk_complete_weight l0 l1 l2 _ _ _ _ _ _ _ _ _ _ _ _ _ hlSum hABR huQ hvQ
  have hW1Eq : vkHlrRealOfInt ((aW : Int) * w10 + (bW : Int) * w11) =
      l1 * vkHlrRealOfInt (qDen : Int) * vkHlrRealOfInt pt.area2 := by
    simp only [w10, w11, pt, vkHlrProjectTri, vkHlrOrient2d, vk_real_add, vk_real_sub, vk_real_mul]
    have hS' : l1 + l2 + l0 = 1 := by rw [← hlSum]; grind only
    have hU' : vkHlrRealOfInt (qDen : Int) * (l1 * vkHlrRealOfInt pt.ub +
        l2 * vkHlrRealOfInt pt.uc + l0 * vkHlrRealOfInt pt.ua) =
        vkHlrRealOfInt (aW : Int) * vkHlrRealOfInt pe0.u +
        vkHlrRealOfInt (bW : Int) * vkHlrRealOfInt pe1.u := by rw [← huQ]; grind only
    have hV' : vkHlrRealOfInt (qDen : Int) * (l1 * vkHlrRealOfInt pt.vb +
        l2 * vkHlrRealOfInt pt.vc + l0 * vkHlrRealOfInt pt.va) =
        vkHlrRealOfInt (aW : Int) * vkHlrRealOfInt pe0.v +
        vkHlrRealOfInt (bW : Int) * vkHlrRealOfInt pe1.v := by rw [← hvQ]; grind only
    have hcyc := vk_complete_weight l1 l2 l0 (vkHlrRealOfInt pt.ub) (vkHlrRealOfInt pt.vb)
      (vkHlrRealOfInt pt.uc) (vkHlrRealOfInt pt.vc) (vkHlrRealOfInt pt.ua) (vkHlrRealOfInt pt.va)
      (vkHlrRealOfInt pe0.u) (vkHlrRealOfInt pe0.v) (vkHlrRealOfInt pe1.u) (vkHlrRealOfInt pe1.v)
      (vkHlrRealOfInt (aW : Int)) (vkHlrRealOfInt (bW : Int)) (vkHlrRealOfInt (qDen : Int))
      hS' hABR hU' hV'
    have hAreaCyc : (vkHlrRealOfInt pt.uc - vkHlrRealOfInt pt.ub) *
        (vkHlrRealOfInt pt.va - vkHlrRealOfInt pt.vb) -
        (vkHlrRealOfInt pt.vc - vkHlrRealOfInt pt.vb) *
        (vkHlrRealOfInt pt.ua - vkHlrRealOfInt pt.ub) =
        (vkHlrRealOfInt pt.ub - vkHlrRealOfInt pt.ua) *
        (vkHlrRealOfInt pt.vc - vkHlrRealOfInt pt.va) -
        (vkHlrRealOfInt pt.vb - vkHlrRealOfInt pt.va) *
        (vkHlrRealOfInt pt.uc - vkHlrRealOfInt pt.ua) := by grind only
    rw [hAreaCyc] at hcyc; exact hcyc
  have hW2Eq : vkHlrRealOfInt ((aW : Int) * w20 + (bW : Int) * w21) =
      l2 * vkHlrRealOfInt (qDen : Int) * vkHlrRealOfInt pt.area2 := by
    simp only [w20, w21, pt, vkHlrProjectTri, vkHlrOrient2d, vk_real_add, vk_real_sub, vk_real_mul]
    have hS' : l2 + l0 + l1 = 1 := by rw [← hlSum]; grind only
    have hU' : vkHlrRealOfInt (qDen : Int) * (l2 * vkHlrRealOfInt pt.uc +
        l0 * vkHlrRealOfInt pt.ua + l1 * vkHlrRealOfInt pt.ub) =
        vkHlrRealOfInt (aW : Int) * vkHlrRealOfInt pe0.u +
        vkHlrRealOfInt (bW : Int) * vkHlrRealOfInt pe1.u := by rw [← huQ]; grind only
    have hV' : vkHlrRealOfInt (qDen : Int) * (l2 * vkHlrRealOfInt pt.vc +
        l0 * vkHlrRealOfInt pt.va + l1 * vkHlrRealOfInt pt.vb) =
        vkHlrRealOfInt (aW : Int) * vkHlrRealOfInt pe0.v +
        vkHlrRealOfInt (bW : Int) * vkHlrRealOfInt pe1.v := by rw [← hvQ]; grind only
    have hcyc := vk_complete_weight l2 l0 l1 (vkHlrRealOfInt pt.uc) (vkHlrRealOfInt pt.vc)
      (vkHlrRealOfInt pt.ua) (vkHlrRealOfInt pt.va) (vkHlrRealOfInt pt.ub) (vkHlrRealOfInt pt.vb)
      (vkHlrRealOfInt pe0.u) (vkHlrRealOfInt pe0.v) (vkHlrRealOfInt pe1.u) (vkHlrRealOfInt pe1.v)
      (vkHlrRealOfInt (aW : Int)) (vkHlrRealOfInt (bW : Int)) (vkHlrRealOfInt (qDen : Int))
      hS' hABR hU' hV'
    have hAreaCyc : (vkHlrRealOfInt pt.ua - vkHlrRealOfInt pt.uc) *
        (vkHlrRealOfInt pt.vb - vkHlrRealOfInt pt.vc) -
        (vkHlrRealOfInt pt.va - vkHlrRealOfInt pt.vc) *
        (vkHlrRealOfInt pt.ub - vkHlrRealOfInt pt.uc) =
        (vkHlrRealOfInt pt.ub - vkHlrRealOfInt pt.ua) *
        (vkHlrRealOfInt pt.vc - vkHlrRealOfInt pt.va) -
        (vkHlrRealOfInt pt.vb - vkHlrRealOfInt pt.va) *
        (vkHlrRealOfInt pt.uc - vkHlrRealOfInt pt.ua) := by grind only
    rw [hAreaCyc] at hcyc; exact hcyc
  have hSum0 : w00 + w10 + w20 = pt.area2 := by
    dsimp only [w00, w10, w20, pt, vkHlrProjectTri, vkHlrOrient2d]; grind only
  have hSum1 : w01 + w11 + w21 = pt.area2 := by
    dsimp only [w01, w11, w21, pt, vkHlrProjectTri, vkHlrOrient2d]; grind only
  have hDEqR : vkHlrRealOfInt ((aW : Int) * d0 + (bW : Int) * d1) =
      tHit * (vkHlrRealOfInt cam.s * vkHlrRealOfInt cam.s) *
        vkHlrRealOfInt (qDen : Int) * vkHlrRealOfInt pt.area2 := by
    have hWZ : (aW : Int) * d0 + (bW : Int) * d1 =
        ((aW : Int) * w00 + (bW : Int) * w01) * pt.za +
        ((aW : Int) * w10 + (bW : Int) * w11) * pt.zb +
        ((aW : Int) * w20 + (bW : Int) * w21) * pt.zc -
        pt.area2 * ((aW : Int) * pe0.depth + (bW : Int) * pe1.depth) := by
      dsimp only [d0, d1]
      calc (aW : Int) * (w00 * (pt.za - pe0.depth) + w10 * (pt.zb - pe0.depth) +
              w20 * (pt.zc - pe0.depth)) +
            (bW : Int) * (w01 * (pt.za - pe1.depth) + w11 * (pt.zb - pe1.depth) +
              w21 * (pt.zc - pe1.depth))
          = ((aW : Int) * w00 + (bW : Int) * w01) * pt.za +
            ((aW : Int) * w10 + (bW : Int) * w11) * pt.zb +
            ((aW : Int) * w20 + (bW : Int) * w21) * pt.zc -
            ((aW : Int) * (w00 + w10 + w20) * pe0.depth +
             (bW : Int) * (w01 + w11 + w21) * pe1.depth) := by grind only
        _ = ((aW : Int) * w00 + (bW : Int) * w01) * pt.za +
            ((aW : Int) * w10 + (bW : Int) * w11) * pt.zb +
            ((aW : Int) * w20 + (bW : Int) * w21) * pt.zc -
            pt.area2 * ((aW : Int) * pe0.depth + (bW : Int) * pe1.depth) := by
            rw [hSum0, hSum1]; grind only
    rw [hWZ, vk_real_sub, vk_real_add, vk_real_add, vk_real_mul, vk_real_mul, vk_real_mul,
      vk_real_mul]
    rw [hW0Eq, hW1Eq, hW2Eq, vk_real_add, vk_real_mul, vk_real_mul]
    exact vk_complete_depth l0 l1 l2 _ _ _ _ _ _ _ _ _ _ _ hdQ
  have hS0 : 0 ≤ (aW : Int) * w00 + (bW : Int) * w01 := by
    have hnn : (0 : CReal) ≤ vkHlrRealOfInt ((aW : Int) * w00 + (bW : Int) * w01) := by
      rw [hW0Eq]; exact CReal.mul_nonneg (CReal.mul_nonneg hl0 hQPos.1) hAPos.1
    exact Rat.intCast_nonneg.mp ((CReal.ofRat_le_iff 0 _).mp hnn)
  have hS1 : 0 ≤ (aW : Int) * w10 + (bW : Int) * w11 := by
    have hnn : (0 : CReal) ≤ vkHlrRealOfInt ((aW : Int) * w10 + (bW : Int) * w11) := by
      rw [hW1Eq]; exact CReal.mul_nonneg (CReal.mul_nonneg hl1 hQPos.1) hAPos.1
    exact Rat.intCast_nonneg.mp ((CReal.ofRat_le_iff 0 _).mp hnn)
  have hS2 : 0 ≤ (aW : Int) * w20 + (bW : Int) * w21 := by
    have hnn : (0 : CReal) ≤ vkHlrRealOfInt ((aW : Int) * w20 + (bW : Int) * w21) := by
      rw [hW2Eq]; exact CReal.mul_nonneg (CReal.mul_nonneg hl2 hQPos.1) hAPos.1
    exact Rat.intCast_nonneg.mp ((CReal.ofRat_le_iff 0 _).mp hnn)
  have hSd : 0 < (aW : Int) * d0 + (bW : Int) * d1 := by
    have hp : (0 : CReal) < vkHlrRealOfInt ((aW : Int) * d0 + (bW : Int) * d1) := by
      rw [hDEqR]
      exact vk_creal_mul_pos (vk_creal_mul_pos (vk_creal_mul_pos htHitPos hS2Pos) hQPos) hAPos
    exact Rat.intCast_pos.mp ((vk_ofRat_lt_iff 0 _).mp hp)
  dsimp only [vkHlrRayHitsTriFront]
  change (if vkHlrSignLin2 aW w00 bW w01 = 0 ∨ vkHlrSignLin2 aW w10 bW w11 = 0 ∨
      vkHlrSignLin2 aW w20 bW w21 = 0 then false
    else (vkHlrSignLin2 aW d0 bW d1 == 2)) = true
  have hNe0 : ¬ (vkHlrSignLin2 aW w00 bW w01 = 0 ∨ vkHlrSignLin2 aW w10 bW w11 = 0 ∨
      vkHlrSignLin2 aW w20 bW w21 = 0) := by
    rintro (h | h | h)
    · exact vk_signLin2_ne0_iff.mpr hS0 h
    · exact vk_signLin2_ne0_iff.mpr hS1 h
    · exact vk_signLin2_ne0_iff.mpr hS2 h
  simp only [hNe0, ite_false]; exact beq_iff_eq.mpr (vk_signLin2_eq2_iff.mpr hSd)

/-- **`vkHlr_visible_no_front_occluder`:** Whenever `brep_vkhlr_classify_segment_vis` returns
`VIS_VISIBLE` (`∀ j, vkHlrRayHitsTriFront = false`), NO front-facing occluder triangle in the
scene intersects the open forward viewing ray from the sub-segment interior witness point! -/
public theorem vkHlr_visible_no_front_occluder {cam : VkHlrCameraModel}
    (hCam : VkHlrCameraOk cam)
    (e0x e0y e0z e1x e1y e1z : Int) (edgeKind srcId : Nat)
    (tris3 : List VkHlrTri3Model) (pNum qDen : Nat)
    (hParam : VkHlrRayParamWf pNum qDen)
    (hAllFront : ∀ (j : Nat) (hj : j < tris3.length),
      0 < (vkHlrProjectTri cam (tris3[j]'hj)).area2)
    (hVis : ∀ (j : Nat) (hj : j < tris3.length),
      vkHlrRayHitsTriFront
        { u0 := (vkHlrProjectPt cam e0x e0y e0z).u
          v0 := (vkHlrProjectPt cam e0x e0y e0z).v
          z0 := (vkHlrProjectPt cam e0x e0y e0z).depth
          u1 := (vkHlrProjectPt cam e1x e1y e1z).u
          v1 := (vkHlrProjectPt cam e1x e1y e1z).v
          z1 := (vkHlrProjectPt cam e1x e1y e1z).depth
          edgeKind := edgeKind, srcEdgeId := srcId }
        pNum qDen (vkHlrProjectTri cam (tris3[j]'hj)) = false) :
    let pEdge := vkHlrLerpPt3 (vkHlrPt3Real e0x e0y e0z) (vkHlrPt3Real e1x e1y e1z)
      (CReal.ofRat ((pNum : Rat) / (qDen : Rat)))
    ∀ (j : Nat) (hj : j < tris3.length) (q : Pt3Real),
      OpenForwardRay3 pEdge (vkHlrCamViewDirReal cam) q →
      ¬ VkHlrInTri3Real
        (vkHlrPt3Real (tris3[j]'hj).x0 (tris3[j]'hj).y0 (tris3[j]'hj).z0)
        (vkHlrPt3Real (tris3[j]'hj).x1 (tris3[j]'hj).y1 (tris3[j]'hj).z1)
        (vkHlrPt3Real (tris3[j]'hj).x2 (tris3[j]'hj).y2 (tris3[j]'hj).z2) q := by
  intro pEdge j hj q ⟨tHit, htPos, hRay⟩ hIn
  have hTrue := vkHlr_ray_hits_tri_front_complete hCam e0x e0y e0z e1x e1y e1z edgeKind srcId
    (tris3[j]'hj) pNum qDen hParam (hAllFront j hj) q tHit htPos hIn hRay
  rw [hVis j hj] at hTrue; exact absurd hTrue (by decide)

/-- **`vkHlr_visible_implies_hlrVisible2D`:** End-to-end discharge of
`SuperpowersSet3.HlrVisible2D`: for any bounded solid `S : Set3` whose forward ray boundary
crossings are covered by the scene's front-facing triangles, a `VIS_VISIBLE` classification
guarantees exact `HlrVisible2D S view_d pEdge`. -/
public theorem vkHlr_visible_implies_hlrVisible2D {cam : VkHlrCameraModel}
    (hCam : VkHlrCameraOk cam)
    (e0x e0y e0z e1x e1y e1z : Int) (edgeKind srcId : Nat)
    (tris3 : List VkHlrTri3Model) (pNum qDen : Nat) (S : Set3)
    (hParam : VkHlrRayParamWf pNum qDen)
    (hAllFront : ∀ (j : Nat) (hj : j < tris3.length),
      0 < (vkHlrProjectTri cam (tris3[j]'hj)).area2)
    (hVis : ∀ (j : Nat) (hj : j < tris3.length),
      vkHlrRayHitsTriFront
        { u0 := (vkHlrProjectPt cam e0x e0y e0z).u
          v0 := (vkHlrProjectPt cam e0x e0y e0z).v
          z0 := (vkHlrProjectPt cam e0x e0y e0z).depth
          u1 := (vkHlrProjectPt cam e1x e1y e1z).u
          v1 := (vkHlrProjectPt cam e1x e1y e1z).v
          z1 := (vkHlrProjectPt cam e1x e1y e1z).depth
          edgeKind := edgeKind, srcEdgeId := srcId }
        pNum qDen (vkHlrProjectTri cam (tris3[j]'hj)) = false)
    (hBnd : Boundary3 S (vkHlrLerpPt3 (vkHlrPt3Real e0x e0y e0z) (vkHlrPt3Real e1x e1y e1z)
      (CReal.ofRat ((pNum : Rat) / (qDen : Rat)))))
    (hBound : ∃ box : Box3Rat, ∀ q : Pt3Real, S q → InBox3 q box)
    (hBndCover : ∀ q : Pt3Real,
      OpenForwardRay3 (vkHlrLerpPt3 (vkHlrPt3Real e0x e0y e0z) (vkHlrPt3Real e1x e1y e1z)
        (CReal.ofRat ((pNum : Rat) / (qDen : Rat)))) (vkHlrCamViewDirReal cam) q →
      Boundary3 S q →
      ∃ (j : Nat) (hj : j < tris3.length),
        VkHlrInTri3Real
          (vkHlrPt3Real (tris3[j]'hj).x0 (tris3[j]'hj).y0 (tris3[j]'hj).z0)
          (vkHlrPt3Real (tris3[j]'hj).x1 (tris3[j]'hj).y1 (tris3[j]'hj).z1)
          (vkHlrPt3Real (tris3[j]'hj).x2 (tris3[j]'hj).y2 (tris3[j]'hj).z2) q) :
    HlrVisible2D S (vkHlrCamViewDirReal cam)
      (vkHlrLerpPt3 (vkHlrPt3Real e0x e0y e0z) (vkHlrPt3Real e1x e1y e1z)
        (CReal.ofRat ((pNum : Rat) / (qDen : Rat)))) := by
  have hNoHit := vkHlr_visible_no_front_occluder hCam e0x e0y e0z e1x e1y e1z edgeKind srcId
    tris3 pNum qDen hParam hAllFront hVis
  have hdNe : vkHlrCamViewDirReal cam ≠ pt3Zero := by
    intro h0
    rcases hCam with ⟨hCamB, _, _, hdd, _, _, _, _⟩
    have hs1 := hCamB.1.1
    have hx : vkHlrRealOfInt cam.dx = 0 := congrArg Prod.fst h0
    have hy : vkHlrRealOfInt cam.dy = 0 := congrArg (fun p => p.2.1) h0
    have hz : vkHlrRealOfInt cam.dz = 0 := congrArg (fun p => p.2.2) h0
    have hdx : cam.dx = 0 := Rat.intCast_inj.mp (CReal.ofRat_inj.mp hx)
    have hdy : cam.dy = 0 := Rat.intCast_inj.mp (CReal.ofRat_inj.mp hy)
    have hdz : cam.dz = 0 := Rat.intCast_inj.mp (CReal.ofRat_inj.mp hz)
    rw [hdx, hdy, hdz] at hdd
    have hs2 : 0 < cam.s * cam.s := Int.mul_pos (by omega) (by omega)
    omega
  obtain ⟨box, hBox⟩ := hBound
  let pEdge := vkHlrLerpPt3 (vkHlrPt3Real e0x e0y e0z) (vkHlrPt3Real e1x e1y e1z)
    (CReal.ofRat ((pNum : Rat) / (qDen : Rat)))
  have hEsc := bounded_in_box_ray_escapes hBox pEdge hdNe
  refine ⟨hBnd, fun t ht hInt => ?_⟩
  obtain ⟨tStar, htStarPos, hBndStar⟩ := ray_interior_hit_implies_boundary_hit hEsc ⟨t, ht, hInt⟩
  obtain ⟨j, hj, hIn⟩ := hBndCover _ ⟨tStar, htStarPos, rfl⟩ hBndStar
  exact hNoHit j hj _ ⟨tStar, htStarPos, rfl⟩ hIn

/-! ## 4. Exact Rational Split Monotonicity & Interior Witness Soundness -/

/-- Exact rational comparison bridge over `CReal`. -/
public theorem vkHlr_splitLt_iff_creal {s1 s2 : VkHlrSplitModel}
    (hq1 : 0 < s1.q) (hq2 : 0 < s2.q) :
    VkHlrSplitLt s1 s2 ↔ vkHlrSplitReal s1 < vkHlrSplitReal s2 := by
  unfold VkHlrSplitLt vkHlrSplitReal
  rw [vk_ofRat_lt_iff]
  have h1 : (0 : Rat) < (s1.q : Rat) := Rat.natCast_pos.mpr hq1
  have h2 : (0 : Rat) < (s2.q : Rat) := Rat.natCast_pos.mpr hq2
  have h12 : (0 : Rat) < (s1.q : Rat) * (s2.q : Rat) := Rat.mul_pos h1 h2
  have hMul : ((s1.p : Rat) / (s1.q : Rat)) * ((s1.q : Rat) * (s2.q : Rat)) =
      (s1.p : Rat) * (s2.q : Rat) := by
    have hne := Rat.ne_of_gt h1
    calc ((s1.p : Rat) / (s1.q : Rat)) * ((s1.q : Rat) * (s2.q : Rat))
        = ((s1.p : Rat) / (s1.q : Rat) * (s1.q : Rat)) * (s2.q : Rat) := by grind
      _ = (s1.p : Rat) * (s2.q : Rat) := by rw [Rat.div_mul_cancel hne]
  have hMul2 : ((s2.p : Rat) / (s2.q : Rat)) * ((s1.q : Rat) * (s2.q : Rat)) =
      (s2.p : Rat) * (s1.q : Rat) := by
    have hne := Rat.ne_of_gt h2
    calc ((s2.p : Rat) / (s2.q : Rat)) * ((s1.q : Rat) * (s2.q : Rat))
        = ((s2.p : Rat) / (s2.q : Rat) * (s2.q : Rat)) * (s1.q : Rat) := by grind
      _ = (s2.p : Rat) * (s1.q : Rat) := by rw [Rat.div_mul_cancel hne]
  constructor
  · intro hlt
    have hr : (s1.p : Rat) * (s2.q : Rat) < (s2.p : Rat) * (s1.q : Rat) := by
      rw [← Rat.natCast_mul, ← Rat.natCast_mul]; exact Rat.natCast_lt_natCast.mpr hlt
    rw [← hMul, ← hMul2] at hr
    have hinv := Rat.inv_pos.mpr h12
    have hm := Rat.mul_lt_mul_of_pos_right hr hinv
    rwa [Rat.mul_assoc, Rat.mul_inv_cancel _ (Rat.ne_of_gt h12), Rat.mul_one,
         Rat.mul_assoc, Rat.mul_inv_cancel _ (Rat.ne_of_gt h12), Rat.mul_one] at hm
  · intro hr
    have hm := Rat.mul_lt_mul_of_pos_right hr h12
    rw [hMul, hMul2, ← Rat.natCast_mul, ← Rat.natCast_mul] at hm
    exact Rat.natCast_lt_natCast.mp hm

/-- **`vkHlr_split_order_monotone`:** Strictly monotone split list `VkHlrSplitsCoverUnit ys`
satisfies exact `CReal` endpoint and chain inequalities `0 = t_0 < t_1 < ... < t_{m-1} = 1`. -/
public theorem vkHlr_split_order_monotone {ys : List VkHlrSplitModel}
    (hCov : VkHlrSplitsCoverUnit ys) :
    (∀ (h0 : 0 < ys.length), vkHlrSplitReal (ys[0]'h0) = (0 : CReal)) ∧
    (∀ (hL : ys.length - 1 < ys.length), vkHlrSplitReal (ys[ys.length - 1]'hL) = (1 : CReal)) ∧
    (∀ (i : Nat) (hi : i + 1 < ys.length),
      vkHlrSplitReal (ys[i]'(Nat.lt_of_succ_lt hi)) < vkHlrSplitReal (ys[i + 1]'hi)) := by
  rcases hCov with ⟨_, ⟨hWf, hLt⟩, hZero, hOne⟩
  refine ⟨fun h0 => ?_, fun hL => ?_, fun i hi => ?_⟩
  · unfold vkHlrSplitReal; rw [hZero h0]
    rw [show ((0 : Nat) : Rat) = (0 : Rat) from rfl, Rat.div_def, Rat.zero_mul]; rfl
  · unfold vkHlrSplitReal
    have hqPos : 0 < (ys[ys.length - 1]'hL).q := (hWf (ys.length - 1) hL).1
    have hqNe : ((ys[ys.length - 1]'hL).q : Rat) ≠ 0 := Rat.ne_of_gt (Rat.natCast_pos.mpr hqPos)
    rw [hOne hL, Rat.div_def, Rat.mul_inv_cancel _ hqNe]; rfl
  · exact (vkHlr_splitLt_iff_creal (hWf i (Nat.lt_of_succ_lt hi)).1
      (hWf (i + 1) hi).1).mp (hLt i hi)

/-- **`vkHlr_interiorWitness_strict_between`:** Both branches (arithmetic midpoint and Farey
mediant) of `vkHlrInteriorWitness sp0 sp1` lie strictly inside `(sp0, sp1)` and satisfy
`VkHlrRayParamWf` (`1 <= q <= 2^62`, `p <= q`). -/
public theorem vkHlr_interiorWitness_strict_between {sp0 sp1 : VkHlrSplitModel}
    (h0 : VkHlrSplitWf sp0) (h1 : VkHlrSplitWf sp1) (hLt : VkHlrSplitLt sp0 sp1) :
    let w := vkHlrInteriorWitness sp0 sp1
    VkHlrRayParamWf w.p w.q ∧
    vkHlrSplitReal sp0 < vkHlrSplitReal w ∧
    vkHlrSplitReal w < vkHlrSplitReal sp1 := by
  rcases h0 with ⟨hq0Pos, hq0Le, hp0Le⟩
  rcases h1 with ⟨hq1Pos, hq1Le, hp1Le⟩
  unfold VkHlrSplitLt at hLt
  unfold vkHlrInteriorWitness
  split
  · rename_i hMid
    have hqPos : 1 ≤ 2 * sp0.q * sp1.q := by
      have h01 : 1 ≤ sp0.q * sp1.q := Nat.mul_pos hq0Pos hq1Pos
      rw [Nat.mul_assoc]; omega
    have hqLe : 2 * sp0.q * sp1.q ≤ vkHlrMaxDen := by
      have h1 : sp0.q * sp1.q ≤ vkHlrMidDenLimit * vkHlrMidDenLimit :=
        Nat.mul_le_mul hMid.1 hMid.2
      have h2 : 2 * (vkHlrMidDenLimit * vkHlrMidDenLimit) ≤ vkHlrMaxDen := by decide
      rw [Nat.mul_assoc]; omega
    have hpLe : sp0.p * sp1.q + sp1.p * sp0.q ≤ 2 * sp0.q * sp1.q := by
      have h1 := Nat.mul_le_mul_right sp1.q hp0Le
      have h2 := Nat.mul_le_mul_right sp0.q hp1Le
      have h3 : sp1.q * sp0.q = sp0.q * sp1.q := Nat.mul_comm _ _
      rw [Nat.mul_assoc]; omega
    have hL : sp0.p * (2 * sp0.q * sp1.q) < (sp0.p * sp1.q + sp1.p * sp0.q) * sp0.q := by
      have h1 : sp0.p * (2 * sp0.q * sp1.q) = sp0.p * sp1.q * sp0.q + sp0.p * sp1.q * sp0.q := by
        grind
      have h2 : (sp0.p * sp1.q + sp1.p * sp0.q) * sp0.q =
          sp0.p * sp1.q * sp0.q + sp1.p * sp0.q * sp0.q := by grind
      rw [h1, h2]; exact Nat.add_lt_add_left (Nat.mul_lt_mul_of_pos_right hLt hq0Pos) _
    have hR : (sp0.p * sp1.q + sp1.p * sp0.q) * sp1.q < sp1.p * (2 * sp0.q * sp1.q) := by
      have h1 : (sp0.p * sp1.q + sp1.p * sp0.q) * sp1.q =
          sp0.p * sp1.q * sp1.q + sp1.p * sp0.q * sp1.q := by grind
      have h2 : sp1.p * (2 * sp0.q * sp1.q) = sp1.p * sp0.q * sp1.q + sp1.p * sp0.q * sp1.q := by
        grind
      rw [h1, h2]; exact Nat.add_lt_add_right (Nat.mul_lt_mul_of_pos_right hLt hq1Pos) _
    exact ⟨⟨hqPos, hqLe, hpLe⟩,
      (vkHlr_splitLt_iff_creal (Nat.lt_of_lt_of_le (by decide) hq0Pos)
        (Nat.lt_of_lt_of_le (by decide) hqPos)).mp hL,
      (vkHlr_splitLt_iff_creal (Nat.lt_of_lt_of_le (by decide) hqPos)
        (Nat.lt_of_lt_of_le (by decide) hq1Pos)).mp hR⟩
  · have hqPos : 1 ≤ sp0.q + sp1.q := by omega
    have hqLe : sp0.q + sp1.q ≤ vkHlrMaxDen := by
      have : vkHlrSplitMaxDen + vkHlrSplitMaxDen = vkHlrMaxDen := by decide
      omega
    have hpLe : sp0.p + sp1.p ≤ sp0.q + sp1.q := by omega
    have hL : sp0.p * (sp0.q + sp1.q) < (sp0.p + sp1.p) * sp0.q := by
      rw [Nat.mul_add, Nat.add_mul]; omega
    have hR : (sp0.p + sp1.p) * sp1.q < sp1.p * (sp0.q + sp1.q) := by
      rw [Nat.add_mul, Nat.mul_add, Nat.mul_comm sp1.p sp1.q]; omega
    exact ⟨⟨hqPos, hqLe, hpLe⟩,
      (vkHlr_splitLt_iff_creal (Nat.lt_of_lt_of_le (by decide) hq0Pos)
        (Nat.lt_of_lt_of_le (by decide) hqPos)).mp hL,
      (vkHlr_splitLt_iff_creal (Nat.lt_of_lt_of_le (by decide) hqPos)
        (Nat.lt_of_lt_of_le (by decide) hq1Pos)).mp hR⟩

/-- Strictly monotone split list rationally equivalent to a well-formed list containing `0/1` and
`1/1` automatically satisfies `VkHlrSplitsCoverUnit`. -/
public theorem vkHlr_splitsCoverUnit_of_ratEquiv {xs ys : List VkHlrSplitModel}
    (h0In : ∃ (i : Nat) (hi : i < xs.length), (xs[i]'hi).p = 0 ∧ 0 < (xs[i]'hi).q)
    (h1In : ∃ (i : Nat) (hi : i < xs.length), (xs[i]'hi).p = (xs[i]'hi).q ∧ 0 < (xs[i]'hi).q)
    (hMono : VkHlrSplitsStrictlyMono ys) (hEq : VkHlrSplitsRatEquiv xs ys) :
    VkHlrSplitsCoverUnit ys := by
  have hChain : ∀ {i j : Nat} (hi : i < ys.length) (hj : j < ys.length),
      i < j → VkHlrSplitLt (ys[i]'hi) (ys[j]'hj) := by
    intro i j hi hj hij
    have hRec : ∀ k (hk : i + k + 1 < ys.length),
        VkHlrSplitLt (ys[i]'hi) (ys[i + k + 1]'hk) := by
      intro k
      induction k with
      | zero => intro hk; exact hMono.2 i hk
      | succ k ih =>
        intro hk
        have h1 := ih (by omega)
        have h2 := hMono.2 (i + k + 1) hk
        have h1R := (vkHlr_splitLt_iff_creal (hMono.1 i hi).1 (hMono.1 _ (by omega)).1).mp h1
        have h2R := (vkHlr_splitLt_iff_creal (hMono.1 _ (by omega)).1 (hMono.1 _ hk).1).mp h2
        exact (vkHlr_splitLt_iff_creal (hMono.1 i hi).1 (hMono.1 _ hk).1).mpr (by grind)
    have hEqJ : i + (j - i - 1) + 1 = j := by omega
    have hRes := hRec (j - i - 1) (by omega)
    simpa [hEqJ] using hRes
  obtain ⟨i0, hi0, hp0, hq0⟩ := h0In
  obtain ⟨j0, hj0, heq0⟩ := hEq.1 i0 hi0
  rw [hp0, Nat.zero_mul] at heq0
  have hy0p : (ys[j0]'hj0).p = 0 := by
    rcases Nat.mul_eq_zero.mp heq0.symm with h | h
    · exact h
    · omega
  obtain ⟨i1, hi1, hp1, hq1⟩ := h1In
  obtain ⟨j1, hj1, heq1⟩ := hEq.1 i1 hi1
  rw [hp1] at heq1
  have hy1p : (ys[j1]'hj1).p = (ys[j1]'hj1).q := by
    have : (xs[i1]'hi1).q * (ys[j1]'hj1).q = (xs[i1]'hi1).q * (ys[j1]'hj1).p := by
      rw [Nat.mul_comm (xs[i1]'hi1).q (ys[j1]'hj1).p]; exact heq1
    exact (Nat.mul_left_cancel hq1 this).symm
  have hjNe : j0 ≠ j1 := by
    intro h; subst h; have := (hMono.1 j0 hj0).1; omega
  have hLen2 : 2 ≤ ys.length := by omega
  have hj0Zero : j0 = 0 := Classical.byContradiction fun hne => by
    have hlt := hChain (show 0 < ys.length by omega) hj0 (by omega)
    unfold VkHlrSplitLt at hlt; rw [hy0p, Nat.zero_mul] at hlt; omega
  have hj1Last : j1 = ys.length - 1 := Classical.byContradiction fun hne => by
    have hlt := hChain hj1 (show ys.length - 1 < ys.length by omega) (by omega)
    unfold VkHlrSplitLt at hlt
    have hle := (hMono.1 (ys.length - 1) (by omega)).2.2
    rw [hy1p] at hlt
    have hmul := Nat.mul_le_mul_right (ys[j1]'hj1).q hle
    rw [Nat.mul_comm (ys[j1]'hj1).q] at hlt; omega
  refine ⟨hLen2, hMono, fun _ => ?_, fun _ => ?_⟩
  · subst hj0Zero; exact hy0p
  · subst hj1Last; exact hy1p

/-! ## 5. Exact 128-Bit Limb-Split Multiply & `i64` Overflow-Safety Lemmas -/

/-- Exact 128-bit unsigned product identity for 32-bit halves in `brep_vkhlr_cmp_mul_u64`. -/
public theorem vkHlr_mul128_split (a b : BitVec 64) :
    let a0 := a &&& 0xFFFFFFFF#64
    let a1 := a >>> 32#64
    let b0 := b &&& 0xFFFFFFFF#64
    let b1 := b >>> 32#64
    let p00 := a0 * b0
    let p01 := a0 * b1
    let p10 := a1 * b0
    let p11 := a1 * b1
    let mid := (p00 >>> 32#64) + (p01 &&& 0xFFFFFFFF#64) + (p10 &&& 0xFFFFFFFF#64)
    let lo := (p00 &&& 0xFFFFFFFF#64) ||| (mid <<< 32#64)
    let hi := p11 + (p01 >>> 32#64) + (p10 >>> 32#64) + (mid >>> 32#64)
    hi.toNat * 2 ^ 64 + lo.toNat = a.toNat * b.toNat := by
  dsimp only
  have haLt := a.isLt; have hbLt := b.isLt
  have hMask : ∀ x : BitVec 64, (x &&& 0xFFFFFFFF#64).toNat = x.toNat % 2 ^ 32 := fun x => by
    rw [BitVec.toNat_and, show (0xFFFFFFFF#64 : BitVec 64).toNat = 2 ^ 32 - 1 from rfl,
      Nat.and_two_pow_sub_one_eq_mod]
  have hShr : ∀ x : BitVec 64, (x >>> 32#64).toNat = x.toNat / 2 ^ 32 := fun x => by
    rw [BitVec.ushiftRight_eq', BitVec.toNat_ushiftRight,
      show (32#64 : BitVec 64).toNat = 32 from rfl, Nat.shiftRight_eq_div_pow]
  have hShl : ∀ x : BitVec 64, (x <<< 32#64).toNat = (x.toNat % 2 ^ 32) * 2 ^ 32 := fun x => by
    rw [BitVec.shiftLeft_eq', BitVec.toNat_shiftLeft,
      show (32#64 : BitVec 64).toNat = 32 from rfl, Nat.shiftLeft_eq]
    have hdiv : x.toNat = x.toNat / 2 ^ 32 * 2 ^ 32 + x.toNat % 2 ^ 32 := by
      rw [Nat.mul_comm]; exact (Nat.div_add_mod x.toNat (2 ^ 32)).symm
    conv => lhs; rw [hdiv]
    rw [Nat.add_mul, Nat.mul_assoc, show (2 ^ 32 : Nat) * 2 ^ 32 = 2 ^ 64 by decide,
      Nat.mul_comm _ (2 ^ 64), Nat.mul_add_mod]
    exact Nat.mod_eq_of_lt (by have := Nat.mod_lt x.toNat (by decide : 0 < 2 ^ 32); omega)
  let a0 := a &&& 0xFFFFFFFF#64; let a1 := a >>> 32#64
  let b0 := b &&& 0xFFFFFFFF#64; let b1 := b >>> 32#64
  let p00 := a0 * b0; let p01 := a0 * b1; let p10 := a1 * b0; let p11 := a1 * b1
  let mid := (p00 >>> 32#64) + (p01 &&& 0xFFFFFFFF#64) + (p10 &&& 0xFFFFFFFF#64)
  have ha0 : a0.toNat = a.toNat % 2 ^ 32 := hMask a
  have ha1 : a1.toNat = a.toNat / 2 ^ 32 := hShr a
  have hb0 : b0.toNat = b.toNat % 2 ^ 32 := hMask b
  have hb1 : b1.toNat = b.toNat / 2 ^ 32 := hShr b
  have ha0Lt : a.toNat % 2 ^ 32 < 2 ^ 32 := Nat.mod_lt _ (by decide)
  have ha1Lt : a.toNat / 2 ^ 32 < 2 ^ 32 := by omega
  have hb0Lt : b.toNat % 2 ^ 32 < 2 ^ 32 := Nat.mod_lt _ (by decide)
  have hb1Lt : b.toNat / 2 ^ 32 < 2 ^ 32 := by omega
  have mulLt : ∀ x y : Nat, x < 2 ^ 32 → y < 2 ^ 32 → x * y < 2 ^ 64 := fun x y hx hy => by
    have h1 := Nat.mul_le_mul (Nat.le_sub_one_of_lt hx) (Nat.le_sub_one_of_lt hy)
    have h2 : (2 ^ 32 - 1) * (2 ^ 32 - 1) < 2 ^ 64 := by decide
    omega
  have hp00 : p00.toNat = (a.toNat % 2 ^ 32) * (b.toNat % 2 ^ 32) := by
    dsimp only [p00]; rw [BitVec.toNat_mul, ha0, hb0, Nat.mod_eq_of_lt (mulLt _ _ ha0Lt hb0Lt)]
  have hp01 : p01.toNat = (a.toNat % 2 ^ 32) * (b.toNat / 2 ^ 32) := by
    dsimp only [p01]; rw [BitVec.toNat_mul, ha0, hb1, Nat.mod_eq_of_lt (mulLt _ _ ha0Lt hb1Lt)]
  have hp10 : p10.toNat = (a.toNat / 2 ^ 32) * (b.toNat % 2 ^ 32) := by
    dsimp only [p10]; rw [BitVec.toNat_mul, ha1, hb0, Nat.mod_eq_of_lt (mulLt _ _ ha1Lt hb0Lt)]
  have hp11 : p11.toNat = (a.toNat / 2 ^ 32) * (b.toNat / 2 ^ 32) := by
    dsimp only [p11]; rw [BitVec.toNat_mul, ha1, hb1, Nat.mod_eq_of_lt (mulLt _ _ ha1Lt hb1Lt)]
  let P00 := (a.toNat % 2 ^ 32) * (b.toNat % 2 ^ 32)
  let P01 := (a.toNat % 2 ^ 32) * (b.toNat / 2 ^ 32)
  let P10 := (a.toNat / 2 ^ 32) * (b.toNat % 2 ^ 32)
  let P11 := (a.toNat / 2 ^ 32) * (b.toNat / 2 ^ 32)
  have hP11Le : P11 ≤ (2 ^ 32 - 1) * (2 ^ 32 - 1) :=
    Nat.mul_le_mul (Nat.le_sub_one_of_lt ha1Lt) (Nat.le_sub_one_of_lt hb1Lt)
  have hP01Div : P01 / 2 ^ 32 ≤ 2 ^ 32 - 2 := by
    have h1 := Nat.mul_le_mul (Nat.le_sub_one_of_lt ha0Lt) (Nat.le_sub_one_of_lt hb1Lt); omega
  have hP10Div : P10 / 2 ^ 32 ≤ 2 ^ 32 - 2 := by
    have h1 := Nat.mul_le_mul (Nat.le_sub_one_of_lt ha1Lt) (Nat.le_sub_one_of_lt hb0Lt); omega
  have hP00Div : P00 / 2 ^ 32 ≤ 2 ^ 32 - 2 := by
    have h1 := Nat.mul_le_mul (Nat.le_sub_one_of_lt ha0Lt) (Nat.le_sub_one_of_lt hb0Lt); omega
  let M := P00 / 2 ^ 32 + P01 % 2 ^ 32 + P10 % 2 ^ 32
  have hMLt : M < 2 ^ 64 := by
    have := Nat.mod_lt P01 (by decide : 0 < 2 ^ 32)
    have := Nat.mod_lt P10 (by decide : 0 < 2 ^ 32)
    dsimp only [M]; omega
  have hMDiv : M / 2 ^ 32 ≤ 2 := by
    have := Nat.mod_lt P01 (by decide : 0 < 2 ^ 32)
    have := Nat.mod_lt P10 (by decide : 0 < 2 ^ 32)
    dsimp only [M]; omega
  have hMid : mid.toNat = M := by
    dsimp only [mid]
    rw [BitVec.toNat_add, BitVec.toNat_add, hShr, hMask, hMask, hp00, hp01, hp10]
    have h1 : P00 / 2 ^ 32 + P01 % 2 ^ 32 < 2 ^ 64 := by dsimp only [M] at hMLt; omega
    rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt hMLt]
  have hLo : ((p00 &&& 0xFFFFFFFF#64) ||| (mid <<< 32#64)).toNat =
      P00 % 2 ^ 32 + (M % 2 ^ 32) * 2 ^ 32 := by
    rw [BitVec.toNat_or, hMask, hp00, hShl, hMid]
    have hDisj : P00 % 2 ^ 32 < 2 ^ 32 := Nat.mod_lt _ (by decide)
    have h1 : (M % 2 ^ 32) * 2 ^ 32 = (M % 2 ^ 32) <<< 32 := (Nat.shiftLeft_eq _ 32).symm
    rw [h1, Nat.or_comm, ← Nat.shiftLeft_add_eq_or_of_lt hDisj, Nat.shiftLeft_eq, Nat.add_comm]
  have hHiSum : P11 + P01 / 2 ^ 32 + P10 / 2 ^ 32 + M / 2 ^ 32 < 2 ^ 64 := by
    have hbound : (2 ^ 32 - 1) * (2 ^ 32 - 1) + (2 ^ 32 - 2) + (2 ^ 32 - 2) + 2 < 2 ^ 64 := by
      decide
    omega
  have hHi : (p11 + (p01 >>> 32#64) + (p10 >>> 32#64) + (mid >>> 32#64)).toNat =
      P11 + P01 / 2 ^ 32 + P10 / 2 ^ 32 + M / 2 ^ 32 := by
    rw [BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_add,
      hp11, hShr, hp01, hShr, hp10, hShr, hMid]
    rw [Nat.mod_eq_of_lt (by omega : P11 + P01 / 2 ^ 32 < 2 ^ 64),
        Nat.mod_eq_of_lt (by omega : P11 + P01 / 2 ^ 32 + P10 / 2 ^ 32 < 2 ^ 64),
        Nat.mod_eq_of_lt hHiSum]
  change (p11 + (p01 >>> 32#64) + (p10 >>> 32#64) + (mid >>> 32#64)).toNat * 2 ^ 64 +
    ((p00 &&& 0xFFFFFFFF#64) ||| (mid <<< 32#64)).toNat = a.toNat * b.toNat
  rw [hHi, hLo]
  have haDecomp : a.toNat = a.toNat / 2 ^ 32 * 2 ^ 32 + a.toNat % 2 ^ 32 := by
    rw [Nat.mul_comm]; exact (Nat.div_add_mod a.toNat (2 ^ 32)).symm
  have hbDecomp : b.toNat = b.toNat / 2 ^ 32 * 2 ^ 32 + b.toNat % 2 ^ 32 := by
    rw [Nat.mul_comm]; exact (Nat.div_add_mod b.toNat (2 ^ 32)).symm
  have hP00Decomp : P00 = P00 / 2 ^ 32 * 2 ^ 32 + P00 % 2 ^ 32 := by
    rw [Nat.mul_comm]; exact (Nat.div_add_mod P00 (2 ^ 32)).symm
  have hP01Decomp : P01 = P01 / 2 ^ 32 * 2 ^ 32 + P01 % 2 ^ 32 := by
    rw [Nat.mul_comm]; exact (Nat.div_add_mod P01 (2 ^ 32)).symm
  have hP10Decomp : P10 = P10 / 2 ^ 32 * 2 ^ 32 + P10 % 2 ^ 32 := by
    rw [Nat.mul_comm]; exact (Nat.div_add_mod P10 (2 ^ 32)).symm
  have hMDecomp : M = M / 2 ^ 32 * 2 ^ 32 + M % 2 ^ 32 := by
    rw [Nat.mul_comm]; exact (Nat.div_add_mod M (2 ^ 32)).symm
  have hPow64 : (2 ^ 64 : Nat) = 2 ^ 32 * 2 ^ 32 := by decide
  calc (P11 + P01 / 2 ^ 32 + P10 / 2 ^ 32 + M / 2 ^ 32) * 2 ^ 64 +
        (P00 % 2 ^ 32 + (M % 2 ^ 32) * 2 ^ 32)
      = P11 * (2 ^ 32 * 2 ^ 32) + (P01 / 2 ^ 32 * 2 ^ 32) * 2 ^ 32 +
        (P10 / 2 ^ 32 * 2 ^ 32) * 2 ^ 32 + (M / 2 ^ 32 * 2 ^ 32 + M % 2 ^ 32) * 2 ^ 32 +
        P00 % 2 ^ 32 := by rw [hPow64]; grind
    _ = P11 * (2 ^ 32 * 2 ^ 32) + (P01 / 2 ^ 32 * 2 ^ 32 + P01 % 2 ^ 32) * 2 ^ 32 +
        (P10 / 2 ^ 32 * 2 ^ 32 + P10 % 2 ^ 32) * 2 ^ 32 +
        (P00 / 2 ^ 32 * 2 ^ 32 + P00 % 2 ^ 32) := by rw [← hMDecomp]; dsimp only [M]; grind
    _ = P11 * (2 ^ 32 * 2 ^ 32) + P01 * 2 ^ 32 + P10 * 2 ^ 32 + P00 := by
        rw [← hP01Decomp, ← hP10Decomp, ← hP00Decomp]
    _ = (a.toNat / 2 ^ 32 * 2 ^ 32 + a.toNat % 2 ^ 32) *
        (b.toNat / 2 ^ 32 * 2 ^ 32 + b.toNat % 2 ^ 32) := by
        dsimp only [P11, P01, P10, P00]; grind
    _ = a.toNat * b.toNat := by rw [← haDecomp, ← hbDecomp]

/-- Exact bounded product lemma `|a| <= A ∧ |b| <= B → |a * b| <= A * B`. -/
public theorem vkHlr_abs_mul_le {a b A B : Int}
    (ha : -A ≤ a ∧ a ≤ A) (hb : -B ≤ b ∧ b ≤ B) : -(A * B) ≤ a * b ∧ a * b ≤ A * B := by
  have hA : 0 ≤ A := by omega
  have hB : 0 ≤ B := by omega
  have h1 := Int.mul_nonneg (show 0 ≤ A - a by omega) (show 0 ≤ B - b by omega)
  have h2 := Int.mul_nonneg (show 0 ≤ A + a by omega) (show 0 ≤ B + b by omega)
  have h3 := Int.mul_nonneg (show 0 ≤ A - a by omega) (show 0 ≤ B + b by omega)
  have h4 := Int.mul_nonneg (show 0 ≤ A + a by omega) (show 0 ≤ B - b by omega)
  constructor <;> grind

/-- Exact `i64` range containment from symmetric bound `|v| <= A <= 2^62`. -/
public theorem vkHlr_inI64_of_bound {v A : Int} (h : -A ≤ v ∧ v ≤ A) (hA : A ≤ 2 ^ 62) :
    vkHlrInI64 v :=
  ⟨Int.le_trans (by decide : -(2 ^ 63 : Int) ≤ -(2 ^ 62 : Int))
     (Int.le_trans (Int.neg_le_neg hA) h.1),
   Int.lt_of_le_of_lt (Int.le_trans h.2 hA) (by decide : (2 ^ 62 : Int) < 2 ^ 63)⟩

/-- Exact `i64` bound on `vkHlrOrient2d` for coordinates `|.| <= 2^18`: `|orient2d| <= 2^39`. -/
public theorem vkHlr_orient2d_bound {ax ay bx by_ cx cy : Int}
    (hax : vkHlrInCoord ax) (hay : vkHlrInCoord ay)
    (hbx : vkHlrInCoord bx) (hby : vkHlrInCoord by_)
    (hcx : vkHlrInCoord cx) (hcy : vkHlrInCoord cy) :
    -(2 ^ 39 : Int) ≤ vkHlrOrient2d ax ay bx by_ cx cy ∧
    vkHlrOrient2d ax ay bx by_ cx cy ≤ 2 ^ 39 := by
  have h1 : -(2 ^ 19 : Int) ≤ bx - ax ∧ bx - ax ≤ 2 ^ 19 := by
    unfold vkHlrInCoord vkHlrCoordBound at hax hbx; omega
  have h2 : -(2 ^ 19 : Int) ≤ cy - ay ∧ cy - ay ≤ 2 ^ 19 := by
    unfold vkHlrInCoord vkHlrCoordBound at hay hcy; omega
  have h3 : -(2 ^ 19 : Int) ≤ by_ - ay ∧ by_ - ay ≤ 2 ^ 19 := by
    unfold vkHlrInCoord vkHlrCoordBound at hay hby; omega
  have h4 : -(2 ^ 19 : Int) ≤ cx - ax ∧ cx - ax ≤ 2 ^ 19 := by
    unfold vkHlrInCoord vkHlrCoordBound at hax hcx; omega
  have hm1 := vkHlr_abs_mul_le h1 h2
  have hm2 := vkHlr_abs_mul_le h3 h4
  unfold vkHlrOrient2d; omega

/-- Exact `i64` bound on depth excess `D0 = w0*(za-z0)+w1*(zb-z0)+w2*(zc-z0)` (`<= 3*2^58`). -/
public theorem vkHlr_depthExcess_bound {w0 w1 w2 za zb zc z0 : Int}
    (hw0 : -(2 ^ 39 : Int) ≤ w0 ∧ w0 ≤ 2 ^ 39)
    (hw1 : -(2 ^ 39 : Int) ≤ w1 ∧ w1 ≤ 2 ^ 39)
    (hw2 : -(2 ^ 39 : Int) ≤ w2 ∧ w2 ≤ 2 ^ 39)
    (hza : vkHlrInCoord za) (hzb : vkHlrInCoord zb)
    (hzc : vkHlrInCoord zc) (hz0 : vkHlrInCoord z0) :
    let d := w0 * (za - z0) + w1 * (zb - z0) + w2 * (zc - z0);
    -(3 * 2 ^ 58 : Int) ≤ d ∧ d ≤ 3 * 2 ^ 58 := by
  have hda : -(2 ^ 19 : Int) ≤ za - z0 ∧ za - z0 ≤ 2 ^ 19 := by
    unfold vkHlrInCoord vkHlrCoordBound at hza hz0; omega
  have hdb : -(2 ^ 19 : Int) ≤ zb - z0 ∧ zb - z0 ≤ 2 ^ 19 := by
    unfold vkHlrInCoord vkHlrCoordBound at hzb hz0; omega
  have hdc : -(2 ^ 19 : Int) ≤ zc - z0 ∧ zc - z0 ≤ 2 ^ 19 := by
    unfold vkHlrInCoord vkHlrCoordBound at hzc hz0; omega
  have m0 := vkHlr_abs_mul_le hw0 hda
  have m1 := vkHlr_abs_mul_le hw1 hdb
  have m2 := vkHlr_abs_mul_le hw2 hdc
  dsimp only; omega

/-- Exact `VkHlrSplitWf` guarantee for every crossing parameter emitted by `vkHlrSegCrossParam`. -/
public theorem vkHlr_segCrossParam_wf {e : VkHlrProjEdgeModel} {cu0 cv0 cu1 cv1 : Int}
    (he : VkHlrProjEdgeWf e)
    (hcu0 : vkHlrInCoord cu0) (hcv0 : vkHlrInCoord cv0)
    (hcu1 : vkHlrInCoord cu1) (hcv1 : vkHlrInCoord cv1)
    {sp : VkHlrSplitModel} (hEq : vkHlrSegCrossParam e cu0 cv0 cu1 cv1 = some sp) :
    VkHlrSplitWf sp ∧ 0 < sp.p ∧ sp.p < sp.q := by
  have hd1 := vkHlr_orient2d_bound hcu0 hcv0 hcu1 hcv1 he.1 he.2.1
  have hd2 := vkHlr_orient2d_bound hcu0 hcv0 hcu1 hcv1 he.2.2.2.1 he.2.2.2.2.1
  unfold vkHlrSegCrossParam at hEq
  dsimp only at hEq
  split at hEq
  · rename_i h1
    injection hEq with hSp; subst hSp; simp only [VkHlrSplitWf]
    refine ⟨⟨by omega, ?_, by omega⟩, by omega, by omega⟩
    have : (2 ^ 39 + 2 ^ 39 : Nat) ≤ vkHlrSplitMaxDen := by decide
    omega
  · split at hEq
    · rename_i _ h2
      injection hEq with hSp; subst hSp; simp only [VkHlrSplitWf]
      refine ⟨⟨by omega, ?_, by omega⟩, by omega, by omega⟩
      have : (2 ^ 39 + 2 ^ 39 : Nat) ≤ vkHlrSplitMaxDen := by decide
      omega
    · cases hEq

/-- Exact `i64` bound on projected point coordinates (`|u, v, depth| <= 3 * 2^37`). -/
public theorem vkHlr_projectPt_bound {cam : VkHlrCameraModel} {x y z : Int}
    (hCam : cam.Bounded) (hx : vkHlrInCoord x) (hy : vkHlrInCoord y) (hz : vkHlrInCoord z) :
    let pp := vkHlrProjectPt cam x y z
    (-(3 * 2 ^ 37 : Int) ≤ pp.u ∧ pp.u ≤ 3 * 2 ^ 37) ∧
    (-(3 * 2 ^ 37 : Int) ≤ pp.v ∧ pp.v ≤ 3 * 2 ^ 37) ∧
    (-(3 * 2 ^ 37 : Int) ≤ pp.depth ∧ pp.depth ≤ 3 * 2 ^ 37) := by
  rcases hCam with ⟨_, hox, hoy, hoz, hux, huy, huz, hvx, hvy, hvz, hdx, hdy, hdz⟩
  have hrx : -(2 ^ 19 : Int) ≤ x - cam.ox ∧ x - cam.ox ≤ 2 ^ 19 := by
    unfold vkHlrInCoord vkHlrCoordBound at hx hox; omega
  have hry : -(2 ^ 19 : Int) ≤ y - cam.oy ∧ y - cam.oy ≤ 2 ^ 19 := by
    unfold vkHlrInCoord vkHlrCoordBound at hy hoy; omega
  have hrz : -(2 ^ 19 : Int) ≤ z - cam.oz ∧ z - cam.oz ≤ 2 ^ 19 := by
    unfold vkHlrInCoord vkHlrCoordBound at hz hoz; omega
  have hU1 := vkHlr_abs_mul_le hux hrx; have hU2 := vkHlr_abs_mul_le huy hry
  have hU3 := vkHlr_abs_mul_le huz hrz
  have hV1 := vkHlr_abs_mul_le hvx hrx; have hV2 := vkHlr_abs_mul_le hvy hry
  have hV3 := vkHlr_abs_mul_le hvz hrz
  have hD1 := vkHlr_abs_mul_le hdx hrx; have hD2 := vkHlr_abs_mul_le hdy hry
  have hD3 := vkHlr_abs_mul_le hdz hrz
  dsimp only [vkHlrProjectPt]; unfold vkHlrCoordBound at *
  exact ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩

/-- Camera `dx, dy, dz` are automatically bounded by `s` whenever `VkHlrCameraOk cam`. -/
public theorem vkHlr_camera_viewDir_le_scale {cam : VkHlrCameraModel} (hCam : VkHlrCameraOk cam) :
    (-cam.s ≤ cam.dx ∧ cam.dx ≤ cam.s) ∧
    (-cam.s ≤ cam.dy ∧ cam.dy ≤ cam.s) ∧
    (-cam.s ≤ cam.dz ∧ cam.dz ≤ cam.s) := by
  rcases hCam with ⟨hCamB, _, _, hdd, _, _, _, _⟩
  have hs := hCamB.1.1
  have hsq : ∀ v : Int, v * v ≤ cam.s * cam.s → -cam.s ≤ v ∧ v ≤ cam.s := fun v hv => by
    constructor
    · exact Classical.byContradiction fun hlt => by
        have h1 : cam.s < -v := by omega
        have h2 : cam.s * cam.s < (-v) * (-v) := by
          have hm1 := Int.mul_lt_mul_of_pos_left h1 (by omega : 0 < cam.s)
          have hm2 := Int.mul_lt_mul_of_pos_right h1 (by omega : 0 < -v)
          exact Int.lt_trans hm1 hm2
        have : (-v) * (-v) = v * v := by grind
        omega
    · exact Classical.byContradiction fun hlt => by
        have h1 : cam.s < v := by omega
        have h2 : cam.s * cam.s < v * v := by
          have hm1 := Int.mul_lt_mul_of_pos_left h1 (by omega : 0 < cam.s)
          have hm2 := Int.mul_lt_mul_of_pos_right h1 (by omega : 0 < v)
          exact Int.lt_trans hm1 hm2
        omega
  have hnn : ∀ v : Int, 0 ≤ v * v := fun v => by
    rcases Int.le_total 0 v with h | h
    · exact Int.mul_nonneg h h
    · have := Int.mul_nonneg (Int.neg_nonneg_of_nonpos h) (Int.neg_nonneg_of_nonpos h); grind
  have hx := hnn cam.dx; have hy := hnn cam.dy; have hz := hnn cam.dz
  exact ⟨hsq cam.dx (by omega), hsq cam.dy (by omega), hsq cam.dz (by omega)⟩

/-! ## 6. `<= std3` Compile-Time Axiom Guards (100% of Public Declarations) -/

#assert_std3 vkHlr_camera_ortho_sound
#assert_std3 vkHlr_camera_cross_uv
#assert_std3 vkHlr_projectTri_area2_eq_normal_dot
#assert_std3 vkHlr_cyl_silh_exact_grazing
#assert_std3 vkHlr_sphere_silh_exact_grazing
#assert_std3 vkHlr_cone_silh_disc_sound
#assert_std3 vkHlr_ray_hits_tri_front_sound
#assert_std3 vkHlr_ray_hits_tri_occludes_set3
#assert_std3 vkHlr_ray_hits_tri_front_complete
#assert_std3 vkHlr_visible_no_front_occluder
#assert_std3 vkHlr_visible_implies_hlrVisible2D
#assert_std3 vkHlr_splitLt_iff_creal
#assert_std3 vkHlr_split_order_monotone
#assert_std3 vkHlr_interiorWitness_strict_between
#assert_std3 vkHlr_splitsCoverUnit_of_ratEquiv
#assert_std3 vkHlr_mul128_split
#assert_std3 vkHlr_abs_mul_le
#assert_std3 vkHlr_inI64_of_bound
#assert_std3 vkHlr_orient2d_bound
#assert_std3 vkHlr_depthExcess_bound
#assert_std3 vkHlr_segCrossParam_wf
#assert_std3 vkHlr_projectPt_bound
#assert_std3 vkHlr_camera_viewDir_le_scale

end LeanQbe.T.Examples.BRep.Proofs
