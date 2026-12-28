/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Flint.Ref.Real
public import LeanQbe.T.Examples.BRep.Ref.Set3
public import LeanQbe.T.Examples.BRep.Ref.HelixSweep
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
# Exact `CReal³` Mathematical Soundness Proofs for `NativeBRepHelixSweep`
  (`BRep/Proofs/HelixSweepMath.lean`)

Zero-Mathlib (`<= std3`, `0 sorry`, `0 maxHeartbeats`, `0 maxRecDepth`, `0` ISA imports,
`100%` `#assert_std3`) pure geometric theorems backing all `5` verified helical & twist sweep
exports:
1. **`hxs_quarter_arc_on_cylinder_and_mono`**: Every point `C(t)` (`t ∈ [0, 1]`) on
   `hxsGenQuarterArc s q` lies **identically on the cylinder of radius `R`**
   (`hxsDistAxisSq s.frame (C t) = R²`), advances strictly monotonically in `z` (`z(t1) < z(t2)`
   for `t1 < t2`), lies inside its exact convex-hull 3D AABB, AND joins consecutively with exact
   `C⁰` & `C¹` continuity (`C_q(1) = C_{q+1}(0)` and `C_q'(1) = C_{q+1}'(0)`)!
2. **`hxs_thread_patch_disjoint_turns`**: Every point `S(u, v)` (`u, v ∈ [0, 1]`) on
   `hxsSweepThreadPatch s q prof` satisfies exact radial distance `r(v)²`, exact axial advance
   `z_prof(v) + (q + u) · P/4`, strict turn-to-turn axial separation under `profile_z_height < P`
   (zero self-intersection between thread turns / coil-spring windings in `CReal³`!), exact `C⁰`
   seam matching between `q` and `q + 1`, exact `HxsPatchAabbValid`, and convex-hull AABB enclosure!
3. **`hxs_twist_extrude_preserves_radius_and_caps`**: Every point `S(u, v)` (`u, v ∈ [0, 1]`) on
   `hxsTwistExtrudePatch t g` preserves exact radial distance `dist_axis(S(u, v))² = r_orig(v)²`,
   interpolates the exact bottom (`z = z_base`) and `SO(2)`-rotated top (`z = z_base + H`)
   profiles, advances strictly monotonically in `z`, matches adjacent profile segments watertightly,
   and lies inside its certified convex-hull 3D AABB!
4. **`hxs_multi_turn_seams_watertight`**: Any patch array certified by `HxsAssemblyValid` has
   exact `C⁰` seam continuity `S_q(1, v) = S_{q+1}(0, v)` for all `v ∈ [0, 1]`, strict axial
   monotonicity, strict turn-to-turn gap `z_max(q) < z_min(q + 4)`, and exact global 3D AABB
   enclosure across all `n_patches` patches!
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.BRep.Proofs

open LeanQbe.T.Examples.Flint.Ref
open LeanQbe.T.Examples.Flint.Proofs
open LeanQbe.T.Examples.BRep.Ref

/-! ## 0. Private `noncomputable` `Lean.Grind.Field CReal` & Order Helpers -/

private noncomputable def hxsPowNC (x : CReal) : Nat → CReal
  | 0 => (1 : CReal)
  | n + 1 => x * hxsPowNC x n

private noncomputable def hxsZPowNC (x : CReal) : Int → CReal
  | .ofNat n => hxsPowNC x n
  | .negSucc n => (hxsPowNC x (n + 1))⁻¹

private theorem hxs_ofRat_lt_iff (p q : Rat) : CReal.ofRat p < CReal.ofRat q ↔ p < q := by
  constructor
  · rintro ⟨hle, hne⟩
    have hpq : p ≤ q := (CReal.ofRat_le_iff p q).mp hle
    exact Rat.not_le.mp fun hqp => hne (congrArg CReal.ofRat (Rat.le_antisymm hpq hqp))
  · intro hlt
    exact ⟨(CReal.ofRat_le_iff p q).mpr (Rat.le_of_lt hlt),
      fun heq => Rat.ne_of_lt hlt (CReal.ofRat_inj.mp heq)⟩

private theorem hxs_inv_one : (1 : CReal)⁻¹ = (1 : CReal) := by
  have h := CReal.mul_inv_cancel (x := (1 : CReal)) CReal.one_ne_zero
  rwa [CReal.one_mul] at h

private theorem hxs_inv_inv (a : CReal) : (a⁻¹)⁻¹ = a := by
  by_cases ha : a = 0
  · subst ha; rw [CReal.inv_zero, CReal.inv_zero]
  · have hne : a⁻¹ ≠ 0 := fun h0 => by
      have h1 := CReal.mul_inv_cancel ha; rw [h0, CReal.mul_zero] at h1
      exact CReal.one_ne_zero h1.symm
    have h1 : a⁻¹ * (a⁻¹)⁻¹ = 1 := CReal.mul_inv_cancel hne
    have h2 : a * (a⁻¹ * (a⁻¹)⁻¹) = a * 1 := congrArg (a * ·) h1
    rw [← CReal.mul_assoc, CReal.mul_inv_cancel ha, CReal.one_mul, CReal.mul_one] at h2
    exact h2

private theorem hxs_zpow_neg (a : CReal) (n : Int) :
    hxsZPowNC a (-n) = (hxsZPowNC a n)⁻¹ := by
  cases n with
  | ofNat k => cases k with | zero => exact hxs_inv_one.symm | succ _ => rfl
  | negSucc j => exact (hxs_inv_inv (hxsPowNC a (j + 1))).symm

private noncomputable local instance : Pow CReal Nat := ⟨hxsPowNC⟩
private noncomputable local instance : Pow CReal Int := ⟨hxsZPowNC⟩

private noncomputable local instance : Lean.Grind.Field CReal where
  nsmul := ⟨fun (n : Nat) (a : CReal) => (n : CReal) * a⟩
  zsmul := ⟨fun (i : Int) (a : CReal) => (i : CReal) * a⟩
  add_assoc := CReal.add_assoc; add_comm := CReal.add_comm; add_zero := CReal.add_zero
  neg_add_cancel := CReal.neg_add_cancel; sub_eq_add_neg := CReal.sub_eq_add_neg
  mul_assoc := CReal.mul_assoc; mul_comm := CReal.mul_comm; mul_one := CReal.mul_one
  one_mul := CReal.one_mul; left_distrib := CReal.mul_add; right_distrib := CReal.add_mul
  zero_mul := CReal.zero_mul; mul_zero := CReal.mul_zero; pow_zero _ := rfl
  pow_succ a n := CReal.mul_comm a (hxsPowNC a n)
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
  zpow_succ a n := by rw [← Int.natCast_add_one]; exact CReal.mul_comm a (hxsPowNC a n)
  zpow_neg := hxs_zpow_neg

private local instance : Lean.Grind.IsCharP CReal 0 :=
  Lean.Grind.IsCharP.mk' 0 CReal fun x => by
    change CReal.ofRat (x : Rat) = CReal.ofRat 0 ↔ x % 0 = 0
    rw [CReal.ofRat_inj, Nat.mod_zero]
    refine ⟨fun h => Classical.byContradiction fun hne => ?_, fun h => by subst h; rfl⟩
    have hpos : (0 : Rat) < (x : Rat) := Rat.natCast_pos.mpr (Nat.pos_of_ne_zero hne)
    rw [h] at hpos; exact absurd hpos (by decide)

private local instance : Lean.Grind.NoNatZeroDivisors CReal :=
  Lean.Grind.Field.noNatZeroDivisors.ofIsCharPZero

private theorem hxs_ofInt_add (a b : Int) :
    hxsOfInt (a + b) = hxsOfInt a + hxsOfInt b := by
  unfold hxsOfInt; rw [Rat.intCast_add, CReal.ofRat_add]

private theorem hxs_ofInt_sub (a b : Int) :
    hxsOfInt (a - b) = hxsOfInt a - hxsOfInt b := by
  unfold hxsOfInt; rw [Rat.intCast_sub, CReal.ofRat_sub]

private theorem hxs_ofInt_mul (a b : Int) :
    hxsOfInt (a * b) = hxsOfInt a * hxsOfInt b := by
  unfold hxsOfInt; rw [Rat.intCast_mul, CReal.ofRat_mul]

private theorem hxs_ofInt_neg (a : Int) :
    hxsOfInt (-a) = -hxsOfInt a := by
  unfold hxsOfInt; rw [Rat.intCast_neg, CReal.ofRat_neg]

private theorem hxs_ofInt_0 : hxsOfInt 0 = (0 : CReal) := rfl
private theorem hxs_ofInt_1 : hxsOfInt 1 = (1 : CReal) := rfl
private theorem hxs_ofInt_2 : hxsOfInt 2 = (2 : CReal) := rfl
private theorem hxs_ofInt_3 : hxsOfInt 3 = (3 : CReal) := rfl
private theorem hxs_ofInt_4 : hxsOfInt 4 = (4 : CReal) := rfl
private theorem hxs_ofInt_6 : hxsOfInt 6 = (6 : CReal) := rfl

private theorem hxs_ofInt_le {a b : Int} (h : a ≤ b) : hxsOfInt a ≤ hxsOfInt b :=
  (CReal.ofRat_le_iff (a : Rat) (b : Rat)).mpr (Rat.intCast_le_intCast.mpr h)

private theorem hxs_ofInt_lt {a b : Int} (h : a < b) : hxsOfInt a < hxsOfInt b :=
  (hxs_ofRat_lt_iff (a : Rat) (b : Rat)).mpr (Rat.intCast_lt_intCast.mpr h)

private theorem hxs_ofInt_pos {a : Int} (h : 0 < a) : (0 : CReal) < hxsOfInt a :=
  hxs_ofInt_lt h

private theorem hxs_ofInt_ne_zero {a : Int} (h : a ≠ 0) : hxsOfInt a ≠ 0 :=
  fun heq => h (Rat.intCast_inj.mp (CReal.ofRat_inj.mp heq))

private theorem hxs_div_eq_of_mul_eq {num den rhs : CReal} (hd : den ≠ 0) (h : num = rhs * den) :
    num / den = rhs := by
  rw [h, CReal.div_eq_mul_inv, CReal.mul_assoc, CReal.mul_inv_cancel hd, CReal.mul_one]

private theorem hxs_c_add_le {a b c d : CReal} (h1 : a ≤ b) (h2 : c ≤ d) : a + c ≤ b + d :=
  CReal.le_trans (CReal.add_le_add_right c h1) (CReal.add_le_add_left b h2)

private theorem hxs_c_sub_nonneg {a b : CReal} (h : a ≤ b) : (0 : CReal) ≤ b - a := by
  have h1 := CReal.add_le_add_right (-a) h
  rwa [CReal.add_neg_cancel, ← CReal.sub_eq_add_neg] at h1

private theorem hxs_c_sub_pos {a b : CReal} (h : a < b) : (0 : CReal) < b - a :=
  ⟨hxs_c_sub_nonneg h.1, fun heq => h.2 (by grind)⟩

private theorem hxs_c_lt_of_sub_pos {a b : CReal} (h : (0 : CReal) < b - a) : a < b := by
  refine ⟨?_, fun heq => h.2 (by grind)⟩
  have h1 := CReal.add_le_add_right a h.1
  rwa [CReal.zero_add, CReal.sub_eq_add_neg, CReal.add_assoc, CReal.neg_add_cancel,
    CReal.add_zero] at h1

private theorem hxs_c_le_of_sub_nonneg {a b : CReal} (h : (0 : CReal) ≤ b - a) : a ≤ b := by
  have h1 := CReal.add_le_add_right a h
  rwa [CReal.zero_add, CReal.sub_eq_add_neg, CReal.add_assoc, CReal.neg_add_cancel,
    CReal.add_zero] at h1

private theorem hxs_c_mul_nonneg {a b : CReal} (ha : (0 : CReal) ≤ a) (hb : (0 : CReal) ≤ b) :
    (0 : CReal) ≤ a * b := by
  simpa [CReal.zero_mul] using CReal.mul_le_mul_of_nonneg_right ha hb

private theorem hxs_c_mul_pos {a b : CReal} (ha : (0 : CReal) < a) (hb : (0 : CReal) < b) :
    (0 : CReal) < a * b := by
  refine ⟨hxs_c_mul_nonneg ha.1 hb.1, fun h => ?_⟩
  rcases CReal.mul_eq_zero_iff.mp h.symm with h0 | h0
  · exact ha.2 h0.symm
  · exact hb.2 h0.symm

private theorem hxs_c_inv_pos {a : CReal} (ha : (0 : CReal) < a) : (0 : CReal) < a⁻¹ := by
  have h1 : a * a⁻¹ = 1 := CReal.mul_inv_cancel ha.2.symm
  have h01 : (0 : CReal) < (1 : CReal) := (hxs_ofRat_lt_iff 0 1).mpr (by decide)
  rcases CReal.le_total 0 a⁻¹ with hnn | hnp
  · exact ⟨hnn, fun h0 => by rw [← h0, CReal.mul_zero] at h1; exact CReal.one_ne_zero h1.symm⟩
  · exfalso
    have hm := CReal.mul_le_mul_of_nonneg_left hnp ha.1
    rw [h1, CReal.mul_zero] at hm
    exact h01.2 (CReal.le_antisymm h01.1 hm)

private theorem hxs_c_div_pos {a b : CReal} (ha : (0 : CReal) < a) (hb : (0 : CReal) < b) :
    (0 : CReal) < a / b := by
  rw [CReal.div_eq_mul_inv]; exact hxs_c_mul_pos ha (hxs_c_inv_pos hb)

private theorem hxs_c_sq_nonneg (x : CReal) : (0 : CReal) ≤ x * x := by
  rcases CReal.le_total 0 x with hnn | hnp
  · exact hxs_c_mul_nonneg hnn hnn
  · have hnx : (0 : CReal) ≤ -x := by
      have h1 := CReal.add_le_add_right (-x) hnp
      rwa [CReal.zero_add, CReal.add_neg_cancel] at h1
    have hm := hxs_c_mul_nonneg hnx hnx
    have heq : (-x) * (-x) = x * x := by grind
    rwa [heq] at hm

private theorem hxs_c_pos_add_nonneg {a b : CReal} (ha : (0 : CReal) < a) (hb : (0 : CReal) ≤ b) :
    (0 : CReal) < a + b := by
  refine ⟨CReal.add_nonneg ha.1 hb, fun h0 => ha.2 (CReal.le_antisymm ha.1 ?_)⟩
  have h1 := CReal.add_le_add_left a hb
  rw [CReal.add_zero, ← h0] at h1; exact h1

private theorem hxs_c_lt_of_lt_le {a b c : CReal} (h1 : a < b) (h2 : b ≤ c) : a < c :=
  ⟨CReal.le_trans h1.1 h2, fun heq => h1.2 (CReal.le_antisymm h1.1 (heq ▸ h2))⟩

private theorem hxs_c_div_le_div {lo hi s num den : CReal}
    (hs : (0 : CReal) < s) (hden : (0 : CReal) < den)
    (hlo : lo * den ≤ num * s) (hhi : num * s ≤ hi * den) :
    lo / s ≤ num / den ∧ num / den ≤ hi / s := by
  have hsNe : s ≠ 0 := hs.2.symm
  have hdNe : den ≠ 0 := hden.2.symm
  have hsdPos : (0 : CReal) < s * den := hxs_c_mul_pos hs hden
  have hinv := hxs_c_inv_pos hsdPos
  constructor
  · apply hxs_c_le_of_sub_nonneg
    have hdiff : num / den - lo / s = (num * s - lo * den) * (s * den)⁻¹ := by grind
    rw [hdiff]; exact hxs_c_mul_nonneg (hxs_c_sub_nonneg hlo) hinv.1
  · apply hxs_c_le_of_sub_nonneg
    have hdiff : hi / s - num / den = (hi * den - num * s) * (s * den)⁻¹ := by grind
    rw [hdiff]; exact hxs_c_mul_nonneg (hxs_c_sub_nonneg hhi) hinv.1

private theorem hxs_int_mul_nonneg_bd {x y lx ux ly uy : Int}
    (hx1 : lx ≤ x) (hx2 : x ≤ ux) (hlx : 0 ≤ lx)
    (hy1 : ly ≤ y) (hy2 : y ≤ uy) (hly : 0 ≤ ly) :
    lx * ly ≤ x * y ∧ x * y ≤ ux * uy :=
  ⟨Int.le_trans (Int.mul_le_mul_of_nonneg_right hx1 hly)
      (Int.mul_le_mul_of_nonneg_left hy1 (Int.le_trans hlx hx1)),
   Int.le_trans (Int.mul_le_mul_of_nonneg_right hx2 (Int.le_trans hly hy1))
      (Int.mul_le_mul_of_nonneg_left hy2 (Int.le_trans hlx (Int.le_trans hx1 hx2)))⟩

private theorem hxs_int_mul_symm_bd {x y bx by_ : Int}
    (hx1 : -bx ≤ x) (hx2 : x ≤ bx) (_hbx : 0 ≤ bx)
    (hy1 : -by_ ≤ y) (hy2 : y ≤ by_) (hby : 0 ≤ by_) :
    -(bx * by_) ≤ x * y ∧ x * y ≤ bx * by_ := by
  rcases Int.le_total 0 x with hxnn | hxnp
  · have h1 := Int.mul_le_mul_of_nonneg_left hy1 hxnn
    have h2 := Int.mul_le_mul_of_nonneg_left hy2 hxnn
    have h3 : -(bx * by_) ≤ x * -by_ := by
      have hle := Int.mul_le_mul_of_nonneg_right hx2 hby
      rw [Int.mul_neg]; omega
    have h4 : x * by_ ≤ bx * by_ := Int.mul_le_mul_of_nonneg_right hx2 hby
    exact ⟨Int.le_trans h3 h1, Int.le_trans h2 h4⟩
  · have hnx : 0 ≤ -x := by omega
    have hnxu : -x ≤ bx := by omega
    have h1 := Int.mul_le_mul_of_nonneg_left hy1 hnx
    have h2 := Int.mul_le_mul_of_nonneg_left hy2 hnx
    have h3 := Int.mul_le_mul_of_nonneg_right hnxu hby
    have hneg1 : (-x) * (-by_) = x * by_ := Int.neg_mul_neg x by_
    have hneg2 : (-x) * by_ = -(x * by_) := Int.neg_mul x by_
    have hneg3 : (-x) * y = -(x * y) := Int.neg_mul x y
    rw [hneg1, hneg3] at h1
    rw [hneg2, hneg3] at h2
    exact ⟨by omega, by omega⟩

private theorem hxs_int_mul_pos {a b : Int} (ha : 0 < a) (hb : 0 < b) : 0 < a * b :=
  Int.mul_pos ha hb

/-! ## 1. Orthonormal Frame & Bernstein Basis Lemmas -/

private theorem hxs_frame_proj_core (ox oy oz ux uy uz vx vy vz wx wy wz s u v w ax ay az
    ru rv rw : CReal) (hsNe : s ≠ 0)
    (h1 : ux * ax + uy * ay + uz * az = ru)
    (h2 : vx * ax + vy * ay + vz * az = rv)
    (h3 : wx * ax + wy * ay + wz * az = rw) :
    (((ox + (u * ux + v * vx + w * wx) / s - ox) * ax +
      (oy + (u * uy + v * vy + w * wy) / s - oy) * ay +
      (oz + (u * uz + v * vz + w * wz) / s - oz) * az) / s) =
    (u * ru + v * rv + w * rw) / (s * s) := by
  have hs2Ne : s * s ≠ 0 := by grind
  apply hxs_div_eq_of_mul_eq hsNe
  have hsub : ∀ o d : CReal, o + d - o = d := fun o d => by grind
  rw [hsub, hsub, hsub]
  have hclear : ∀ a b c : CReal,
      (a / s) * ax + (b / s) * ay + (c / s) * az = (a * ax + b * ay + c * az) / s :=
    fun a b c => by grind
  rw [hclear]
  have hnum : (u * ux + v * vx + w * wx) * ax + (u * uy + v * vy + w * wy) * ay +
      (u * uz + v * vz + w * wz) * az = u * ru + v * rv + w * rw := by
    rw [← h1, ← h2, ← h3]; grind
  rw [hnum]; grind

private theorem hxs_frame_proj_world {f : HxsFrameModel} (hf : HxsFrameValid f) (u v w : CReal) :
    hxsLocalU f (hxsWorldPt f u v w) = u ∧
    hxsLocalV f (hxsWorldPt f u v w) = v ∧
    hxsAxialCoord f (hxsWorldPt f u v w) = w ∧
    hxsDistAxisSq f (hxsWorldPt f u v w) = u * u + v * v := by
  rcases hf with ⟨hs1, _, _, _, _, _, _, _, _, _, _, _, _, _, huu, hvv, hww, huv, hvw, hwu, _⟩
  have hsNe : hxsOfInt f.frameScale ≠ 0 := hxs_ofInt_ne_zero (by omega)
  have huuR : hxsOfInt f.ux * hxsOfInt f.ux + hxsOfInt f.uy * hxsOfInt f.uy +
      hxsOfInt f.uz * hxsOfInt f.uz = hxsOfInt f.frameScale * hxsOfInt f.frameScale := by
    have := congrArg hxsOfInt huu; simpa only [hxs_ofInt_add, hxs_ofInt_mul] using this
  have hvvR : hxsOfInt f.vx * hxsOfInt f.vx + hxsOfInt f.vy * hxsOfInt f.vy +
      hxsOfInt f.vz * hxsOfInt f.vz = hxsOfInt f.frameScale * hxsOfInt f.frameScale := by
    have := congrArg hxsOfInt hvv; simpa only [hxs_ofInt_add, hxs_ofInt_mul] using this
  have hwwR : hxsOfInt f.wx * hxsOfInt f.wx + hxsOfInt f.wy * hxsOfInt f.wy +
      hxsOfInt f.wz * hxsOfInt f.wz = hxsOfInt f.frameScale * hxsOfInt f.frameScale := by
    have := congrArg hxsOfInt hww; simpa only [hxs_ofInt_add, hxs_ofInt_mul] using this
  have huvR : hxsOfInt f.ux * hxsOfInt f.vx + hxsOfInt f.uy * hxsOfInt f.vy +
      hxsOfInt f.uz * hxsOfInt f.vz = 0 := by
    have := congrArg hxsOfInt huv; simpa only [hxs_ofInt_add, hxs_ofInt_mul, hxs_ofInt_0] using this
  have hvuR : hxsOfInt f.vx * hxsOfInt f.ux + hxsOfInt f.vy * hxsOfInt f.uy +
      hxsOfInt f.vz * hxsOfInt f.uz = 0 := by
    rw [CReal.mul_comm (hxsOfInt f.vx), CReal.mul_comm (hxsOfInt f.vy),
      CReal.mul_comm (hxsOfInt f.vz)]; exact huvR
  have hvwR : hxsOfInt f.vx * hxsOfInt f.wx + hxsOfInt f.vy * hxsOfInt f.wy +
      hxsOfInt f.vz * hxsOfInt f.wz = 0 := by
    have := congrArg hxsOfInt hvw; simpa only [hxs_ofInt_add, hxs_ofInt_mul, hxs_ofInt_0] using this
  have hwvR : hxsOfInt f.wx * hxsOfInt f.vx + hxsOfInt f.wy * hxsOfInt f.vy +
      hxsOfInt f.wz * hxsOfInt f.vz = 0 := by
    rw [CReal.mul_comm (hxsOfInt f.wx), CReal.mul_comm (hxsOfInt f.wy),
      CReal.mul_comm (hxsOfInt f.wz)]; exact hvwR
  have hwuR : hxsOfInt f.wx * hxsOfInt f.ux + hxsOfInt f.wy * hxsOfInt f.uy +
      hxsOfInt f.wz * hxsOfInt f.uz = 0 := by
    have := congrArg hxsOfInt hwu; simpa only [hxs_ofInt_add, hxs_ofInt_mul, hxs_ofInt_0] using this
  have huwR : hxsOfInt f.ux * hxsOfInt f.wx + hxsOfInt f.uy * hxsOfInt f.wy +
      hxsOfInt f.uz * hxsOfInt f.wz = 0 := by
    rw [CReal.mul_comm (hxsOfInt f.ux), CReal.mul_comm (hxsOfInt f.uy),
      CReal.mul_comm (hxsOfInt f.uz)]; exact hwuR
  have hCancel : ∀ x : CReal, (x * (hxsOfInt f.frameScale * hxsOfInt f.frameScale)) /
      (hxsOfInt f.frameScale * hxsOfInt f.frameScale) = x := fun x =>
    hxs_div_eq_of_mul_eq (fun h => by
      rcases CReal.mul_eq_zero_iff.mp h with h0 | h0 <;> exact hsNe h0) rfl
  have hU : hxsLocalU f (hxsWorldPt f u v w) = u := by
    unfold hxsLocalU hxsWorldPt
    rw [hxs_frame_proj_core _ _ _ _ _ _ _ _ _ _ _ _ _ u v w _ _ _ _ 0 0 hsNe huuR hvuR hwuR,
      CReal.mul_zero, CReal.mul_zero, CReal.add_zero, CReal.add_zero]
    exact hCancel u
  have hV : hxsLocalV f (hxsWorldPt f u v w) = v := by
    unfold hxsLocalV hxsWorldPt
    rw [hxs_frame_proj_core _ _ _ _ _ _ _ _ _ _ _ _ _ u v w _ _ _ 0 _ 0 hsNe huvR hvvR hwvR,
      CReal.mul_zero, CReal.zero_add, CReal.mul_zero, CReal.add_zero]
    exact hCancel v
  have hW : hxsAxialCoord f (hxsWorldPt f u v w) = w := by
    unfold hxsAxialCoord hxsWorldPt
    rw [hxs_frame_proj_core _ _ _ _ _ _ _ _ _ _ _ _ _ u v w _ _ _ 0 0 _ hsNe huwR hvwR hwwR,
      CReal.mul_zero, CReal.mul_zero, CReal.zero_add, CReal.zero_add]
    exact hCancel w
  refine ⟨hU, hV, hW, ?_⟩
  unfold hxsDistAxisSq; rw [hU, hV]

private theorem hxs_bern1_nonneg {t : CReal} (ht : hxsUnit01 t) (i : Nat) :
    (0 : CReal) ≤ hxsBern1 i t := by
  cases i with
  | zero => exact hxs_c_sub_nonneg ht.2
  | succ _ => exact ht.1

private theorem hxs_bern2_nonneg {t : CReal} (ht : hxsUnit01 t) (i : Nat) :
    (0 : CReal) ≤ hxsBern2 i t := by
  have h1t : (0 : CReal) ≤ 1 - t := hxs_c_sub_nonneg ht.2
  have h2 : (0 : CReal) ≤ (2 : CReal) := (hxs_ofInt_pos (by decide : (0 : Int) < 2)).1
  cases i with
  | zero => exact hxs_c_mul_nonneg h1t h1t
  | succ j =>
    cases j with
    | zero => exact hxs_c_mul_nonneg (hxs_c_mul_nonneg h2 ht.1) h1t
    | succ _ => exact hxs_c_mul_nonneg ht.1 ht.1

private theorem hxs_bern3_nonneg {t : CReal} (ht : hxsUnit01 t) (i : Nat) :
    (0 : CReal) ≤ hxsBern3 i t := by
  have h1t : (0 : CReal) ≤ 1 - t := hxs_c_sub_nonneg ht.2
  have h3 : (0 : CReal) ≤ (3 : CReal) := (hxs_ofInt_pos (by decide : (0 : Int) < 3)).1
  cases i with
  | zero => exact hxs_c_mul_nonneg (hxs_c_mul_nonneg h1t h1t) h1t
  | succ j =>
    cases j with
    | zero => exact hxs_c_mul_nonneg (hxs_c_mul_nonneg (hxs_c_mul_nonneg h3 ht.1) h1t) h1t
    | succ k =>
      cases k with
      | zero => exact hxs_c_mul_nonneg (hxs_c_mul_nonneg (hxs_c_mul_nonneg h3 ht.1) ht.1) h1t
      | succ _ => exact hxs_c_mul_nonneg (hxs_c_mul_nonneg ht.1 ht.1) ht.1

private theorem hxs_bern2_sum (t : CReal) :
    hxsBern2 0 t + hxsBern2 1 t + hxsBern2 2 t = 1 := by
  unfold hxsBern2; grind

private theorem hxs_bern3_sum (t : CReal) :
    hxsBern3 0 t + hxsBern3 1 t + hxsBern3 2 t + hxsBern3 3 t = 1 := by
  unfold hxsBern3; grind

/-! ## 2. Exact Cubic Helical Basis Polynomial Identities -/

private noncomputable def hxsBasisW (q : Nat) (t : CReal) : CReal :=
  hxsBern3 0 t * hxsOfInt (hxsCubicBasis q 0).1 +
  hxsBern3 1 t * hxsOfInt (hxsCubicBasis q 1).1 +
  hxsBern3 2 t * hxsOfInt (hxsCubicBasis q 2).1 +
  hxsBern3 3 t * hxsOfInt (hxsCubicBasis q 3).1

private noncomputable def hxsBasisX (q : Nat) (t : CReal) : CReal :=
  hxsBern3 0 t * hxsOfInt (hxsCubicBasis q 0).2.1 +
  hxsBern3 1 t * hxsOfInt (hxsCubicBasis q 1).2.1 +
  hxsBern3 2 t * hxsOfInt (hxsCubicBasis q 2).2.1 +
  hxsBern3 3 t * hxsOfInt (hxsCubicBasis q 3).2.1

private noncomputable def hxsBasisY (q : Nat) (t : CReal) : CReal :=
  hxsBern3 0 t * hxsOfInt (hxsCubicBasis q 0).2.2.1 +
  hxsBern3 1 t * hxsOfInt (hxsCubicBasis q 1).2.2.1 +
  hxsBern3 2 t * hxsOfInt (hxsCubicBasis q 2).2.2.1 +
  hxsBern3 3 t * hxsOfInt (hxsCubicBasis q 3).2.2.1

private noncomputable def hxsBasisT (q : Nat) (t : CReal) : CReal :=
  hxsBern3 0 t * hxsOfInt (hxsCubicBasis q 0).2.2.2 +
  hxsBern3 1 t * hxsOfInt (hxsCubicBasis q 1).2.2.2 +
  hxsBern3 2 t * hxsOfInt (hxsCubicBasis q 2).2.2.2 +
  hxsBern3 3 t * hxsOfInt (hxsCubicBasis q 3).2.2.2

private theorem hxs_cubic_basis_identities (q : Nat) (t : CReal) :
    (0 : CReal) < hxsBasisW q t ∧
    hxsBasisX q t * hxsBasisX q t + hxsBasisY q t * hxsBasisY q t =
      hxsBasisW q t * hxsBasisW q t ∧
    hxsBasisT q t = t * hxsBasisW q t := by
  have h3pos : (0 : CReal) < (3 : CReal) := hxs_ofInt_pos (by decide : (0 : Int) < 3)
  have h1pos : (0 : CReal) < (1 : CReal) := hxs_ofInt_pos (by decide : (0 : Int) < 1)
  by_cases hev : (q % 2 == 0) = true
  · have hW : hxsBasisW q t = (3 : CReal) * (1 + t * t) := by
      unfold hxsBasisW hxsCubicBasis hxsBern3
      simp only [hev, ↓reduceIte, hxs_ofInt_3, hxs_ofInt_4, hxs_ofInt_6]; grind
    have hX : hxsBasisX q t = (3 : CReal) * (1 - t * t) := by
      unfold hxsBasisX hxsCubicBasis hxsBern3
      simp only [hev, ↓reduceIte, hxs_ofInt_0, hxs_ofInt_2, hxs_ofInt_3]; grind
    have hY : hxsBasisY q t = (6 : CReal) * t := by
      unfold hxsBasisY hxsCubicBasis hxsBern3
      simp only [hev, ↓reduceIte, hxs_ofInt_0, hxs_ofInt_2, hxs_ofInt_4, hxs_ofInt_6]; grind
    have hT : hxsBasisT q t = (3 : CReal) * t * (1 + t * t) := by
      unfold hxsBasisT hxsCubicBasis hxsBern3
      simp only [hev, ↓reduceIte, hxs_ofInt_0, hxs_ofInt_1, hxs_ofInt_2, hxs_ofInt_6]; grind
    refine ⟨?_, ?_, ?_⟩
    · rw [hW]; exact hxs_c_mul_pos h3pos (hxs_c_pos_add_nonneg h1pos (hxs_c_sq_nonneg t))
    · rw [hW, hX, hY]; grind
    · rw [hW, hT]; grind
  · have hodd : (q % 2 == 0) = false := Bool.eq_false_iff.mpr hev
    have hW : hxsBasisW q t = (3 : CReal) * (1 + (1 - t) * (1 - t)) := by
      unfold hxsBasisW hxsCubicBasis hxsBern3
      simp only [hodd, ↓reduceIte, Bool.false_eq_true, hxs_ofInt_3, hxs_ofInt_4, hxs_ofInt_6]; grind
    have hX : hxsBasisX q t = (6 : CReal) * (1 - t) := by
      unfold hxsBasisX hxsCubicBasis hxsBern3
      simp only [hodd, ↓reduceIte, Bool.false_eq_true, hxs_ofInt_0, hxs_ofInt_2, hxs_ofInt_4,
        hxs_ofInt_6]; grind
    have hY : hxsBasisY q t = (3 : CReal) * (1 - (1 - t) * (1 - t)) := by
      unfold hxsBasisY hxsCubicBasis hxsBern3
      simp only [hodd, ↓reduceIte, Bool.false_eq_true, hxs_ofInt_0, hxs_ofInt_2, hxs_ofInt_3]; grind
    have hT : hxsBasisT q t = (3 : CReal) * t * (1 + (1 - t) * (1 - t)) := by
      unfold hxsBasisT hxsCubicBasis hxsBern3
      simp only [hodd, ↓reduceIte, Bool.false_eq_true, hxs_ofInt_0, hxs_ofInt_2, hxs_ofInt_3]; grind
    refine ⟨?_, ?_, ?_⟩
    · rw [hW]; exact hxs_c_mul_pos h3pos (hxs_c_pos_add_nonneg h1pos (hxs_c_sq_nonneg (1 - t)))
    · rw [hW, hX, hY]; grind
    · rw [hW, hT]; grind

/-! ## 3. Quarter-Axis World-Point Decomposition & Convex-Hull Lemmas -/

private theorem hxs_quarter_world_decomp {s : HxsSpecModel} (hs : HxsSpecValid s) (q : Nat)
    (xc yc zc : CReal) :
    let ab := hxsQuarterAxes s q
    let sc := hxsOfInt s.frame.frameScale
    let pt : Pt3 :=
      ( hxsOfInt s.frame.ox + (xc * hxsOfInt ab.1.1 + yc * hxsOfInt ab.2.1 +
        zc * hxsOfInt s.frame.wx) / sc,
        hxsOfInt s.frame.oy + (xc * hxsOfInt ab.1.2.1 + yc * hxsOfInt ab.2.2.1 +
          zc * hxsOfInt s.frame.wy) / sc,
        hxsOfInt s.frame.oz + (xc * hxsOfInt ab.1.2.2 + yc * hxsOfInt ab.2.2.2 +
          zc * hxsOfInt s.frame.wz) / sc )
    hxsDistAxisSq s.frame pt = xc * xc + yc * yc ∧
    hxsAxialCoord s.frame pt = zc := by
  rcases hs with ⟨hFr, _, _, _, _, _, _, hHand, _⟩
  have hhSq : hxsOfInt s.handedness * hxsOfInt s.handedness = 1 := by
    rcases hHand with hh | hh
    · rw [hh, hxs_ofInt_1]; grind
    · rw [hh, hxs_ofInt_neg, hxs_ofInt_1]; grind
  have hmod : q % 4 = 0 ∨ q % 4 = 1 ∨ q % 4 = 2 ∨ q % 4 = 3 := by omega
  have hproj := hxs_frame_proj_world hFr
  rcases hmod with hq | hq | hq | hq
  · dsimp only [hxsQuarterAxes]; simp only [hq]
    have hEq :
        ( hxsOfInt s.frame.ox + (xc * hxsOfInt s.frame.ux +
          yc * hxsOfInt (s.handedness * s.frame.vx) +
            zc * hxsOfInt s.frame.wx) / hxsOfInt s.frame.frameScale,
          hxsOfInt s.frame.oy + (xc * hxsOfInt s.frame.uy +
            yc * hxsOfInt (s.handedness * s.frame.vy) +
            zc * hxsOfInt s.frame.wy) / hxsOfInt s.frame.frameScale,
          hxsOfInt s.frame.oz + (xc * hxsOfInt s.frame.uz +
            yc * hxsOfInt (s.handedness * s.frame.vz) +
            zc * hxsOfInt s.frame.wz) / hxsOfInt s.frame.frameScale ) =
        hxsWorldPt s.frame xc (hxsOfInt s.handedness * yc) zc := by
      unfold hxsWorldPt; simp only [hxs_ofInt_mul]
      refine Prod.ext (by grind) (Prod.ext (by grind) (by grind))
    rw [hEq]; have hp := hproj xc (hxsOfInt s.handedness * yc) zc
    exact ⟨by rw [hp.2.2.2]; grind, hp.2.2.1⟩
  · dsimp only [hxsQuarterAxes]; simp only [hq]
    have hEq :
        ( hxsOfInt s.frame.ox + (xc * hxsOfInt (s.handedness * s.frame.vx) +
          yc * hxsOfInt (-s.frame.ux) +
            zc * hxsOfInt s.frame.wx) / hxsOfInt s.frame.frameScale,
          hxsOfInt s.frame.oy + (xc * hxsOfInt (s.handedness * s.frame.vy) +
            yc * hxsOfInt (-s.frame.uy) +
            zc * hxsOfInt s.frame.wy) / hxsOfInt s.frame.frameScale,
          hxsOfInt s.frame.oz + (xc * hxsOfInt (s.handedness * s.frame.vz) +
            yc * hxsOfInt (-s.frame.uz) +
            zc * hxsOfInt s.frame.wz) / hxsOfInt s.frame.frameScale ) =
        hxsWorldPt s.frame (-yc) (hxsOfInt s.handedness * xc) zc := by
      unfold hxsWorldPt; simp only [hxs_ofInt_neg, hxs_ofInt_mul]
      refine Prod.ext (by grind) (Prod.ext (by grind) (by grind))
    rw [hEq]; have hp := hproj (-yc) (hxsOfInt s.handedness * xc) zc
    exact ⟨by rw [hp.2.2.2]; grind, hp.2.2.1⟩
  · dsimp only [hxsQuarterAxes]; simp only [hq]
    have hEq :
        ( hxsOfInt s.frame.ox + (xc * hxsOfInt (-s.frame.ux) +
          yc * hxsOfInt (-(s.handedness * s.frame.vx)) +
            zc * hxsOfInt s.frame.wx) / hxsOfInt s.frame.frameScale,
          hxsOfInt s.frame.oy + (xc * hxsOfInt (-s.frame.uy) +
            yc * hxsOfInt (-(s.handedness * s.frame.vy)) +
            zc * hxsOfInt s.frame.wy) / hxsOfInt s.frame.frameScale,
          hxsOfInt s.frame.oz + (xc * hxsOfInt (-s.frame.uz) +
            yc * hxsOfInt (-(s.handedness * s.frame.vz)) +
            zc * hxsOfInt s.frame.wz) / hxsOfInt s.frame.frameScale ) =
        hxsWorldPt s.frame (-xc) (-(hxsOfInt s.handedness * yc)) zc := by
      unfold hxsWorldPt; simp only [hxs_ofInt_neg, hxs_ofInt_mul]
      refine Prod.ext (by grind) (Prod.ext (by grind) (by grind))
    rw [hEq]; have hp := hproj (-xc) (-(hxsOfInt s.handedness * yc)) zc
    exact ⟨by rw [hp.2.2.2]; grind, hp.2.2.1⟩
  · dsimp only [hxsQuarterAxes]; simp only [hq]
    have hEq :
        ( hxsOfInt s.frame.ox + (xc * hxsOfInt (-(s.handedness * s.frame.vx)) +
          yc * hxsOfInt s.frame.ux +
            zc * hxsOfInt s.frame.wx) / hxsOfInt s.frame.frameScale,
          hxsOfInt s.frame.oy + (xc * hxsOfInt (-(s.handedness * s.frame.vy)) +
            yc * hxsOfInt s.frame.uy +
            zc * hxsOfInt s.frame.wy) / hxsOfInt s.frame.frameScale,
          hxsOfInt s.frame.oz + (xc * hxsOfInt (-(s.handedness * s.frame.vz)) +
            yc * hxsOfInt s.frame.uz +
            zc * hxsOfInt s.frame.wz) / hxsOfInt s.frame.frameScale ) =
        hxsWorldPt s.frame yc (-(hxsOfInt s.handedness * xc)) zc := by
      unfold hxsWorldPt; simp only [hxs_ofInt_neg, hxs_ofInt_mul]
      refine Prod.ext (by grind) (Prod.ext (by grind) (by grind))
    rw [hEq]; have hp := hproj yc (-(hxsOfInt s.handedness * xc)) zc
    exact ⟨by rw [hp.2.2.2]; grind, hp.2.2.1⟩

private theorem hxs_convex_axis_step {lo hi s b w v : CReal}
    (hb : (0 : CReal) ≤ b) (hlo : lo * w ≤ v * s) (hhi : v * s ≤ hi * w) :
    lo * (b * w) ≤ (b * v) * s ∧ (b * v) * s ≤ hi * (b * w) := by
  constructor
  · apply hxs_c_le_of_sub_nonneg
    have heq : (b * v) * s - lo * (b * w) = b * (v * s - lo * w) := by grind
    rw [heq]; exact hxs_c_mul_nonneg hb (hxs_c_sub_nonneg hlo)
  · apply hxs_c_le_of_sub_nonneg
    have heq : hi * (b * w) - (b * v) * s = b * (hi * w - v * s) := by grind
    rw [heq]; exact hxs_c_mul_nonneg hb (hxs_c_sub_nonneg hhi)

private theorem hxs_box_step_contains {b : HxsBox3Model} {pt : HxsCtrlPtModel} {mul : Int}
    (_hxb : b.xmin ≤ b.xmax) (_hyb : b.ymin ≤ b.ymax) (_hzb : b.zmin ≤ b.zmax) :
    let b' := hxsBoxStep b pt mul
    b'.xmin ≤ b.xmin ∧ b.xmax ≤ b'.xmax ∧
    b'.ymin ≤ b.ymin ∧ b.ymax ≤ b'.ymax ∧
    b'.zmin ≤ b.zmin ∧ b.zmax ≤ b'.zmax ∧
    b'.xmin ≤ pt.wx * mul ∧ pt.wx * mul ≤ b'.xmax ∧
    b'.ymin ≤ pt.wy * mul ∧ pt.wy * mul ≤ b'.ymax ∧
    b'.zmin ≤ pt.wz * mul ∧ pt.wz * mul ≤ b'.zmax ∧
    b'.scaleDen = b.scaleDen := by
  dsimp only [hxsBoxStep]
  refine ⟨by split <;> omega, by split <;> omega, by split <;> omega, by split <;> omega,
    by split <;> omega, by split <;> omega, by split <;> omega, by split <;> omega,
    by split <;> omega, by split <;> omega, by split <;> omega, by split <;> omega, rfl⟩

private theorem hxs_box_fold_contains (sd : Int) :
    ∀ (xs : List (HxsCtrlPtModel × Int)) (b : HxsBox3Model),
      b.scaleDen = sd →
      b.xmin ≤ b.xmax → b.ymin ≤ b.ymax → b.zmin ≤ b.zmax →
      let b' := xs.foldl (fun acc pm => hxsBoxStep acc pm.1 pm.2) b
      b'.scaleDen = sd ∧
      b'.xmin ≤ b.xmin ∧ b.xmax ≤ b'.xmax ∧
      b'.ymin ≤ b.ymin ∧ b.ymax ≤ b'.ymax ∧
      b'.zmin ≤ b.zmin ∧ b.zmax ≤ b'.zmax ∧
      ∀ p m, (p, m) ∈ xs →
        b'.xmin ≤ p.wx * m ∧ p.wx * m ≤ b'.xmax ∧
        b'.ymin ≤ p.wy * m ∧ p.wy * m ≤ b'.ymax ∧
        b'.zmin ≤ p.wz * m ∧ p.wz * m ≤ b'.zmax
  | [], b, hsd, _, _, _ => by
      simp only [List.foldl_nil]
      exact ⟨hsd, Int.le_refl _, Int.le_refl _, Int.le_refl _, Int.le_refl _,
        Int.le_refl _, Int.le_refl _, fun _ _ h => nomatch h⟩
  | (pt, mul) :: rest, b, hsd, hxb, hyb, hzb => by
      simp only [List.foldl_cons]
      have hst := hxs_box_step_contains (b := b) (pt := pt) (mul := mul) hxb hyb hzb
      have ih := hxs_box_fold_contains sd rest (hxsBoxStep b pt mul)
        (by rw [hst.2.2.2.2.2.2.2.2.2.2.2.2, hsd])
        (by omega) (by omega) (by omega)
      refine ⟨ih.1, by omega, by omega, by omega, by omega, by omega, by omega, ?_⟩
      intro p m hmem
      rcases List.mem_cons.mp hmem with heq | hrest
      · injection heq with hp hm; subst hp hm
        exact ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩
      · exact ih.2.2.2.2.2.2.2 p m hrest

private theorem hxs_boxOfScaledPts_encloses {pt0 : HxsCtrlPtModel} {mul0 : Int}
    {rest : List (HxsCtrlPtModel × Int)} {sd : Int} :
    let b := hxsBoxOfScaledPts ((pt0, mul0) :: rest) sd
    b.scaleDen = sd ∧
    b.xmin ≤ b.xmax ∧ b.ymin ≤ b.ymax ∧ b.zmin ≤ b.zmax ∧
    ∀ p m, (p, m) ∈ (pt0, mul0) :: rest →
      b.xmin ≤ p.wx * m ∧ p.wx * m ≤ b.xmax ∧
      b.ymin ≤ p.wy * m ∧ p.wy * m ≤ b.ymax ∧
      b.zmin ≤ p.wz * m ∧ p.wz * m ≤ b.zmax := by
  dsimp only [hxsBoxOfScaledPts]
  have hfold := hxs_box_fold_contains sd rest (hxsBoxInit pt0 mul0 sd) rfl
    (Int.le_refl _) (Int.le_refl _) (Int.le_refl _)
  refine ⟨hfold.1, ?_, ?_, ?_, ?_⟩
  · have := hfold.2.1; have := hfold.2.2.1; dsimp [hxsBoxInit] at *; omega
  · have := hfold.2.2.2.1; have := hfold.2.2.2.2.1; dsimp [hxsBoxInit] at *; omega
  · have := hfold.2.2.2.2.2.1; have := hfold.2.2.2.2.2.2.1; dsimp [hxsBoxInit] at *; omega
  · intro p m hmem
    rcases List.mem_cons.mp hmem with heq | hrest
    · injection heq with hp hm; subst hp hm
      dsimp only [hxsBoxInit] at hfold
      exact ⟨hfold.2.1, hfold.2.2.1, hfold.2.2.2.1, hfold.2.2.2.2.1,
        hfold.2.2.2.2.2.1, hfold.2.2.2.2.2.2.1⟩
    · exact hfold.2.2.2.2.2.2.2 p m hrest

private theorem hxs_scaled_box_implies_cross {b : HxsBox3Model} {p : HxsCtrlPtModel} {mul : Int}
    (hpw : 0 < p.w) (hmul : p.w * mul = b.scaleDen)
    (hxlo : b.xmin ≤ p.wx * mul) (hxhi : p.wx * mul ≤ b.xmax)
    (hylo : b.ymin ≤ p.wy * mul) (hyhi : p.wy * mul ≤ b.ymax)
    (hzlo : b.zmin ≤ p.wz * mul) (hzhi : p.wz * mul ≤ b.zmax) :
    b.xmin * p.w ≤ p.wx * b.scaleDen ∧ p.wx * b.scaleDen ≤ b.xmax * p.w ∧
    b.ymin * p.w ≤ p.wy * b.scaleDen ∧ p.wy * b.scaleDen ≤ b.ymax * p.w ∧
    b.zmin * p.w ≤ p.wz * b.scaleDen ∧ p.wz * b.scaleDen ≤ b.zmax * p.w := by
  have h1 : p.wx * b.scaleDen = (p.wx * mul) * p.w := by rw [← hmul]; grind
  have h2 : p.wy * b.scaleDen = (p.wy * mul) * p.w := by rw [← hmul]; grind
  have h3 : p.wz * b.scaleDen = (p.wz * mul) * p.w := by rw [← hmul]; grind
  rw [h1, h2, h3]
  have hw0 : (0 : Int) ≤ p.w := Int.le_of_lt hpw
  exact ⟨Int.mul_le_mul_of_nonneg_right hxlo hw0, Int.mul_le_mul_of_nonneg_right hxhi hw0,
         Int.mul_le_mul_of_nonneg_right hylo hw0, Int.mul_le_mul_of_nonneg_right hyhi hw0,
         Int.mul_le_mul_of_nonneg_right hzlo hw0, Int.mul_le_mul_of_nonneg_right hzhi hw0⟩

private theorem hxs_c_sum2_bound {lo hi s a0 a1 w0 w1 : CReal}
    (h0 : lo * w0 ≤ a0 * s ∧ a0 * s ≤ hi * w0)
    (h1 : lo * w1 ≤ a1 * s ∧ a1 * s ≤ hi * w1) :
    lo * (w0 + w1) ≤ (a0 + a1) * s ∧ (a0 + a1) * s ≤ hi * (w0 + w1) := by
  have hL := hxs_c_add_le h0.1 h1.1
  have hR := hxs_c_add_le h0.2 h1.2
  rw [← CReal.mul_add, ← CReal.add_mul] at hL
  rw [← CReal.add_mul, ← CReal.mul_add] at hR
  exact ⟨hL, hR⟩

private theorem hxs_c_sum3_bound {lo hi s a0 a1 a2 w0 w1 w2 : CReal}
    (h0 : lo * w0 ≤ a0 * s ∧ a0 * s ≤ hi * w0)
    (h1 : lo * w1 ≤ a1 * s ∧ a1 * s ≤ hi * w1)
    (h2 : lo * w2 ≤ a2 * s ∧ a2 * s ≤ hi * w2) :
    lo * (w0 + w1 + w2) ≤ (a0 + a1 + a2) * s ∧ (a0 + a1 + a2) * s ≤ hi * (w0 + w1 + w2) :=
  hxs_c_sum2_bound (hxs_c_sum2_bound h0 h1) h2

private theorem hxs_c_sum4_bound {lo hi s a0 a1 a2 a3 w0 w1 w2 w3 : CReal}
    (h0 : lo * w0 ≤ a0 * s ∧ a0 * s ≤ hi * w0)
    (h1 : lo * w1 ≤ a1 * s ∧ a1 * s ≤ hi * w1)
    (h2 : lo * w2 ≤ a2 * s ∧ a2 * s ≤ hi * w2)
    (h3 : lo * w3 ≤ a3 * s ∧ a3 * s ≤ hi * w3) :
    lo * (w0 + w1 + w2 + w3) ≤ (a0 + a1 + a2 + a3) * s ∧
    (a0 + a1 + a2 + a3) * s ≤ hi * (w0 + w1 + w2 + w3) :=
  hxs_c_sum2_bound (hxs_c_sum3_bound h0 h1 h2) h3

private theorem hxs_cubic_convex_hull {pts : List HxsCtrlPtModel} {b : HxsBox3Model} {t : CReal}
    (ht : hxsUnit01 t) (hsd : 0 < b.scaleDen) (hden : (0 : CReal) < hxsEvalCubicDenom pts t)
    (hpts : ∀ k, k < 4 →
      let p := hxsCtrlPtGet pts k
      b.xmin * p.w ≤ p.wx * b.scaleDen ∧ p.wx * b.scaleDen ≤ b.xmax * p.w ∧
      b.ymin * p.w ≤ p.wy * b.scaleDen ∧ p.wy * b.scaleDen ≤ b.ymax * p.w ∧
      b.zmin * p.w ≤ p.wz * b.scaleDen ∧ p.wz * b.scaleDen ≤ b.zmax * p.w) :
    HxsInBox3Real (hxsEvalCubicReal pts t) b := by
  have hstep : ∀ (f : HxsCtrlPtModel → Int) (lo hi : Int),
      (∀ k, k < 4 →
        lo * (hxsCtrlPtGet pts k).w ≤ f (hxsCtrlPtGet pts k) * b.scaleDen ∧
        f (hxsCtrlPtGet pts k) * b.scaleDen ≤ hi * (hxsCtrlPtGet pts k).w) →
      hxsOfInt lo / hxsOfInt b.scaleDen ≤
        (hxsBern3 0 t * hxsOfInt (f (hxsCtrlPtGet pts 0)) +
         hxsBern3 1 t * hxsOfInt (f (hxsCtrlPtGet pts 1)) +
         hxsBern3 2 t * hxsOfInt (f (hxsCtrlPtGet pts 2)) +
         hxsBern3 3 t * hxsOfInt (f (hxsCtrlPtGet pts 3))) / hxsEvalCubicDenom pts t ∧
      (hxsBern3 0 t * hxsOfInt (f (hxsCtrlPtGet pts 0)) +
       hxsBern3 1 t * hxsOfInt (f (hxsCtrlPtGet pts 1)) +
       hxsBern3 2 t * hxsOfInt (f (hxsCtrlPtGet pts 2)) +
       hxsBern3 3 t * hxsOfInt (f (hxsCtrlPtGet pts 3))) / hxsEvalCubicDenom pts t ≤
        hxsOfInt hi / hxsOfInt b.scaleDen := by
    intro f lo hi hbd
    have hk : ∀ k, k < 4 →
        hxsOfInt lo * (hxsBern3 k t * hxsOfInt (hxsCtrlPtGet pts k).w) ≤
          (hxsBern3 k t * hxsOfInt (f (hxsCtrlPtGet pts k))) * hxsOfInt b.scaleDen ∧
        (hxsBern3 k t * hxsOfInt (f (hxsCtrlPtGet pts k))) * hxsOfInt b.scaleDen ≤
          hxsOfInt hi * (hxsBern3 k t * hxsOfInt (hxsCtrlPtGet pts k).w) := by
      intro k hklt
      have ⟨h1, h2⟩ := hbd k hklt
      exact hxs_convex_axis_step (hxs_bern3_nonneg ht k)
        (by simpa only [hxs_ofInt_mul] using hxs_ofInt_le h1)
        (by simpa only [hxs_ofInt_mul] using hxs_ofInt_le h2)
    have hsum := hxs_c_sum4_bound (hk 0 (by omega)) (hk 1 (by omega))
      (hk 2 (by omega)) (hk 3 (by omega))
    exact hxs_c_div_le_div (hxs_ofInt_pos hsd) hden hsum.1 hsum.2
  have hx := hstep HxsCtrlPtModel.wx b.xmin b.xmax fun k hk => ⟨(hpts k hk).1, (hpts k hk).2.1⟩
  have hy := hstep HxsCtrlPtModel.wy b.ymin b.ymax fun k hk =>
    ⟨(hpts k hk).2.2.1, (hpts k hk).2.2.2.1⟩
  have hz := hstep HxsCtrlPtModel.wz b.zmin b.zmax fun k hk =>
    ⟨(hpts k hk).2.2.2.2.1, (hpts k hk).2.2.2.2.2⟩
  exact ⟨hx.1, hx.2, hy.1, hy.2, hz.1, hz.2⟩

private theorem hxs_grid32_convex_hull {pts : List HxsCtrlPtModel} {b : HxsBox3Model} {u v : CReal}
    (hu : hxsUnit01 u) (hv : hxsUnit01 v) (hsd : 0 < b.scaleDen)
    (hden : (0 : CReal) < hxsEvalThreadPatchDenom pts u v)
    (hpts : ∀ k, k < 12 →
      let p := hxsCtrlPtGet pts k
      b.xmin * p.w ≤ p.wx * b.scaleDen ∧ p.wx * b.scaleDen ≤ b.xmax * p.w ∧
      b.ymin * p.w ≤ p.wy * b.scaleDen ∧ p.wy * b.scaleDen ≤ b.ymax * p.w ∧
      b.zmin * p.w ≤ p.wz * b.scaleDen ∧ p.wz * b.scaleDen ≤ b.zmax * p.w) :
    HxsInBox3Real (hxsEvalThreadPatchReal pts u v) b := by
  have hstep : ∀ (f : HxsCtrlPtModel → Int) (lo hi : Int),
      (∀ k, k < 12 →
        lo * (hxsCtrlPtGet pts k).w ≤ f (hxsCtrlPtGet pts k) * b.scaleDen ∧
        f (hxsCtrlPtGet pts k) * b.scaleDen ≤ hi * (hxsCtrlPtGet pts k).w) →
      hxsOfInt lo / hxsOfInt b.scaleDen ≤
        hxsGrid32Sum f pts u v / hxsEvalThreadPatchDenom pts u v ∧
      hxsGrid32Sum f pts u v / hxsEvalThreadPatchDenom pts u v ≤
        hxsOfInt hi / hxsOfInt b.scaleDen := by
    intro f lo hi hbd
    have hrow : ∀ i : Nat, i < 4 →
        hxsOfInt lo * (hxsBern3 i u * (
          hxsBern2 0 v * hxsOfInt (hxsCtrlPtGet pts (3 * i)).w +
          hxsBern2 1 v * hxsOfInt (hxsCtrlPtGet pts (3 * i + 1)).w +
          hxsBern2 2 v * hxsOfInt (hxsCtrlPtGet pts (3 * i + 2)).w)) ≤
        (hxsBern3 i u * (
          hxsBern2 0 v * hxsOfInt (f (hxsCtrlPtGet pts (3 * i))) +
          hxsBern2 1 v * hxsOfInt (f (hxsCtrlPtGet pts (3 * i + 1))) +
          hxsBern2 2 v * hxsOfInt (f (hxsCtrlPtGet pts (3 * i + 2))))) * hxsOfInt b.scaleDen ∧
        (hxsBern3 i u * (
          hxsBern2 0 v * hxsOfInt (f (hxsCtrlPtGet pts (3 * i))) +
          hxsBern2 1 v * hxsOfInt (f (hxsCtrlPtGet pts (3 * i + 1))) +
          hxsBern2 2 v * hxsOfInt (f (hxsCtrlPtGet pts (3 * i + 2))))) * hxsOfInt b.scaleDen ≤
        hxsOfInt hi * (hxsBern3 i u * (
          hxsBern2 0 v * hxsOfInt (hxsCtrlPtGet pts (3 * i)).w +
          hxsBern2 1 v * hxsOfInt (hxsCtrlPtGet pts (3 * i + 1)).w +
          hxsBern2 2 v * hxsOfInt (hxsCtrlPtGet pts (3 * i + 2)).w)) := by
      intro i hilt
      have hj : ∀ j, j < 3 →
          hxsOfInt lo * (hxsBern2 j v * hxsOfInt (hxsCtrlPtGet pts (3 * i + j)).w) ≤
          (hxsBern2 j v * hxsOfInt (f (hxsCtrlPtGet pts (3 * i + j)))) * hxsOfInt b.scaleDen ∧
          (hxsBern2 j v * hxsOfInt (f (hxsCtrlPtGet pts (3 * i + j)))) * hxsOfInt b.scaleDen ≤
          hxsOfInt hi * (hxsBern2 j v * hxsOfInt (hxsCtrlPtGet pts (3 * i + j)).w) := by
        intro j hjlt
        have ⟨h1, h2⟩ := hbd (3 * i + j) (by omega)
        exact hxs_convex_axis_step (hxs_bern2_nonneg hv j)
          (by simpa only [hxs_ofInt_mul] using hxs_ofInt_le h1)
          (by simpa only [hxs_ofInt_mul] using hxs_ofInt_le h2)
      have hs3 := hxs_c_sum3_bound (by simpa only [Nat.add_zero] using hj 0 (by omega))
        (hj 1 (by omega)) (hj 2 (by omega))
      exact hxs_convex_axis_step (hxs_bern3_nonneg hu i) hs3.1 hs3.2
    have hsum := hxs_c_sum4_bound (hrow 0 (by omega)) (hrow 1 (by omega))
      (hrow 2 (by omega)) (hrow 3 (by omega))
    exact hxs_c_div_le_div (hxs_ofInt_pos hsd) hden hsum.1 hsum.2
  have hx := hstep HxsCtrlPtModel.wx b.xmin b.xmax fun k hk => ⟨(hpts k hk).1, (hpts k hk).2.1⟩
  have hy := hstep HxsCtrlPtModel.wy b.ymin b.ymax fun k hk =>
    ⟨(hpts k hk).2.2.1, (hpts k hk).2.2.2.1⟩
  have hz := hstep HxsCtrlPtModel.wz b.zmin b.zmax fun k hk =>
    ⟨(hpts k hk).2.2.2.2.1, (hpts k hk).2.2.2.2.2⟩
  exact ⟨hx.1, hx.2, hy.1, hy.2, hz.1, hz.2⟩

private theorem hxs_grid21_convex_hull {pts : List HxsCtrlPtModel} {b : HxsBox3Model} {u v : CReal}
    (hu : hxsUnit01 u) (hv : hxsUnit01 v) (hsd : 0 < b.scaleDen)
    (hden : (0 : CReal) < hxsEvalTwistPatchDenom pts u v)
    (hpts : ∀ k, k < 6 →
      let p := hxsCtrlPtGet pts k
      b.xmin * p.w ≤ p.wx * b.scaleDen ∧ p.wx * b.scaleDen ≤ b.xmax * p.w ∧
      b.ymin * p.w ≤ p.wy * b.scaleDen ∧ p.wy * b.scaleDen ≤ b.ymax * p.w ∧
      b.zmin * p.w ≤ p.wz * b.scaleDen ∧ p.wz * b.scaleDen ≤ b.zmax * p.w) :
    HxsInBox3Real (hxsEvalTwistPatchReal pts u v) b := by
  have hstep : ∀ (f : HxsCtrlPtModel → Int) (lo hi : Int),
      (∀ k, k < 6 →
        lo * (hxsCtrlPtGet pts k).w ≤ f (hxsCtrlPtGet pts k) * b.scaleDen ∧
        f (hxsCtrlPtGet pts k) * b.scaleDen ≤ hi * (hxsCtrlPtGet pts k).w) →
      hxsOfInt lo / hxsOfInt b.scaleDen ≤
        hxsGrid21Sum f pts u v / hxsEvalTwistPatchDenom pts u v ∧
      hxsGrid21Sum f pts u v / hxsEvalTwistPatchDenom pts u v ≤
        hxsOfInt hi / hxsOfInt b.scaleDen := by
    intro f lo hi hbd
    have hrow : ∀ i : Nat, i < 3 →
        hxsOfInt lo * (hxsBern2 i u * (
          hxsBern1 0 v * hxsOfInt (hxsCtrlPtGet pts (2 * i)).w +
          hxsBern1 1 v * hxsOfInt (hxsCtrlPtGet pts (2 * i + 1)).w)) ≤
        (hxsBern2 i u * (
          hxsBern1 0 v * hxsOfInt (f (hxsCtrlPtGet pts (2 * i))) +
          hxsBern1 1 v * hxsOfInt (f (hxsCtrlPtGet pts (2 * i + 1))))) * hxsOfInt b.scaleDen ∧
        (hxsBern2 i u * (
          hxsBern1 0 v * hxsOfInt (f (hxsCtrlPtGet pts (2 * i))) +
          hxsBern1 1 v * hxsOfInt (f (hxsCtrlPtGet pts (2 * i + 1))))) * hxsOfInt b.scaleDen ≤
        hxsOfInt hi * (hxsBern2 i u * (
          hxsBern1 0 v * hxsOfInt (hxsCtrlPtGet pts (2 * i)).w +
          hxsBern1 1 v * hxsOfInt (hxsCtrlPtGet pts (2 * i + 1)).w)) := by
      intro i hilt
      have ⟨h0lo, h0hi⟩ := hbd (2 * i) (by omega)
      have ⟨h1lo, h1hi⟩ := hbd (2 * i + 1) (by omega)
      have c0 := hxs_convex_axis_step (hxs_bern1_nonneg hv 0)
        (by simpa only [hxs_ofInt_mul] using hxs_ofInt_le h0lo)
        (by simpa only [hxs_ofInt_mul] using hxs_ofInt_le h0hi)
      have c1 := hxs_convex_axis_step (hxs_bern1_nonneg hv 1)
        (by simpa only [hxs_ofInt_mul] using hxs_ofInt_le h1lo)
        (by simpa only [hxs_ofInt_mul] using hxs_ofInt_le h1hi)
      have hs2 := hxs_c_sum2_bound c0 c1
      exact hxs_convex_axis_step (hxs_bern2_nonneg hu i) hs2.1 hs2.2
    have hsum := hxs_c_sum3_bound (hrow 0 (by omega)) (hrow 1 (by omega)) (hrow 2 (by omega))
    exact hxs_c_div_le_div (hxs_ofInt_pos hsd) hden hsum.1 hsum.2
  have hx := hstep HxsCtrlPtModel.wx b.xmin b.xmax fun k hk => ⟨(hpts k hk).1, (hpts k hk).2.1⟩
  have hy := hstep HxsCtrlPtModel.wy b.ymin b.ymax fun k hk =>
    ⟨(hpts k hk).2.2.1, (hpts k hk).2.2.2.1⟩
  have hz := hstep HxsCtrlPtModel.wz b.zmin b.zmax fun k hk =>
    ⟨(hpts k hk).2.2.2.2.1, (hpts k hk).2.2.2.2.2⟩
  exact ⟨hx.1, hx.2, hy.1, hy.2, hz.1, hz.2⟩

/-! ## 4. Headline Theorem 1 — Exact Cylinder Membership, Axial Monotonicity,
  & `C⁰`/`C¹` Continuity -/

private theorem hxs_helix_axis_factor (q : Nat) (t : CReal) (sc o a b wv r z wp pitch : CReal)
    (hsc : sc ≠ 0) (hwq : hxsBasisW q t ≠ 0) (hwp : wp ≠ 0) :
    let mk := fun k =>
      hxsOfInt (hxsCubicBasis q k).1 * wp * (4 : CReal) * sc * o +
      (4 : CReal) * (hxsOfInt (hxsCubicBasis q k).2.1 * a +
        hxsOfInt (hxsCubicBasis q k).2.2.1 * b) * r +
      (hxsOfInt (hxsCubicBasis q k).1 * ((4 : CReal) * z + wp * hxsOfInt (q : Int) * pitch) +
        hxsOfInt (hxsCubicBasis q k).2.2.2 * wp * pitch) * wv
    (hxsBern3 0 t * mk 0 + hxsBern3 1 t * mk 1 + hxsBern3 2 t * mk 2 + hxsBern3 3 t * mk 3) /
      ((4 : CReal) * sc * hxsBasisW q t * wp) =
    o + ((r / wp) * (hxsBasisX q t / hxsBasisW q t) * a +
         (r / wp) * (hxsBasisY q t / hxsBasisW q t) * b +
         (z / wp + ((hxsOfInt (q : Int) + t) * pitch) / (4 : CReal)) * wv) / sc := by
  have hT := (hxs_cubic_basis_identities q t).2.2
  have hdenNe : (4 : CReal) * sc * hxsBasisW q t * wp ≠ 0 := by grind
  apply hxs_div_eq_of_mul_eq hdenNe
  have hBW : hxsBern3 0 t * hxsOfInt (hxsCubicBasis q 0).1 +
      hxsBern3 1 t * hxsOfInt (hxsCubicBasis q 1).1 +
      hxsBern3 2 t * hxsOfInt (hxsCubicBasis q 2).1 +
      hxsBern3 3 t * hxsOfInt (hxsCubicBasis q 3).1 = hxsBasisW q t := rfl
  have hBX : hxsBern3 0 t * hxsOfInt (hxsCubicBasis q 0).2.1 +
      hxsBern3 1 t * hxsOfInt (hxsCubicBasis q 1).2.1 +
      hxsBern3 2 t * hxsOfInt (hxsCubicBasis q 2).2.1 +
      hxsBern3 3 t * hxsOfInt (hxsCubicBasis q 3).2.1 = hxsBasisX q t := rfl
  have hBY : hxsBern3 0 t * hxsOfInt (hxsCubicBasis q 0).2.2.1 +
      hxsBern3 1 t * hxsOfInt (hxsCubicBasis q 1).2.2.1 +
      hxsBern3 2 t * hxsOfInt (hxsCubicBasis q 2).2.2.1 +
      hxsBern3 3 t * hxsOfInt (hxsCubicBasis q 3).2.2.1 = hxsBasisY q t := rfl
  have hBT : hxsBern3 0 t * hxsOfInt (hxsCubicBasis q 0).2.2.2 +
      hxsBern3 1 t * hxsOfInt (hxsCubicBasis q 1).2.2.2 +
      hxsBern3 2 t * hxsOfInt (hxsCubicBasis q 2).2.2.2 +
      hxsBern3 3 t * hxsOfInt (hxsCubicBasis q 3).2.2.2 = hxsBasisT q t := rfl
  have hL : hxsBern3 0 t * (hxsOfInt (hxsCubicBasis q 0).1 * wp * 4 * sc * o +
        4 * (hxsOfInt (hxsCubicBasis q 0).2.1 * a + hxsOfInt (hxsCubicBasis q 0).2.2.1 * b) * r +
        (hxsOfInt (hxsCubicBasis q 0).1 * (4 * z + wp * hxsOfInt (q : Int) * pitch) +
          hxsOfInt (hxsCubicBasis q 0).2.2.2 * wp * pitch) * wv) +
      hxsBern3 1 t * (hxsOfInt (hxsCubicBasis q 1).1 * wp * 4 * sc * o +
        4 * (hxsOfInt (hxsCubicBasis q 1).2.1 * a + hxsOfInt (hxsCubicBasis q 1).2.2.1 * b) * r +
        (hxsOfInt (hxsCubicBasis q 1).1 * (4 * z + wp * hxsOfInt (q : Int) * pitch) +
          hxsOfInt (hxsCubicBasis q 1).2.2.2 * wp * pitch) * wv) +
      hxsBern3 2 t * (hxsOfInt (hxsCubicBasis q 2).1 * wp * 4 * sc * o +
        4 * (hxsOfInt (hxsCubicBasis q 2).2.1 * a + hxsOfInt (hxsCubicBasis q 2).2.2.1 * b) * r +
        (hxsOfInt (hxsCubicBasis q 2).1 * (4 * z + wp * hxsOfInt (q : Int) * pitch) +
          hxsOfInt (hxsCubicBasis q 2).2.2.2 * wp * pitch) * wv) +
      hxsBern3 3 t * (hxsOfInt (hxsCubicBasis q 3).1 * wp * 4 * sc * o +
        4 * (hxsOfInt (hxsCubicBasis q 3).2.1 * a + hxsOfInt (hxsCubicBasis q 3).2.2.1 * b) * r +
        (hxsOfInt (hxsCubicBasis q 3).1 * (4 * z + wp * hxsOfInt (q : Int) * pitch) +
          hxsOfInt (hxsCubicBasis q 3).2.2.2 * wp * pitch) * wv) =
      hxsBasisW q t * (wp * 4 * sc * o) +
      4 * (hxsBasisX q t * a + hxsBasisY q t * b) * r +
      (hxsBasisW q t * (4 * z + wp * hxsOfInt (q : Int) * pitch) +
        hxsBasisT q t * (wp * pitch)) * wv := by
    rw [← hBW, ← hBX, ← hBY, ← hBT]; grind
  rw [hL, hT]; grind

private theorem hxs_quarter_arc_eval_closed {s : HxsSpecModel} (hs : HxsSpecValid s) (q : Nat)
    (t : CReal) :
    let arc := hxsGenQuarterArc s q
    let ab := hxsQuarterAxes s q
    let wq := hxsBasisW q t
    let xc := hxsOfInt s.radius * (hxsBasisX q t / wq)
    let yc := hxsOfInt s.radius * (hxsBasisY q t / wq)
    let zc := ((hxsOfInt (q : Int) + t) * hxsOfInt s.pitch) / (4 : CReal)
    let sc := hxsOfInt s.frame.frameScale
    (0 : CReal) < hxsEvalCubicDenom arc.pts t ∧
    hxsEvalCubicReal arc.pts t =
      ( hxsOfInt s.frame.ox + (xc * hxsOfInt ab.1.1 + yc * hxsOfInt ab.2.1 +
        zc * hxsOfInt s.frame.wx) / sc,
        hxsOfInt s.frame.oy + (xc * hxsOfInt ab.1.2.1 + yc * hxsOfInt ab.2.2.1 +
          zc * hxsOfInt s.frame.wy) / sc,
        hxsOfInt s.frame.oz + (xc * hxsOfInt ab.1.2.2 + yc * hxsOfInt ab.2.2.2 +
          zc * hxsOfInt s.frame.wz) / sc ) := by
  have hbi := hxs_cubic_basis_identities q t
  have hsPos : (0 : CReal) < hxsOfInt s.frame.frameScale := hxs_ofInt_pos (by have := hs.1.1; omega)
  have h4Pos : (0 : CReal) < (4 : CReal) := hxs_ofInt_pos (by decide : (0 : Int) < 4)
  have hDenEq : hxsEvalCubicDenom (hxsGenQuarterArc s q).pts t =
      (4 : CReal) * hxsOfInt s.frame.frameScale * hxsBasisW q t * (1 : CReal) := by
    unfold hxsEvalCubicDenom hxsGenQuarterArc hxsHelixPt hxsCtrlPtGet hxsBasisW
    simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, hxs_ofInt_mul,
      hxs_ofInt_1, hxs_ofInt_4]; grind
  have hDenPos : (0 : CReal) < hxsEvalCubicDenom (hxsGenQuarterArc s q).pts t := by
    rw [hDenEq, CReal.mul_one]; exact hxs_c_mul_pos (hxs_c_mul_pos h4Pos hsPos) hbi.1
  have hWNe : hxsBasisW q t ≠ 0 := hbi.1.2.symm
  have hsNe : hxsOfInt s.frame.frameScale ≠ 0 := hsPos.2.symm
  have hOneNe : (1 : CReal) ≠ 0 := CReal.one_ne_zero
  refine ⟨hDenPos, ?_⟩
  unfold hxsEvalCubicReal
  rw [hDenEq]
  dsimp only [hxsGenQuarterArc, hxsHelixPt, hxsCtrlPtGet,
    List.getElem?_cons_zero, List.getElem?_cons_succ]
  have hOne : ∀ (o a b wv : Int),
      (hxsBern3 0 t * hxsOfInt ((hxsCubicBasis q 0).1 * 1 * 4 * s.frame.frameScale * o +
          4 * ((hxsCubicBasis q 0).2.1 * a + (hxsCubicBasis q 0).2.2.1 * b) * s.radius +
          ((hxsCubicBasis q 0).1 * (4 * 0 + 1 * (q : Int) * s.pitch) +
            (hxsCubicBasis q 0).2.2.2 * 1 * s.pitch) * wv) +
       hxsBern3 1 t * hxsOfInt ((hxsCubicBasis q 1).1 * 1 * 4 * s.frame.frameScale * o +
          4 * ((hxsCubicBasis q 1).2.1 * a + (hxsCubicBasis q 1).2.2.1 * b) * s.radius +
          ((hxsCubicBasis q 1).1 * (4 * 0 + 1 * (q : Int) * s.pitch) +
            (hxsCubicBasis q 1).2.2.2 * 1 * s.pitch) * wv) +
       hxsBern3 2 t * hxsOfInt ((hxsCubicBasis q 2).1 * 1 * 4 * s.frame.frameScale * o +
          4 * ((hxsCubicBasis q 2).2.1 * a + (hxsCubicBasis q 2).2.2.1 * b) * s.radius +
          ((hxsCubicBasis q 2).1 * (4 * 0 + 1 * (q : Int) * s.pitch) +
            (hxsCubicBasis q 2).2.2.2 * 1 * s.pitch) * wv) +
       hxsBern3 3 t * hxsOfInt ((hxsCubicBasis q 3).1 * 1 * 4 * s.frame.frameScale * o +
          4 * ((hxsCubicBasis q 3).2.1 * a + (hxsCubicBasis q 3).2.2.1 * b) * s.radius +
          ((hxsCubicBasis q 3).1 * (4 * 0 + 1 * (q : Int) * s.pitch) +
            (hxsCubicBasis q 3).2.2.2 * 1 * s.pitch) * wv)) /
        ((4 : CReal) * hxsOfInt s.frame.frameScale * hxsBasisW q t * (1 : CReal)) =
      hxsOfInt o +
        (hxsOfInt s.radius * (hxsBasisX q t / hxsBasisW q t) * hxsOfInt a +
         hxsOfInt s.radius * (hxsBasisY q t / hxsBasisW q t) * hxsOfInt b +
         ((hxsOfInt (q : Int) + t) * hxsOfInt s.pitch) / (4 : CReal) * hxsOfInt wv) /
          hxsOfInt s.frame.frameScale := by
    intro o a b wv
    have hf := hxs_helix_axis_factor q t (hxsOfInt s.frame.frameScale) (hxsOfInt o)
      (hxsOfInt a) (hxsOfInt b) (hxsOfInt wv) (hxsOfInt s.radius) (0 : CReal) (1 : CReal)
      (hxsOfInt s.pitch) hsNe hWNe hOneNe
    dsimp only at hf
    simp only [hxs_ofInt_add, hxs_ofInt_mul, hxs_ofInt_0, hxs_ofInt_1, hxs_ofInt_4]
    rw [hf]
    have hdiv1 : hxsOfInt s.radius / (1 : CReal) = hxsOfInt s.radius := by grind
    have hdiv0 : (0 : CReal) / (1 : CReal) = 0 := by grind
    rw [hdiv1, hdiv0, CReal.zero_add]
  exact Prod.ext (hOne _ _ _ _) (Prod.ext (hOne _ _ _ _) (hOne _ _ _ _))

private theorem hxs_quarter_axes_succ (s : HxsSpecModel) (q : Nat) :
    let ab := hxsQuarterAxes s q
    hxsQuarterAxes s (q + 1) = ((ab.2.1, ab.2.2.1, ab.2.2.2), (-ab.1.1, -ab.1.2.1, -ab.1.2.2)) := by
  have hmod : q % 4 = 0 ∨ q % 4 = 1 ∨ q % 4 = 2 ∨ q % 4 = 3 := by omega
  rcases hmod with hq | hq | hq | hq
  · have hq1 : (q + 1) % 4 = 1 := by omega
    dsimp only [hxsQuarterAxes]; simp only [hq, hq1]
  · have hq1 : (q + 1) % 4 = 2 := by omega
    dsimp only [hxsQuarterAxes]; simp only [hq, hq1]
  · have hq1 : (q + 1) % 4 = 3 := by omega
    dsimp only [hxsQuarterAxes]; simp only [hq, hq1, Int.neg_neg]
  · have hq1 : (q + 1) % 4 = 0 := by omega
    dsimp only [hxsQuarterAxes]; simp only [hq, hq1, Int.neg_neg]

private theorem hxs_helixPt_seam_eq (s : HxsSpecModel) (q : Nat) (wr wz wp : Int) :
    hxsHelixPt s q 3 wr wz wp = hxsHelixPt s (q + 1) 0 wr wz wp := by
  have hax := hxs_quarter_axes_succ s q
  dsimp only [hxsHelixPt]
  rw [hax]
  by_cases hev : q % 2 = 0
  · have hevB : (q % 2 == 0) = true := by simp [hev]
    have hoddB : ((q + 1) % 2 == 0) = false := by simp; omega
    dsimp only [hxsCubicBasis]; simp only [hevB, hoddB, ↓reduceIte, Bool.false_eq_true]
    rw [HxsCtrlPtModel.mk.injEq]; refine ⟨by grind, by grind, by grind, by grind⟩
  · have hoddB : (q % 2 == 0) = false := by simp; omega
    have hevB : ((q + 1) % 2 == 0) = true := by simp; omega
    dsimp only [hxsCubicBasis]; simp only [hoddB, hevB, ↓reduceIte, Bool.false_eq_true]
    rw [HxsCtrlPtModel.mk.injEq]; refine ⟨by grind, by grind, by grind, by grind⟩

private theorem hxs_quarter_arc_c1_join {s : HxsSpecModel} (hs : HxsSpecValid s) (q : Nat) :
    hxsCubicDeriv1Real (hxsGenQuarterArc s q).pts =
    hxsCubicDeriv0Real (hxsGenQuarterArc s (q + 1)).pts := by
  have hsNe : hxsOfInt s.frame.frameScale ≠ 0 := hxs_ofInt_ne_zero (by have := hs.1.1; omega)
  have hax := hxs_quarter_axes_succ s q
  dsimp only [hxsCubicDeriv1Real, hxsCubicDeriv0Real, hxsGenQuarterArc, hxsCtrlPtGet,
    List.getElem?_cons_zero, List.getElem?_cons_succ, hxsHelixPt]
  rw [hax]
  have hq1 : hxsOfInt ((q + 1 : Nat) : Int) = hxsOfInt (q : Int) + 1 := by
    have : ((q + 1 : Nat) : Int) = (q : Int) + 1 := by omega
    rw [this, hxs_ofInt_add, hxs_ofInt_1]
  by_cases hev : q % 2 = 0
  · have hevB : (q % 2 == 0) = true := by simp [hev]
    have hoddB : ((q + 1) % 2 == 0) = false := by simp; omega
    dsimp only [hxsCubicBasis]; simp only [hevB, hoddB, ↓reduceIte, Bool.false_eq_true]
    simp only [hxs_ofInt_add, hxs_ofInt_mul, hxs_ofInt_neg,
      hxs_ofInt_0, hxs_ofInt_1, hxs_ofInt_2, hxs_ofInt_4, hxs_ofInt_6, hq1]
    refine Prod.ext (by grind) (Prod.ext (by grind) (by grind))
  · have hoddB : (q % 2 == 0) = false := by simp; omega
    have hevB : ((q + 1) % 2 == 0) = true := by simp; omega
    dsimp only [hxsCubicBasis]; simp only [hoddB, hevB, ↓reduceIte, Bool.false_eq_true]
    simp only [hxs_ofInt_add, hxs_ofInt_mul, hxs_ofInt_neg,
      hxs_ofInt_0, hxs_ofInt_1, hxs_ofInt_2, hxs_ofInt_3, hxs_ofInt_4, hq1]
    refine Prod.ext (by grind) (Prod.ext (by grind) (by grind))

private theorem hxs_basis_wk_mul12 (q k : Nat) (hk : k < 4) :
    (hxsCubicBasis q k).1 * hxsBasisMul12 q k = 12 ∧ 0 < (hxsCubicBasis q k).1 := by
  by_cases hev : (q % 2 == 0) = true
  · dsimp only [hxsCubicBasis, hxsBasisMul12]; simp only [hev, ↓reduceIte]
    match k, hk with
    | 0, _ => decide | 1, _ => decide | 2, _ => decide | 3, _ => decide
  · have hodd : (q % 2 == 0) = false := Bool.eq_false_iff.mpr hev
    dsimp only [hxsCubicBasis, hxsBasisMul12]; simp only [hodd, ↓reduceIte, Bool.false_eq_true]
    match k, hk with
    | 0, _ => decide | 1, _ => decide | 2, _ => decide | 3, _ => decide

/-- **[HEADLINE MATH 1]** Every point `C(t)` (`t ∈ [0, 1]`) on `hxsGenQuarterArc s q` lies
**identically on the cylinder of radius `R`**, advances strictly monotonically in `z`, lies inside
its exact convex-hull 3D AABB, and joins consecutive quarter turns with exact `C⁰` & `C¹`
continuity in `CReal³`! -/
public theorem hxs_quarter_arc_on_cylinder_and_mono {s : HxsSpecModel} (hs : HxsSpecValid s)
    (q : Nat) :
    let arc := hxsGenQuarterArc s q
    (∀ t : CReal, hxsUnit01 t →
      (0 : CReal) < hxsEvalCubicDenom arc.pts t ∧
      hxsDistAxisSq s.frame (hxsEvalCubicReal arc.pts t) =
        hxsOfInt s.radius * hxsOfInt s.radius ∧
      hxsAxialCoord s.frame (hxsEvalCubicReal arc.pts t) =
        ((hxsOfInt (q : Int) + t) * hxsOfInt s.pitch) / (4 : CReal) ∧
      HxsInBox3Real (hxsEvalCubicReal arc.pts t) arc.aabb) ∧
    (∀ t1 t2 : CReal, t1 < t2 →
      hxsAxialCoord s.frame (hxsEvalCubicReal arc.pts t1) <
      hxsAxialCoord s.frame (hxsEvalCubicReal arc.pts t2)) ∧
    hxsEvalCubicReal arc.pts 1 = hxsEvalCubicReal (hxsGenQuarterArc s (q + 1)).pts 0 ∧
    hxsCubicDeriv1Real arc.pts = hxsCubicDeriv0Real (hxsGenQuarterArc s (q + 1)).pts := by
  have hsPos : 0 < s.frame.frameScale := by have := hs.1.1; omega
  have hBox := hxs_boxOfScaledPts_encloses
    (pt0 := hxsHelixPt s q 0 s.radius 0 1) (mul0 := hxsBasisMul12 q 0)
    (rest := [ (hxsHelixPt s q 1 s.radius 0 1, hxsBasisMul12 q 1),
               (hxsHelixPt s q 2 s.radius 0 1, hxsBasisMul12 q 2),
               (hxsHelixPt s q 3 s.radius 0 1, hxsBasisMul12 q 3) ])
    (sd := 48 * s.frame.frameScale)
  refine ⟨fun t ht => ?_, fun t1 t2 hlt => ?_, ?_, hxs_quarter_arc_c1_join hs q⟩
  · have hcl := hxs_quarter_arc_eval_closed hs q t
    have hbi := hxs_cubic_basis_identities q t
    have hWNe : hxsBasisW q t ≠ 0 := hbi.1.2.symm
    have hdec := hxs_quarter_world_decomp hs q
      (hxsOfInt s.radius * (hxsBasisX q t / hxsBasisW q t))
      (hxsOfInt s.radius * (hxsBasisY q t / hxsBasisW q t))
      (((hxsOfInt (q : Int) + t) * hxsOfInt s.pitch) / (4 : CReal))
    refine ⟨hcl.1, ?_, ?_, ?_⟩
    · rw [hcl.2, hdec.1]; have hxy := hbi.2.1; grind
    · rw [hcl.2, hdec.2]
    · have hsdEq : (hxsGenQuarterArc s q).aabb.scaleDen = 48 * s.frame.frameScale := hBox.1
      have hsdPos : 0 < (hxsGenQuarterArc s q).aabb.scaleDen := by rw [hsdEq]; omega
      refine hxs_cubic_convex_hull ht hsdPos hcl.1 ?_
      intro k hk
      have hmul := hxs_basis_wk_mul12 q k hk
      have hmem : (hxsHelixPt s q k s.radius 0 1, hxsBasisMul12 q k) ∈
          [ (hxsHelixPt s q 0 s.radius 0 1, hxsBasisMul12 q 0),
            (hxsHelixPt s q 1 s.radius 0 1, hxsBasisMul12 q 1),
            (hxsHelixPt s q 2 s.radius 0 1, hxsBasisMul12 q 2),
            (hxsHelixPt s q 3 s.radius 0 1, hxsBasisMul12 q 3) ] := by
        match k, hk with | 0, _ => simp | 1, _ => simp | 2, _ => simp | 3, _ => simp
      have hptEq : hxsCtrlPtGet (hxsGenQuarterArc s q).pts k = hxsHelixPt s q k s.radius 0 1 := by
        match k, hk with | 0, _ => rfl | 1, _ => rfl | 2, _ => rfl | 3, _ => rfl
      have hbd := hBox.2.2.2.2 _ _ hmem
      rw [hptEq]
      refine hxs_scaled_box_implies_cross ?_ ?_ hbd.1 hbd.2.1 hbd.2.2.1 hbd.2.2.2.1
        hbd.2.2.2.2.1 hbd.2.2.2.2.2
      · change 0 < (hxsCubicBasis q k).1 * 1 * 4 * s.frame.frameScale
        exact hxs_int_mul_pos (hxs_int_mul_pos (hxs_int_mul_pos hmul.2 (by decide)) (by decide))
          hsPos
      · change (hxsCubicBasis q k).1 * 1 * 4 * s.frame.frameScale * hxsBasisMul12 q k =
          (hxsGenQuarterArc s q).aabb.scaleDen
        rw [hsdEq]; grind
  · have hcl1 := hxs_quarter_arc_eval_closed hs q t1
    have hcl2 := hxs_quarter_arc_eval_closed hs q t2
    have hdec1 := hxs_quarter_world_decomp hs q
      (hxsOfInt s.radius * (hxsBasisX q t1 / hxsBasisW q t1))
      (hxsOfInt s.radius * (hxsBasisY q t1 / hxsBasisW q t1))
      (((hxsOfInt (q : Int) + t1) * hxsOfInt s.pitch) / (4 : CReal))
    have hdec2 := hxs_quarter_world_decomp hs q
      (hxsOfInt s.radius * (hxsBasisX q t2 / hxsBasisW q t2))
      (hxsOfInt s.radius * (hxsBasisY q t2 / hxsBasisW q t2))
      (((hxsOfInt (q : Int) + t2) * hxsOfInt s.pitch) / (4 : CReal))
    rw [hcl1.2, hcl2.2, hdec1.2, hdec2.2]
    apply hxs_c_lt_of_sub_pos
    have hdiff : ((hxsOfInt (q : Int) + t2) * hxsOfInt s.pitch) / (4 : CReal) -
        ((hxsOfInt (q : Int) + t1) * hxsOfInt s.pitch) / (4 : CReal) =
        ((t2 - t1) * hxsOfInt s.pitch) / (4 : CReal) := by grind
    rw [hdiff]
    exact hxs_c_div_pos (hxs_c_mul_pos (hxs_c_sub_pos hlt)
      (hxs_ofInt_pos (by have := hs.2.2.2.1; omega))) (hxs_ofInt_pos (by decide : (0 : Int) < 4))
  · have hseam := hxs_helixPt_seam_eq s q s.radius 0 1
    have hwPos : (0 : CReal) < hxsOfInt (hxsHelixPt s q 3 s.radius 0 1).w := by
      have hwk := (hxs_basis_wk_mul12 q 3 (by omega)).2
      exact hxs_ofInt_pos (hxs_int_mul_pos
        (hxs_int_mul_pos (hxs_int_mul_pos hwk (by decide)) (by decide)) hsPos)
    have hwNe : hxsOfInt (hxsHelixPt s q 3 s.radius 0 1).w ≠ 0 := hwPos.2.symm
    unfold hxsEvalCubicReal hxsEvalCubicDenom hxsGenQuarterArc hxsCtrlPtGet hxsBern3
    simp only [List.getElem?_cons_zero, List.getElem?_cons_succ]
    rw [← hseam]
    refine Prod.ext (by grind) (Prod.ext (by grind) (by grind))

/-! ## 5. Headline Theorem 2 — Helical Thread / Coil-Spring Patch Disjointness & Convex Hull -/

private theorem hxs_wp_mul12_exact {wp : Int} (hwp : HxsWpValid wp) :
    wp * hxsWpMul12 wp = 12 ∧ 0 < wp ∧ 0 < hxsWpMul12 wp := by
  rcases hwp with rfl | rfl | rfl | rfl | rfl <;> decide

private theorem hxs_normProfile_valid {s : HxsSpecModel} {prof : HxsProfileModel}
    (hp : HxsProfileValid s prof) :
    let np := hxsNormProfile prof
    HxsProfPtValid s np.1.1 np.1.2.1 np.1.2.2 ∧
    HxsProfPtValid s np.2.1.1 np.2.1.2.1 np.2.1.2.2 ∧
    HxsProfPtValid s np.2.2.1 np.2.2.2.1 np.2.2.2.2 := by
  rcases hp with ⟨hk, hwp0, hwp2, hv0, hv2⟩ | ⟨hk, hv0, hv1, hv2⟩
  · dsimp only [hxsNormProfile]; simp only [hk, beq_self_eq_true, ↓reduceIte]
    rcases hv0 with ⟨_, hr0lo, hr0hi, hz0lo, hz0hi⟩
    rcases hv2 with ⟨_, hr2lo, hr2hi, hz2lo, hz2hi⟩
    refine ⟨⟨Or.inr (Or.inl rfl), by omega, by omega, by omega, by omega⟩,
            ⟨Or.inr (Or.inl rfl), by omega, by omega, by omega, by omega⟩,
            ⟨Or.inr (Or.inl rfl), by omega, by omega, by omega, by omega⟩⟩
  · have hne : (prof.profileKind == 0) = false := by simp [hk]
    dsimp only [hxsNormProfile]; rw [hne]; exact ⟨hv0, hv1, hv2⟩

private theorem hxs_profile_denom_pos {s : HxsSpecModel} {prof : HxsProfileModel}
    (hp : HxsProfileValid s prof) {v : CReal} (hv : hxsUnit01 v) :
    let np := hxsNormProfile prof
    (0 : CReal) < hxsBern2 0 v * hxsOfInt np.1.2.2 + hxsBern2 1 v * hxsOfInt np.2.1.2.2 +
      hxsBern2 2 v * hxsOfInt np.2.2.2.2 := by
  have hnv := hxs_normProfile_valid hp
  have hw0 : (1 : CReal) ≤ hxsOfInt (hxsNormProfile prof).1.2.2 := by
    have h := (hxs_wp_mul12_exact hnv.1.1).2.1
    simpa only [hxs_ofInt_1] using hxs_ofInt_le (show (1 : Int) ≤ _ by omega)
  have hw1 : (1 : CReal) ≤ hxsOfInt (hxsNormProfile prof).2.1.2.2 := by
    have h := (hxs_wp_mul12_exact hnv.2.1.1).2.1
    simpa only [hxs_ofInt_1] using hxs_ofInt_le (show (1 : Int) ≤ _ by omega)
  have hw2 : (1 : CReal) ≤ hxsOfInt (hxsNormProfile prof).2.2.2.2 := by
    have h := (hxs_wp_mul12_exact hnv.2.2.1).2.1
    simpa only [hxs_ofInt_1] using hxs_ofInt_le (show (1 : Int) ≤ _ by omega)
  have h1 := CReal.mul_le_mul_of_nonneg_left hw0 (hxs_bern2_nonneg hv 0)
  have h2 := CReal.mul_le_mul_of_nonneg_left hw1 (hxs_bern2_nonneg hv 1)
  have h3 := CReal.mul_le_mul_of_nonneg_left hw2 (hxs_bern2_nonneg hv 2)
  have hsum := hxs_c_add_le (hxs_c_add_le h1 h2) h3
  have h1eq : hxsBern2 0 v * 1 + hxsBern2 1 v * 1 + hxsBern2 2 v * 1 = (1 : CReal) := by
    have := hxs_bern2_sum v; grind
  rw [h1eq] at hsum
  exact hxs_c_lt_of_lt_le (hxs_ofInt_pos (by decide : (0 : Int) < 1)) hsum

private theorem hxs_profile_z_bounds {s : HxsSpecModel} {prof : HxsProfileModel}
    (hp : HxsProfileValid s prof) {v : CReal} (hv : hxsUnit01 v) :
    (0 : CReal) ≤ hxsEvalProfileZReal prof v ∧
    hxsEvalProfileZReal prof v ≤ hxsOfInt s.profileZHeight := by
  have hnv := hxs_normProfile_valid hp
  have hden := hxs_profile_denom_pos hp hv
  have h1pos : (0 : CReal) < (1 : CReal) := hxs_ofInt_pos (by decide : (0 : Int) < 1)
  have hpt : ∀ {wz wp : Int}, 0 ≤ wz → wz ≤ s.profileZHeight * wp →
      (0 : CReal) * hxsOfInt wp ≤ hxsOfInt wz * (1 : CReal) ∧
      hxsOfInt wz * (1 : CReal) ≤ hxsOfInt s.profileZHeight * hxsOfInt wp := by
    intro wz wp hlo hhi
    rw [CReal.zero_mul, CReal.mul_one]
    exact ⟨hxs_ofInt_le hlo, by simpa only [hxs_ofInt_mul] using hxs_ofInt_le hhi⟩
  have c0 := hxs_convex_axis_step (hxs_bern2_nonneg hv 0)
    (hpt hnv.1.2.2.2.1 hnv.1.2.2.2.2).1 (hpt hnv.1.2.2.2.1 hnv.1.2.2.2.2).2
  have c1 := hxs_convex_axis_step (hxs_bern2_nonneg hv 1)
    (hpt hnv.2.1.2.2.2.1 hnv.2.1.2.2.2.2).1 (hpt hnv.2.1.2.2.2.1 hnv.2.1.2.2.2.2).2
  have c2 := hxs_convex_axis_step (hxs_bern2_nonneg hv 2)
    (hpt hnv.2.2.2.2.2.1 hnv.2.2.2.2.2.2).1 (hpt hnv.2.2.2.2.2.1 hnv.2.2.2.2.2.2).2
  have hsum := hxs_c_sum3_bound c0 c1 c2
  have hres := hxs_c_div_le_div h1pos hden hsum.1 hsum.2
  have h0 : (0 : CReal) / (1 : CReal) = 0 := by grind
  have h1 : hxsOfInt s.profileZHeight / (1 : CReal) = hxsOfInt s.profileZHeight := by grind
  rw [h0, h1] at hres
  exact hres

private theorem hxs_thread_patch_eval_closed {s : HxsSpecModel} (hs : HxsSpecValid s)
    {prof : HxsProfileModel} (hp : HxsProfileValid s prof) (q : Nat) {u v : CReal}
    (hv : hxsUnit01 v) :
    let tp := hxsSweepThreadPatch s q prof
    let ab := hxsQuarterAxes s q
    let wq := hxsBasisW q u
    let rv := hxsEvalProfileRReal prof v
    let zv := hxsEvalProfileZReal prof v
    let xc := rv * (hxsBasisX q u / wq)
    let yc := rv * (hxsBasisY q u / wq)
    let zc := zv + ((hxsOfInt (q : Int) + u) * hxsOfInt s.pitch) / (4 : CReal)
    let sc := hxsOfInt s.frame.frameScale
    (0 : CReal) < hxsEvalThreadPatchDenom tp.pts u v ∧
    hxsEvalThreadPatchReal tp.pts u v =
      ( hxsOfInt s.frame.ox + (xc * hxsOfInt ab.1.1 + yc * hxsOfInt ab.2.1 +
        zc * hxsOfInt s.frame.wx) / sc,
        hxsOfInt s.frame.oy + (xc * hxsOfInt ab.1.2.1 + yc * hxsOfInt ab.2.2.1 +
          zc * hxsOfInt s.frame.wy) / sc,
        hxsOfInt s.frame.oz + (xc * hxsOfInt ab.1.2.2 + yc * hxsOfInt ab.2.2.2 +
          zc * hxsOfInt s.frame.wz) / sc ) := by
  have hbi := hxs_cubic_basis_identities q u
  have hwpPos := hxs_profile_denom_pos hp hv
  have hsPos : (0 : CReal) < hxsOfInt s.frame.frameScale := hxs_ofInt_pos (by have := hs.1.1; omega)
  have h4Pos : (0 : CReal) < (4 : CReal) := hxs_ofInt_pos (by decide : (0 : Int) < 4)
  let np := hxsNormProfile prof
  let wpv := hxsBern2 0 v * hxsOfInt np.1.2.2 + hxsBern2 1 v * hxsOfInt np.2.1.2.2 +
             hxsBern2 2 v * hxsOfInt np.2.2.2.2
  let wrv := hxsBern2 0 v * hxsOfInt np.1.1 + hxsBern2 1 v * hxsOfInt np.2.1.1 +
             hxsBern2 2 v * hxsOfInt np.2.2.1
  let wzv := hxsBern2 0 v * hxsOfInt np.1.2.1 + hxsBern2 1 v * hxsOfInt np.2.1.2.1 +
             hxsBern2 2 v * hxsOfInt np.2.2.2.1
  have hDenEq : hxsEvalThreadPatchDenom (hxsSweepThreadPatch s q prof).pts u v =
      (4 : CReal) * hxsOfInt s.frame.frameScale * hxsBasisW q u * wpv := by
    unfold hxsEvalThreadPatchDenom hxsGrid32Sum hxsSweepThreadPatch hxsHelixPt hxsCtrlPtGet
      hxsBasisW
    simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, hxs_ofInt_mul, hxs_ofInt_4]
    grind
  have hDenPos : (0 : CReal) < hxsEvalThreadPatchDenom (hxsSweepThreadPatch s q prof).pts u v := by
    rw [hDenEq]; exact hxs_c_mul_pos (hxs_c_mul_pos (hxs_c_mul_pos h4Pos hsPos) hbi.1) hwpPos
  have hWNe : hxsBasisW q u ≠ 0 := hbi.1.2.symm
  have hWpNe : wpv ≠ 0 := hwpPos.2.symm
  have hsNe : hxsOfInt s.frame.frameScale ≠ 0 := hsPos.2.symm
  have hRowCol : ∀ (o a b wv : Int) (k : Nat),
      let pt := fun wr wz wp =>
        hxsOfInt ((hxsCubicBasis q k).1 * wp * 4 * s.frame.frameScale * o +
          4 * ((hxsCubicBasis q k).2.1 * a + (hxsCubicBasis q k).2.2.1 * b) * wr +
          ((hxsCubicBasis q k).1 * (4 * wz + wp * (q : Int) * s.pitch) +
            (hxsCubicBasis q k).2.2.2 * wp * s.pitch) * wv)
      hxsBern2 0 v * pt np.1.1 np.1.2.1 np.1.2.2 +
      hxsBern2 1 v * pt np.2.1.1 np.2.1.2.1 np.2.1.2.2 +
      hxsBern2 2 v * pt np.2.2.1 np.2.2.2.1 np.2.2.2.2 =
      hxsOfInt (hxsCubicBasis q k).1 * wpv * (4 : CReal) * hxsOfInt s.frame.frameScale *
        hxsOfInt o +
      (4 : CReal) * (hxsOfInt (hxsCubicBasis q k).2.1 * hxsOfInt a +
        hxsOfInt (hxsCubicBasis q k).2.2.1 * hxsOfInt b) * wrv +
      (hxsOfInt (hxsCubicBasis q k).1 * ((4 : CReal) * wzv +
        wpv * hxsOfInt (q : Int) * hxsOfInt s.pitch) +
        hxsOfInt (hxsCubicBasis q k).2.2.2 * wpv * hxsOfInt s.pitch) * hxsOfInt wv := by
    intro o a b wv k
    simp only [hxs_ofInt_add, hxs_ofInt_mul, hxs_ofInt_4]
    grind
  refine ⟨hDenPos, ?_⟩
  unfold hxsEvalThreadPatchReal hxsGrid32Sum hxsEvalProfileRReal hxsEvalProfileZReal
  rw [hDenEq]
  dsimp only [hxsSweepThreadPatch, hxsHelixPt, hxsCtrlPtGet,
    List.getElem?_cons_zero, List.getElem?_cons_succ]
  have hAxis : ∀ (o a b wv : Int),
      let pt := fun k wr wz wp =>
        hxsOfInt ((hxsCubicBasis q k).1 * wp * 4 * s.frame.frameScale * o +
          4 * ((hxsCubicBasis q k).2.1 * a + (hxsCubicBasis q k).2.2.1 * b) * wr +
          ((hxsCubicBasis q k).1 * (4 * wz + wp * (q : Int) * s.pitch) +
            (hxsCubicBasis q k).2.2.2 * wp * s.pitch) * wv)
      (hxsBern3 0 u * (hxsBern2 0 v * pt 0 np.1.1 np.1.2.1 np.1.2.2 +
                       hxsBern2 1 v * pt 0 np.2.1.1 np.2.1.2.1 np.2.1.2.2 +
                       hxsBern2 2 v * pt 0 np.2.2.1 np.2.2.2.1 np.2.2.2.2) +
       hxsBern3 1 u * (hxsBern2 0 v * pt 1 np.1.1 np.1.2.1 np.1.2.2 +
                       hxsBern2 1 v * pt 1 np.2.1.1 np.2.1.2.1 np.2.1.2.2 +
                       hxsBern2 2 v * pt 1 np.2.2.1 np.2.2.2.1 np.2.2.2.2) +
       hxsBern3 2 u * (hxsBern2 0 v * pt 2 np.1.1 np.1.2.1 np.1.2.2 +
                       hxsBern2 1 v * pt 2 np.2.1.1 np.2.1.2.1 np.2.1.2.2 +
                       hxsBern2 2 v * pt 2 np.2.2.1 np.2.2.2.1 np.2.2.2.2) +
       hxsBern3 3 u * (hxsBern2 0 v * pt 3 np.1.1 np.1.2.1 np.1.2.2 +
                       hxsBern2 1 v * pt 3 np.2.1.1 np.2.1.2.1 np.2.1.2.2 +
                       hxsBern2 2 v * pt 3 np.2.2.1 np.2.2.2.1 np.2.2.2.2)) /
        ((4 : CReal) * hxsOfInt s.frame.frameScale * hxsBasisW q u * wpv) =
      hxsOfInt o +
        ((wrv / wpv) * (hxsBasisX q u / hxsBasisW q u) * hxsOfInt a +
         (wrv / wpv) * (hxsBasisY q u / hxsBasisW q u) * hxsOfInt b +
         (wzv / wpv + ((hxsOfInt (q : Int) + u) * hxsOfInt s.pitch) / (4 : CReal)) * hxsOfInt wv) /
          hxsOfInt s.frame.frameScale := by
    intro o a b wv
    dsimp only
    rw [hRowCol o a b wv 0, hRowCol o a b wv 1, hRowCol o a b wv 2, hRowCol o a b wv 3]
    exact hxs_helix_axis_factor q u (hxsOfInt s.frame.frameScale) (hxsOfInt o)
      (hxsOfInt a) (hxsOfInt b) (hxsOfInt wv) wrv wzv wpv (hxsOfInt s.pitch) hsNe hWNe hWpNe
  exact Prod.ext (hAxis _ _ _ _) (Prod.ext (hAxis _ _ _ _) (hAxis _ _ _ _))

private theorem hxs_helixPt_bounds {s : HxsSpecModel} (hs : HxsSpecValid s) {q k : Nat}
    (hq : (q : Int) < s.nQuarters) (hk : k < 4) {wr wz wp : Int} (hp : HxsProfPtValid s wr wz wp) :
    let pt := hxsHelixPt s q k wr wz wp
    (1 : Int) ≤ pt.w ∧ pt.w ≤ 147456 ∧
    hxsInPtBound pt.wx ∧ hxsInPtBound pt.wy ∧ hxsInPtBound pt.wz := by
  rcases hs with ⟨⟨hs1, hs2, hox, hoy, hoz, hux, huy, huz, hvx, hvy, hvz, hwx, hwy, hwz, _⟩,
    hr1, hr2, hp1, hp2, hnq1, hnq2, hh, hrmin1, hrmin2, hrmax1, hrmax2, hrmLt, hzh1, hzh2, hzhLt⟩
  rcases hp with ⟨hwp, hwrlo, hwrhi, hwzlo, hwzhi⟩
  have hwpBd : (1 : Int) ≤ wp ∧ wp ≤ 6 := by
    rcases hwp with rfl | rfl | rfl | rfl | rfl <;> omega
  have hcb : (3 : Int) ≤ (hxsCubicBasis q k).1 ∧ (hxsCubicBasis q k).1 ≤ 6 ∧
      (0 : Int) ≤ (hxsCubicBasis q k).2.1 ∧ (hxsCubicBasis q k).2.1 ≤ 6 ∧
      (0 : Int) ≤ (hxsCubicBasis q k).2.2.1 ∧ (hxsCubicBasis q k).2.2.1 ≤ 6 ∧
      (0 : Int) ≤ (hxsCubicBasis q k).2.2.2 ∧ (hxsCubicBasis q k).2.2.2 ≤ 6 := by
    by_cases hev : (q % 2 == 0) = true
    · dsimp only [hxsCubicBasis]; rw [hev]
      match k, hk with | 0, _ => decide | 1, _ => decide | 2, _ => decide | 3, _ => decide
    · have hodd : (q % 2 == 0) = false := Bool.eq_false_iff.mpr hev
      dsimp only [hxsCubicBasis]; rw [hodd]
      match k, hk with | 0, _ => decide | 1, _ => decide | 2, _ => decide | 3, _ => decide
  have hwOutBd : (12 : Int) ≤ (hxsCubicBasis q k).1 * wp * 4 * s.frame.frameScale ∧
      (hxsCubicBasis q k).1 * wp * 4 * s.frame.frameScale ≤ 147456 := by
    have h1 := hxs_int_mul_nonneg_bd hcb.1 hcb.2.1 (by omega) hwpBd.1 hwpBd.2 (by omega)
    have h2 := hxs_int_mul_nonneg_bd (by omega : (12 : Int) ≤ (hxsCubicBasis q k).1 * wp * 4)
      (by omega : (hxsCubicBasis q k).1 * wp * 4 ≤ 144) (by omega) hs1 hs2 (by omega)
    exact ⟨by omega, by omega⟩
  have hwrBd : (0 : Int) ≤ wr ∧ wr ≤ 196608 := by
    have h1 := hxs_int_mul_nonneg_bd (by omega : (0 : Int) ≤ s.radius - s.profileRMin)
      (by omega : s.radius - s.profileRMin ≤ 32768) (by omega) hwpBd.1 hwpBd.2 (by omega)
    have h2 := hxs_int_mul_nonneg_bd (by omega : (0 : Int) ≤ s.radius + s.profileRMax)
      (by omega : s.radius + s.profileRMax ≤ 32768) (by omega) hwpBd.1 hwpBd.2 (by omega)
    exact ⟨by omega, by omega⟩
  have hwzBd : (0 : Int) ≤ wz ∧ wz ≤ 98304 := by
    have h2 := hxs_int_mul_nonneg_bd hzh1 hzh2 (by omega) hwpBd.1 hwpBd.2 (by omega)
    exact ⟨hwzlo, by omega⟩
  have hqBd : (0 : Int) ≤ (q : Int) ∧ (q : Int) ≤ 127 := by omega
  have hqpBd : (0 : Int) ≤ wp * (q : Int) * s.pitch ∧ wp * (q : Int) * s.pitch ≤ 12484608 := by
    have h1 := hxs_int_mul_nonneg_bd hwpBd.1 hwpBd.2 (by omega) hqBd.1 hqBd.2 (by omega)
    have h2 := hxs_int_mul_nonneg_bd h1.1 h1.2 (by omega) hp1 hp2 (by omega)
    exact ⟨by omega, by omega⟩
  have hzcBd : (0 : Int) ≤ (hxsCubicBasis q k).1 * (4 * wz + wp * (q : Int) * s.pitch) +
        (hxsCubicBasis q k).2.2.2 * wp * s.pitch ∧
      (hxsCubicBasis q k).1 * (4 * wz + wp * (q : Int) * s.pitch) +
        (hxsCubicBasis q k).2.2.2 * wp * s.pitch ≤ 79000000 := by
    have h1 := hxs_int_mul_nonneg_bd hcb.1 hcb.2.1 (by omega)
      (by omega : (0 : Int) ≤ 4 * wz + wp * (q : Int) * s.pitch)
      (by omega : 4 * wz + wp * (q : Int) * s.pitch ≤ 12877824) (by omega)
    have h2 := hxs_int_mul_nonneg_bd hcb.2.2.2.2.2.2.1 hcb.2.2.2.2.2.2.2 (by omega)
      hwpBd.1 hwpBd.2 (by omega)
    have h3 := hxs_int_mul_nonneg_bd h2.1 h2.2 (by omega) hp1 hp2 (by omega)
    exact ⟨by omega, by omega⟩
  have haxBd : ∀ a b : Int, (-1024 : Int) ≤ a → a ≤ 1024 → (-1024 : Int) ≤ b → b ≤ 1024 →
      ∀ o wv : Int, hxsInCoordBound o → hxsInAxisBound wv →
      hxsInPtBound ((hxsCubicBasis q k).1 * wp * 4 * s.frame.frameScale * o +
        4 * ((hxsCubicBasis q k).2.1 * a + (hxsCubicBasis q k).2.2.1 * b) * wr +
        ((hxsCubicBasis q k).1 * (4 * wz + wp * (q : Int) * s.pitch) +
          (hxsCubicBasis q k).2.2.2 * wp * s.pitch) * wv) := by
    intro a b ha1 ha2 hb1 hb2 o wv ⟨ho1, ho2⟩ ⟨hw1, hw2⟩
    have ht1 := hxs_int_mul_symm_bd (by omega : (-147456 : Int) ≤ _) hwOutBd.2 (by omega)
      ho1 ho2 (by omega)
    have hxa := hxs_int_mul_symm_bd (by omega : (-6 : Int) ≤ (hxsCubicBasis q k).2.1)
      hcb.2.2.2.1 (by omega) ha1 ha2 (by omega)
    have hyb := hxs_int_mul_symm_bd (by omega : (-6 : Int) ≤ (hxsCubicBasis q k).2.2.1)
      hcb.2.2.2.2.2.1 (by omega) hb1 hb2 (by omega)
    have ht2 := hxs_int_mul_symm_bd
      (by omega : (-49152 : Int) ≤ 4 * ((hxsCubicBasis q k).2.1 * a +
        (hxsCubicBasis q k).2.2.1 * b))
      (by omega : 4 * ((hxsCubicBasis q k).2.1 * a + (hxsCubicBasis q k).2.2.1 * b) ≤ 49152)
      (by omega) (by omega : (-196608 : Int) ≤ wr) hwrBd.2 (by omega)
    have ht3 := hxs_int_mul_symm_bd (by omega : (-79000000 : Int) ≤ _) hzcBd.2 (by omega)
      hw1 hw2 (by omega)
    unfold hxsInPtBound; exact ⟨by omega, by omega⟩
  have hvhx : (-1024 : Int) ≤ s.handedness * s.frame.vx ∧ s.handedness * s.frame.vx ≤ 1024 := by
    rcases hh with hh | hh <;> rw [hh] <;> unfold hxsInAxisBound at hvx <;> omega
  have hvhy : (-1024 : Int) ≤ s.handedness * s.frame.vy ∧ s.handedness * s.frame.vy ≤ 1024 := by
    rcases hh with hh | hh <;> rw [hh] <;> unfold hxsInAxisBound at hvy <;> omega
  have hvhz : (-1024 : Int) ≤ s.handedness * s.frame.vz ∧ s.handedness * s.frame.vz ≤ 1024 := by
    rcases hh with hh | hh <;> rw [hh] <;> unfold hxsInAxisBound at hvz <;> omega
  have hmod : q % 4 = 0 ∨ q % 4 = 1 ∨ q % 4 = 2 ∨ q % 4 = 3 := by omega
  dsimp only [hxsHelixPt]
  refine ⟨by omega, hwOutBd.2, ?_, ?_, ?_⟩
  · dsimp only [hxsQuarterAxes]; rcases hmod with hq4 | hq4 | hq4 | hq4 <;> simp only [hq4] <;>
    exact haxBd _ _ (by unfold hxsInAxisBound at *; omega) (by unfold hxsInAxisBound at *; omega)
      (by unfold hxsInAxisBound at *; omega) (by unfold hxsInAxisBound at *; omega) _ _ hox hwx
  · dsimp only [hxsQuarterAxes]; rcases hmod with hq4 | hq4 | hq4 | hq4 <;> simp only [hq4] <;>
    exact haxBd _ _ (by unfold hxsInAxisBound at *; omega) (by unfold hxsInAxisBound at *; omega)
      (by unfold hxsInAxisBound at *; omega) (by unfold hxsInAxisBound at *; omega) _ _ hoy hwy
  · dsimp only [hxsQuarterAxes]; rcases hmod with hq4 | hq4 | hq4 | hq4 <;> simp only [hq4] <;>
    exact haxBd _ _ (by unfold hxsInAxisBound at *; omega) (by unfold hxsInAxisBound at *; omega)
      (by unfold hxsInAxisBound at *; omega) (by unfold hxsInAxisBound at *; omega) _ _ hoz hwz

public theorem hxs_thread_patch_aabb_valid {s : HxsSpecModel} (hs : HxsSpecValid s)
    {prof : HxsProfileModel} (hp : HxsProfileValid s prof) {q : Nat}
    (hq : (q : Int) < s.nQuarters) :
    HxsPatchAabbValid (hxsSweepThreadPatch s q prof) (576 * s.frame.frameScale) := by
  have hnv := hxs_normProfile_valid hp
  let p0 := (hxsNormProfile prof).1
  let p1 := (hxsNormProfile prof).2.1
  let p2 := (hxsNormProfile prof).2.2
  let scaled :=
    [ (hxsHelixPt s q 0 p0.1 p0.2.1 p0.2.2, hxsBasisMul12 q 0 * hxsWpMul12 p0.2.2),
      (hxsHelixPt s q 1 p0.1 p0.2.1 p0.2.2, hxsBasisMul12 q 1 * hxsWpMul12 p0.2.2),
      (hxsHelixPt s q 2 p0.1 p0.2.1 p0.2.2, hxsBasisMul12 q 2 * hxsWpMul12 p0.2.2),
      (hxsHelixPt s q 3 p0.1 p0.2.1 p0.2.2, hxsBasisMul12 q 3 * hxsWpMul12 p0.2.2),
      (hxsHelixPt s q 0 p1.1 p1.2.1 p1.2.2, hxsBasisMul12 q 0 * hxsWpMul12 p1.2.2),
      (hxsHelixPt s q 1 p1.1 p1.2.1 p1.2.2, hxsBasisMul12 q 1 * hxsWpMul12 p1.2.2),
      (hxsHelixPt s q 2 p1.1 p1.2.1 p1.2.2, hxsBasisMul12 q 2 * hxsWpMul12 p1.2.2),
      (hxsHelixPt s q 3 p1.1 p1.2.1 p1.2.2, hxsBasisMul12 q 3 * hxsWpMul12 p1.2.2),
      (hxsHelixPt s q 0 p2.1 p2.2.1 p2.2.2, hxsBasisMul12 q 0 * hxsWpMul12 p2.2.2),
      (hxsHelixPt s q 1 p2.1 p2.2.1 p2.2.2, hxsBasisMul12 q 1 * hxsWpMul12 p2.2.2),
      (hxsHelixPt s q 2 p2.1 p2.2.1 p2.2.2, hxsBasisMul12 q 2 * hxsWpMul12 p2.2.2),
      (hxsHelixPt s q 3 p2.1 p2.2.1 p2.2.2, hxsBasisMul12 q 3 * hxsWpMul12 p2.2.2) ]
  have hBox := hxs_boxOfScaledPts_encloses
    (pt0 := hxsHelixPt s q 0 p0.1 p0.2.1 p0.2.2)
    (mul0 := hxsBasisMul12 q 0 * hxsWpMul12 p0.2.2)
    (rest := scaled.tail) (sd := 576 * s.frame.frameScale)
  have hScaledBd : ∀ pt mul, (pt, mul) ∈ scaled →
      hxsInAabbBound (pt.wx * mul) ∧ hxsInAabbBound (pt.wy * mul) ∧
        hxsInAabbBound (pt.wz * mul) := by
    have hptMul : ∀ i, i < 4 → ∀ wr wz wp, HxsProfPtValid s wr wz wp →
        let pt := hxsHelixPt s q i wr wz wp
        let m := hxsBasisMul12 q i * hxsWpMul12 wp
        hxsInAabbBound (pt.wx * m) ∧ hxsInAabbBound (pt.wy * m) ∧ hxsInAabbBound (pt.wz * m) := by
      intro i hi wr wz wp hpp
      have hpb := hxs_helixPt_bounds hs hq hi hpp
      have hm1 : (1 : Int) ≤ hxsBasisMul12 q i ∧ hxsBasisMul12 q i ≤ 4 := by
        by_cases hev : (q % 2 == 0) = true
        · dsimp only [hxsBasisMul12]; simp only [hev, ↓reduceIte]
          match i, hi with | 0, _ => decide | 1, _ => decide | 2, _ => decide | 3, _ => decide
        · have hodd : (q % 2 == 0) = false := Bool.eq_false_iff.mpr hev
          dsimp only [hxsBasisMul12]; simp only [hodd, ↓reduceIte, Bool.false_eq_true]
          match i, hi with | 0, _ => decide | 1, _ => decide | 2, _ => decide | 3, _ => decide
      have hm2 : (1 : Int) ≤ hxsWpMul12 wp ∧ hxsWpMul12 wp ≤ 12 := by
        rcases hpp.1 with rfl | rfl | rfl | rfl | rfl <;> decide
      have hm := hxs_int_mul_nonneg_bd hm1.1 hm1.2 (by omega) hm2.1 hm2.2 (by omega)
      unfold hxsInPtBound at hpb; unfold hxsInAabbBound
      have bx := hxs_int_mul_symm_bd hpb.2.2.1.1 hpb.2.2.1.2 (by omega)
        (by omega : (-48 : Int) ≤ _) hm.2 (by omega)
      have by_ := hxs_int_mul_symm_bd hpb.2.2.2.1.1 hpb.2.2.2.1.2 (by omega)
        (by omega : (-48 : Int) ≤ _) hm.2 (by omega)
      have bz := hxs_int_mul_symm_bd hpb.2.2.2.2.1 hpb.2.2.2.2.2 (by omega)
        (by omega : (-48 : Int) ≤ _) hm.2 (by omega)
      exact ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩
    intro pt mul hmem
    simp only [scaled, List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with h | h | h | h | h | h | h | h | h | h | h | h <;>
      (injection h with h1 h2; subst h1 h2)
    · exact hptMul 0 (by omega) _ _ _ hnv.1
    · exact hptMul 1 (by omega) _ _ _ hnv.1
    · exact hptMul 2 (by omega) _ _ _ hnv.1
    · exact hptMul 3 (by omega) _ _ _ hnv.1
    · exact hptMul 0 (by omega) _ _ _ hnv.2.1
    · exact hptMul 1 (by omega) _ _ _ hnv.2.1
    · exact hptMul 2 (by omega) _ _ _ hnv.2.1
    · exact hptMul 3 (by omega) _ _ _ hnv.2.1
    · exact hptMul 0 (by omega) _ _ _ hnv.2.2
    · exact hptMul 1 (by omega) _ _ _ hnv.2.2
    · exact hptMul 2 (by omega) _ _ _ hnv.2.2
    · exact hptMul 3 (by omega) _ _ _ hnv.2.2
  have hBoxInBd : ∀ (xs : List (HxsCtrlPtModel × Int)) (b : HxsBox3Model),
      hxsInAabbBound b.xmin → hxsInAabbBound b.xmax →
      hxsInAabbBound b.ymin → hxsInAabbBound b.ymax →
      hxsInAabbBound b.zmin → hxsInAabbBound b.zmax →
      (∀ pt mul, (pt, mul) ∈ xs →
        hxsInAabbBound (pt.wx * mul) ∧ hxsInAabbBound (pt.wy * mul) ∧
          hxsInAabbBound (pt.wz * mul)) →
      let b' := xs.foldl (fun acc pm => hxsBoxStep acc pm.1 pm.2) b
      hxsInAabbBound b'.xmin ∧ hxsInAabbBound b'.xmax ∧
      hxsInAabbBound b'.ymin ∧ hxsInAabbBound b'.ymax ∧
      hxsInAabbBound b'.zmin ∧ hxsInAabbBound b'.zmax := by
    intro xs
    induction xs with
    | nil => intro b h1 h2 h3 h4 h5 h6 _; exact ⟨h1, h2, h3, h4, h5, h6⟩
    | cons hd tl ih =>
      intro b h1 h2 h3 h4 h5 h6 hall
      have hhd := hall hd.1 hd.2 (List.mem_cons_self ..)
      apply ih (hxsBoxStep b hd.1 hd.2)
      · dsimp only [hxsBoxStep]; split; exact hhd.1; exact h1
      · dsimp only [hxsBoxStep]; split; exact hhd.1; exact h2
      · dsimp only [hxsBoxStep]; split; exact hhd.2.1; exact h3
      · dsimp only [hxsBoxStep]; split; exact hhd.2.1; exact h4
      · dsimp only [hxsBoxStep]; split; exact hhd.2.2; exact h5
      · dsimp only [hxsBoxStep]; split; exact hhd.2.2; exact h6
      · intro pt mul hm; exact hall pt mul (List.mem_cons_of_mem _ hm)
  have h0bd := hScaledBd _ _ (List.mem_cons_self ..)
  have hAabbBd := hBoxInBd scaled.tail
    (hxsBoxInit (hxsHelixPt s q 0 p0.1 p0.2.1 p0.2.2) (hxsBasisMul12 q 0 * hxsWpMul12 p0.2.2)
      (576 * s.frame.frameScale))
    h0bd.1 h0bd.1 h0bd.2.1 h0bd.2.1 h0bd.2.2 h0bd.2.2
    fun pt mul hm => hScaledBd pt mul (List.mem_cons_of_mem _ hm)
  refine ⟨rfl, hBox.1, hAabbBd.1, hAabbBd.2.1, hAabbBd.2.2.1, hAabbBd.2.2.2.1,
    hAabbBd.2.2.2.2.1, hAabbBd.2.2.2.2.2, hBox.2.1, hBox.2.2.1, hBox.2.2.2.1, ?_⟩
  intro k hk
  have hPtOk : ∀ i, i < 4 → ∀ wr wz wp, HxsProfPtValid s wr wz wp →
      (hxsHelixPt s q i wr wz wp, hxsBasisMul12 q i * hxsWpMul12 wp) ∈ scaled →
      HxsCtrlPtInBox (hxsHelixPt s q i wr wz wp) (hxsSweepThreadPatch s q prof).aabb := by
    intro i hi wr wz wp hpp hmem
    have hpb := hxs_helixPt_bounds hs hq hi hpp
    have hbd := hBox.2.2.2.2 _ _ hmem
    have hwk := (hxs_basis_wk_mul12 q i hi).1
    have hwp := (hxs_wp_mul12_exact hpp.1).1
    have hmulEq : (hxsHelixPt s q i wr wz wp).w * (hxsBasisMul12 q i * hxsWpMul12 wp) =
        (hxsSweepThreadPatch s q prof).aabb.scaleDen := by
      have hsdEq : (hxsSweepThreadPatch s q prof).aabb.scaleDen = 576 * s.frame.frameScale := hBox.1
      rw [hsdEq]; change (hxsCubicBasis q i).1 * wp * 4 * s.frame.frameScale *
        (hxsBasisMul12 q i * hxsWpMul12 wp) = 576 * s.frame.frameScale
      grind
    have hcr := hxs_scaled_box_implies_cross (by omega) hmulEq hbd.1 hbd.2.1 hbd.2.2.1
      hbd.2.2.2.1 hbd.2.2.2.2.1 hbd.2.2.2.2.2
    exact ⟨hpb.1, hpb.2.1, hpb.2.2.1, hpb.2.2.2.1, hpb.2.2.2.2,
      hcr.1, hcr.2.1, hcr.2.2.1, hcr.2.2.2.1, hcr.2.2.2.2.1, hcr.2.2.2.2.2⟩
  match k, hk with
  | 0, _ => exact hPtOk 0 (by omega) _ _ _ hnv.1 (by simp [scaled, p0])
  | 1, _ => exact hPtOk 0 (by omega) _ _ _ hnv.2.1 (by simp [scaled, p1])
  | 2, _ => exact hPtOk 0 (by omega) _ _ _ hnv.2.2 (by simp [scaled, p2])
  | 3, _ => exact hPtOk 1 (by omega) _ _ _ hnv.1 (by simp [scaled, p0])
  | 4, _ => exact hPtOk 1 (by omega) _ _ _ hnv.2.1 (by simp [scaled, p1])
  | 5, _ => exact hPtOk 1 (by omega) _ _ _ hnv.2.2 (by simp [scaled, p2])
  | 6, _ => exact hPtOk 2 (by omega) _ _ _ hnv.1 (by simp [scaled, p0])
  | 7, _ => exact hPtOk 2 (by omega) _ _ _ hnv.2.1 (by simp [scaled, p1])
  | 8, _ => exact hPtOk 2 (by omega) _ _ _ hnv.2.2 (by simp [scaled, p2])
  | 9, _ => exact hPtOk 3 (by omega) _ _ _ hnv.1 (by simp [scaled, p0])
  | 10, _ => exact hPtOk 3 (by omega) _ _ _ hnv.2.1 (by simp [scaled, p1])
  | 11, _ => exact hPtOk 3 (by omega) _ _ _ hnv.2.2 (by simp [scaled, p2])

/-- **[HEADLINE MATH 2]** Helical Thread / Coil-Spring Patch Soundness:
Under `profile_z_height < P`, every point on `hxsSweepThreadPatch s q prof` satisfies exact radial
profile distance, exact axial advance, **strict turn-to-turn axial disjointness** in `CReal³`
(zero self-intersection between thread turns or coil-spring windings!), exact `C⁰` seam matching
between quarter `q` and `q + 1`, and tight convex-hull 3D AABB enclosure! -/
public theorem hxs_thread_patch_disjoint_turns {s : HxsSpecModel} (hs : HxsSpecValid s)
    {prof : HxsProfileModel} (hp : HxsProfileValid s prof) {q : Nat}
    (hq : (q : Int) < s.nQuarters) :
    let tp := hxsSweepThreadPatch s q prof
    let tpNext := hxsSweepThreadPatch s (q + 1) prof
    let tpTurn := hxsSweepThreadPatch s (q + 4) prof
    (∀ u v : CReal, hxsUnit01 u → hxsUnit01 v →
      (0 : CReal) < hxsEvalThreadPatchDenom tp.pts u v ∧
      hxsDistAxisSq s.frame (hxsEvalThreadPatchReal tp.pts u v) =
        hxsEvalProfileRReal prof v * hxsEvalProfileRReal prof v ∧
      hxsAxialCoord s.frame (hxsEvalThreadPatchReal tp.pts u v) =
        hxsEvalProfileZReal prof v + ((hxsOfInt (q : Int) + u) * hxsOfInt s.pitch) / (4 : CReal) ∧
      HxsInBox3Real (hxsEvalThreadPatchReal tp.pts u v) tp.aabb) ∧
    (∀ u v1 v2 : CReal, hxsUnit01 u → hxsUnit01 v1 → hxsUnit01 v2 →
      hxsAxialCoord s.frame (hxsEvalThreadPatchReal tp.pts u v1) <
      hxsAxialCoord s.frame (hxsEvalThreadPatchReal tpTurn.pts u v2)) ∧
    HxsSeamEq tp tpNext ∧
    (∀ v : CReal, hxsUnit01 v →
      hxsEvalThreadPatchReal tp.pts 1 v = hxsEvalThreadPatchReal tpNext.pts 0 v) := by
  have haabb := hxs_thread_patch_aabb_valid hs hp hq
  have hSeam : HxsSeamEq (hxsSweepThreadPatch s q prof) (hxsSweepThreadPatch s (q + 1) prof) := by
    refine ⟨rfl, rfl, fun j hj => ?_⟩
    match j, hj with
    | 0, _ => exact congrArg some (hxs_helixPt_seam_eq s q _ _ _)
    | 1, _ => exact congrArg some (hxs_helixPt_seam_eq s q _ _ _)
    | 2, _ => exact congrArg some (hxs_helixPt_seam_eq s q _ _ _)
  refine ⟨fun u v hu hv => ?_, fun u v1 v2 _ hv1 hv2 => ?_, hSeam, fun v _ => ?_⟩
  · have hcl := hxs_thread_patch_eval_closed hs hp q hv (u := u)
    have hbi := hxs_cubic_basis_identities q u
    have hWNe : hxsBasisW q u ≠ 0 := hbi.1.2.symm
    have hdec := hxs_quarter_world_decomp hs q
      (hxsEvalProfileRReal prof v * (hxsBasisX q u / hxsBasisW q u))
      (hxsEvalProfileRReal prof v * (hxsBasisY q u / hxsBasisW q u))
      (hxsEvalProfileZReal prof v + ((hxsOfInt (q : Int) + u) * hxsOfInt s.pitch) / (4 : CReal))
    refine ⟨hcl.1, ?_, ?_, ?_⟩
    · rw [hcl.2, hdec.1]; have hxy := hbi.2.1; grind
    · rw [hcl.2, hdec.2]
    · refine hxs_grid32_convex_hull hu hv (by rw [haabb.2.1]; have := hs.1.1; omega) hcl.1 ?_
      intro k hk
      have hlen : (hxsSweepThreadPatch s q prof).pts.length = 12 := rfl
      have hget : hxsCtrlPtGet (hxsSweepThreadPatch s q prof).pts k =
          (hxsSweepThreadPatch s q prof).pts[k]'(by omega) := by
        unfold hxsCtrlPtGet
        rw [List.getElem?_eq_getElem (by omega : k < (hxsSweepThreadPatch s q prof).pts.length)]
      rw [hget]
      exact (haabb.2.2.2.2.2.2.2.2.2.2.2 k (by omega)).2.2.2.2.2
  · have hcl1 := hxs_thread_patch_eval_closed hs hp q hv1 (u := u)
    have hcl2 := hxs_thread_patch_eval_closed hs hp (q + 4) hv2 (u := u)
    have hdec1 := hxs_quarter_world_decomp hs q
      (hxsEvalProfileRReal prof v1 * (hxsBasisX q u / hxsBasisW q u))
      (hxsEvalProfileRReal prof v1 * (hxsBasisY q u / hxsBasisW q u))
      (hxsEvalProfileZReal prof v1 + ((hxsOfInt (q : Int) + u) * hxsOfInt s.pitch) / (4 : CReal))
    have hdec2 := hxs_quarter_world_decomp hs (q + 4)
      (hxsEvalProfileRReal prof v2 * (hxsBasisX (q + 4) u / hxsBasisW (q + 4) u))
      (hxsEvalProfileRReal prof v2 * (hxsBasisY (q + 4) u / hxsBasisW (q + 4) u))
      (hxsEvalProfileZReal prof v2 +
        ((hxsOfInt ((q + 4 : Nat) : Int) + u) * hxsOfInt s.pitch) / (4 : CReal))
    rw [hcl1.2, hcl2.2, hdec1.2, hdec2.2]
    have hz1 := hxs_profile_z_bounds hp hv1
    have hz2 := hxs_profile_z_bounds hp hv2
    have hzhLt : s.profileZHeight < s.pitch := by
      rcases hs with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hzhLt⟩; exact hzhLt
    have hgap : (0 : CReal) < hxsOfInt s.pitch - hxsOfInt s.profileZHeight :=
      hxs_c_sub_pos (hxs_ofInt_lt hzhLt)
    have hq4 : hxsOfInt ((q + 4 : Nat) : Int) = hxsOfInt (q : Int) + 4 := by
      have : ((q + 4 : Nat) : Int) = (q : Int) + 4 := by omega
      rw [this, hxs_ofInt_add, hxs_ofInt_4]
    apply hxs_c_lt_of_sub_pos
    have hdiff : (hxsEvalProfileZReal prof v2 +
        ((hxsOfInt ((q + 4 : Nat) : Int) + u) * hxsOfInt s.pitch) / (4 : CReal)) -
      (hxsEvalProfileZReal prof v1 +
        ((hxsOfInt (q : Int) + u) * hxsOfInt s.pitch) / (4 : CReal)) =
      (hxsOfInt s.pitch - hxsOfInt s.profileZHeight) +
        hxsEvalProfileZReal prof v2 +
          (hxsOfInt s.profileZHeight - hxsEvalProfileZReal prof v1) := by
      rw [hq4]; grind
    rw [hdiff]
    exact hxs_c_pos_add_nonneg (hxs_c_pos_add_nonneg hgap hz2.1) (hxs_c_sub_nonneg hz1.2)
  · unfold hxsEvalThreadPatchReal hxsEvalThreadPatchDenom hxsGrid32Sum hxsBern3 hxsSweepThreadPatch
      hxsCtrlPtGet
    simp only [List.getElem?_cons_zero, List.getElem?_cons_succ]
    rw [hxs_helixPt_seam_eq s q (hxsNormProfile prof).1.1 (hxsNormProfile prof).1.2.1
          (hxsNormProfile prof).1.2.2,
        hxs_helixPt_seam_eq s q (hxsNormProfile prof).2.1.1 (hxsNormProfile prof).2.1.2.1
          (hxsNormProfile prof).2.1.2.2,
        hxs_helixPt_seam_eq s q (hxsNormProfile prof).2.2.1 (hxsNormProfile prof).2.2.2.1
          (hxsNormProfile prof).2.2.2.2]
    refine Prod.ext (by grind) (Prod.ext (by grind) (by grind))

/-! ## 6. Headline Theorem 3 — Twist-Extruded Helical Gear Flank Radial & Cap Soundness -/

private theorem hxs_twist_axis_factor (d a sc o ux vx wx zb h x0 y0 x1 y1 u v : CReal)
    (hsc : sc ≠ 0) (hwu : d * d + a * a * u * u ≠ 0) :
    let d2 := d * d; let a2 := a * a; let da := d * a
    let w0 := (2 : CReal) * d2; let w2 := (2 : CReal) * (d2 + a2)
    let pt := fun wk ck sk zfk px py =>
      wk * sc * o + (ck * px - sk * py) * ux + (sk * px + ck * py) * vx +
      (wk * zb + zfk * h) * wx
    (hxsBern2 0 u * (hxsBern1 0 v * pt w0 w0 0 0 x0 y0 + hxsBern1 1 v * pt w0 w0 0 0 x1 y1) +
     hxsBern2 1 u * (hxsBern1 0 v * pt w0 w0 (2 * da) d2 x0 y0 +
                     hxsBern1 1 v * pt w0 w0 (2 * da) d2 x1 y1) +
     hxsBern2 2 u * (hxsBern1 0 v * pt w2 (2 * (d2 - a2)) (4 * da) w2 x0 y0 +
                     hxsBern1 1 v * pt w2 (2 * (d2 - a2)) (4 * da) w2 x1 y1)) /
      ((2 : CReal) * sc * (d * d + a * a * u * u)) =
    o + ((((d2 - a2 * u * u) / (d2 + a2 * u * u)) * ((1 - v) * x0 + v * x1) -
          (((2 : CReal) * da * u) / (d2 + a2 * u * u)) * ((1 - v) * y0 + v * y1)) * ux +
         ((((2 : CReal) * da * u) / (d2 + a2 * u * u)) * ((1 - v) * x0 + v * x1) +
          ((d2 - a2 * u * u) / (d2 + a2 * u * u)) * ((1 - v) * y0 + v * y1)) * vx +
         (zb + h * ((d2 * u + a2 * u * u) / (d2 + a2 * u * u))) * wx) / sc := by
  have hdenNe : (2 : CReal) * sc * (d * d + a * a * u * u) ≠ 0 := by grind
  apply hxs_div_eq_of_mul_eq hdenNe
  unfold hxsBern2 hxsBern1
  have hW : ((1 - u) * (1 - u)) * (2 * (d * d)) + (2 * u * (1 - u)) * (2 * (d * d)) +
      (u * u) * (2 * (d * d + a * a)) = 2 * (d * d + a * a * u * u) := by grind
  have hC : ((1 - u) * (1 - u)) * (2 * (d * d)) + (2 * u * (1 - u)) * (2 * (d * d)) +
      (u * u) * (2 * (d * d - a * a)) = 2 * (d * d - a * a * u * u) := by grind
  have hS : ((1 - u) * (1 - u)) * 0 + (2 * u * (1 - u)) * (2 * (d * a)) +
      (u * u) * (4 * (d * a)) = 4 * (d * a) * u := by grind
  have hZ : ((1 - u) * (1 - u)) * 0 + (2 * u * (1 - u)) * (d * d) +
      (u * u) * (2 * (d * d + a * a)) = 2 * (d * d * u + a * a * u * u) := by grind
  have hRhs :
      (o + ((((d * d - a * a * u * u) / (d * d + a * a * u * u)) * ((1 - v) * x0 + v * x1) -
            ((2 * (d * a) * u) / (d * d + a * a * u * u)) * ((1 - v) * y0 + v * y1)) * ux +
           (((2 * (d * a) * u) / (d * d + a * a * u * u)) * ((1 - v) * x0 + v * x1) +
            ((d * d - a * a * u * u) / (d * d + a * a * u * u)) * ((1 - v) * y0 + v * y1)) * vx +
           (zb + h * ((d * d * u + a * a * u * u) / (d * d + a * a * u * u))) * wx) / sc) *
      (2 * sc * (d * d + a * a * u * u)) =
      2 * (d * d + a * a * u * u) * sc * o +
      (2 * (d * d - a * a * u * u) * ((1 - v) * x0 + v * x1) -
        4 * (d * a) * u * ((1 - v) * y0 + v * y1)) * ux +
      (4 * (d * a) * u * ((1 - v) * x0 + v * x1) +
        2 * (d * d - a * a * u * u) * ((1 - v) * y0 + v * y1)) * vx +
      (2 * (d * d + a * a * u * u) * zb + 2 * (d * d * u + a * a * u * u) * h) * wx := by grind
  rw [hRhs, ← hW, ← hC, ← hS, ← hZ]; grind

private theorem hxs_twist_eval_closed {t : HxsTwistSpecModel} (ht : HxsTwistSpecValid t)
    (g : HxsSeg2Model) (u v : CReal) :
    let tp := hxsTwistExtrudePatch t g
    let d := hxsOfInt t.twistDen
    let a := hxsOfInt t.twistNum
    let wu := d * d + a * a * u * u
    let cu := (d * d - a * a * u * u) / wu
    let su := ((2 : CReal) * d * a * u) / wu
    let zfu := (d * d * u + a * a * u * u) / wu
    let xv := hxsSeg2XReal g v
    let yv := hxsSeg2YReal g v
    (0 : CReal) < wu ∧
    (0 : CReal) < hxsEvalTwistPatchDenom tp.pts u v ∧
    hxsEvalTwistPatchReal tp.pts u v =
      hxsWorldPt t.frame (cu * xv - su * yv) (su * xv + cu * yv)
        (hxsOfInt t.zBase + hxsOfInt t.height * zfu) := by
  have hdPos : (0 : CReal) < hxsOfInt t.twistDen := by
    rcases ht with ⟨_, _, _, _, hd1, _⟩; exact hxs_ofInt_pos (by omega)
  have hsPos : (0 : CReal) < hxsOfInt t.frame.frameScale := hxs_ofInt_pos (by have := ht.1.1; omega)
  have h2Pos : (0 : CReal) < (2 : CReal) := hxs_ofInt_pos (by decide : (0 : Int) < 2)
  have hwuPos : (0 : CReal) < hxsOfInt t.twistDen * hxsOfInt t.twistDen +
      hxsOfInt t.twistNum * hxsOfInt t.twistNum * u * u := by
    have h1 := hxs_c_mul_pos hdPos hdPos
    have h2 : (0 : CReal) ≤ (hxsOfInt t.twistNum * u) * (hxsOfInt t.twistNum * u) :=
      hxs_c_sq_nonneg _
    have heq : hxsOfInt t.twistNum * hxsOfInt t.twistNum * u * u =
        (hxsOfInt t.twistNum * u) * (hxsOfInt t.twistNum * u) := by grind
    rw [heq]; exact hxs_c_pos_add_nonneg h1 h2
  have hwuNe : hxsOfInt t.twistDen * hxsOfInt t.twistDen +
      hxsOfInt t.twistNum * hxsOfInt t.twistNum * u * u ≠ 0 := hwuPos.2.symm
  have hsNe : hxsOfInt t.frame.frameScale ≠ 0 := hsPos.2.symm
  have hDenEq : hxsEvalTwistPatchDenom (hxsTwistExtrudePatch t g).pts u v =
      (2 : CReal) * hxsOfInt t.frame.frameScale *
        (hxsOfInt t.twistDen * hxsOfInt t.twistDen +
         hxsOfInt t.twistNum * hxsOfInt t.twistNum * u * u) := by
    unfold hxsEvalTwistPatchDenom hxsGrid21Sum hxsTwistExtrudePatch hxsTwistPt hxsCtrlPtGet
      hxsBern2 hxsBern1
    simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, hxs_ofInt_add, hxs_ofInt_mul,
      hxs_ofInt_2]; grind
  have hDenPos : (0 : CReal) < hxsEvalTwistPatchDenom (hxsTwistExtrudePatch t g).pts u v := by
    rw [hDenEq]; exact hxs_c_mul_pos (hxs_c_mul_pos h2Pos hsPos) hwuPos
  refine ⟨hwuPos, hDenPos, ?_⟩
  unfold hxsEvalTwistPatchReal
  rw [hDenEq]
  unfold hxsGrid21Sum hxsTwistExtrudePatch hxsTwistPt hxsCtrlPtGet
    hxsWorldPt hxsSeg2XReal hxsSeg2YReal
  simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, hxs_ofInt_add, hxs_ofInt_sub,
    hxs_ofInt_mul, hxs_ofInt_0, hxs_ofInt_2, hxs_ofInt_4]
  have hAx : ∀ (o ux vx wx : Int),
      let d := hxsOfInt t.twistDen; let a := hxsOfInt t.twistNum
      let d2 := d * d; let a2 := a * a; let da := d * a
      let sc := hxsOfInt t.frame.frameScale
      let zb := hxsOfInt t.zBase; let h := hxsOfInt t.height
      let x0 := hxsOfInt g.x0; let y0 := hxsOfInt g.y0
      let x1 := hxsOfInt g.x1; let y1 := hxsOfInt g.y1
      let pt := fun wk ck sk zfk px py =>
        wk * sc * hxsOfInt o + (ck * px - sk * py) * hxsOfInt ux +
        (sk * px + ck * py) * hxsOfInt vx + (wk * zb + zfk * h) * hxsOfInt wx
      (hxsBern2 0 u * (hxsBern1 0 v * pt (2 * d2) (2 * d2) 0 0 x0 y0 +
                       hxsBern1 1 v * pt (2 * d2) (2 * d2) 0 0 x1 y1) +
       hxsBern2 1 u * (hxsBern1 0 v * pt (2 * d2) (2 * d2) (2 * da) d2 x0 y0 +
                       hxsBern1 1 v * pt (2 * d2) (2 * d2) (2 * da) d2 x1 y1) +
       hxsBern2 2 u * (hxsBern1 0 v * pt (2 * (d2 + a2)) (2 * (d2 - a2)) (4 * da) (2 * (d2 +
         a2)) x0 y0 +
                       hxsBern1 1 v * pt (2 * (d2 + a2)) (2 * (d2 - a2)) (4 * da) (2 * (d2 +
                         a2)) x1 y1)) /
        (2 * sc * (d2 + a2 * u * u)) =
      hxsOfInt o +
        ((((d2 - a2 * u * u) / (d2 + a2 * u * u)) * ((1 - v) * x0 + v * x1) -
          ((2 * d * a * u) / (d2 + a2 * u * u)) * ((1 - v) * y0 + v * y1)) * hxsOfInt ux +
         (((2 * d * a * u) / (d2 + a2 * u * u)) * ((1 - v) * x0 + v * x1) +
          ((d2 - a2 * u * u) / (d2 + a2 * u * u)) * ((1 - v) * y0 + v * y1)) * hxsOfInt vx +
         (zb + h * ((d2 * u + a2 * u * u) / (d2 + a2 * u * u))) * hxsOfInt wx) / sc := by
    intro o ux vx wx
    have hf := hxs_twist_axis_factor (hxsOfInt t.twistDen) (hxsOfInt t.twistNum)
      (hxsOfInt t.frame.frameScale) (hxsOfInt o) (hxsOfInt ux) (hxsOfInt vx) (hxsOfInt wx)
      (hxsOfInt t.zBase) (hxsOfInt t.height) (hxsOfInt g.x0) (hxsOfInt g.y0)
      (hxsOfInt g.x1) (hxsOfInt g.y1) u v hsNe hwuNe
    dsimp only at hf ⊢
    have hmul : (2 : CReal) * (hxsOfInt t.twistDen * hxsOfInt t.twistNum) * u =
        (2 : CReal) * hxsOfInt t.twistDen * hxsOfInt t.twistNum * u := by grind
    simpa only [hmul] using hf
  exact Prod.ext (hAx _ _ _ _) (Prod.ext (hAx _ _ _ _) (hAx _ _ _ _))

private theorem hxs_twist_z_diff_eq (zb h d a u1 u2 : CReal)
    (hw1 : d * d + a * a * u1 * u1 ≠ 0) (hw2 : d * d + a * a * u2 * u2 ≠ 0) :
    (zb + h * ((d * d * u2 + a * a * u2 * u2) / (d * d + a * a * u2 * u2))) -
    (zb + h * ((d * d * u1 + a * a * u1 * u1) / (d * d + a * a * u1 * u1))) =
    (h * (u2 - u1) * ((d * d) * (d * d) + (d * d) * (a * a) * (u1 * (1 - u2) + u2))) /
    ((d * d + a * a * u1 * u1) * (d * d + a * a * u2 * u2)) := by
  have hdenNe : (d * d + a * a * u1 * u1) * (d * d + a * a * u2 * u2) ≠ 0 := by grind
  symm; apply hxs_div_eq_of_mul_eq hdenNe; grind

/-- **[HEADLINE MATH 3]** Exact Twist-Extruded Helical Gear Flank Soundness:
Every point `S(u, v)` (`u, v ∈ [0, 1]`) on `hxsTwistExtrudePatch t g`:
* preserves exact radial distance `dist_axis(S(u, v))² = x(v)² + y(v)²` identically in `CReal³`,
* interpolates the exact bottom profile at `u = 0` (`z = z_base`) and `SO(2)`-rotated top profile
  at `u = 1` (`z = z_base + H`),
* advances strictly monotonically along `W` for `0 ≤ u1 < u2 ≤ 1`,
* joins adjacent profile segments (`g1.x1 = g2.x0 ∧ g1.y1 = g2.y0`) with exact `C⁰` watertight
  edge equality for all `u ∈ [0, 1]`, and
* lies inside its certified convex-hull 3D AABB! -/
public theorem hxs_twist_extrude_preserves_radius_and_caps {t : HxsTwistSpecModel}
    (ht : HxsTwistSpecValid t) (g : HxsSeg2Model) :
    let tp := hxsTwistExtrudePatch t g
    (∀ u v : CReal, hxsUnit01 u → hxsUnit01 v →
      (0 : CReal) < hxsEvalTwistPatchDenom tp.pts u v ∧
      hxsDistAxisSq t.frame (hxsEvalTwistPatchReal tp.pts u v) =
        hxsSeg2XReal g v * hxsSeg2XReal g v + hxsSeg2YReal g v * hxsSeg2YReal g v ∧
      HxsInBox3Real (hxsEvalTwistPatchReal tp.pts u v) tp.aabb) ∧
    (∀ v : CReal,
      hxsEvalTwistPatchReal tp.pts 0 v =
        hxsWorldPt t.frame (hxsSeg2XReal g v) (hxsSeg2YReal g v) (hxsOfInt t.zBase) ∧
      hxsAxialCoord t.frame (hxsEvalTwistPatchReal tp.pts 1 v) =
        hxsOfInt (t.zBase + t.height)) ∧
    (∀ u1 u2 v : CReal, hxsUnit01 u1 → hxsUnit01 u2 → u1 < u2 →
      hxsAxialCoord t.frame (hxsEvalTwistPatchReal tp.pts u1 v) <
      hxsAxialCoord t.frame (hxsEvalTwistPatchReal tp.pts u2 v)) ∧
    (∀ g2 : HxsSeg2Model, g.x1 = g2.x0 → g.y1 = g2.y0 → ∀ u : CReal,
      hxsEvalTwistPatchReal tp.pts u 1 =
      hxsEvalTwistPatchReal (hxsTwistExtrudePatch t g2).pts u 0) := by
  have hdPos : 0 < t.twistDen := by rcases ht with ⟨_, _, _, _, hd1, _⟩; omega
  have hhPos : 0 < t.height := by rcases ht with ⟨_, _, hh1, _⟩; omega
  have hsPos : 0 < t.frame.frameScale := by have := ht.1.1; omega
  have hd2Pos : 0 < t.twistDen * t.twistDen := hxs_int_mul_pos hdPos hdPos
  have ha2Nn : 0 ≤ t.twistNum * t.twistNum := by
    rcases Int.le_total 0 t.twistNum with h | h
    · exact Int.mul_nonneg h h
    · have := Int.mul_nonneg (show 0 ≤ -t.twistNum by omega) (show 0 ≤ -t.twistNum by omega)
      rw [Int.neg_mul_neg] at this; exact this
  have hd2a2Pos : 0 < t.twistDen * t.twistDen + t.twistNum * t.twistNum := by omega
  let d2 := t.twistDen * t.twistDen
  let d2a2 := d2 + t.twistNum * t.twistNum
  have hBox := hxs_boxOfScaledPts_encloses
    (pt0 := hxsTwistPt t 0 g.x0 g.y0) (mul0 := d2a2)
    (rest := [ (hxsTwistPt t 0 g.x1 g.y1, d2a2),
               (hxsTwistPt t 1 g.x0 g.y0, d2a2),
               (hxsTwistPt t 1 g.x1 g.y1, d2a2),
               (hxsTwistPt t 2 g.x0 g.y0, d2),
               (hxsTwistPt t 2 g.x1 g.y1, d2) ])
    (sd := 2 * d2 * d2a2 * t.frame.frameScale)
  refine ⟨fun u v hu hv => ?_, fun v => ?_, fun u1 u2 v hu1 hu2 hlt => ?_,
    fun g2 hx hy u => ?_⟩
  · have hcl := hxs_twist_eval_closed ht g u v
    have hwuNe := hcl.1.2.symm
    have hproj := hxs_frame_proj_world ht.1
      (((hxsOfInt t.twistDen * hxsOfInt t.twistDen -
         hxsOfInt t.twistNum * hxsOfInt t.twistNum * u * u) /
        (hxsOfInt t.twistDen * hxsOfInt t.twistDen +
         hxsOfInt t.twistNum * hxsOfInt t.twistNum * u * u)) * hxsSeg2XReal g v -
       (((2 : CReal) * hxsOfInt t.twistDen * hxsOfInt t.twistNum * u) /
        (hxsOfInt t.twistDen * hxsOfInt t.twistDen +
         hxsOfInt t.twistNum * hxsOfInt t.twistNum * u * u)) * hxsSeg2YReal g v)
      ((((2 : CReal) * hxsOfInt t.twistDen * hxsOfInt t.twistNum * u) /
        (hxsOfInt t.twistDen * hxsOfInt t.twistDen +
         hxsOfInt t.twistNum * hxsOfInt t.twistNum * u * u)) * hxsSeg2XReal g v +
       ((hxsOfInt t.twistDen * hxsOfInt t.twistDen -
         hxsOfInt t.twistNum * hxsOfInt t.twistNum * u * u) /
        (hxsOfInt t.twistDen * hxsOfInt t.twistDen +
         hxsOfInt t.twistNum * hxsOfInt t.twistNum * u * u)) * hxsSeg2YReal g v)
      (hxsOfInt t.zBase + hxsOfInt t.height *
        ((hxsOfInt t.twistDen * hxsOfInt t.twistDen * u +
          hxsOfInt t.twistNum * hxsOfInt t.twistNum * u * u) /
         (hxsOfInt t.twistDen * hxsOfInt t.twistDen +
          hxsOfInt t.twistNum * hxsOfInt t.twistNum * u * u)))
    refine ⟨hcl.2.1, ?_, ?_⟩
    · rw [hcl.2.2, hproj.2.2.2]; grind
    · have hsdEq : (hxsTwistExtrudePatch t g).aabb.scaleDen =
          2 * d2 * d2a2 * t.frame.frameScale := hBox.1
      have hsdPos : 0 < (hxsTwistExtrudePatch t g).aabb.scaleDen := by
        rw [hsdEq]
        exact hxs_int_mul_pos (hxs_int_mul_pos (hxs_int_mul_pos (by decide) hd2Pos) hd2a2Pos) hsPos
      refine hxs_grid21_convex_hull hu hv hsdPos hcl.2.1 ?_
      intro k hk
      have hPtOk : ∀ (pt : HxsCtrlPtModel) (mul : Int),
          0 < pt.w → pt.w * mul = 2 * d2 * d2a2 * t.frame.frameScale →
          (pt, mul) ∈ [ (hxsTwistPt t 0 g.x0 g.y0, d2a2),
                        (hxsTwistPt t 0 g.x1 g.y1, d2a2),
                        (hxsTwistPt t 1 g.x0 g.y0, d2a2),
                        (hxsTwistPt t 1 g.x1 g.y1, d2a2),
                        (hxsTwistPt t 2 g.x0 g.y0, d2),
                        (hxsTwistPt t 2 g.x1 g.y1, d2) ] →
          let b := (hxsTwistExtrudePatch t g).aabb
          b.xmin * pt.w ≤ pt.wx * b.scaleDen ∧ pt.wx * b.scaleDen ≤ b.xmax * pt.w ∧
          b.ymin * pt.w ≤ pt.wy * b.scaleDen ∧ pt.wy * b.scaleDen ≤ b.ymax * pt.w ∧
          b.zmin * pt.w ≤ pt.wz * b.scaleDen ∧ pt.wz * b.scaleDen ≤ b.zmax * pt.w := by
        intro pt mul hpw hmul hmem
        have hbd := hBox.2.2.2.2 pt mul hmem
        exact hxs_scaled_box_implies_cross hpw (by rw [hsdEq]; exact hmul)
          hbd.1 hbd.2.1 hbd.2.2.1 hbd.2.2.2.1 hbd.2.2.2.2.1 hbd.2.2.2.2.2
      have hw01Pos : 0 < 2 * d2 * t.frame.frameScale :=
        hxs_int_mul_pos (hxs_int_mul_pos (by decide) hd2Pos) hsPos
      have hw2Pos : 0 < 2 * d2a2 * t.frame.frameScale :=
        hxs_int_mul_pos (hxs_int_mul_pos (by decide) hd2a2Pos) hsPos
      match k, hk with
      | 0, _ => exact hPtOk (hxsTwistPt t 0 g.x0 g.y0) d2a2 hw01Pos
                  (by change 2 * d2 * t.frame.frameScale * d2a2 = _; grind) (by simp)
      | 1, _ => exact hPtOk (hxsTwistPt t 0 g.x1 g.y1) d2a2 hw01Pos
                  (by change 2 * d2 * t.frame.frameScale * d2a2 = _; grind) (by simp)
      | 2, _ => exact hPtOk (hxsTwistPt t 1 g.x0 g.y0) d2a2 hw01Pos
                  (by change 2 * d2 * t.frame.frameScale * d2a2 = _; grind) (by simp)
      | 3, _ => exact hPtOk (hxsTwistPt t 1 g.x1 g.y1) d2a2 hw01Pos
                  (by change 2 * d2 * t.frame.frameScale * d2a2 = _; grind) (by simp)
      | 4, _ => exact hPtOk (hxsTwistPt t 2 g.x0 g.y0) d2 hw2Pos
                  (by change 2 * d2a2 * t.frame.frameScale * d2 = _; grind) (by simp)
      | 5, _ => exact hPtOk (hxsTwistPt t 2 g.x1 g.y1) d2 hw2Pos
                  (by change 2 * d2a2 * t.frame.frameScale * d2 = _; grind) (by simp)
  · have hcl0 := hxs_twist_eval_closed ht g 0 v
    have hcl1 := hxs_twist_eval_closed ht g 1 v
    have hw0Ne := hcl0.1.2.symm
    have hw1Ne := hcl1.1.2.symm
    constructor
    · rw [hcl0.2.2]; unfold hxsWorldPt
      refine Prod.ext (by grind) (Prod.ext (by grind) (by grind))
    · rw [hcl1.2.2, (hxs_frame_proj_world ht.1 _ _ _).2.2.1, hxs_ofInt_add]
      grind
  · have hcl1 := hxs_twist_eval_closed ht g u1 v
    have hcl2 := hxs_twist_eval_closed ht g u2 v
    rw [hcl1.2.2, hcl2.2.2, (hxs_frame_proj_world ht.1 _ _ _).2.2.1,
      (hxs_frame_proj_world ht.1 _ _ _).2.2.1]
    have hw1Ne := hcl1.1.2.symm
    have hw2Ne := hcl2.1.2.symm
    have hdPosR : (0 : CReal) < hxsOfInt t.twistDen := hxs_ofInt_pos hdPos
    have hhPosR : (0 : CReal) < hxsOfInt t.height := hxs_ofInt_pos hhPos
    have hterm1 : (0 : CReal) < (hxsOfInt t.twistDen * hxsOfInt t.twistDen) *
        (hxsOfInt t.twistDen * hxsOfInt t.twistDen) :=
      hxs_c_mul_pos (hxs_c_mul_pos hdPosR hdPosR) (hxs_c_mul_pos hdPosR hdPosR)
    have hterm2 : (0 : CReal) ≤
        (hxsOfInt t.twistDen * hxsOfInt t.twistDen) * (hxsOfInt t.twistNum * hxsOfInt t.twistNum) *
        (u1 * (1 - u2) + u2) :=
      hxs_c_mul_nonneg
        (hxs_c_mul_nonneg (hxs_c_sq_nonneg _) (hxs_c_sq_nonneg _))
        (CReal.add_nonneg (hxs_c_mul_nonneg hu1.1 (hxs_c_sub_nonneg hu2.2)) hu2.1)
    have hnumPos : (0 : CReal) < hxsOfInt t.height * (u2 - u1) *
        ((hxsOfInt t.twistDen * hxsOfInt t.twistDen) *
          (hxsOfInt t.twistDen * hxsOfInt t.twistDen) +
         (hxsOfInt t.twistDen * hxsOfInt t.twistDen) * (hxsOfInt t.twistNum * hxsOfInt t.twistNum) *
          (u1 * (1 - u2) + u2)) :=
      hxs_c_mul_pos (hxs_c_mul_pos hhPosR (hxs_c_sub_pos hlt)) (hxs_c_pos_add_nonneg hterm1 hterm2)
    apply hxs_c_lt_of_sub_pos
    rw [hxs_twist_z_diff_eq (hxsOfInt t.zBase) (hxsOfInt t.height) (hxsOfInt t.twistDen)
      (hxsOfInt t.twistNum) u1 u2 hw1Ne hw2Ne]
    exact hxs_c_div_pos hnumPos (hxs_c_mul_pos hcl1.1 hcl2.1)
  · unfold hxsEvalTwistPatchReal hxsEvalTwistPatchDenom hxsGrid21Sum hxsTwistExtrudePatch
      hxsCtrlPtGet hxsBern1
    simp only [List.getElem?_cons_zero, List.getElem?_cons_succ]
    rw [hx, hy]
    refine Prod.ext (by grind) (Prod.ext (by grind) (by grind))

/-! ## 7. Headline Theorem 4 — Multi-Turn Assembly Seams & Global AABB Enclosure -/

private theorem hxs_mergeBox_contains (a b : HxsBox3Model) :
    let c := hxsMergeBox a b
    c.scaleDen = a.scaleDen ∧
    c.xmin ≤ a.xmin ∧ a.xmax ≤ c.xmax ∧ c.ymin ≤ a.ymin ∧ a.ymax ≤ c.ymax ∧
    c.zmin ≤ a.zmin ∧ a.zmax ≤ c.zmax ∧
    c.xmin ≤ b.xmin ∧ b.xmax ≤ c.xmax ∧ c.ymin ≤ b.ymin ∧ b.ymax ≤ c.ymax ∧
    c.zmin ≤ b.zmin ∧ b.zmax ≤ c.zmax := by
  dsimp only [hxsMergeBox]
  refine ⟨rfl, by split <;> omega, by split <;> omega, by split <;> omega, by split <;> omega,
    by split <;> omega, by split <;> omega, by split <;> omega, by split <;> omega,
    by split <;> omega, by split <;> omega, by split <;> omega, by split <;> omega⟩

private theorem hxs_globalAabb_fold_contains :
    ∀ (ps : List HxsThreadPatchModel) (acc : HxsBox3Model),
      let g := ps.foldl (fun a cur => hxsMergeBox a cur.aabb) acc
      g.scaleDen = acc.scaleDen ∧
      g.xmin ≤ acc.xmin ∧ acc.xmax ≤ g.xmax ∧
      g.ymin ≤ acc.ymin ∧ acc.ymax ≤ g.ymax ∧
      g.zmin ≤ acc.zmin ∧ acc.zmax ≤ g.zmax ∧
      ∀ p ∈ ps,
        g.xmin ≤ p.aabb.xmin ∧ p.aabb.xmax ≤ g.xmax ∧
        g.ymin ≤ p.aabb.ymin ∧ p.aabb.ymax ≤ g.ymax ∧
        g.zmin ≤ p.aabb.zmin ∧ p.aabb.zmax ≤ g.zmax
  | [], acc => by
      dsimp only [List.foldl_nil]
      exact ⟨rfl, Int.le_refl _, Int.le_refl _, Int.le_refl _, Int.le_refl _,
        Int.le_refl _, Int.le_refl _, fun _ h => nomatch h⟩
  | p :: rest, acc => by
      simp only [List.foldl_cons]
      have hm := hxs_mergeBox_contains acc p.aabb
      have ih := hxs_globalAabb_fold_contains rest (hxsMergeBox acc p.aabb)
      refine ⟨by rw [ih.1, hm.1], by omega, by omega, by omega, by omega, by omega, by omega, ?_⟩
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hrest
      · exact ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩
      · exact ih.2.2.2.2.2.2.2 x hrest

private theorem hxs_patch_denom_pos {tp : HxsThreadPatchModel} {scale0 : Int}
    (hv : HxsPatchAabbValid tp scale0) {u v : CReal} (hu : hxsUnit01 u) (hv01 : hxsUnit01 v) :
    (0 : CReal) < hxsEvalThreadPatchDenom tp.pts u v := by
  have hwGe1 : ∀ k, k < 12 → (1 : CReal) ≤ hxsOfInt (hxsCtrlPtGet tp.pts k).w := by
    intro k hk
    have hlen := hv.1
    have hget : hxsCtrlPtGet tp.pts k = tp.pts[k]'(by omega) := by
      unfold hxsCtrlPtGet; rw [List.getElem?_eq_getElem (by omega : k < tp.pts.length)]
    rw [hget]; exact hxs_ofInt_le (hv.2.2.2.2.2.2.2.2.2.2.2 k (by omega)).1
  have hrow : ∀ i, i < 4 →
      hxsBern3 i u ≤ hxsBern3 i u * (
        hxsBern2 0 v * hxsOfInt (hxsCtrlPtGet tp.pts (3 * i)).w +
        hxsBern2 1 v * hxsOfInt (hxsCtrlPtGet tp.pts (3 * i + 1)).w +
        hxsBern2 2 v * hxsOfInt (hxsCtrlPtGet tp.pts (3 * i + 2)).w) := by
    intro i hi
    have c0 := CReal.mul_le_mul_of_nonneg_left (hwGe1 (3 * i) (by omega)) (hxs_bern2_nonneg hv01 0)
    have c1 :=
      CReal.mul_le_mul_of_nonneg_left (hwGe1 (3 * i + 1) (by omega)) (hxs_bern2_nonneg hv01 1)
    have c2 :=
      CReal.mul_le_mul_of_nonneg_left (hwGe1 (3 * i + 2) (by omega)) (hxs_bern2_nonneg hv01 2)
    have hsum := hxs_c_add_le (hxs_c_add_le c0 c1) c2
    have h1eq : hxsBern2 0 v * 1 + hxsBern2 1 v * 1 + hxsBern2 2 v * 1 = (1 : CReal) := by
      have := hxs_bern2_sum v; grind
    rw [h1eq] at hsum
    have hmul := CReal.mul_le_mul_of_nonneg_left hsum (hxs_bern3_nonneg hu i)
    rwa [CReal.mul_one] at hmul
  have hsum4 := hxs_c_add_le
    (hxs_c_add_le (hxs_c_add_le (hrow 0 (by omega)) (hrow 1 (by omega))) (hrow 2 (by omega)))
    (hrow 3 (by omega))
  rw [hxs_bern3_sum u] at hsum4
  exact hxs_c_lt_of_lt_le (hxs_ofInt_pos (by decide : (0 : Int) < 1)) hsum4

/-- **[HEADLINE MATH 4]** Whole-Helix Multi-Turn Watertightness & Global AABB Theorem:
Any patch array certified by `HxsAssemblyValid ps` guarantees:
1. Exact `C⁰` seam continuity `S_q(1, v) = S_{q+1}(0, v)` for ALL `v ∈ [0, 1]` and ALL `q`,
2. Strict axial monotonicity `z_start(q) < z_start(q + 1)` across all consecutive quarters,
3. Strict turn-to-turn axial slab non-overlap `z_max(q) < z_min(q + 4)` for all `q + 4 < n`, and
4. Exact global 3D AABB enclosure `HxsInBox3Real (S_q(u, v)) cert.globalAabb` for EVERY point on
   EVERY patch `q` across all `u, v ∈ [0, 1]` in `CReal³`! -/
public theorem hxs_multi_turn_seams_watertight {ps : List HxsThreadPatchModel}
    (hv : HxsAssemblyValid ps) :
    let cert := hxsEvalAssemblyCert ps
    (∀ (q : Nat) (hq : q + 1 < ps.length),
      (ps[q]'(by omega)).zStart48 < (ps[q + 1]'hq).zStart48 ∧
      ∀ v : CReal,
        hxsEvalThreadPatchReal (ps[q]'(by omega)).pts 1 v =
        hxsEvalThreadPatchReal (ps[q + 1]'hq).pts 0 v) ∧
    (∀ (q : Nat) (hq : q + 4 < ps.length),
      (ps[q]'(by omega)).zMax48 < (ps[q + 4]'hq).zMin48) ∧
    (∀ (q : Nat) (hq : q < ps.length) (u v : CReal), hxsUnit01 u → hxsUnit01 v →
      HxsInBox3Real (hxsEvalThreadPatchReal (ps[q]'hq).pts u v) cert.globalAabb) := by
  rcases hv with ⟨hLen1, _, scale0, hs01, _, hPatches, hSeams, hGaps⟩
  cases ps with
  | nil => simp at hLen1
  | cons p0 rest =>
    have hg := hxs_globalAabb_fold_contains rest p0.aabb
    have hp0 := hPatches 0 (by simp)
    have hsdGlobal : (hxsEvalAssemblyCert (p0 :: rest)).globalAabb.scaleDen = scale0 := by
      change (rest.foldl (fun a cur => hxsMergeBox a cur.aabb) p0.aabb).scaleDen = scale0
      rw [hg.1]; exact hp0.2.1
    refine ⟨fun q hq => ?_, hGaps, fun q hq u v hu hv01 => ?_⟩
    · have ⟨hmono, _, _, hseq⟩ := hSeams q hq
      refine ⟨hmono, fun v => ?_⟩
      have h0 : hxsCtrlPtGet ((p0 :: rest)[q]'(by omega)).pts 9 =
          hxsCtrlPtGet ((p0 :: rest)[q + 1]'hq).pts 0 := by
        unfold hxsCtrlPtGet; rw [hseq 0 (by omega)]
      have h1 : hxsCtrlPtGet ((p0 :: rest)[q]'(by omega)).pts 10 =
          hxsCtrlPtGet ((p0 :: rest)[q + 1]'hq).pts 1 := by
        unfold hxsCtrlPtGet; rw [hseq 1 (by omega)]
      have h2 : hxsCtrlPtGet ((p0 :: rest)[q]'(by omega)).pts 11 =
          hxsCtrlPtGet ((p0 :: rest)[q + 1]'hq).pts 2 := by
        unfold hxsCtrlPtGet; rw [hseq 2 (by omega)]
      unfold hxsEvalThreadPatchReal hxsEvalThreadPatchDenom hxsGrid32Sum hxsBern3
      rw [h0, h1, h2]
      refine Prod.ext (by grind) (Prod.ext (by grind) (by grind))
    · have hpq := hPatches q hq
      have hden := hxs_patch_denom_pos hpq hu hv01
      have hSub : HxsInBox3Real (hxsEvalThreadPatchReal ((p0 :: rest)[q]'hq).pts u v)
          ((p0 :: rest)[q]'hq).aabb := by
        refine hxs_grid32_convex_hull hu hv01 (by rw [hpq.2.1]; omega) hden ?_
        intro k hk
        have hlen := hpq.1
        have hget : hxsCtrlPtGet ((p0 :: rest)[q]'hq).pts k =
            ((p0 :: rest)[q]'hq).pts[k]'(by omega) := by
          unfold hxsCtrlPtGet
          rw [List.getElem?_eq_getElem (by omega : k < ((p0 :: rest)[q]'hq).pts.length)]
        rw [hget]
        exact (hpq.2.2.2.2.2.2.2.2.2.2.2 k (by omega)).2.2.2.2.2
      have hEncl :
          let ga := (hxsEvalAssemblyCert (p0 :: rest)).globalAabb
          let pa := ((p0 :: rest)[q]'hq).aabb
          ga.xmin ≤ pa.xmin ∧ pa.xmax ≤ ga.xmax ∧
          ga.ymin ≤ pa.ymin ∧ pa.ymax ≤ ga.ymax ∧
          ga.zmin ≤ pa.zmin ∧ pa.zmax ≤ ga.zmax := by
        cases q with
        | zero => exact ⟨hg.2.1, hg.2.2.1, hg.2.2.2.1, hg.2.2.2.2.1,
            hg.2.2.2.2.2.1, hg.2.2.2.2.2.2.1⟩
        | succ q' =>
          have hmem : (p0 :: rest)[q' + 1]'hq ∈ rest := by
            simp only [List.getElem_cons_succ]; exact List.getElem_mem _
          exact hg.2.2.2.2.2.2.2 _ hmem
      have hs0Pos : (0 : CReal) < hxsOfInt scale0 := hxs_ofInt_pos (by omega)
      have hDivLe : ∀ {a b : Int}, a ≤ b →
          hxsOfInt a / hxsOfInt scale0 ≤ hxsOfInt b / hxsOfInt scale0 := by
        intro a b hab
        rw [CReal.div_eq_mul_inv, CReal.div_eq_mul_inv]
        exact CReal.mul_le_mul_of_nonneg_right (hxs_ofInt_le hab) (hxs_c_inv_pos hs0Pos).1
      unfold HxsInBox3Real at hSub ⊢
      rw [hpq.2.1] at hSub; rw [hsdGlobal]
      exact ⟨CReal.le_trans (hDivLe hEncl.1) hSub.1,
             CReal.le_trans hSub.2.1 (hDivLe hEncl.2.1),
             CReal.le_trans (hDivLe hEncl.2.2.1) hSub.2.2.1,
             CReal.le_trans hSub.2.2.2.1 (hDivLe hEncl.2.2.2.1),
             CReal.le_trans (hDivLe hEncl.2.2.2.2.1) hSub.2.2.2.2.1,
             CReal.le_trans hSub.2.2.2.2.2 (hDivLe hEncl.2.2.2.2.2)⟩

#assert_std3 hxs_quarter_arc_on_cylinder_and_mono
#assert_std3 hxs_thread_patch_aabb_valid
#assert_std3 hxs_thread_patch_disjoint_turns
#assert_std3 hxs_twist_extrude_preserves_radius_and_caps
#assert_std3 hxs_multi_turn_seams_watertight

end LeanQbe.T.Examples.BRep.Proofs
