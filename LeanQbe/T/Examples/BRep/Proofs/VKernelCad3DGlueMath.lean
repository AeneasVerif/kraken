/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Flint.Ref.Real
public import LeanQbe.T.Examples.BRep.Ref.Set3
public import LeanQbe.T.Examples.BRep.Ref.VKernelAnalyticBool
public import LeanQbe.T.Examples.BRep.Ref.VKernelCad3D
public import LeanQbe.T.Examples.BRep.Proofs.VKernelCad3DCoreMath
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
# Gap-4a Host-Glue Mathematical Soundness Proofs (`BRep/Proofs/VKernelCad3DGlueMath.lean`)

Zero-Mathlib (`<= std3`, `0 sorry`, `0 admit`, `0 maxHeartbeats`, `0` ISA imports,
`0` `Flint.Proofs.RealGrind`, `0` `BRep.Proofs.CRealBridge`, local private `vkCad3dGluePowNC`,
`100%` `#assert_std3`, strict `vkCad3d*` / `VkCad3d*` public prefix for `[M7]`):
1. `vkCad3d_check_convex_containment_sound`: exact `CReal³` interior containment
   `VkCad3dConvexContained a b eps → ∀ p, vkabSolidSet3 (vkCad3dPrimToSolidDesc b) p →
   Interior (vkabSolidSet3 (vkCad3dPrimToSolidDesc a)) p` across ALL 15 primitive pairs
   `A ∈ {BOX, CYLINDER, SPHERE} × B ∈ {BOX, CYLINDER, CONE, SPHERE, TORUS}`!
2. `vkCad3d_pbt_push_i64_exact` & `vkCad3d_promote_nodes_eval_exact`: exact 2-limb round-trip &
   monotonic prefix preservation for `VkPolyShell` + `Bsp3D` → `BrepPbtArena` promotion.
3. `vkCad3d_seg2d_pair_ok_disjoint` & `vkCad3d_check_2d_loop_simple_sound`: exact `CReal²`
   non-intersection of all non-adjacent line/arc/circle segment pairs and loop closure/non-degen.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.BRep.Proofs

open LeanQbe.T.Examples.Flint.Ref
open LeanQbe.T.Examples.Flint.Proofs
open LeanQbe.T.Examples.BRep.Ref

/-! ## 0. Local Private `CReal` Algebra & Vector Geometry (`0` `RealGrind`/`CRealBridge`) -/

private noncomputable def vkCad3dGluePowNC (x : CReal) : Nat → CReal
  | 0 => (1 : CReal)
  | n + 1 => x * vkCad3dGluePowNC x n

private noncomputable def vkCad3dGlueZPowNC (x : CReal) : Int → CReal
  | .ofNat n => vkCad3dGluePowNC x n
  | .negSucc n => (vkCad3dGluePowNC x (n + 1))⁻¹

private theorem vcg_ofRat_lt_iff (p q : Rat) : CReal.ofRat p < CReal.ofRat q ↔ p < q := by
  constructor
  · rintro ⟨hle, hne⟩
    have hpq : p ≤ q := (CReal.ofRat_le_iff p q).mp hle
    exact Rat.not_le.mp fun hqp => hne (congrArg CReal.ofRat (Rat.le_antisymm hpq hqp))
  · intro hlt
    exact ⟨(CReal.ofRat_le_iff p q).mpr (Rat.le_of_lt hlt),
      fun heq => Rat.ne_of_lt hlt (CReal.ofRat_inj.mp heq)⟩
private theorem vcg_le_of_not_lt {a b : CReal} (h : ¬ b < a) : a ≤ b := by
  rcases CReal.le_total a b with h1 | h2
  · exact h1
  · exact Classical.byContradiction (fun hne =>
      h ⟨h2, fun heq => hne (by rw [heq]; exact CReal.le_refl _)⟩)
private theorem vcg_not_lt_of_le {a b : CReal} (h : a ≤ b) : ¬ b < a :=
  fun ⟨hba, hne⟩ => hne (CReal.le_antisymm hba h)
private theorem vcg_lt_iff {a b : CReal} : a < b ↔ a ≤ b ∧ ¬ b ≤ a :=
  ⟨fun ⟨hab, hne⟩ => ⟨hab, fun hba => hne (CReal.le_antisymm hab hba)⟩,
   fun ⟨hab, hn⟩ => ⟨hab, fun heq => hn (by rw [heq]; exact CReal.le_refl _)⟩⟩
private theorem vcg_zero_lt_one : (0 : CReal) < (1 : CReal) :=
  (vcg_ofRat_lt_iff 0 1).mpr (by decide)
private theorem vcg_inv_one : (1 : CReal)⁻¹ = (1 : CReal) := by
  have h := CReal.mul_inv_cancel (x := (1 : CReal)) CReal.one_ne_zero
  rwa [CReal.one_mul] at h
private theorem vcg_inv_inv (a : CReal) : (a⁻¹)⁻¹ = a := by
  by_cases ha : a = 0
  · subst ha; rw [CReal.inv_zero, CReal.inv_zero]
  · have hne : a⁻¹ ≠ 0 := fun h0 => by
      have h1 := CReal.mul_inv_cancel ha; rw [h0, CReal.mul_zero] at h1
      exact CReal.one_ne_zero h1.symm
    have h2 := congrArg (a * ·) (CReal.mul_inv_cancel hne)
    rw [← CReal.mul_assoc, CReal.mul_inv_cancel ha, CReal.one_mul, CReal.mul_one] at h2
    exact h2
private theorem vcg_zpow_neg (a : CReal) (n : Int) :
    vkCad3dGlueZPowNC a (-n) = (vkCad3dGlueZPowNC a n)⁻¹ := by
  cases n with
  | ofNat k => cases k with | zero => exact vcg_inv_one.symm | succ _ => rfl
  | negSucc j => exact (vcg_inv_inv (vkCad3dGluePowNC a (j + 1))).symm
private theorem vcg_mul_lt_left {a b c : CReal} (h : a < b) (hc : (0 : CReal) < c) :
    c * a < c * b := by
  refine ⟨CReal.mul_le_mul_of_nonneg_left h.1 hc.1, fun heq => ?_⟩
  have h0 : c * (b - a) = 0 := by rw [CReal.mul_sub, heq, CReal.sub_self]
  rcases CReal.mul_eq_zero_iff.mp h0 with hc0 | hba0
  · exact hc.2 hc0.symm
  · exact h.2 (CReal.sub_eq_zero_iff.mp hba0).symm
private theorem vcg_mul_lt_right {a b c : CReal} (h : a < b) (hc : (0 : CReal) < c) :
    a * c < b * c := by
  rw [CReal.mul_comm a c, CReal.mul_comm b c]; exact vcg_mul_lt_left h hc

private noncomputable local instance : Pow CReal Nat := ⟨vkCad3dGluePowNC⟩
private noncomputable local instance : Pow CReal Int := ⟨vkCad3dGlueZPowNC⟩

private noncomputable local instance : Lean.Grind.Field CReal where
  nsmul := ⟨fun (n : Nat) (a : CReal) => (n : CReal) * a⟩
  zsmul := ⟨fun (i : Int) (a : CReal) => (i : CReal) * a⟩
  add_assoc := CReal.add_assoc; add_comm := CReal.add_comm; add_zero := CReal.add_zero
  neg_add_cancel := CReal.neg_add_cancel; sub_eq_add_neg := CReal.sub_eq_add_neg
  mul_assoc := CReal.mul_assoc; mul_comm := CReal.mul_comm; mul_one := CReal.mul_one
  one_mul := CReal.one_mul; left_distrib := CReal.mul_add; right_distrib := CReal.add_mul
  zero_mul := CReal.zero_mul; mul_zero := CReal.mul_zero; pow_zero _ := rfl
  pow_succ a n := CReal.mul_comm a (vkCad3dGluePowNC a n)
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
  zpow_succ a n := by rw [← Int.natCast_add_one]; exact CReal.mul_comm a (vkCad3dGluePowNC a n)
  zpow_neg := vcg_zpow_neg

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

private local instance : Std.LawfulOrderLT CReal where lt_iff _ _ := vcg_lt_iff

private local instance : Lean.Grind.OrderedAdd CReal where
  add_le_left_iff {a b} c := ⟨CReal.add_le_add_right c, fun h => by
    have h' := CReal.add_le_add_right (-c) h
    rwa [CReal.add_assoc, CReal.add_neg_cancel, CReal.add_zero,
      CReal.add_assoc, CReal.add_neg_cancel, CReal.add_zero] at h'⟩

private local instance : Lean.Grind.OrderedRing CReal where
  zero_lt_one := vcg_zero_lt_one
  mul_lt_mul_of_pos_left := vcg_mul_lt_left
  mul_lt_mul_of_pos_right := vcg_mul_lt_right

private theorem vcg_zero_mul (a : CReal) : (0 : CReal) * a = 0 := CReal.zero_mul a
private theorem vcg_neg_mul (a b : CReal) : (-a) * b = -(a * b) := CReal.neg_mul a b
private theorem vcg_mul_neg (a b : CReal) : a * (-b) = -(a * b) := by
  rw [CReal.mul_comm, CReal.neg_mul, CReal.mul_comm]
private theorem vcg_neg_neg (a : CReal) : -(-a) = a := by grind
private theorem vcg_inv_pos {a : CReal} (ha : (0 : CReal) < a) : (0 : CReal) < a⁻¹ := by
  rcases CReal.le_total a⁻¹ (0 : CReal) with h | h
  · exfalso
    have h1 := CReal.mul_le_mul_of_nonneg_left h ha.1
    rw [CReal.mul_inv_cancel ha.2.symm, CReal.mul_zero] at h1
    exact (vcg_lt_iff.mp vcg_zero_lt_one).2 h1
  · refine ⟨h, fun h0 => ?_⟩
    have h1 := CReal.mul_inv_cancel ha.2.symm
    rw [← h0, CReal.mul_zero] at h1; exact CReal.one_ne_zero h1.symm

private noncomputable abbrev vcgI (n : Int) : CReal := CReal.ofRat (n : Rat)

private theorem vcgI_add (a b : Int) : vcgI (a + b) = vcgI a + vcgI b := by
  unfold vcgI; rw [← CReal.ofRat_add, Rat.intCast_add]

private theorem vcgI_sub (a b : Int) : vcgI (a - b) = vcgI a - vcgI b := by
  unfold vcgI; rw [← CReal.ofRat_sub, Rat.intCast_sub]

private theorem vcgI_mul (a b : Int) : vcgI (a * b) = vcgI a * vcgI b := by
  unfold vcgI; rw [← CReal.ofRat_mul, Rat.intCast_mul]

private theorem vcgI_neg (a : Int) : vcgI (-a) = -vcgI a := by
  unfold vcgI; rw [← CReal.ofRat_neg, Rat.intCast_neg]

private theorem vcgI_le_iff (a b : Int) : vcgI a ≤ vcgI b ↔ a ≤ b := by
  unfold vcgI; rw [CReal.ofRat_le_iff, Rat.intCast_le_intCast]

private theorem vcgI_lt_iff (a b : Int) : vcgI a < vcgI b ↔ a < b := by
  rw [vcg_lt_iff, vcgI_le_iff, vcgI_le_iff]; omega

private theorem vcg_sq_nonneg (x : CReal) : (0 : CReal) ≤ x * x := by
  rcases CReal.le_total (0 : CReal) x with h | h
  · have := CReal.mul_le_mul_of_nonneg_left h h; rwa [CReal.mul_zero] at this
  · have hn : (0 : CReal) ≤ -x := by grind
    have := CReal.mul_le_mul_of_nonneg_left hn hn
    rw [CReal.mul_zero, vcg_neg_mul, vcg_mul_neg, vcg_neg_neg] at this; exact this

private theorem vcg_mul_pos {a b : CReal} (ha : (0 : CReal) < a) (hb : (0 : CReal) < b) :
    (0 : CReal) < a * b := by
  have h := CReal.mul_le_mul_of_nonneg_left hb.1 ha.1
  rw [CReal.mul_zero] at h
  refine ⟨h, fun heq => ?_⟩
  rcases CReal.mul_eq_zero_iff.mp heq.symm with h0 | h0
  · exact ha.2 h0.symm
  · exact hb.2 h0.symm

private theorem vcg_mul_nonneg {a b : CReal} (ha : (0 : CReal) ≤ a) (hb : (0 : CReal) ≤ b) :
    (0 : CReal) ≤ a * b := by
  have := CReal.mul_le_mul_of_nonneg_left hb ha; rwa [CReal.mul_zero] at this

private theorem vcg_abs_le_of_sq_le {a m : CReal} (hm : (0 : CReal) ≤ m)
    (hsq : a * a ≤ m * m) : -m ≤ a ∧ a ≤ m := by
  constructor
  · apply Classical.byContradiction; intro hlt
    have h1 : (0 : CReal) < -a - m := by grind
    have h2 : (0 : CReal) < -a + m := by grind
    have hp := vcg_mul_pos h1 h2; grind
  · apply Classical.byContradiction; intro hlt
    have h1 : (0 : CReal) < a - m := by grind
    have h2 : (0 : CReal) < a + m := by grind
    have hp := vcg_mul_pos h1 h2; grind

private theorem vcg_abs_lt_of_sq_lt {a m : CReal} (hm : (0 : CReal) < m)
    (hsq : a * a < m * m) : -m < a ∧ a < m := by
  constructor
  · apply Classical.byContradiction; intro hle
    have h1 : (0 : CReal) ≤ -a - m := by grind
    have h2 : (0 : CReal) ≤ -a + m := by grind
    have hp := vcg_mul_nonneg h1 h2; grind
  · apply Classical.byContradiction; intro hle
    have h1 : (0 : CReal) ≤ a - m := by grind
    have h2 : (0 : CReal) ≤ a + m := by grind
    have hp := vcg_mul_nonneg h1 h2; grind

private theorem vcg_sq_lt_cancel {k a b : CReal} (hk : (0 : CReal) < k)
    (h : k * a < k * b) : a < b := by
  apply Classical.byContradiction; intro hge
  have := CReal.mul_le_mul_of_nonneg_left (vcg_le_of_not_lt hge) hk.1
  exact vcg_not_lt_of_le this h

private theorem vcg_sq_le_cancel {k a b : CReal} (hk : (0 : CReal) < k)
    (h : k * a ≤ k * b) : a ≤ b := by
  apply Classical.byContradiction; intro hlt
  have hgt : b < a := by grind
  have h1 : k * b < k * a := by
    have := vcg_mul_pos hk (by grind : (0 : CReal) < a - b); grind
  exact vcg_not_lt_of_le h h1

private theorem vcg_cs2 (a1 a2 b1 b2 : CReal) :
    (a1 * b1 + a2 * b2) * (a1 * b1 + a2 * b2) ≤
    (a1 * a1 + a2 * a2) * (b1 * b1 + b2 * b2) := by
  have hnn := vcg_sq_nonneg (a1 * b2 - a2 * b1); grind

private theorem vcg_cs3 (a1 a2 a3 b1 b2 b3 : CReal) :
    (a1 * b1 + a2 * b2 + a3 * b3) * (a1 * b1 + a2 * b2 + a3 * b3) ≤
    (a1 * a1 + a2 * a2 + a3 * a3) * (b1 * b1 + b2 * b2 + b3 * b3) := by
  have h1 := vcg_sq_nonneg (a1 * b2 - a2 * b1)
  have h2 := vcg_sq_nonneg (a2 * b3 - a3 * b2)
  have h3 := vcg_sq_nonneg (a3 * b1 - a1 * b3)
  grind

private theorem vcg_tri_sq2 {u1 u2 v1 v2 A B : CReal} (hA : (0 : CReal) < A) (hB : (0 : CReal) ≤ B)
    (hu : u1 * u1 + u2 * u2 < A * A) (hv : v1 * v1 + v2 * v2 ≤ B * B) :
    (u1 + v1) * (u1 + v1) + (u2 + v2) * (u2 + v2) < (A + B) * (A + B) := by
  have hcs := vcg_cs2 u1 u2 v1 v2
  have huNN : (0 : CReal) ≤ u1 * u1 + u2 * u2 := by
    have := vcg_sq_nonneg u1; have := vcg_sq_nonneg u2; grind
  have hvNN : (0 : CReal) ≤ v1 * v1 + v2 * v2 := by
    have := vcg_sq_nonneg v1; have := vcg_sq_nonneg v2; grind
  have hAB : (u1 * v1 + u2 * v2) * (u1 * v1 + u2 * v2) ≤ (A * B) * (A * B) := by
    have h1 := CReal.mul_le_mul_of_nonneg_right hu.1 hvNN
    have h2 := CReal.mul_le_mul_of_nonneg_left hv (vcg_mul_nonneg hA.1 hA.1)
    have h3 : (A * A) * (B * B) = (A * B) * (A * B) := by grind
    exact CReal.le_trans hcs (CReal.le_trans h1 (h3 ▸ h2))
  have hDot := (vcg_abs_le_of_sq_le (vcg_mul_nonneg hA.1 hB) hAB).2
  grind

private theorem vcg_tri_sq3 {u1 u2 u3 v1 v2 v3 A B : CReal}
    (hA : (0 : CReal) < A) (hB : (0 : CReal) ≤ B)
    (hu : u1 * u1 + u2 * u2 + u3 * u3 < A * A)
    (hv : v1 * v1 + v2 * v2 + v3 * v3 ≤ B * B) :
    (u1 + v1) * (u1 + v1) + (u2 + v2) * (u2 + v2) + (u3 + v3) * (u3 + v3) <
      (A + B) * (A + B) := by
  have hcs := vcg_cs3 u1 u2 u3 v1 v2 v3
  have huNN : (0 : CReal) ≤ u1 * u1 + u2 * u2 + u3 * u3 := by
    have := vcg_sq_nonneg u1; have := vcg_sq_nonneg u2; have := vcg_sq_nonneg u3; grind
  have hvNN : (0 : CReal) ≤ v1 * v1 + v2 * v2 + v3 * v3 := by
    have := vcg_sq_nonneg v1; have := vcg_sq_nonneg v2; have := vcg_sq_nonneg v3; grind
  have hAB : (u1 * v1 + u2 * v2 + u3 * v3) * (u1 * v1 + u2 * v2 + u3 * v3) ≤ (A * B) * (A * B) := by
    have h1 := CReal.mul_le_mul_of_nonneg_right hu.1 hvNN
    have h2 := CReal.mul_le_mul_of_nonneg_left hv (vcg_mul_nonneg hA.1 hA.1)
    have h3 : (A * A) * (B * B) = (A * B) * (A * B) := by grind
    exact CReal.le_trans hcs (CReal.le_trans h1 (h3 ▸ h2))
  have hDot := (vcg_abs_le_of_sq_le (vcg_mul_nonneg hA.1 hB) hAB).2
  grind

private theorem vcg_quad_conv {t u v : CReal} (ht0 : (0 : CReal) ≤ t) (ht1 : t ≤ (1 : CReal)) :
    ((1 - t) * u + t * v) * ((1 - t) * u + t * v) ≤ (1 - t) * (u * u) + t * (v * v) := by
  have hnn := vcg_mul_nonneg (vcg_mul_nonneg ht0 (by grind : (0 : CReal) ≤ 1 - t))
    (vcg_sq_nonneg (u - v))
  grind

/-- Exact algebraic 3D orthonormal frame identity (via BAC-CAB + Lagrange, zero determinants):
if `|u|² = |v|² = |w|² = s² > 0` and `u ⊥ v ⊥ w ⊥ u`, then for every `d ∈ CReal³`:
1. `s² * d = (d·u) u + (d·v) v + (d·w) w`, and
2. `(d·u)² + (d·v)² + (d·w)² = s² * |d|²`. -/
private theorem vcg_ortho_basis {s ux uy uz vx vy vz wx wy wz dx dy dz : CReal}
    (hs : (0 : CReal) < s)
    (hu : ux * ux + uy * uy + uz * uz = s * s)
    (hv : vx * vx + vy * vy + vz * vz = s * s)
    (hw : wx * wx + wy * wy + wz * wz = s * s)
    (huv : ux * vx + uy * vy + uz * vz = 0)
    (hvw : vx * wx + vy * wy + vz * wz = 0)
    (hwu : wx * ux + wy * uy + wz * uz = 0) :
    let lx := dx * ux + dy * uy + dz * uz
    let ly := dx * vx + dy * vy + dz * vz
    let lz := dx * wx + dy * wy + dz * wz
    (s * s * dx = lx * ux + ly * vx + lz * wx ∧
     s * s * dy = lx * uy + ly * vy + lz * wy ∧
     s * s * dz = lx * uz + ly * vz + lz * wz) ∧
    lx * lx + ly * ly + lz * lz = s * s * (dx * dx + dy * dy + dz * dz) := by
  let lx := dx * ux + dy * uy + dz * uz
  let ly := dx * vx + dy * vy + dz * vz
  let lz := dx * wx + dy * wy + dz * wz
  let rx := s * s * dx - (lx * ux + ly * vx + lz * wx)
  let ry := s * s * dy - (lx * uy + ly * vy + lz * wy)
  let rz := s * s * dz - (lx * uz + ly * vz + lz * wz)
  have hru : rx * ux + ry * uy + rz * uz = 0 := by
    dsimp only [rx, ry, rz, lx, ly, lz]; grind
  have hrv : rx * vx + ry * vy + rz * vz = 0 := by
    dsimp only [rx, ry, rz, lx, ly, lz]; grind
  have hrw : rx * wx + ry * wy + rz * wz = 0 := by
    dsimp only [rx, ry, rz, lx, ly, lz]; grind
  let cx := uy * vz - uz * vy; let cy := uz * vx - ux * vz; let cz := ux * vy - uy * vx
  have hc2 : cx * cx + cy * cy + cz * cz = (s * s) * (s * s) := by
    have hLag : cx * cx + cy * cy + cz * cz + (ux * vx + uy * vy + uz * vz) *
        (ux * vx + uy * vy + uz * vz) =
        (ux * ux + uy * uy + uz * uz) * (vx * vx + vy * vy + vz * vz) := by
      dsimp only [cx, cy, cz]; grind
    rw [huv, hu, hv] at hLag; grind
  have hwcX : wy * cz - wz * cy = 0 := by
    have hBac : wy * cz - wz * cy = (wx * vx + wy * vy + wz * vz) * ux -
        (wx * ux + wy * uy + wz * uz) * vx := by dsimp only [cx, cy, cz]; grind
    rw [hBac, show wx * vx + wy * vy + wz * vz = vx * wx + vy * wy + vz * wz by grind, hvw, hwu]
    grind
  have hwcY : wz * cx - wx * cz = 0 := by
    have hBac : wz * cx - wx * cz = (wx * vx + wy * vy + wz * vz) * uy -
        (wx * ux + wy * uy + wz * uz) * vy := by dsimp only [cx, cy, cz]; grind
    rw [hBac, show wx * vx + wy * vy + wz * vz = vx * wx + vy * wy + vz * wz by grind, hvw, hwu]
    grind
  have hwcZ : wx * cy - wy * cx = 0 := by
    have hBac : wx * cy - wy * cx = (wx * vx + wy * vy + wz * vz) * uz -
        (wx * ux + wy * uy + wz * uz) * vz := by dsimp only [cx, cy, cz]; grind
    rw [hBac, show wx * vx + wy * vy + wz * vz = vx * wx + vy * wy + vz * wz by grind, hvw, hwu]
    grind
  have hwcDot2 : (wx * cx + wy * cy + wz * cz) * (wx * cx + wy * cy + wz * cz) =
      (s * s) * ((s * s) * (s * s)) := by
    have hLag : (wy * cz - wz * cy) * (wy * cz - wz * cy) +
        (wz * cx - wx * cz) * (wz * cx - wx * cz) +
        (wx * cy - wy * cx) * (wx * cy - wy * cx) +
        (wx * cx + wy * cy + wz * cz) * (wx * cx + wy * cy + wz * cz) =
        (wx * wx + wy * wy + wz * wz) * (cx * cx + cy * cy + cz * cz) := by grind
    rw [hwcX, hwcY, hwcZ, hw, hc2] at hLag; grind
  have hwcNe : wx * cx + wy * cy + wz * cz ≠ 0 := by
    intro h0; rw [h0] at hwcDot2
    have hs2 := vcg_mul_pos hs hs
    have hs6 := vcg_mul_pos hs2 (vcg_mul_pos hs2 hs2)
    grind
  have hrcX : ry * cz - rz * cy = 0 := by
    have hBac : ry * cz - rz * cy = (rx * vx + ry * vy + rz * vz) * ux -
        (rx * ux + ry * uy + rz * uz) * vx := by dsimp only [cx, cy, cz]; grind
    rw [hBac, hrv, hru]; grind
  have hrcY : rz * cx - rx * cz = 0 := by
    have hBac : rz * cx - rx * cz = (rx * vx + ry * vy + rz * vz) * uy -
        (rx * ux + ry * uy + rz * uz) * vy := by dsimp only [cx, cy, cz]; grind
    rw [hBac, hrv, hru]; grind
  have hrcZ : rx * cy - ry * cx = 0 := by
    have hBac : rx * cy - ry * cx = (rx * vx + ry * vy + rz * vz) * uz -
        (rx * ux + ry * uy + rz * uz) * vz := by dsimp only [cx, cy, cz]; grind
    rw [hBac, hrv, hru]; grind
  have hrx0 : rx = 0 := by
    have hBac : wy * (rx * cy - ry * cx) - wz * (rz * cx - rx * cz) =
        (wx * cx + wy * cy + wz * cz) * rx - (rx * wx + ry * wy + rz * wz) * cx := by grind
    rw [hrcZ, hrcY, hrw] at hBac
    have h0 : (wx * cx + wy * cy + wz * cz) * rx = 0 := by grind
    exact (CReal.mul_eq_zero_iff.mp h0).resolve_left hwcNe
  have hry0 : ry = 0 := by
    have hBac : wz * (ry * cz - rz * cy) - wx * (rx * cy - ry * cx) =
        (wx * cx + wy * cy + wz * cz) * ry - (rx * wx + ry * wy + rz * wz) * cy := by grind
    rw [hrcX, hrcZ, hrw] at hBac
    have h0 : (wx * cx + wy * cy + wz * cz) * ry = 0 := by grind
    exact (CReal.mul_eq_zero_iff.mp h0).resolve_left hwcNe
  have hrz0 : rz = 0 := by
    have hBac : wx * (rz * cx - rx * cz) - wy * (ry * cz - rz * cy) =
        (wx * cx + wy * cy + wz * cz) * rz - (rx * wx + ry * wy + rz * wz) * cz := by grind
    rw [hrcY, hrcX, hrw] at hBac
    have h0 : (wx * cx + wy * cy + wz * cz) * rz = 0 := by grind
    exact (CReal.mul_eq_zero_iff.mp h0).resolve_left hwcNe
  have h1 : s * s * dx = lx * ux + ly * vx + lz * wx := by dsimp only [rx] at hrx0; grind
  have h2 : s * s * dy = lx * uy + ly * vy + lz * wy := by dsimp only [ry] at hry0; grind
  have h3 : s * s * dz = lx * uz + ly * vz + lz * wz := by dsimp only [rz] at hrz0; grind
  refine ⟨⟨h1, h2, h3⟩, ?_⟩
  have hDot : s * s * (dx * dx + dy * dy + dz * dz) =
      (s * s * dx) * dx + (s * s * dy) * dy + (s * s * dz) * dz := by grind
  rw [hDot, h1, h2, h3]; dsimp only [lx, ly, lz]; grind

private theorem vcg_ortho_cols {s ux uy uz vx vy vz wx wy wz : CReal}
    (hs : (0 : CReal) < s)
    (hu : ux * ux + uy * uy + uz * uz = s * s)
    (hv : vx * vx + vy * vy + vz * vz = s * s)
    (hw : wx * wx + wy * wy + wz * wz = s * s)
    (huv : ux * vx + uy * vy + uz * vz = 0)
    (hvw : vx * wx + vy * wy + vz * wz = 0)
    (hwu : wx * ux + wy * uy + wz * uz = 0) :
    ux * ux + vx * vx + wx * wx = s * s ∧
    uy * uy + vy * vy + wy * wy = s * s ∧
    uz * uz + vz * vz + wz * wz = s * s := by
  have hx := (vcg_ortho_basis (dx := 1) (dy := 0) (dz := 0) hs hu hv hw huv hvw hwu).2
  have hy := (vcg_ortho_basis (dx := 0) (dy := 1) (dz := 0) hs hu hv hw huv hvw hwu).2
  have hz := (vcg_ortho_basis (dx := 0) (dy := 0) (dz := 1) hs hu hv hw huv hvw hwu).2
  exact ⟨by grind, by grind, by grind⟩

/-! ## 1. Convex Containment Soundness (`vkCad3d_check_convex_containment_sound`) -/

private noncomputable def vcgInStrictShrunk (a : VkCad3dPrimDescModel) (m : CReal)
    (q : Pt3) : Prop :=
  if a.kind = vkCad3dPrimBox then
    vcgI a.bminX + m < q.1 ∧ q.1 < vcgI a.bmaxX - m ∧
    vcgI a.bminY + m < q.2.1 ∧ q.2.1 < vcgI a.bmaxY - m ∧
    vcgI a.bminZ + m < q.2.2 ∧ q.2.2 < vcgI a.bmaxZ - m
  else if a.kind = vkCad3dPrimSphere then
    m < vcgI a.r1 ∧
    (q.1 - vcgI a.cx) * (q.1 - vcgI a.cx) +
    (q.2.1 - vcgI a.cy) * (q.2.1 - vcgI a.cy) +
    (q.2.2 - vcgI a.cz) * (q.2.2 - vcgI a.cz) < (vcgI a.r1 - m) * (vcgI a.r1 - m)
  else if a.kind = vkCad3dPrimCylinder then
    let sa := vcgI (a.frameScale : Int)
    let dx := q.1 - vcgI a.cx; let dy := q.2.1 - vcgI a.cy; let dz := q.2.2 - vcgI a.cz
    let lx := dx * vcgI a.ux + dy * vcgI a.uy + dz * vcgI a.uz
    let ly := dx * vcgI a.vx + dy * vcgI a.vy + dz * vcgI a.vz
    let lz := dx * vcgI a.wx + dy * vcgI a.wy + dz * vcgI a.wz
    m < vcgI a.r1 ∧
    sa * (vcgI a.z0 + m) < lz ∧ lz < sa * (vcgI a.z1 - m) ∧
    lx * lx + ly * ly < (sa * (vcgI a.r1 - m)) * (sa * (vcgI a.r1 - m))
  else False

private theorem vcg_inStrictShrunk_convex {a : VkCad3dPrimDescModel} {m t : CReal}
    {p1 p2 : Pt3} (ht0 : (0 : CReal) ≤ t) (ht1 : t ≤ (1 : CReal))
    (h1 : vcgInStrictShrunk a m p1) (h2 : vcgInStrictShrunk a m p2) :
    vcgInStrictShrunk a m ((1 - t) * p1.1 + t * p2.1,
      (1 - t) * p1.2.1 + t * p2.2.1, (1 - t) * p1.2.2 + t * p2.2.2) := by
  have hLinLt : ∀ x1 x2 lo hi : CReal, lo < x1 → x1 < hi → lo < x2 → x2 < hi →
      lo < (1 - t) * x1 + t * x2 ∧ (1 - t) * x1 + t * x2 < hi := by
    intro x1 x2 lo hi h1l h1h h2l h2h
    by_cases ht0' : t = 0
    · subst ht0'; grind
    · by_cases ht1' : t = 1
      · subst ht1'; grind
      · have htp : (0 : CReal) < t := ⟨ht0, fun h => ht0' h.symm⟩
        have h1tp : (0 : CReal) < 1 - t := ⟨by grind, fun h => ht1' (by grind)⟩
        have a1 := vcg_mul_pos h1tp (by grind : (0 : CReal) < x1 - lo)
        have a2 := vcg_mul_pos htp (by grind : (0 : CReal) < x2 - lo)
        have b1 := vcg_mul_pos h1tp (by grind : (0 : CReal) < hi - x1)
        have b2 := vcg_mul_pos htp (by grind : (0 : CReal) < hi - x2)
        exact ⟨by grind, by grind⟩
  have hLinLt1 : ∀ x1 x2 hi : CReal, x1 < hi → x2 < hi → (1 - t) * x1 + t * x2 < hi := by
    intro x1 x2 hi h1h h2h
    by_cases ht0' : t = 0
    · subst ht0'; grind
    · by_cases ht1' : t = 1
      · subst ht1'; grind
      · have htp : (0 : CReal) < t := ⟨ht0, fun h => ht0' h.symm⟩
        have h1tp : (0 : CReal) < 1 - t := ⟨by grind, fun h => ht1' (by grind)⟩
        have b1 := vcg_mul_pos h1tp (by grind : (0 : CReal) < hi - x1)
        have b2 := vcg_mul_pos htp (by grind : (0 : CReal) < hi - x2)
        grind
  unfold vcgInStrictShrunk at h1 h2 ⊢
  by_cases hBx : a.kind = vkCad3dPrimBox
  · simp only [hBx, ↓reduceIte] at h1 h2 ⊢
    have hx := hLinLt p1.1 p2.1 _ _ h1.1 h1.2.1 h2.1 h2.2.1
    have hy := hLinLt p1.2.1 p2.2.1 _ _ h1.2.2.1 h1.2.2.2.1 h2.2.2.1 h2.2.2.2.1
    have hz := hLinLt p1.2.2 p2.2.2 _ _ h1.2.2.2.2.1 h1.2.2.2.2.2 h2.2.2.2.2.1 h2.2.2.2.2.2
    exact ⟨hx.1, hx.2, hy.1, hy.2, hz.1, hz.2⟩
  · simp only [hBx, ↓reduceIte] at h1 h2 ⊢
    by_cases hSp : a.kind = vkCad3dPrimSphere
    · simp only [hSp, ↓reduceIte] at h1 h2 ⊢
      refine ⟨h1.1, ?_⟩
      have hd1 : (1 - t) * p1.1 + t * p2.1 - vcgI a.cx =
          (1 - t) * (p1.1 - vcgI a.cx) + t * (p2.1 - vcgI a.cx) := by grind
      have hd2 : (1 - t) * p1.2.1 + t * p2.2.1 - vcgI a.cy =
          (1 - t) * (p1.2.1 - vcgI a.cy) + t * (p2.2.1 - vcgI a.cy) := by grind
      have hd3 : (1 - t) * p1.2.2 + t * p2.2.2 - vcgI a.cz =
          (1 - t) * (p1.2.2 - vcgI a.cz) + t * (p2.2.2 - vcgI a.cz) := by grind
      rw [hd1, hd2, hd3]
      have c1 := vcg_quad_conv (u := p1.1 - vcgI a.cx) (v := p2.1 - vcgI a.cx) ht0 ht1
      have c2 := vcg_quad_conv (u := p1.2.1 - vcgI a.cy) (v := p2.2.1 - vcgI a.cy) ht0 ht1
      have c3 := vcg_quad_conv (u := p1.2.2 - vcgI a.cz) (v := p2.2.2 - vcgI a.cz) ht0 ht1
      have hB := hLinLt1 _ _ ((vcgI a.r1 - m) * (vcgI a.r1 - m)) h1.2 h2.2
      clear hLinLt hLinLt1; grind
    · simp only [hSp, ↓reduceIte] at h1 h2 ⊢
      by_cases hCy : a.kind = vkCad3dPrimCylinder
      · simp only [hCy, ↓reduceIte] at h1 h2 ⊢
        let lx1 := (p1.1 - vcgI a.cx) * vcgI a.ux + (p1.2.1 - vcgI a.cy) * vcgI a.uy +
          (p1.2.2 - vcgI a.cz) * vcgI a.uz
        let lx2 := (p2.1 - vcgI a.cx) * vcgI a.ux + (p2.2.1 - vcgI a.cy) * vcgI a.uy +
          (p2.2.2 - vcgI a.cz) * vcgI a.uz
        let ly1 := (p1.1 - vcgI a.cx) * vcgI a.vx + (p1.2.1 - vcgI a.cy) * vcgI a.vy +
          (p1.2.2 - vcgI a.cz) * vcgI a.vz
        let ly2 := (p2.1 - vcgI a.cx) * vcgI a.vx + (p2.2.1 - vcgI a.cy) * vcgI a.vy +
          (p2.2.2 - vcgI a.cz) * vcgI a.vz
        let lz1 := (p1.1 - vcgI a.cx) * vcgI a.wx + (p1.2.1 - vcgI a.cy) * vcgI a.wy +
          (p1.2.2 - vcgI a.cz) * vcgI a.wz
        let lz2 := (p2.1 - vcgI a.cx) * vcgI a.wx + (p2.2.1 - vcgI a.cy) * vcgI a.wy +
          (p2.2.2 - vcgI a.cz) * vcgI a.wz
        have hlx : ((1 - t) * p1.1 + t * p2.1 - vcgI a.cx) * vcgI a.ux +
            ((1 - t) * p1.2.1 + t * p2.2.1 - vcgI a.cy) * vcgI a.uy +
            ((1 - t) * p1.2.2 + t * p2.2.2 - vcgI a.cz) * vcgI a.uz =
            (1 - t) * lx1 + t * lx2 := by dsimp only [lx1, lx2]; grind
        have hly : ((1 - t) * p1.1 + t * p2.1 - vcgI a.cx) * vcgI a.vx +
            ((1 - t) * p1.2.1 + t * p2.2.1 - vcgI a.cy) * vcgI a.vy +
            ((1 - t) * p1.2.2 + t * p2.2.2 - vcgI a.cz) * vcgI a.vz =
            (1 - t) * ly1 + t * ly2 := by dsimp only [ly1, ly2]; grind
        have hlz : ((1 - t) * p1.1 + t * p2.1 - vcgI a.cx) * vcgI a.wx +
            ((1 - t) * p1.2.1 + t * p2.2.1 - vcgI a.cy) * vcgI a.wy +
            ((1 - t) * p1.2.2 + t * p2.2.2 - vcgI a.cz) * vcgI a.wz =
            (1 - t) * lz1 + t * lz2 := by dsimp only [lz1, lz2]; grind
        rw [hlx, hly, hlz]
        have hz := hLinLt lz1 lz2 _ _ h1.2.1 h1.2.2.1 h2.2.1 h2.2.2.1
        have c1 := vcg_quad_conv (u := lx1) (v := lx2) ht0 ht1
        have c2 := vcg_quad_conv (u := ly1) (v := ly2) ht0 ht1
        have hB := hLinLt1 (lx1 * lx1 + ly1 * ly1) (lx2 * lx2 + ly2 * ly2) _ h1.2.2.2 h2.2.2.2
        refine ⟨h1.1, hz.1, hz.2, ?_⟩
        clear hLinLt hLinLt1; grind
      · simp only [hCy, ↓reduceIte] at h1

private theorem vcg_pt_in_convex_prim_to_shrunk {a : VkCad3dPrimDescModel}
    {px py pz margin : Int} {scPt : Nat}
    (_haV : vkCad3dPrimValidA a)
    (hOk : vkCad3dPtInConvexPrimBool a px py pz margin scPt = true) :
    0 < scPt ∧ 0 ≤ margin ∧
    vcgInStrictShrunk a (vcgI margin)
      (vcgI px / vcgI (scPt : Int), vcgI py / vcgI (scPt : Int),
       vcgI pz / vcgI (scPt : Int)) := by
  unfold vkCad3dPtInConvexPrimBool at hOk
  by_cases hBad : (scPt == 0 || scPt > vkabFrameScaleMax ||
      margin < 0 || margin > vkCad3dCoordBound) = true
  · simp only [hBad, ↓reduceIte] at hOk; cases hOk
  · simp only [hBad, Bool.false_eq_true, ↓reduceIte] at hOk
    have hscPos : 0 < scPt := by
      apply Classical.byContradiction; intro h0
      have : scPt = 0 := by omega
      subst this; exact hBad (by simp)
    have hMargNN : 0 ≤ margin := by
      apply Classical.byContradiction; intro hlt
      have : decide (margin < 0) = true := decide_eq_true (by omega)
      exact hBad (by simp [this])
    have hspPos : (0 : CReal) < vcgI (scPt : Int) := (vcgI_lt_iff 0 (scPt : Int)).mpr (by omega)
    have hspNe : vcgI (scPt : Int) ≠ 0 := hspPos.2.symm
    have hMulDiv : ∀ v : Int,
        vcgI (scPt : Int) * (vcgI v / vcgI (scPt : Int)) = vcgI v := fun v => by
      rw [CReal.div_eq_mul_inv, CReal.mul_comm (vcgI v), ← CReal.mul_assoc,
        CReal.mul_inv_cancel hspNe, CReal.one_mul]
    refine ⟨hscPos, hMargNN, ?_⟩
    unfold vcgInStrictShrunk
    by_cases hBx : a.kind = vkCad3dPrimBox
    · simp only [hBx, beq_self_eq_true, ↓reduceIte, decide_eq_true_eq] at hOk ⊢
      have hx1 := (vcgI_lt_iff _ _).mpr hOk.1
      have hx2 := (vcgI_lt_iff _ _).mpr hOk.2.1
      have hy1 := (vcgI_lt_iff _ _).mpr hOk.2.2.1
      have hy2 := (vcgI_lt_iff _ _).mpr hOk.2.2.2.1
      have hz1 := (vcgI_lt_iff _ _).mpr hOk.2.2.2.2.1
      have hz2 := (vcgI_lt_iff _ _).mpr hOk.2.2.2.2.2
      simp only [vcgI_mul, vcgI_add, vcgI_sub] at hx1 hx2 hy1 hy2 hz1 hz2
      exact ⟨vcg_sq_lt_cancel hspPos (by rw [hMulDiv]; exact hx1),
        vcg_sq_lt_cancel hspPos (by rw [hMulDiv]; exact hx2),
        vcg_sq_lt_cancel hspPos (by rw [hMulDiv]; exact hy1),
        vcg_sq_lt_cancel hspPos (by rw [hMulDiv]; exact hy2),
        vcg_sq_lt_cancel hspPos (by rw [hMulDiv]; exact hz1),
        vcg_sq_lt_cancel hspPos (by rw [hMulDiv]; exact hz2)⟩
    · have hBxB : (a.kind == vkCad3dPrimBox) = false := beq_false_of_ne hBx
      simp only [hBx, hBxB, Bool.false_eq_true, ↓reduceIte] at hOk ⊢
      by_cases hSp : a.kind = vkCad3dPrimSphere
      · simp only [hSp, beq_self_eq_true, ↓reduceIte, decide_eq_true_eq] at hOk ⊢
        refine ⟨(vcgI_lt_iff _ _).mpr hOk.1, ?_⟩
        have hlt := (vcgI_lt_iff _ _).mpr hOk.2
        have hdx : vcgI (px - (scPt : Int) * a.cx) =
            vcgI (scPt : Int) * (vcgI px / vcgI (scPt : Int) - vcgI a.cx) := by
          rw [vcgI_sub, vcgI_mul, CReal.mul_sub, hMulDiv]
        have hdy : vcgI (py - (scPt : Int) * a.cy) =
            vcgI (scPt : Int) * (vcgI py / vcgI (scPt : Int) - vcgI a.cy) := by
          rw [vcgI_sub, vcgI_mul, CReal.mul_sub, hMulDiv]
        have hdz : vcgI (pz - (scPt : Int) * a.cz) =
            vcgI (scPt : Int) * (vcgI pz / vcgI (scPt : Int) - vcgI a.cz) := by
          rw [vcgI_sub, vcgI_mul, CReal.mul_sub, hMulDiv]
        simp only [vcgI_add, vcgI_mul, hdx, hdy, hdz, vcgI_sub] at hlt
        refine vcg_sq_lt_cancel (vcg_mul_pos hspPos hspPos) ?_
        clear hMulDiv hOk; grind
      · have hSpB : (a.kind == vkCad3dPrimSphere) = false := beq_false_of_ne hSp
        simp only [hSp, hSpB, Bool.false_eq_true, ↓reduceIte] at hOk ⊢
        by_cases hCy : a.kind = vkCad3dPrimCylinder
        · simp only [hCy, beq_self_eq_true, ↓reduceIte, decide_eq_true_eq] at hOk ⊢
          have hdx : vcgI (px - (scPt : Int) * a.cx) =
              vcgI (scPt : Int) * (vcgI px / vcgI (scPt : Int) - vcgI a.cx) := by
            rw [vcgI_sub, vcgI_mul, CReal.mul_sub, hMulDiv]
          have hdy : vcgI (py - (scPt : Int) * a.cy) =
              vcgI (scPt : Int) * (vcgI py / vcgI (scPt : Int) - vcgI a.cy) := by
            rw [vcgI_sub, vcgI_mul, CReal.mul_sub, hMulDiv]
          have hdz : vcgI (pz - (scPt : Int) * a.cz) =
              vcgI (scPt : Int) * (vcgI pz / vcgI (scPt : Int) - vcgI a.cz) := by
            rw [vcgI_sub, vcgI_mul, CReal.mul_sub, hMulDiv]
          have hz1 := (vcgI_lt_iff _ _).mpr hOk.2.1
          have hz2 := (vcgI_lt_iff _ _).mpr hOk.2.2.1
          have hrad := (vcgI_lt_iff _ _).mpr hOk.2.2.2
          simp only [vcgI_add, vcgI_sub, vcgI_mul, hdx, hdy, hdz] at hz1 hz2 hrad
          have hFac : ∀ (qC x y z u v w : CReal),
              qC * x * u + qC * y * v + qC * z * w = qC * (x * u + y * v + z * w) := by
            intros; grind
          have hMul2 : ∀ (qC a b : CReal), qC * a * b = qC * (a * b) :=
            fun _ _ _ => CReal.mul_assoc ..
          have hSq2 : ∀ (qC a : CReal), (qC * a) * (qC * a) = (qC * qC) * (a * a) := fun qC a => by
            clear hMulDiv hOk hz1 hz2 hrad hFac hMul2 hdx hdy hdz; grind
          refine ⟨(vcgI_lt_iff _ _).mpr hOk.1,
            vcg_sq_lt_cancel hspPos (by rw [← hMul2, ← hFac]; exact hz1),
            vcg_sq_lt_cancel hspPos (by rw [← hFac, ← hMul2]; exact hz2),
            vcg_sq_lt_cancel (vcg_mul_pos hspPos hspPos) ?_⟩
          rw [hFac, hFac, hMul2 (vcgI (scPt : Int)) (vcgI (a.frameScale : Int)),
            hSq2, hSq2, hSq2, ← CReal.mul_add] at hrad
          exact hrad
        · have hCyB : (a.kind == vkCad3dPrimCylinder) = false := beq_false_of_ne hCy
          simp only [hCyB, Bool.false_eq_true, ↓reduceIte] at hOk

private theorem vcg_ball_from_shrunk {a : VkCad3dPrimDescModel} {m : CReal} {c q : Pt3}
    (haV : vkCad3dPrimValidA a) (hm : (0 : CReal) ≤ m)
    (hc : vcgInStrictShrunk a m c)
    (hDist : (q.1 - c.1) * (q.1 - c.1) + (q.2.1 - c.2.1) * (q.2.1 - c.2.1) +
             (q.2.2 - c.2.2) * (q.2.2 - c.2.2) ≤ m * m) :
    vcgInStrictShrunk a (0 : CReal) q := by
  unfold vcgInStrictShrunk at hc ⊢
  by_cases hBx : a.kind = vkCad3dPrimBox
  · simp only [hBx, ↓reduceIte] at hc ⊢
    have hx := vcg_abs_le_of_sq_le (a := q.1 - c.1) hm (by
      have h1 := vcg_sq_nonneg (q.2.1 - c.2.1); have h2 := vcg_sq_nonneg (q.2.2 - c.2.2)
      clear haV; grind)
    have hy := vcg_abs_le_of_sq_le (a := q.2.1 - c.2.1) hm (by
      have h1 := vcg_sq_nonneg (q.1 - c.1); have h2 := vcg_sq_nonneg (q.2.2 - c.2.2)
      clear haV; grind)
    have hz := vcg_abs_le_of_sq_le (a := q.2.2 - c.2.2) hm (by
      have h1 := vcg_sq_nonneg (q.1 - c.1); have h2 := vcg_sq_nonneg (q.2.1 - c.2.1)
      clear haV; grind)
    clear haV hDist; grind
  · simp only [hBx, ↓reduceIte] at hc ⊢
    by_cases hSp : a.kind = vkCad3dPrimSphere
    · simp only [hSp, ↓reduceIte] at hc ⊢
      have hT := vcg_tri_sq3 (u1 := c.1 - vcgI a.cx) (u2 := c.2.1 - vcgI a.cy)
        (u3 := c.2.2 - vcgI a.cz) (v1 := q.1 - c.1) (v2 := q.2.1 - c.2.1)
        (v3 := q.2.2 - c.2.2) (A := vcgI a.r1 - m) (B := m)
        (by grind) hm hc.2 hDist
      refine ⟨by grind, ?_⟩
      have hEq1 : (c.1 - vcgI a.cx) + (q.1 - c.1) = q.1 - vcgI a.cx := by grind
      have hEq2 : (c.2.1 - vcgI a.cy) + (q.2.1 - c.2.1) = q.2.1 - vcgI a.cy := by grind
      have hEq3 : (c.2.2 - vcgI a.cz) + (q.2.2 - c.2.2) = q.2.2 - vcgI a.cz := by grind
      have hEq4 : vcgI a.r1 - m + m = vcgI a.r1 - 0 := by grind
      rwa [hEq1, hEq2, hEq3, hEq4] at hT
    · simp only [hSp, ↓reduceIte] at hc ⊢
      by_cases hCy : a.kind = vkCad3dPrimCylinder
      · simp only [hCy, ↓reduceIte] at hc ⊢
        have hOrtho : vkCad3dPrimFrameOrtho a := by
          rcases haV.2 with h | h | h
          · exact absurd (h.1.symm.trans hCy) (by decide)
          · exact absurd (h.1.symm.trans hCy) (by decide)
          · exact h.2.2.2
        have hsa : (0 : CReal) < vcgI (a.frameScale : Int) :=
          (vcgI_lt_iff 0 (a.frameScale : Int)).mpr (by have := haV.1.1; omega)
        have hu := congrArg vcgI hOrtho.2.2.2.2.2.2.2.2.2.1
        have hv := congrArg vcgI hOrtho.2.2.2.2.2.2.2.2.2.2.1
        have hw := congrArg vcgI hOrtho.2.2.2.2.2.2.2.2.2.2.2.1
        have huv := congrArg vcgI hOrtho.2.2.2.2.2.2.2.2.2.2.2.2.1
        have hvw := congrArg vcgI hOrtho.2.2.2.2.2.2.2.2.2.2.2.2.2.1
        have hwu := congrArg vcgI hOrtho.2.2.2.2.2.2.2.2.2.2.2.2.2.2
        simp only [vcgI_add, vcgI_mul] at hu hv hw huv hvw hwu
        have hNorm := (vcg_ortho_basis (dx := q.1 - c.1) (dy := q.2.1 - c.2.1)
          (dz := q.2.2 - c.2.2) hsa hu hv hw huv hvw hwu).2
        let dlx := (q.1 - c.1) * vcgI a.ux + (q.2.1 - c.2.1) * vcgI a.uy +
          (q.2.2 - c.2.2) * vcgI a.uz
        let dly := (q.1 - c.1) * vcgI a.vx + (q.2.1 - c.2.1) * vcgI a.vy +
          (q.2.2 - c.2.2) * vcgI a.vz
        let dlz := (q.1 - c.1) * vcgI a.wx + (q.2.1 - c.2.1) * vcgI a.wy +
          (q.2.2 - c.2.2) * vcgI a.wz
        have hDsq : dlx * dlx + dly * dly + dlz * dlz ≤
            (vcgI (a.frameScale : Int) * m) * (vcgI (a.frameScale : Int) * m) := by
          have h1 := CReal.mul_le_mul_of_nonneg_left hDist (vcg_mul_nonneg hsa.1 hsa.1)
          have h2 : vcgI (a.frameScale : Int) * vcgI (a.frameScale : Int) * (m * m) =
              (vcgI (a.frameScale : Int) * m) * (vcgI (a.frameScale : Int) * m) := by
            clear hNorm hDist h1; grind
          dsimp only [dlx, dly, dlz]; rw [hNorm]; exact h2 ▸ h1
        have hDz := vcg_abs_le_of_sq_le (a := dlz) (vcg_mul_nonneg hsa.1 hm) (by
          have h1 := vcg_sq_nonneg dlx; have h2 := vcg_sq_nonneg dly
          generalize dlx * dlx = X at hDsq h1; generalize dly * dly = Y at hDsq h2
          generalize dlz * dlz = Z at hDsq ⊢
          generalize (vcgI (a.frameScale : Int) * m) * (vcgI (a.frameScale : Int) * m) = M at hDsq ⊢
          have h12 : (0 : CReal) ≤ X + Y := CReal.le_trans h1
            (by have := CReal.add_le_add_right X h2; rwa [CReal.zero_add, CReal.add_comm] at this)
          have hZ : Z ≤ X + Y + Z := by
            have := CReal.add_le_add_right Z h12; rwa [CReal.zero_add] at this
          exact CReal.le_trans hZ hDsq)
        have hDrho : dlx * dlx + dly * dly ≤
            (vcgI (a.frameScale : Int) * m) * (vcgI (a.frameScale : Int) * m) := by
          have h1 := vcg_sq_nonneg dlz
          have hL : dlx * dlx + dly * dly ≤ dlx * dlx + dly * dly + dlz * dlz := by
            have := CReal.add_le_add_right (dlx * dlx + dly * dly) h1
            rwa [CReal.zero_add, CReal.add_comm (dlz * dlz)] at this
          exact CReal.le_trans hL hDsq
        have hT := vcg_tri_sq2
          (u1 := (c.1 - vcgI a.cx) * vcgI a.ux + (c.2.1 - vcgI a.cy) * vcgI a.uy +
                 (c.2.2 - vcgI a.cz) * vcgI a.uz)
          (u2 := (c.1 - vcgI a.cx) * vcgI a.vx + (c.2.1 - vcgI a.cy) * vcgI a.vy +
                 (c.2.2 - vcgI a.cz) * vcgI a.vz)
          (v1 := dlx) (v2 := dly)
          (A := vcgI (a.frameScale : Int) * (vcgI a.r1 - m))
          (B := vcgI (a.frameScale : Int) * m)
          (vcg_mul_pos hsa (by grind)) (vcg_mul_nonneg hsa.1 hm) hc.2.2.2 hDrho
        refine ⟨by clear hu hv hw huv hvw hwu hNorm hDist hDsq hDrho hT; grind,
          by clear hu hv hw huv hvw hwu hNorm hDist hDsq hDrho hT; grind,
          by clear hu hv hw huv hvw hwu hNorm hDist hDsq hDrho hT; grind, ?_⟩
        have hEqX : (c.1 - vcgI a.cx) * vcgI a.ux + (c.2.1 - vcgI a.cy) * vcgI a.uy +
            (c.2.2 - vcgI a.cz) * vcgI a.uz + dlx =
            (q.1 - vcgI a.cx) * vcgI a.ux + (q.2.1 - vcgI a.cy) * vcgI a.uy +
            (q.2.2 - vcgI a.cz) * vcgI a.uz := by dsimp only [dlx]; grind
        have hEqY : (c.1 - vcgI a.cx) * vcgI a.vx + (c.2.1 - vcgI a.cy) * vcgI a.vy +
            (c.2.2 - vcgI a.cz) * vcgI a.vz + dly =
            (q.1 - vcgI a.cx) * vcgI a.vx + (q.2.1 - vcgI a.cy) * vcgI a.vy +
            (q.2.2 - vcgI a.cz) * vcgI a.vz := by dsimp only [dly]; grind
        have hEqR : vcgI (a.frameScale : Int) * (vcgI a.r1 - m) +
            vcgI (a.frameScale : Int) * m =
            vcgI (a.frameScale : Int) * (vcgI a.r1 - 0) := by grind
        rwa [hEqX, hEqY, hEqR] at hT
      · simp only [hCy, ↓reduceIte] at hc

private theorem vcg_ball_self (p : Pt3) {r : CReal} (hr : (0 : CReal) < r) : Ball p r p := by
  unfold Ball distSq; have := vcg_mul_pos hr hr; grind

private theorem vcg_interior_sub_interior_reg {S : Set3} {q : Pt3} (h : Interior S q) :
    Interior (Regularize S) q := by
  obtain ⟨r, hr, hB⟩ := h
  refine ⟨r, hr, fun p hp => ?_⟩
  have h2r : (0 : CReal) < (2 : CReal) * r :=
    vcg_mul_pos ((vcg_ofRat_lt_iff 0 2).mpr (by decide)) hr
  let d2 := distSq q p
  have hd2NN : (0 : CReal) ≤ d2 := by
    unfold d2 distSq
    have := vcg_sq_nonneg (q.1 - p.1); have := vcg_sq_nonneg (q.2.1 - p.2.1)
    have := vcg_sq_nonneg (q.2.2 - p.2.2); grind
  have hd2Lt : d2 < r * r := hp
  let δ := (r * r - d2) / ((2 : CReal) * r)
  have hδPos : (0 : CReal) < δ := by
    dsimp only [δ]; rw [CReal.div_eq_mul_inv]
    exact vcg_mul_pos (by grind) (vcg_inv_pos h2r)
  have h2rδ : (2 : CReal) * r * δ = r * r - d2 := by
    dsimp only [δ]; rw [CReal.div_eq_mul_inv, CReal.mul_comm (r * r - d2), ← CReal.mul_assoc,
      CReal.mul_inv_cancel h2r.2.symm, CReal.one_mul]
  have hδLtR : δ < r := by
    refine vcg_sq_lt_cancel h2r ?_
    have hr2 : (0 : CReal) < r * r := vcg_mul_pos hr hr
    rw [h2rδ]; grind
  have hRd2 : d2 < (r - δ) * (r - δ) := by
    have hδ2 : (0 : CReal) < δ * δ := vcg_mul_pos hδPos hδPos
    grind
  have hInP : Interior S p := by
    refine ⟨δ, hδPos, fun x hx => hB x ?_⟩
    unfold Ball distSq at hx ⊢
    have hT := vcg_tri_sq3 (u1 := q.1 - p.1) (u2 := q.2.1 - p.2.1) (u3 := q.2.2 - p.2.2)
      (v1 := p.1 - x.1) (v2 := p.2.1 - x.2.1) (v3 := p.2.2 - x.2.2)
      (A := r - δ) (B := δ) (by grind) hδPos.1 (by dsimp only [d2, distSq] at hRd2; exact hRd2)
      hx.1
    have e1 : (q.1 - p.1) + (p.1 - x.1) = q.1 - x.1 := by grind
    have e2 : (q.2.1 - p.2.1) + (p.2.1 - x.2.1) = q.2.1 - x.2.1 := by grind
    have e3 : (q.2.2 - p.2.2) + (p.2.2 - x.2.2) = q.2.2 - x.2.2 := by grind
    have e4 : r - δ + δ = r := by grind
    rwa [e1, e2, e3, e4] at hT
  intro ε hε
  exact ⟨p, vcg_ball_self p hε, hInP⟩

private theorem vcg_reg_sub_of_cont_le {S : Set3} {f : Pt3 → CReal} {p : Pt3}
    (hSub : ∀ q, S q → f q ≤ (0 : CReal)) (hC : VkCad3dContAt f p) (hReg : Regularize S p) :
    f p ≤ (0 : CReal) := by
  apply Classical.byContradiction; intro hgt
  have hPos : (0 : CReal) < f p := by grind
  obtain ⟨r, hr, hB⟩ := vkCad3d_contAt_pos_ball hC hPos
  obtain ⟨q, hqBall, ⟨r', hr', hqInt⟩⟩ := hReg r hr
  have hqIn : S q := hqInt q (vcg_ball_self q hr')
  exact vcg_not_lt_of_le (hSub q hqIn) (hB q hqBall)

private noncomputable def vcgPrimRawSet3 (p : VkCad3dPrimDescModel) (q : Pt3) : Prop :=
  if p.kind = vkCad3dPrimBox then
    vcgI p.bminX ≤ q.1 ∧ q.1 ≤ vcgI p.bmaxX ∧
    vcgI p.bminY ≤ q.2.1 ∧ q.2.1 ≤ vcgI p.bmaxY ∧
    vcgI p.bminZ ≤ q.2.2 ∧ q.2.2 ≤ vcgI p.bmaxZ
  else
    let sKind :=
      if p.kind = vkCad3dPrimCylinder then vkabSurfCylinder
      else if p.kind = vkCad3dPrimCone then vkabSurfCone
      else if p.kind = vkCad3dPrimSphere then vkabSurfSphere
      else vkabSurfTorus
    let sf : VkabSurfModel :=
      { surfId := 0, kind := sKind, frameScale := p.frameScale
        cx := p.cx, cy := p.cy, cz := p.cz
        ux := p.ux, uy := p.uy, uz := p.uz
        vx := p.vx, vy := p.vy, vz := p.vz
        wx := p.wx, wy := p.wy, wz := p.wz, r1 := p.r1, r2 := p.r2 }
    vkabSurfEvalReal sf q ≤ (0 : CReal) ∧
    ((p.kind = vkCad3dPrimCylinder ∨ p.kind = vkCad3dPrimCone) →
      let lz := (q.1 - vcgI p.cx) * vcgI p.wx + (q.2.1 - vcgI p.cy) * vcgI p.wy +
        (q.2.2 - vcgI p.cz) * vcgI p.wz
      vcgI ((p.frameScale : Int) * p.z0) ≤ lz ∧ lz ≤ vcgI ((p.frameScale : Int) * p.z1))

private theorem vcg_prim_raw_iff (p : VkCad3dPrimDescModel) :
    let sol := vkCad3dPrimToSolidDesc p
    let raw := (vkabSolidRawSet3Aux sol.surfs sol.nodes []).getD (sol.nodes.length - 1)
      (fun _ => False)
    ∀ q : Pt3, raw q ↔ vcgPrimRawSet3 p q := by
  dsimp only; intro q
  unfold vkCad3dPrimToSolidDesc vcgPrimRawSet3
  by_cases hBx : p.kind = vkCad3dPrimBox
  · simp only [hBx, ↓reduceIte, vkabSolidRawSet3Aux, vkabCsgLeaf, vkabCsgInter,
      List.length_cons, List.length_nil, List.nil_append, List.cons_append,
      List.getD_eq_getElem?_getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
      Option.getD_some, vkabSurfHalfSet3, vkabSurfEvalReal, vkabSurfPlane,
      Nat.reduceEqDiff, Nat.add_one_sub_one, Nat.reduceAdd]
    have h0 : CReal.ofRat ((0 : Int) : Rat) = (0 : CReal) := rfl
    have h1 : CReal.ofRat ((1 : Int) : Rat) = (1 : CReal) := rfl
    have hm1 : CReal.ofRat ((-1 : Int) : Rat) = -(1 : CReal) := by
      rw [Rat.intCast_neg, CReal.ofRat_neg]; exact congrArg Neg.neg h1
    simp only [h0, h1, hm1]
    constructor
    · intro h; rcases h with ⟨⟨⟨⟨⟨h0', h1'⟩, h2'⟩, h3'⟩, h4'⟩, h5'⟩
      simp only [vcgI] at *
      exact ⟨by grind, by grind, by grind, by grind, by grind, by grind⟩
    · rintro ⟨a1, a2, a3, a4, a5, a6⟩
      simp only [vcgI] at a1 a2 a3 a4 a5 a6
      exact ⟨⟨⟨⟨⟨by grind, by grind⟩, by grind⟩, by grind⟩, by grind⟩, by grind⟩
  · simp only [hBx, ↓reduceIte, vkabSolidRawSet3Aux, vkabCsgLeaf,
      List.length_cons, List.length_nil, List.nil_append, List.getD_eq_getElem?_getD,
      List.getElem?_cons_zero, Option.getD_some, vkabSurfHalfSet3, Nat.sub_self]
    by_cases hSl : p.kind = vkCad3dPrimCylinder ∨ p.kind = vkCad3dPrimCone
    · simp only [hSl, ↓reduceIte, Nat.one_ne_zero]
      exact ⟨fun ⟨h1, h2, h3⟩ => ⟨h1, fun _ => ⟨h2, h3⟩⟩,
        fun ⟨h1, h2⟩ => ⟨h1, (h2 trivial).1, (h2 trivial).2⟩⟩
    · simp only [hSl, ↓reduceIte]
      exact ⟨fun h => ⟨h, fun h' => absurd h' (by decide)⟩, fun ⟨h, _⟩ => h⟩

private theorem vcg_prim_reg_sub_raw (p : VkCad3dPrimDescModel) (q : Pt3)
    (hReg : vkabSolidSet3 (vkCad3dPrimToSolidDesc p) q) : vcgPrimRawSet3 p q := by
  have hIff := vcg_prim_raw_iff p
  unfold vkabSolidSet3 at hReg
  have hC : ∀ f : Pt3 → CReal, VkCad3dContAt f q →
      (∀ x, vcgPrimRawSet3 p x → f x ≤ (0 : CReal)) → f q ≤ (0 : CReal) := fun f hCf hS =>
    vcg_reg_sub_of_cont_le (fun x hx => hS x ((hIff x).mp hx)) hCf hReg
  unfold vcgPrimRawSet3 at hC ⊢
  by_cases hBx : p.kind = vkCad3dPrimBox
  · simp only [hBx, ↓reduceIte] at hC ⊢
    have h1 := hC (fun x => vcgI p.bminX - x.1)
      (vkCad3d_contAt_sub (vkCad3d_contAt_const _ q) (vkCad3d_contAt_x q)) (fun _ h => by grind)
    have h2 := hC (fun x => x.1 - vcgI p.bmaxX)
      (vkCad3d_contAt_sub (vkCad3d_contAt_x q) (vkCad3d_contAt_const _ q)) (fun _ h => by grind)
    have h3 := hC (fun x => vcgI p.bminY - x.2.1)
      (vkCad3d_contAt_sub (vkCad3d_contAt_const _ q) (vkCad3d_contAt_y q)) (fun _ h => by grind)
    have h4 := hC (fun x => x.2.1 - vcgI p.bmaxY)
      (vkCad3d_contAt_sub (vkCad3d_contAt_y q) (vkCad3d_contAt_const _ q)) (fun _ h => by grind)
    have h5 := hC (fun x => vcgI p.bminZ - x.2.2)
      (vkCad3d_contAt_sub (vkCad3d_contAt_const _ q) (vkCad3d_contAt_z q)) (fun _ h => by grind)
    have h6 := hC (fun x => x.2.2 - vcgI p.bmaxZ)
      (vkCad3d_contAt_sub (vkCad3d_contAt_z q) (vkCad3d_contAt_const _ q)) (fun _ h => by grind)
    exact ⟨by grind, by grind, by grind, by grind, by grind, by grind⟩
  · simp only [hBx, ↓reduceIte] at hC ⊢
    let sKind :=
      if p.kind = vkCad3dPrimCylinder then vkabSurfCylinder
      else if p.kind = vkCad3dPrimCone then vkabSurfCone
      else if p.kind = vkCad3dPrimSphere then vkabSurfSphere
      else vkabSurfTorus
    let sf : VkabSurfModel :=
      { surfId := 0, kind := sKind, frameScale := p.frameScale
        cx := p.cx, cy := p.cy, cz := p.cz
        ux := p.ux, uy := p.uy, uz := p.uz
        vx := p.vx, vy := p.vy, vz := p.vz
        wx := p.wx, wy := p.wy, wz := p.wz, r1 := p.r1, r2 := p.r2 }
    have hSurf : vkabSurfEvalReal sf q ≤ (0 : CReal) :=
      hC (vkabSurfEvalReal sf) (vkCad3d_surf_cont_at sf q) (fun _ h => h.1)
    refine ⟨hSurf, fun hSl => ?_⟩
    let lzFn : Pt3 → CReal := fun x =>
      (x.1 - vcgI p.cx) * vcgI p.wx + (x.2.1 - vcgI p.cy) * vcgI p.wy +
      (x.2.2 - vcgI p.cz) * vcgI p.wz
    have hContLz : VkCad3dContAt lzFn q :=
      vkCad3d_contAt_add
        (vkCad3d_contAt_add
          (vkCad3d_contAt_mul (vkCad3d_contAt_sub (vkCad3d_contAt_x q)
            (vkCad3d_contAt_const _ q)) (vkCad3d_contAt_const _ q))
          (vkCad3d_contAt_mul (vkCad3d_contAt_sub (vkCad3d_contAt_y q)
            (vkCad3d_contAt_const _ q)) (vkCad3d_contAt_const _ q)))
        (vkCad3d_contAt_mul (vkCad3d_contAt_sub (vkCad3d_contAt_z q)
          (vkCad3d_contAt_const _ q)) (vkCad3d_contAt_const _ q))
    have hLo := hC (fun x => vcgI ((p.frameScale : Int) * p.z0) - lzFn x)
      (vkCad3d_contAt_sub (vkCad3d_contAt_const _ q) hContLz) (fun x h => by
        have := (h.2 hSl).1; dsimp only [lzFn] at *; grind)
    have hHi := hC (fun x => lzFn x - vcgI ((p.frameScale : Int) * p.z1))
      (vkCad3d_contAt_sub hContLz (vkCad3d_contAt_const _ q)) (fun x h => by
        have := (h.2 hSl).2; dsimp only [lzFn] at *; grind)
    exact ⟨by dsimp only [lzFn] at hLo; grind, by dsimp only [lzFn] at hHi; grind⟩

private theorem vcg_strict_to_interior {a : VkCad3dPrimDescModel} {q : Pt3}
    (haV : vkCad3dPrimValidA a)
    (haOrtho : a.kind = vkCad3dPrimSphere → vkCad3dPrimFrameOrtho a)
    (hq : vcgInStrictShrunk a (0 : CReal) q) :
    Interior (vkabSolidSet3 (vkCad3dPrimToSolidDesc a)) q := by
  have hRawIff := vcg_prim_raw_iff a
  suffices hIntRaw : Interior (vcgPrimRawSet3 a) q by
    obtain ⟨r, hr, hB⟩ := hIntRaw
    exact vcg_interior_sub_interior_reg ⟨r, hr, fun p hp => (hRawIff p).mpr (hB p hp)⟩
  have hMin : ∀ {r1 r2 : CReal}, (0 : CReal) < r1 → (0 : CReal) < r2 →
      ∃ r : CReal, (0 : CReal) < r ∧ r ≤ r1 ∧ r ≤ r2 := fun {r1 r2} h1 h2 => by
    rcases CReal.le_total r1 r2 with h | h
    · exact ⟨r1, h1, CReal.le_refl _, h⟩
    · exact ⟨r2, h2, h, CReal.le_refl _⟩
  have hBallMono : ∀ {r r' : CReal} {p' : Pt3}, r ≤ r' → (0 : CReal) < r →
      Ball q r p' → Ball q r' p' := fun {r r' p'} hle hr hb => by
    have hsq := CReal.le_trans (CReal.mul_le_mul_of_nonneg_left hle hr.1)
      (CReal.mul_le_mul_of_nonneg_right hle (CReal.le_trans hr.1 hle))
    unfold Ball at hb ⊢
    exact ⟨CReal.le_trans hb.1 hsq, fun h => hb.2 (CReal.le_antisymm hb.1 (h ▸ hsq))⟩
  have hIntAnd : ∀ {S1 S2 : Set3}, Interior S1 q → Interior S2 q →
      Interior (fun p => S1 p ∧ S2 p) q := by
    rintro S1 S2 ⟨r1, hr1, h1⟩ ⟨r2, hr2, h2⟩
    obtain ⟨r, hr, hle1, hle2⟩ := hMin hr1 hr2
    exact ⟨r, hr, fun p hp => ⟨h1 p (hBallMono hle1 hr hp), h2 p (hBallMono hle2 hr hp)⟩⟩
  unfold vcgInStrictShrunk at hq
  by_cases hBx : a.kind = vkCad3dPrimBox
  · simp only [hBx, ↓reduceIte] at hq
    have hGap : ∀ (f : Pt3 → CReal), VkCad3dContAt f q → f q < (0 : CReal) →
        Interior (fun p => f p ≤ (0 : CReal)) q := fun f hC hNeg => by
      obtain ⟨r, hr, hB⟩ := vkCad3d_contAt_neg_ball hC hNeg
      exact ⟨r, hr, fun p hp => (hB p hp).1⟩
    have hX1 := hGap (fun p => vcgI a.bminX - p.1)
      (vkCad3d_contAt_sub (vkCad3d_contAt_const _ q) (vkCad3d_contAt_x q)) (by grind)
    have hX2 := hGap (fun p => p.1 - vcgI a.bmaxX)
      (vkCad3d_contAt_sub (vkCad3d_contAt_x q) (vkCad3d_contAt_const _ q)) (by grind)
    have hY1 := hGap (fun p => vcgI a.bminY - p.2.1)
      (vkCad3d_contAt_sub (vkCad3d_contAt_const _ q) (vkCad3d_contAt_y q)) (by grind)
    have hY2 := hGap (fun p => p.2.1 - vcgI a.bmaxY)
      (vkCad3d_contAt_sub (vkCad3d_contAt_y q) (vkCad3d_contAt_const _ q)) (by grind)
    have hZ1 := hGap (fun p => vcgI a.bminZ - p.2.2)
      (vkCad3d_contAt_sub (vkCad3d_contAt_const _ q) (vkCad3d_contAt_z q)) (by grind)
    have hZ2 := hGap (fun p => p.2.2 - vcgI a.bmaxZ)
      (vkCad3d_contAt_sub (vkCad3d_contAt_z q) (vkCad3d_contAt_const _ q)) (by grind)
    obtain ⟨r, hr, hB⟩ := hIntAnd (hIntAnd hX1 hX2) (hIntAnd (hIntAnd hY1 hY2) (hIntAnd hZ1 hZ2))
    refine ⟨r, hr, fun p hp => ?_⟩
    unfold vcgPrimRawSet3; simp only [hBx, ↓reduceIte]
    have := hB p hp; clear hMin hBallMono hIntAnd hGap hB hRawIff; grind
  · simp only [hBx, ↓reduceIte] at hq
    by_cases hSp : a.kind = vkCad3dPrimSphere
    · simp only [hSp, ↓reduceIte] at hq
      have hO := haOrtho hSp
      have hsa : (0 : CReal) < vcgI (a.frameScale : Int) :=
        (vcgI_lt_iff 0 (a.frameScale : Int)).mpr (by have := haV.1.1; omega)
      have hu := congrArg vcgI hO.2.2.2.2.2.2.2.2.2.1
      have hv := congrArg vcgI hO.2.2.2.2.2.2.2.2.2.2.1
      have hw := congrArg vcgI hO.2.2.2.2.2.2.2.2.2.2.2.1
      have huv := congrArg vcgI hO.2.2.2.2.2.2.2.2.2.2.2.2.1
      have hvw := congrArg vcgI hO.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      have hwu := congrArg vcgI hO.2.2.2.2.2.2.2.2.2.2.2.2.2.2
      simp only [vcgI_add, vcgI_mul] at hu hv hw huv hvw hwu
      let sf : VkabSurfModel :=
        { surfId := 0, kind := vkabSurfSphere, frameScale := a.frameScale
          cx := a.cx, cy := a.cy, cz := a.cz, ux := a.ux, uy := a.uy, uz := a.uz
          vx := a.vx, vy := a.vy, vz := a.vz, wx := a.wx, wy := a.wy, wz := a.wz
          r1 := a.r1, r2 := a.r2 }
      have hNeg : vkabSurfEvalReal sf q < (0 : CReal) := by
        unfold vkabSurfEvalReal; dsimp only [sf]
        have hNorm := (vcg_ortho_basis (dx := q.1 - vcgI a.cx) (dy := q.2.1 - vcgI a.cy)
          (dz := q.2.2 - vcgI a.cz) hsa hu hv hw huv hvw hwu).2
        simp only [vkabSurfSphere, vkabSurfPlane, vkabSurfCylinder, vkabSurfCone,
          Nat.reduceEqDiff, ↓reduceIte]
        have hlt := vcg_mul_pos (vcg_mul_pos hsa hsa) (by grind :
          (0 : CReal) < vcgI a.r1 * vcgI a.r1 -
            ((q.1 - vcgI a.cx) * (q.1 - vcgI a.cx) + (q.2.1 - vcgI a.cy) * (q.2.1 - vcgI a.cy) +
             (q.2.2 - vcgI a.cz) * (q.2.2 - vcgI a.cz)))
        have hNorm' : (q.1 - CReal.ofRat ↑a.cx) * CReal.ofRat ↑a.ux +
            (q.2.1 - CReal.ofRat ↑a.cy) * CReal.ofRat ↑a.uy +
            (q.2.2 - CReal.ofRat ↑a.cz) * CReal.ofRat ↑a.uz =
            (q.1 - vcgI a.cx) * vcgI a.ux + (q.2.1 - vcgI a.cy) * vcgI a.uy +
            (q.2.2 - vcgI a.cz) * vcgI a.uz := rfl
        change _ - (vcgI (a.frameScale : Int) * vcgI a.r1) *
          (vcgI (a.frameScale : Int) * vcgI a.r1) < (0 : CReal)
        rw [show ((q.1 - vcgI a.cx) * vcgI a.ux + (q.2.1 - vcgI a.cy) * vcgI a.uy +
            (q.2.2 - vcgI a.cz) * vcgI a.uz) *
            ((q.1 - vcgI a.cx) * vcgI a.ux + (q.2.1 - vcgI a.cy) * vcgI a.uy +
            (q.2.2 - vcgI a.cz) * vcgI a.uz) +
            ((q.1 - vcgI a.cx) * vcgI a.vx + (q.2.1 - vcgI a.cy) * vcgI a.vy +
            (q.2.2 - vcgI a.cz) * vcgI a.vz) *
            ((q.1 - vcgI a.cx) * vcgI a.vx + (q.2.1 - vcgI a.cy) * vcgI a.vy +
            (q.2.2 - vcgI a.cz) * vcgI a.vz) +
            ((q.1 - vcgI a.cx) * vcgI a.wx + (q.2.1 - vcgI a.cy) * vcgI a.wy +
            (q.2.2 - vcgI a.cz) * vcgI a.wz) *
            ((q.1 - vcgI a.cx) * vcgI a.wx + (q.2.1 - vcgI a.cy) * vcgI a.wy +
            (q.2.2 - vcgI a.cz) * vcgI a.wz) =
            vcgI (a.frameScale : Int) * vcgI (a.frameScale : Int) *
            ((q.1 - vcgI a.cx) * (q.1 - vcgI a.cx) + (q.2.1 - vcgI a.cy) * (q.2.1 - vcgI a.cy) +
             (q.2.2 - vcgI a.cz) * (q.2.2 - vcgI a.cz)) from hNorm]
        clear hNorm hNorm' hu hv hw huv hvw hwu hO
        generalize vcgI (a.frameScale : Int) = S at hlt ⊢
        generalize vcgI a.r1 = R at hlt ⊢
        generalize (q.1 - vcgI a.cx) * (q.1 - vcgI a.cx) +
          (q.2.1 - vcgI a.cy) * (q.2.1 - vcgI a.cy) +
          (q.2.2 - vcgI a.cz) * (q.2.2 - vcgI a.cz) = D at hlt ⊢
        grind
      obtain ⟨r, hr, hB⟩ := vkCad3d_contAt_neg_ball (vkCad3d_surf_cont_at sf q) hNeg
      refine ⟨r, hr, fun p hp => ?_⟩
      unfold vcgPrimRawSet3
      simp only [hSp, vkCad3dPrimSphere, vkCad3dPrimBox, vkCad3dPrimCylinder, vkCad3dPrimCone,
        Nat.reduceEqDiff, ↓reduceIte, or_self]
      exact ⟨(hB p hp).1, fun h => absurd h (by decide)⟩
    · simp only [hSp, ↓reduceIte] at hq
      by_cases hCy : a.kind = vkCad3dPrimCylinder
      · simp only [hCy, ↓reduceIte] at hq
        let sf : VkabSurfModel :=
          { surfId := 0, kind := vkabSurfCylinder, frameScale := a.frameScale
            cx := a.cx, cy := a.cy, cz := a.cz, ux := a.ux, uy := a.uy, uz := a.uz
            vx := a.vx, vy := a.vy, vz := a.vz, wx := a.wx, wy := a.wy, wz := a.wz
            r1 := a.r1, r2 := a.r2 }
        let lzFn : Pt3 → CReal := fun p =>
          (p.1 - vcgI a.cx) * vcgI a.wx + (p.2.1 - vcgI a.cy) * vcgI a.wy +
          (p.2.2 - vcgI a.cz) * vcgI a.wz
        have hContLz : VkCad3dContAt lzFn q :=
          vkCad3d_contAt_add
            (vkCad3d_contAt_add
              (vkCad3d_contAt_mul (vkCad3d_contAt_sub (vkCad3d_contAt_x q)
                (vkCad3d_contAt_const _ q)) (vkCad3d_contAt_const _ q))
              (vkCad3d_contAt_mul (vkCad3d_contAt_sub (vkCad3d_contAt_y q)
                (vkCad3d_contAt_const _ q)) (vkCad3d_contAt_const _ q)))
            (vkCad3d_contAt_mul (vkCad3d_contAt_sub (vkCad3d_contAt_z q)
              (vkCad3d_contAt_const _ q)) (vkCad3d_contAt_const _ q))
        have hNegS : vkabSurfEvalReal sf q < (0 : CReal) := by
          unfold vkabSurfEvalReal; dsimp only [sf]
          simp only [vkabSurfCylinder, vkabSurfPlane, Nat.reduceEqDiff, ↓reduceIte]
          simp only [vcgI] at hq ⊢; grind
        obtain ⟨r0, hr0, hB0⟩ := vkCad3d_contAt_neg_ball (vkCad3d_surf_cont_at sf q) hNegS
        obtain ⟨r1, hr1, hB1⟩ := vkCad3d_contAt_neg_ball
          (vkCad3d_contAt_sub (vkCad3d_contAt_const (vcgI ((a.frameScale : Int) * a.z0)) q)
            hContLz) (by rw [vcgI_mul]; dsimp only [lzFn] at *; grind)
        obtain ⟨r2, hr2, hB2⟩ := vkCad3d_contAt_neg_ball
          (vkCad3d_contAt_sub hContLz
            (vkCad3d_contAt_const (vcgI ((a.frameScale : Int) * a.z1)) q))
          (by rw [vcgI_mul]; dsimp only [lzFn] at *; grind)
        obtain ⟨r, hr, hB⟩ := hIntAnd ⟨r0, hr0, fun p hp => (hB0 p hp).1⟩
          (hIntAnd ⟨r1, hr1, fun p hp => (hB1 p hp).1⟩ ⟨r2, hr2, fun p hp => (hB2 p hp).1⟩)
        refine ⟨r, hr, fun p hp => ?_⟩
        unfold vcgPrimRawSet3
        simp only [hCy, vkCad3dPrimCylinder, vkCad3dPrimBox, Nat.reduceEqDiff, ↓reduceIte, true_or]
        have hP := hB p hp
        refine ⟨hP.1, fun _ => ⟨?_, ?_⟩⟩
        · have := hP.2.1; dsimp only [lzFn] at this ⊢; grind
        · have := hP.2.2; dsimp only [lzFn] at this ⊢; grind
      · simp only [hCy, ↓reduceIte] at hq

private theorem vcg_all8_to_bbox {a b : VkCad3dPrimDescModel} {eps : Int} {p : Pt3}
    (haV : vkCad3dPrimValidA a) (heps : 0 ≤ eps)
    (h8 : vkCad3dAll8CornersIn a b eps)
    (hx1 : vcgI b.bminX ≤ p.1) (hx2 : p.1 ≤ vcgI b.bmaxX)
    (hy1 : vcgI b.bminY ≤ p.2.1) (hy2 : p.2.1 ≤ vcgI b.bmaxY)
    (hz1 : vcgI b.bminZ ≤ p.2.2) (hz2 : p.2.2 ≤ vcgI b.bmaxZ) :
    vcgInStrictShrunk a (0 : CReal) p := by
  have hC : ∀ ix iy iz : Bool, vcgInStrictShrunk a (0 : CReal)
      (vcgI (if ix then b.bmaxX else b.bminX),
       vcgI (if iy then b.bmaxY else b.bminY),
       vcgI (if iz then b.bmaxZ else b.bminZ)) := by
    intro ix iy iz
    have hOk := (vcg_pt_in_convex_prim_to_shrunk haV (h8 ix iy iz)).2.2
    have h1 : vcgI ((1 : Nat) : Int) = (1 : CReal) := rfl
    have hDiv1 : ∀ z : Int, vcgI z / vcgI ((1 : Nat) : Int) = vcgI z := fun z => by
      rw [h1, CReal.div_eq_mul_inv, vcg_inv_one, CReal.mul_one]
    rw [hDiv1, hDiv1, hDiv1] at hOk
    exact vcg_ball_from_shrunk haV ((vcgI_le_iff 0 eps).mpr heps) hOk
      (by have := vcg_sq_nonneg (vcgI eps); grind)
  have hSeg : ∀ {x1 x2 x : CReal} (P : CReal → Prop),
      x1 ≤ x → x ≤ x2 → P x1 → P x2 →
      (∀ t : CReal, (0 : CReal) ≤ t → t ≤ (1 : CReal) → P ((1 - t) * x1 + t * x2)) → P x := by
    intro x1 x2 x P h1 h2 hp1 hp2 hConv
    by_cases hEq : x1 = x2
    · have : x = x1 := CReal.le_antisymm (hEq ▸ h2) h1; rwa [this]
    · have hPos : (0 : CReal) < x2 - x1 := by
        have hle : x1 ≤ x2 := CReal.le_trans h1 h2; grind
      let t := (x - x1) / (x2 - x1)
      have ht0 : (0 : CReal) ≤ t := by
        dsimp only [t]; rw [CReal.div_eq_mul_inv]
        have := CReal.mul_le_mul_of_nonneg_right (by grind : (0 : CReal) ≤ x - x1)
          (vcg_inv_pos hPos).1
        rwa [vcg_zero_mul] at this
      have ht1 : t ≤ (1 : CReal) := by
        dsimp only [t]; rw [CReal.div_eq_mul_inv]
        have := CReal.mul_le_mul_of_nonneg_right (by grind : x - x1 ≤ x2 - x1)
          (vcg_inv_pos hPos).1
        rwa [CReal.mul_inv_cancel hPos.2.symm] at this
      have hEqX : (1 - t) * x1 + t * x2 = x := by
        dsimp only [t]; rw [CReal.div_eq_mul_inv]
        have hne : x2 - x1 ≠ 0 := hPos.2.symm
        clear h1 h2 hp1 hp2 hConv hPos ht0 ht1; grind
      rw [← hEqX]; exact hConv t ht0 ht1
  have hX : ∀ iy iz : Bool, vcgInStrictShrunk a (0 : CReal)
      (p.1, vcgI (if iy then b.bmaxY else b.bminY), vcgI (if iz then b.bmaxZ else b.bminZ)) := by
    intro iy iz
    exact hSeg (fun x => vcgInStrictShrunk a (0 : CReal)
        (x, vcgI (if iy then b.bmaxY else b.bminY), vcgI (if iz then b.bmaxZ else b.bminZ)))
      hx1 hx2 (hC false iy iz) (hC true iy iz) (fun t ht0 ht1 => by
        have h1 := vcg_inStrictShrunk_convex ht0 ht1 (hC false iy iz) (hC true iy iz)
        have eY : (1 - t) * vcgI (if iy then b.bmaxY else b.bminY) +
            t * vcgI (if iy then b.bmaxY else b.bminY) =
            vcgI (if iy then b.bmaxY else b.bminY) := by grind
        have eZ : (1 - t) * vcgI (if iz then b.bmaxZ else b.bminZ) +
            t * vcgI (if iz then b.bmaxZ else b.bminZ) =
            vcgI (if iz then b.bmaxZ else b.bminZ) := by grind
        rwa [eY, eZ] at h1)
  have hXY : ∀ iz : Bool, vcgInStrictShrunk a (0 : CReal)
      (p.1, p.2.1, vcgI (if iz then b.bmaxZ else b.bminZ)) := by
    intro iz
    exact hSeg (fun y => vcgInStrictShrunk a (0 : CReal)
        (p.1, y, vcgI (if iz then b.bmaxZ else b.bminZ)))
      hy1 hy2 (hX false iz) (hX true iz) (fun t ht0 ht1 => by
        have h1 := vcg_inStrictShrunk_convex ht0 ht1 (hX false iz) (hX true iz)
        have eX : (1 - t) * p.1 + t * p.1 = p.1 := by grind
        have eZ : (1 - t) * vcgI (if iz then b.bmaxZ else b.bminZ) +
            t * vcgI (if iz then b.bmaxZ else b.bminZ) =
            vcgI (if iz then b.bmaxZ else b.bminZ) := by grind
        rwa [eX, eZ] at h1)
  exact hSeg (fun z => vcgInStrictShrunk a (0 : CReal) (p.1, p.2.1, z))
    hz1 hz2 (hXY false) (hXY true) (fun t ht0 ht1 => by
      have h1 := vcg_inStrictShrunk_convex ht0 ht1 (hXY false) (hXY true)
      have eX : (1 - t) * p.1 + t * p.1 = p.1 := by grind
      have eY : (1 - t) * p.2.1 + t * p.2.1 = p.2.1 := by grind
      rwa [eX, eY] at h1)

private theorem vcg_cyl_cone_in_bbox {b : VkCad3dPrimDescModel} {p : Pt3}
    (hbB : vkCad3dPrimCoordsBounded b) (hbO : vkCad3dPrimFrameOrtho b)
    (hKind : b.kind = vkCad3dPrimCylinder ∨ b.kind = vkCad3dPrimCone)
    (hr1 : 0 < b.r1) (hr2 : b.kind = vkCad3dPrimCone → 0 < b.r2)
    (hEnc : vkCad3dPrimBBoxEncloses b)
    (hIn : vkabSolidSet3 (vkCad3dPrimToSolidDesc b) p) :
    vcgI b.bminX ≤ p.1 ∧ p.1 ≤ vcgI b.bmaxX ∧
    vcgI b.bminY ≤ p.2.1 ∧ p.2.1 ≤ vcgI b.bmaxY ∧
    vcgI b.bminZ ≤ p.2.2 ∧ p.2.2 ≤ vcgI b.bmaxZ := by
  have hsb : (0 : CReal) < vcgI (b.frameScale : Int) :=
    (vcgI_lt_iff 0 (b.frameScale : Int)).mpr (by have := hbB.1; omega)
  have hu := congrArg vcgI hbO.2.2.2.2.2.2.2.2.2.1
  have hv := congrArg vcgI hbO.2.2.2.2.2.2.2.2.2.2.1
  have hw := congrArg vcgI hbO.2.2.2.2.2.2.2.2.2.2.2.1
  have huv := congrArg vcgI hbO.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hvw := congrArg vcgI hbO.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hwu := congrArg vcgI hbO.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  simp only [vcgI_add, vcgI_mul] at hu hv hw huv hvw hwu
  have hDecomp := (vcg_ortho_basis (dx := p.1 - vcgI b.cx) (dy := p.2.1 - vcgI b.cy)
    (dz := p.2.2 - vcgI b.cz) hsb hu hv hw huv hvw hwu).1
  have hCols := vcg_ortho_cols hsb hu hv hw huv hvw hwu
  let lx := (p.1 - vcgI b.cx) * vcgI b.ux + (p.2.1 - vcgI b.cy) * vcgI b.uy +
    (p.2.2 - vcgI b.cz) * vcgI b.uz
  let ly := (p.1 - vcgI b.cx) * vcgI b.vx + (p.2.1 - vcgI b.cy) * vcgI b.vy +
    (p.2.2 - vcgI b.cz) * vcgI b.vz
  let lz := (p.1 - vcgI b.cx) * vcgI b.wx + (p.2.1 - vcgI b.cy) * vcgI b.wy +
    (p.2.2 - vcgI b.cz) * vcgI b.wz
  let rNum : Int := if b.kind = vkCad3dPrimCone then
    b.r1 * max (Int.natAbs b.z0) (Int.natAbs b.z1) else b.r1
  let rDen : Int := if b.kind = vkCad3dPrimCone then b.r2 else 1
  have hrDenPos : (0 : CReal) < vcgI rDen := (vcgI_lt_iff 0 rDen).mpr (by
    dsimp only [rDen]; split
    · rename_i hc; exact hr2 hc
    · omega)
  have hrNumNN : (0 : CReal) ≤ vcgI rNum := (vcgI_le_iff 0 rNum).mpr (by
    dsimp only [rNum]; split
    · exact Int.mul_nonneg (by omega) (by omega)
    · omega)
  have hSlabAndRad : vcgI (b.frameScale : Int) * vcgI b.z0 ≤ lz ∧
      lz ≤ vcgI (b.frameScale : Int) * vcgI b.z1 ∧
      (vcgI rDen * vcgI rDen) * (lx * lx + ly * ly) ≤
        (vcgI (b.frameScale : Int) * vcgI rNum) * (vcgI (b.frameScale : Int) * vcgI rNum) := by
    have hRaw := vcg_prim_reg_sub_raw b p hIn
    unfold vcgPrimRawSet3 at hRaw
    rcases hKind with hCy | hCo
    · simp only [hCy, vkCad3dPrimCylinder, vkCad3dPrimBox, vkCad3dPrimCone, Nat.reduceEqDiff,
        ↓reduceIte, true_or, vkabSurfEvalReal, vkabSurfCylinder, vkabSurfPlane] at hRaw
      have hSl := hRaw.2 trivial
      have hlo := hSl.1; have hhi := hSl.2
      rw [vcgI_mul] at hlo hhi
      refine ⟨hlo, hhi, ?_⟩
      dsimp only [rDen, rNum]; simp only [hCy, vkCad3dPrimCylinder, vkCad3dPrimCone,
        Nat.reduceEqDiff, ↓reduceIte]
      have h1 : vcgI 1 = (1 : CReal) := rfl
      rw [h1]
      have hRad := hRaw.1; dsimp only [lx, ly, vcgI] at hRad ⊢
      clear hu hv hw huv hvw hwu hDecomp hCols hSl hlo hhi hRaw; grind
    · simp only [hCo, vkCad3dPrimCone, vkCad3dPrimBox, vkCad3dPrimCylinder, Nat.reduceEqDiff,
        ↓reduceIte, or_true, vkabSurfEvalReal, vkabSurfCone, vkabSurfPlane,
        vkabSurfCylinder] at hRaw
      have hSl := hRaw.2 trivial
      have hlo := hSl.1; have hhi := hSl.2
      rw [vcgI_mul] at hlo hhi
      refine ⟨hlo, hhi, ?_⟩
      dsimp only [rDen, rNum]; simp only [hCo, ↓reduceIte]
      let mz : Int := max (Int.natAbs b.z0) (Int.natAbs b.z1)
      have hMz0 : -mz ≤ b.z0 ∧ b.z0 ≤ mz := by dsimp only [mz]; omega
      have hMz1 : -mz ≤ b.z1 ∧ b.z1 ≤ mz := by dsimp only [mz]; omega
      have hLzL : -(vcgI (b.frameScale : Int) * vcgI mz) ≤ lz := by
        have h1 := CReal.mul_le_mul_of_nonneg_left ((vcgI_le_iff (-mz) b.z0).mpr hMz0.1) hsb.1
        rw [vcgI_neg, vcg_mul_neg] at h1; exact CReal.le_trans h1 hlo
      have hLzU : lz ≤ vcgI (b.frameScale : Int) * vcgI mz := by
        have h1 := CReal.mul_le_mul_of_nonneg_left ((vcgI_le_iff b.z1 mz).mpr hMz1.2) hsb.1
        exact CReal.le_trans hhi h1
      have hLzSq : lz * lz ≤ (vcgI (b.frameScale : Int) * vcgI mz) *
          (vcgI (b.frameScale : Int) * vcgI mz) := by
        have h1 := vcg_mul_nonneg
          (by grind : (0 : CReal) ≤ vcgI (b.frameScale : Int) * vcgI mz - lz)
          (by grind : (0 : CReal) ≤ vcgI (b.frameScale : Int) * vcgI mz + lz)
        grind
      have hR1sq := vcg_mul_nonneg (vcgI_le_iff 0 b.r1 |>.mpr (by omega))
        (vcgI_le_iff 0 b.r1 |>.mpr (by omega))
      have hCone := hRaw.1
      have hMul := CReal.mul_le_mul_of_nonneg_left hLzSq hR1sq
      rw [vcgI_mul]
      dsimp only [lx, ly, lz, mz, vcgI] at hCone hMul ⊢; grind
  have hAxis : ∀ (coord bmin bmax c w u v : CReal) (wI : Int)
      (hDe : vcgI (b.frameScale : Int) * vcgI (b.frameScale : Int) * (coord - c) =
        lx * u + ly * v + lz * w)
      (hCol : u * u + v * v + w * w = vcgI (b.frameScale : Int) * vcgI (b.frameScale : Int))
      (hwEq : w = vcgI wI)
      (hE1 : vcgI (b.frameScale : Int) * vcgI rDen * (bmin - c) ≤
        vcgI rDen * vcgI (min (b.z0 * wI) (b.z1 * wI)) -
        vcgI (b.frameScale : Int) * vcgI rNum)
      (hE2 : vcgI rDen * vcgI (max (b.z0 * wI) (b.z1 * wI)) +
        vcgI (b.frameScale : Int) * vcgI rNum ≤
        vcgI (b.frameScale : Int) * vcgI rDen * (bmax - c)),
      bmin ≤ coord ∧ coord ≤ bmax := by
    intro coord bmin bmax c w u v wI hDe hCol hwEq hE1 hE2
    have hUV : u * u + v * v ≤ vcgI (b.frameScale : Int) * vcgI (b.frameScale : Int) := by
      have := vcg_sq_nonneg w; grind
    have hCS := vcg_cs2 lx ly u v
    have hBnd : (vcgI rDen * (lx * u + ly * v)) * (vcgI rDen * (lx * u + ly * v)) ≤
        (vcgI (b.frameScale : Int) * vcgI (b.frameScale : Int) * vcgI rNum) *
        (vcgI (b.frameScale : Int) * vcgI (b.frameScale : Int) * vcgI rNum) := by
      have h1 := CReal.mul_le_mul_of_nonneg_left hCS (vcg_mul_nonneg hrDenPos.1 hrDenPos.1)
      have h2 := CReal.mul_le_mul_of_nonneg_right hSlabAndRad.2.2
        (by have := vcg_sq_nonneg u; have := vcg_sq_nonneg v; grind : (0 : CReal) ≤ u * u + v * v)
      have h3 := CReal.mul_le_mul_of_nonneg_left hUV
        (vcg_sq_nonneg (vcgI (b.frameScale : Int) * vcgI rNum))
      have hEqL : vcgI rDen * vcgI rDen * ((lx * u + ly * v) * (lx * u + ly * v)) =
          (vcgI rDen * (lx * u + ly * v)) * (vcgI rDen * (lx * u + ly * v)) := by grind
      have hEqM : vcgI rDen * vcgI rDen * ((lx * lx + ly * ly) * (u * u + v * v)) =
          (vcgI rDen * vcgI rDen * (lx * lx + ly * ly)) * (u * u + v * v) := by grind
      have hEqR : (vcgI (b.frameScale : Int) * vcgI rNum) *
          (vcgI (b.frameScale : Int) * vcgI rNum) *
          (vcgI (b.frameScale : Int) * vcgI (b.frameScale : Int)) =
          (vcgI (b.frameScale : Int) * vcgI (b.frameScale : Int) * vcgI rNum) *
          (vcgI (b.frameScale : Int) * vcgI (b.frameScale : Int) * vcgI rNum) := by grind
      rw [hEqL] at h1; rw [hEqM] at h1; rw [hEqR] at h3
      exact CReal.le_trans h1 (CReal.le_trans h2 h3)
    have hAbs := vcg_abs_le_of_sq_le
      (vcg_mul_nonneg (vcg_mul_nonneg hsb.1 hsb.1) hrNumNN) hBnd
    have hLzW : vcgI (b.frameScale : Int) * vcgI (min (b.z0 * wI) (b.z1 * wI)) ≤ lz * w ∧
        lz * w ≤ vcgI (b.frameScale : Int) * vcgI (max (b.z0 * wI) (b.z1 * wI)) := by
      rw [hwEq]
      by_cases hw0 : 0 ≤ wI
      · have hMinEq : min (b.z0 * wI) (b.z1 * wI) ≤ b.z0 * wI := Int.min_le_left _ _
        have hMaxEq : b.z1 * wI ≤ max (b.z0 * wI) (b.z1 * wI) := Int.le_max_right _ _
        have hWnn : (0 : CReal) ≤ vcgI wI := (vcgI_le_iff 0 wI).mpr hw0
        have hL := CReal.mul_le_mul_of_nonneg_right hSlabAndRad.1 hWnn
        have hU := CReal.mul_le_mul_of_nonneg_right hSlabAndRad.2.1 hWnn
        have hL0 := CReal.mul_le_mul_of_nonneg_left ((vcgI_le_iff _ _).mpr hMinEq) hsb.1
        have hU0 := CReal.mul_le_mul_of_nonneg_left ((vcgI_le_iff _ _).mpr hMaxEq) hsb.1
        rw [vcgI_mul] at hL0 hU0
        exact ⟨CReal.le_trans hL0 (by grind), CReal.le_trans (by grind) hU0⟩
      · have hMinEq : min (b.z0 * wI) (b.z1 * wI) ≤ b.z1 * wI := Int.min_le_right _ _
        have hMaxEq : b.z0 * wI ≤ max (b.z0 * wI) (b.z1 * wI) := Int.le_max_left _ _
        have hWnn : (0 : CReal) ≤ -vcgI wI := by
          have h := (vcgI_le_iff wI 0).mpr (by omega)
          have h0 : vcgI 0 = (0 : CReal) := rfl; rw [h0] at h
          have h1 := CReal.add_le_add_right (-vcgI wI) h
          rwa [CReal.add_neg_cancel, CReal.zero_add] at h1
        have hL := CReal.mul_le_mul_of_nonneg_right hSlabAndRad.2.1 hWnn
        have hU := CReal.mul_le_mul_of_nonneg_right hSlabAndRad.1 hWnn
        have hL0 := CReal.mul_le_mul_of_nonneg_left ((vcgI_le_iff _ _).mpr hMinEq) hsb.1
        have hU0 := CReal.mul_le_mul_of_nonneg_left ((vcgI_le_iff _ _).mpr hMaxEq) hsb.1
        rw [vcgI_mul] at hL0 hU0
        rw [vcg_mul_neg, vcg_mul_neg] at hL hU
        have hNegFlip : ∀ x y : CReal, -y ≤ -x → x ≤ y := fun x y h => by
          have h1 := CReal.add_le_add_right (x + y) h
          have hA : -y + (x + y) = x := by
            rw [CReal.add_comm x y, ← CReal.add_assoc, CReal.neg_add_cancel, CReal.zero_add]
          have hB : -x + (x + y) = y := by
            rw [← CReal.add_assoc, CReal.neg_add_cancel, CReal.zero_add]
          rwa [hA, hB] at h1
        have hL' := hNegFlip _ _ hL; have hU' := hNegFlip _ _ hU
        rw [CReal.mul_assoc] at hL' hU'
        exact ⟨CReal.le_trans hL0 hL', CReal.le_trans hU' hU0⟩
    have hKpos := vcg_mul_pos (vcg_mul_pos hsb hsb) hrDenPos
    constructor
    · refine vcg_sq_le_cancel hKpos ?_
      have h1 := CReal.mul_le_mul_of_nonneg_left hE1 hsb.1
      have h2 := CReal.mul_le_mul_of_nonneg_left hLzW.1 hrDenPos.1
      have h3 := hAbs.1
      have h4 : vcgI rDen * (vcgI (b.frameScale : Int) * vcgI (b.frameScale : Int) * (coord - c)) =
          vcgI rDen * (lx * u + ly * v) + vcgI rDen * (lz * w) := by
        rw [hDe]
        clear hu hv hw huv hvw hwu hCS hBnd hLzW hAbs hDe hCol hE1 hE2 hUV hSlabAndRad hDecomp
          hCols h1 h2 h3
        generalize vcgI rDen = rD; generalize lx * u + ly * v = A; generalize lz * w = B; grind
      clear hu hv hw huv hvw hwu hCS hBnd hLzW hAbs hDe hCol hE1 hE2 hUV hSlabAndRad hDecomp hCols
      generalize vcgI rDen * (lx * u + ly * v) = DU at h3 h4
      generalize vcgI rDen * (lz * w) = DW at h2 h4
      generalize vcgI (b.frameScale : Int) = S at h1 h2 h3 h4 ⊢
      generalize vcgI rDen = D at h1 h2 h4 ⊢
      generalize vcgI rNum = N at h1 h3
      generalize vcgI (min (b.z0 * wI) (b.z1 * wI)) = M at h1 h2
      grind
    · refine vcg_sq_le_cancel hKpos ?_
      have h1 := CReal.mul_le_mul_of_nonneg_left hE2 hsb.1
      have h2 := CReal.mul_le_mul_of_nonneg_left hLzW.2 hrDenPos.1
      have h3 := hAbs.2
      have h4 : vcgI rDen * (vcgI (b.frameScale : Int) * vcgI (b.frameScale : Int) * (coord - c)) =
          vcgI rDen * (lx * u + ly * v) + vcgI rDen * (lz * w) := by
        rw [hDe]
        clear hu hv hw huv hvw hwu hCS hBnd hLzW hAbs hDe hCol hE1 hE2 hUV hSlabAndRad hDecomp
          hCols h1 h2 h3
        generalize vcgI rDen = rD; generalize lx * u + ly * v = A; generalize lz * w = B; grind
      clear hu hv hw huv hvw hwu hCS hBnd hLzW hAbs hDe hCol hE1 hE2 hUV hSlabAndRad hDecomp hCols
      generalize vcgI rDen * (lx * u + ly * v) = DU at h3 h4
      generalize vcgI rDen * (lz * w) = DW at h2 h4
      generalize vcgI (b.frameScale : Int) = S at h1 h2 h3 h4 ⊢
      generalize vcgI rDen = D at h1 h2 h4 ⊢
      generalize vcgI rNum = N at h1 h3
      generalize vcgI (max (b.z0 * wI) (b.z1 * wI)) = M at h1 h2
      grind
  unfold vkCad3dPrimBBoxEncloses at hEnc
  have hNotTor : b.kind ≠ vkCad3dPrimTorus := by
    rcases hKind with h | h <;> (rw [h]; decide)
  simp only [hNotTor, hKind, ↓reduceIte] at hEnc
  have hEx1 := (vcgI_le_iff _ _).mpr hEnc.1
  have hEx2 := (vcgI_le_iff _ _).mpr hEnc.2.1
  have hEy1 := (vcgI_le_iff _ _).mpr hEnc.2.2.1
  have hEy2 := (vcgI_le_iff _ _).mpr hEnc.2.2.2.1
  have hEz1 := (vcgI_le_iff _ _).mpr hEnc.2.2.2.2.1
  have hEz2 := (vcgI_le_iff _ _).mpr hEnc.2.2.2.2.2
  simp only [vcgI_mul, vcgI_add, vcgI_sub] at hEx1 hEx2 hEy1 hEy2 hEz1 hEz2
  have hx := hAxis p.1 (vcgI b.bminX) (vcgI b.bmaxX) (vcgI b.cx) (vcgI b.wx) (vcgI b.ux)
    (vcgI b.vx) b.wx hDecomp.1 hCols.1 rfl hEx1 hEx2
  have hy := hAxis p.2.1 (vcgI b.bminY) (vcgI b.bmaxY) (vcgI b.cy) (vcgI b.wy) (vcgI b.uy)
    (vcgI b.vy) b.wy hDecomp.2.1 hCols.2.1 rfl hEy1 hEy2
  have hz := hAxis p.2.2 (vcgI b.bminZ) (vcgI b.bmaxZ) (vcgI b.cz) (vcgI b.wz) (vcgI b.uz)
    (vcgI b.vz) b.wz hDecomp.2.2 hCols.2.2 rfl hEz1 hEz2
  exact ⟨hx.1, hx.2, hy.1, hy.2, hz.1, hz.2⟩

/-- **Gap-4a Convex Containment Exact `CReal³` Soundness**:
if `VkCad3dConvexContained a b eps` holds for any convex outer primitive
`a ∈ {BOX, CYLINDER, SPHERE}` and any inner primitive `b ∈ {BOX, CYLINDER, CONE, SPHERE, TORUS}`
(with valid orthonormal frames for curved primitives), then EVERY point of `b` lies strictly in
the topological `Interior` of `a`! -/
public theorem vkCad3d_check_convex_containment_sound
    {a b : VkCad3dPrimDescModel} {eps : Int}
    (hCont : VkCad3dConvexContained a b eps)
    (haOrtho : a.kind = vkCad3dPrimSphere → vkCad3dPrimFrameOrtho a)
    (hbOrtho : b.kind ≠ vkCad3dPrimBox → vkCad3dPrimFrameOrtho b) :
    ∀ p : Pt3, vkabSolidSet3 (vkCad3dPrimToSolidDesc b) p →
      Interior (vkabSolidSet3 (vkCad3dPrimToSolidDesc a)) p := by
  intro p hInB
  obtain ⟨heps0, hepsMax, haV, hbB, hbKind, hRest⟩ := hCont
  refine vcg_strict_to_interior haV haOrtho ?_
  have hRawB := vcg_prim_reg_sub_raw b p hInB
  by_cases hBx : b.kind = vkCad3dPrimBox
  · simp only [hBx, ↓reduceIte] at hRest
    unfold vcgPrimRawSet3 at hRawB; simp only [hBx, ↓reduceIte] at hRawB
    exact vcg_all8_to_bbox haV heps0 hRest.2.2.2
      hRawB.1 hRawB.2.1 hRawB.2.2.1 hRawB.2.2.2.1 hRawB.2.2.2.2.1 hRawB.2.2.2.2.2
  · simp only [hBx, ↓reduceIte] at hRest
    have hbO := hbOrtho hBx
    have hsb : (0 : CReal) < vcgI (b.frameScale : Int) :=
      (vcgI_lt_iff 0 (b.frameScale : Int)).mpr (by have := hbB.1; omega)
    have hu := congrArg vcgI hbO.2.2.2.2.2.2.2.2.2.1
    have hv := congrArg vcgI hbO.2.2.2.2.2.2.2.2.2.2.1
    have hw := congrArg vcgI hbO.2.2.2.2.2.2.2.2.2.2.2.1
    have huv := congrArg vcgI hbO.2.2.2.2.2.2.2.2.2.2.2.2.1
    have hvw := congrArg vcgI hbO.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have hwu := congrArg vcgI hbO.2.2.2.2.2.2.2.2.2.2.2.2.2.2
    simp only [vcgI_add, vcgI_mul] at hu hv hw huv hvw hwu
    by_cases hSp : b.kind = vkCad3dPrimSphere
    · simp only [hSp, ↓reduceIte] at hRest
      unfold vcgPrimRawSet3 at hRawB
      simp only [hSp, vkCad3dPrimSphere, vkCad3dPrimBox, vkCad3dPrimCylinder, vkCad3dPrimCone,
        Nat.reduceEqDiff, ↓reduceIte, or_self, vkabSurfEvalReal, vkabSurfSphere, vkabSurfPlane,
        vkabSurfCylinder, vkabSurfCone] at hRawB
      have hNorm := (vcg_ortho_basis (dx := p.1 - vcgI b.cx) (dy := p.2.1 - vcgI b.cy)
        (dz := p.2.2 - vcgI b.cz) hsb hu hv hw huv hvw hwu).2
      have hDist : (p.1 - vcgI b.cx) * (p.1 - vcgI b.cx) +
          (p.2.1 - vcgI b.cy) * (p.2.1 - vcgI b.cy) +
          (p.2.2 - vcgI b.cz) * (p.2.2 - vcgI b.cz) ≤
          vcgI (b.r1 + eps) * vcgI (b.r1 + eps) := by
        have hLe := vcg_sq_le_cancel (vcg_mul_pos hsb hsb) (by
          have hS : vcgI (b.frameScale : Int) * vcgI (b.frameScale : Int) *
              ((p.1 - vcgI b.cx) * (p.1 - vcgI b.cx) + (p.2.1 - vcgI b.cy) * (p.2.1 - vcgI b.cy) +
               (p.2.2 - vcgI b.cz) * (p.2.2 - vcgI b.cz)) -
              (vcgI (b.frameScale : Int) * vcgI b.r1) * (vcgI (b.frameScale : Int) * vcgI b.r1) ≤
              (0 : CReal) := by
            have hR0 := hRawB.1
            change _ - (vcgI (b.frameScale : Int) * vcgI b.r1) *
              (vcgI (b.frameScale : Int) * vcgI b.r1) ≤ (0 : CReal) at hR0
            rwa [hNorm] at hR0
          have h1 := CReal.add_le_add_right
            ((vcgI (b.frameScale : Int) * vcgI b.r1) * (vcgI (b.frameScale : Int) * vcgI b.r1)) hS
          rw [CReal.zero_add, CReal.sub_eq_add_neg, CReal.add_assoc, CReal.neg_add_cancel,
            CReal.add_zero] at h1
          have hEqR : (vcgI (b.frameScale : Int) * vcgI b.r1) *
              (vcgI (b.frameScale : Int) * vcgI b.r1) =
              vcgI (b.frameScale : Int) * vcgI (b.frameScale : Int) *
              (vcgI b.r1 * vcgI b.r1) := by
            clear h1 hS hNorm hRawB hInB hu hv hw huv hvw hwu; grind
          rw [hEqR] at h1; exact h1)
        have hR : vcgI b.r1 * vcgI b.r1 ≤ vcgI (b.r1 + eps) * vcgI (b.r1 + eps) := by
          rw [vcgI_add]
          have hr : (0 : CReal) ≤ vcgI b.r1 := (vcgI_le_iff 0 b.r1).mpr (by omega)
          have he : (0 : CReal) ≤ vcgI eps := (vcgI_le_iff 0 eps).mpr heps0
          have := vcg_mul_nonneg he (by grind : (0 : CReal) ≤ vcgI b.r1 + vcgI b.r1 + vcgI eps)
          grind
        exact CReal.le_trans hLe hR
      have hSh := (vcg_pt_in_convex_prim_to_shrunk haV hRest.2).2.2
      have h1 : vcgI ((1 : Nat) : Int) = (1 : CReal) := rfl
      have hDiv1 : ∀ z : Int, vcgI z / vcgI ((1 : Nat) : Int) = vcgI z := fun z => by
        rw [h1, CReal.div_eq_mul_inv, vcg_inv_one, CReal.mul_one]
      rw [hDiv1, hDiv1, hDiv1] at hSh
      exact vcg_ball_from_shrunk haV ((vcgI_le_iff 0 (b.r1 + eps)).mpr (by omega)) hSh hDist
    · simp only [hSp, ↓reduceIte] at hRest
      by_cases hTor : b.kind = vkCad3dPrimTorus
      · simp only [hTor, ↓reduceIte] at hRest
        unfold vcgPrimRawSet3 at hRawB
        simp only [hTor, vkCad3dPrimTorus, vkCad3dPrimBox, vkCad3dPrimCylinder, vkCad3dPrimCone,
          vkCad3dPrimSphere, Nat.reduceEqDiff, ↓reduceIte, or_self, vkabSurfEvalReal,
          vkabSurfTorus, vkabSurfPlane, vkabSurfCylinder, vkabSurfCone, vkabSurfSphere] at hRawB
        have hNorm := (vcg_ortho_basis (dx := p.1 - vcgI b.cx) (dy := p.2.1 - vcgI b.cy)
          (dz := p.2.2 - vcgI b.cz) hsb hu hv hw huv hvw hwu).2
        let lx := (p.1 - vcgI b.cx) * vcgI b.ux + (p.2.1 - vcgI b.cy) * vcgI b.uy +
          (p.2.2 - vcgI b.cz) * vcgI b.uz
        let ly := (p.1 - vcgI b.cx) * vcgI b.vx + (p.2.1 - vcgI b.cy) * vcgI b.vy +
          (p.2.2 - vcgI b.cz) * vcgI b.vz
        let lz := (p.1 - vcgI b.cx) * vcgI b.wx + (p.2.1 - vcgI b.cy) * vcgI b.wy +
          (p.2.2 - vcgI b.cz) * vcgI b.wz
        let R2 := lx * lx + ly * ly + lz * lz
        let A := vcgI (b.frameScale : Int) * vcgI b.r1
        let B := vcgI (b.frameScale : Int) * vcgI b.r2
        have hApos : (0 : CReal) < A := vcg_mul_pos hsb ((vcgI_lt_iff 0 b.r1).mpr (by omega))
        have hBpos : (0 : CReal) < B := vcg_mul_pos hsb ((vcgI_lt_iff 0 b.r2).mpr hRest.1)
        have hR2le : R2 ≤ (A + B) * (A + B) := by
          have hT : (R2 + A * A - B * B) * (R2 + A * A - B * B) ≤
              (4 : CReal) * (A * A) * (lx * lx + ly * ly) := by
            have hS := hRawB.1
            have h4 : CReal.ofRat (4 : Rat) = (4 : CReal) := rfl
            change (R2 + A * A - B * B) * (R2 + A * A - B * B) -
              (4 : CReal) * (A * A) * (lx * lx + ly * ly) ≤ (0 : CReal) at hS
            clear hNorm hApos hBpos hu hv hw huv hvw hwu hRawB hInB
            generalize R2 + A * A - B * B = Q at hS ⊢
            generalize (4 : CReal) * (A * A) * (lx * lx + ly * ly) = M at hS ⊢
            grind
          have hLz := vcg_mul_nonneg (vcg_mul_nonneg ((vcgI_le_iff 0 4).mpr (by omega))
            (vcg_sq_nonneg A)) (vcg_sq_nonneg lz)
          have h4c : vcgI 4 = (4 : CReal) := rfl
          rw [h4c] at hLz
          have hFac : (R2 - (A + B) * (A + B)) * (R2 - (A - B) * (A - B)) ≤ (0 : CReal) := by
            clear hNorm hApos hBpos hu hv hw huv hvw hwu hRawB hInB
            have hR2def : R2 = (lx * lx + ly * ly) + lz * lz := rfl
            rw [hR2def] at hT ⊢
            generalize lx * lx + ly * ly = rh at hT ⊢
            generalize lz * lz = z2 at hT hLz ⊢
            generalize A = aC at hT hLz ⊢; generalize B = bC at hT ⊢; grind
          clear hT hLz hNorm hu hv hw huv hvw hwu hRawB hInB
          generalize R2 = rV at hFac ⊢; generalize A = aV at hApos hFac ⊢
          generalize B = bV at hBpos hFac ⊢
          apply Classical.byContradiction; intro hgt
          have h1 : (0 : CReal) < rV - (aV + bV) * (aV + bV) := by grind
          have hABlt : (aV - bV) * (aV - bV) < (aV + bV) * (aV + bV) := by
            have := vcg_mul_pos hApos hBpos; grind
          have h2 : (0 : CReal) < rV - (aV - bV) * (aV - bV) := by grind
          exact vcg_not_lt_of_le hFac (vcg_mul_pos h1 h2)
        have hRadB : (p.1 - vcgI b.cx) * (p.1 - vcgI b.cx) +
            (p.2.1 - vcgI b.cy) * (p.2.1 - vcgI b.cy) +
            (p.2.2 - vcgI b.cz) * (p.2.2 - vcgI b.cz) ≤
            vcgI (b.r1 + b.r2) * vcgI (b.r1 + b.r2) := by
          refine vcg_sq_le_cancel (vcg_mul_pos hsb hsb) ?_
          rw [vcgI_add]
          have hEqR : R2 = vcgI (b.frameScale : Int) * vcgI (b.frameScale : Int) *
              ((p.1 - vcgI b.cx) * (p.1 - vcgI b.cx) + (p.2.1 - vcgI b.cy) * (p.2.1 - vcgI b.cy) +
               (p.2.2 - vcgI b.cz) * (p.2.2 - vcgI b.cz)) := hNorm
          rw [← hEqR]
          have hEqAB : (A + B) * (A + B) =
              vcgI (b.frameScale : Int) * vcgI (b.frameScale : Int) *
              ((vcgI b.r1 + vcgI b.r2) * (vcgI b.r1 + vcgI b.r2)) := by
            dsimp only [A, B]; clear hNorm hEqR hR2le hu hv hw huv hvw hwu hRawB hInB; grind
          rwa [← hEqAB]
        by_cases haSp : a.kind = vkCad3dPrimSphere
        · simp only [haSp, ↓reduceIte] at hRest
          have hSh := (vcg_pt_in_convex_prim_to_shrunk haV hRest.2.2.2).2.2
          have h1 : vcgI ((1 : Nat) : Int) = (1 : CReal) := rfl
          have hDiv1 : ∀ z : Int, vcgI z / vcgI ((1 : Nat) : Int) = vcgI z := fun z => by
            rw [h1, CReal.div_eq_mul_inv, vcg_inv_one, CReal.mul_one]
          rw [hDiv1, hDiv1, hDiv1] at hSh
          have hDist : (p.1 - vcgI b.cx) * (p.1 - vcgI b.cx) +
              (p.2.1 - vcgI b.cy) * (p.2.1 - vcgI b.cy) +
              (p.2.2 - vcgI b.cz) * (p.2.2 - vcgI b.cz) ≤
              vcgI (b.r1 + b.r2 + eps) * vcgI (b.r1 + b.r2 + eps) := by
            have hR : vcgI (b.r1 + b.r2) * vcgI (b.r1 + b.r2) ≤
                vcgI (b.r1 + b.r2 + eps) * vcgI (b.r1 + b.r2 + eps) := by
              rw [vcgI_add (b.r1 + b.r2) eps]
              have hr : (0 : CReal) ≤ vcgI (b.r1 + b.r2) := (vcgI_le_iff 0 _).mpr (by omega)
              have he : (0 : CReal) ≤ vcgI eps := (vcgI_le_iff 0 eps).mpr heps0
              clear hSh hNorm hR2le hRadB hu hv hw huv hvw hwu hRawB hInB hApos hBpos haV hbB hbO
                hsb hRest heps0 hepsMax
              generalize vcgI (b.r1 + b.r2) = R at hr ⊢; generalize vcgI eps = E at he ⊢
              have hSumNN : (0 : CReal) ≤ R + R + E := by
                have h2R : (0 : CReal) ≤ R + R :=
                  CReal.le_trans hr (by
                    have := CReal.add_le_add_right R hr; rwa [CReal.zero_add] at this)
                exact CReal.le_trans h2R (by
                  have := CReal.add_le_add_right (R + R) he
                  rwa [CReal.zero_add, CReal.add_comm E] at this)
              have hNN : (0 : CReal) ≤ E * (R + R + E) := vcg_mul_nonneg he hSumNN
              have hExp : (R + E) * (R + E) = R * R + E * (R + R + E) := by
                clear hr he hSumNN hNN; grind
              rw [hExp]
              have := CReal.add_le_add_right (R * R) hNN
              rwa [CReal.zero_add, CReal.add_comm (E * (R + R + E))] at this
            exact CReal.le_trans hRadB hR
          exact vcg_ball_from_shrunk haV ((vcgI_le_iff 0 _).mpr (by omega)) hSh hDist
        · simp only [haSp, ↓reduceIte] at hRest
          have hEnc := hRest.2.2.1; unfold vkCad3dPrimBBoxEncloses at hEnc
          simp only [hTor, ↓reduceIte] at hEnc
          have hrNN : (0 : CReal) ≤ vcgI (b.r1 + b.r2) := (vcgI_le_iff 0 _).mpr (by omega)
          have hx := vcg_abs_le_of_sq_le (a := p.1 - vcgI b.cx) hrNN (by
            have h1 := vcg_sq_nonneg (p.2.1 - vcgI b.cy)
            have h2 := vcg_sq_nonneg (p.2.2 - vcgI b.cz)
            clear hNorm hInB hRawB hApos hBpos; grind)
          have hy := vcg_abs_le_of_sq_le (a := p.2.1 - vcgI b.cy) hrNN (by
            have h1 := vcg_sq_nonneg (p.1 - vcgI b.cx)
            have h2 := vcg_sq_nonneg (p.2.2 - vcgI b.cz)
            clear hNorm hInB hRawB hApos hBpos; grind)
          have hz := vcg_abs_le_of_sq_le (a := p.2.2 - vcgI b.cz) hrNN (by
            have h1 := vcg_sq_nonneg (p.1 - vcgI b.cx)
            have h2 := vcg_sq_nonneg (p.2.1 - vcgI b.cy)
            clear hNorm hInB hRawB hApos hBpos; grind)
          have h1 := (vcgI_le_iff _ _).mpr hEnc.1; have h2 := (vcgI_le_iff _ _).mpr hEnc.2.1
          have h3 := (vcgI_le_iff _ _).mpr hEnc.2.2.1; have h4 := (vcgI_le_iff _ _).mpr hEnc.2.2.2.1
          have h5 := (vcgI_le_iff _ _).mpr hEnc.2.2.2.2.1
          have h6 := (vcgI_le_iff _ _).mpr hEnc.2.2.2.2.2
          simp only [vcgI_add, vcgI_sub] at h1 h2 h3 h4 h5 h6 hx hy hz
          exact vcg_all8_to_bbox haV heps0 hRest.2.2.2
            (by clear hNorm hRadB hInB hRawB h3 h4 h5 h6 hy hz; grind)
            (by clear hNorm hRadB hInB hRawB h3 h4 h5 h6 hy hz; grind)
            (by clear hNorm hRadB hInB hRawB h1 h2 h5 h6 hx hz; grind)
            (by clear hNorm hRadB hInB hRawB h1 h2 h5 h6 hx hz; grind)
            (by clear hNorm hRadB hInB hRawB h1 h2 h3 h4 hx hy; grind)
            (by clear hNorm hRadB hInB hRawB h1 h2 h3 h4 hx hy; grind)
      · simp only [hTor, ↓reduceIte] at hRest
        have hKind : b.kind = vkCad3dPrimCylinder ∨ b.kind = vkCad3dPrimCone := by
          unfold vkCad3dPrimBox vkCad3dPrimCylinder vkCad3dPrimCone vkCad3dPrimSphere
            vkCad3dPrimTorus at *; omega
        by_cases hFast : b.kind = vkCad3dPrimCylinder ∧ a.kind ≠ vkCad3dPrimBox
        · have hCyB : b.kind = vkCad3dPrimCylinder := hFast.1
          have hNotBxA : a.kind ≠ vkCad3dPrimBox := hFast.2
          simp only [hCyB, hNotBxA, ne_eq, not_false_eq_true, and_self, ↓reduceIte] at hRest
          unfold vcgPrimRawSet3 at hRawB
          simp only [hCyB, vkCad3dPrimCylinder, vkCad3dPrimBox, Nat.reduceEqDiff, ↓reduceIte,
            true_or, vkabSurfEvalReal, vkabSurfCylinder, vkabSurfPlane] at hRawB
          have hDecomp := vcg_ortho_basis (dx := p.1 - vcgI b.cx) (dy := p.2.1 - vcgI b.cy)
            (dz := p.2.2 - vcgI b.cz) hsb hu hv hw huv hvw hwu
          let lx := (p.1 - vcgI b.cx) * vcgI b.ux + (p.2.1 - vcgI b.cy) * vcgI b.uy +
            (p.2.2 - vcgI b.cz) * vcgI b.uz
          let ly := (p.1 - vcgI b.cx) * vcgI b.vx + (p.2.1 - vcgI b.cy) * vcgI b.vy +
            (p.2.2 - vcgI b.cz) * vcgI b.vz
          let lz := (p.1 - vcgI b.cx) * vcgI b.wx + (p.2.1 - vcgI b.cy) * vcgI b.wy +
            (p.2.2 - vcgI b.cz) * vcgI b.wz
          have hlo : vcgI (b.frameScale : Int) * vcgI b.z0 ≤ lz := by
            have := (hRawB.2 trivial).1; rwa [vcgI_mul] at this
          have hhi : lz ≤ vcgI (b.frameScale : Int) * vcgI b.z1 := by
            have := (hRawB.2 trivial).2; rwa [vcgI_mul] at this
          have hSh0 := (vcg_pt_in_convex_prim_to_shrunk haV hRest.2.2.2.2.2.2.2.2.1).2.2
          have hSh1 := (vcg_pt_in_convex_prim_to_shrunk haV hRest.2.2.2.2.2.2.2.2.2).2.2
          have hSpan : (0 : CReal) < vcgI (b.frameScale : Int) * (vcgI b.z1 - vcgI b.z0) :=
            vcg_mul_pos hsb (by have := (vcgI_lt_iff b.z0 b.z1).mpr hRest.2.1; grind)
          let t := (lz - vcgI (b.frameScale : Int) * vcgI b.z0) /
            (vcgI (b.frameScale : Int) * (vcgI b.z1 - vcgI b.z0))
          have ht0 : (0 : CReal) ≤ t := by
            dsimp only [t]; rw [CReal.div_eq_mul_inv]
            exact vcg_mul_nonneg (by grind) (vcg_inv_pos hSpan).1
          have ht1 : t ≤ (1 : CReal) := by
            dsimp only [t]; rw [CReal.div_eq_mul_inv]
            have := CReal.mul_le_mul_of_nonneg_right
              (by grind : lz - vcgI (b.frameScale : Int) * vcgI b.z0 ≤
                vcgI (b.frameScale : Int) * (vcgI b.z1 - vcgI b.z0)) (vcg_inv_pos hSpan).1
            rwa [CReal.mul_inv_cancel hSpan.2.symm] at this
          have hAxisSh := vcg_inStrictShrunk_convex ht0 ht1 hSh0 hSh1
          let axPt : Pt3 :=
            (vcgI b.cx + lz * vcgI b.wx / (vcgI (b.frameScale : Int) * vcgI (b.frameScale : Int)),
             vcgI b.cy + lz * vcgI b.wy / (vcgI (b.frameScale : Int) * vcgI (b.frameScale : Int)),
             vcgI b.cz + lz * vcgI b.wz / (vcgI (b.frameScale : Int) * vcgI (b.frameScale : Int)))
          have hAxEq : ∀ (cI wI : Int),
              (1 - t) * (vcgI ((b.frameScale : Int) * cI + b.z0 * wI) / vcgI (b.frameScale : Int)) +
              t * (vcgI ((b.frameScale : Int) * cI + b.z1 * wI) / vcgI (b.frameScale : Int)) =
              vcgI cI + lz * vcgI wI / (vcgI (b.frameScale : Int) * vcgI (b.frameScale : Int)) := by
            intro cI wI
            simp only [vcgI_add, vcgI_mul]; dsimp only [t]; rw [CReal.div_eq_mul_inv,
              CReal.div_eq_mul_inv, CReal.div_eq_mul_inv, CReal.div_eq_mul_inv]
            have hsbNe : vcgI (b.frameScale : Int) ≠ 0 := hsb.2.symm
            have hdzNe : vcgI b.z1 - vcgI b.z0 ≠ 0 := by
              have := (vcgI_lt_iff b.z0 b.z1).mpr hRest.2.1; grind
            clear hSh0 hSh1 hAxisSh hInB hDecomp hRest ht0 ht1 hlo hhi hSpan hu hv hw huv hvw hwu
            grind
          have hAxIn : vcgInStrictShrunk a (vcgI (b.r1 + eps)) axPt := by
            dsimp only [axPt]; rw [← hAxEq b.cx b.wx, ← hAxEq b.cy b.wy, ← hAxEq b.cz b.wz]
            exact hAxisSh
          have hDist : (p.1 - axPt.1) * (p.1 - axPt.1) +
              (p.2.1 - axPt.2.1) * (p.2.1 - axPt.2.1) +
              (p.2.2 - axPt.2.2) * (p.2.2 - axPt.2.2) ≤
              vcgI (b.r1 + eps) * vcgI (b.r1 + eps) := by
            have hs4 := vcg_mul_pos (vcg_mul_pos hsb hsb) (vcg_mul_pos hsb hsb)
            refine vcg_sq_le_cancel hs4 ?_
            have hs2Ne : vcgI (b.frameScale : Int) * vcgI (b.frameScale : Int) ≠ 0 :=
              (vcg_mul_pos hsb hsb).2.symm
            have hdx : (vcgI (b.frameScale : Int) * vcgI (b.frameScale : Int)) * (p.1 - axPt.1) =
                lx * vcgI b.ux + ly * vcgI b.vx := by
              dsimp only [axPt]; rw [CReal.div_eq_mul_inv]
              have h1 := hDecomp.1.1; dsimp only [lx, ly, lz] at h1 ⊢
              clear hSh0 hSh1 hAxisSh hAxIn hAxEq hInB hRawB hRest ht0 ht1 hlo hhi hSpan hDecomp
                hu hv hw huv hvw hwu
              generalize vcgI (b.frameScale : Int) * vcgI (b.frameScale : Int) = S2 at h1 hs2Ne ⊢
              generalize lx * vcgI b.ux + ly * vcgI b.vx = R at h1 ⊢
              generalize lz * vcgI b.wx = W at h1 ⊢
              have hS2 : S2 * (W * S2⁻¹) = W := by
                rw [CReal.mul_comm W S2⁻¹, ← CReal.mul_assoc, CReal.mul_inv_cancel hs2Ne,
                  CReal.one_mul]
              grind
            have hdy : (vcgI (b.frameScale : Int) * vcgI (b.frameScale : Int)) *
                (p.2.1 - axPt.2.1) =
                lx * vcgI b.uy + ly * vcgI b.vy := by
              dsimp only [axPt]; rw [CReal.div_eq_mul_inv]
              have h1 := hDecomp.1.2.1; dsimp only [lx, ly, lz] at h1 ⊢
              clear hSh0 hSh1 hAxisSh hAxIn hAxEq hInB hRawB hRest ht0 ht1 hlo hhi hSpan hDecomp
                hdx hu hv hw huv hvw hwu
              generalize vcgI (b.frameScale : Int) * vcgI (b.frameScale : Int) = S2 at h1 hs2Ne ⊢
              generalize lx * vcgI b.uy + ly * vcgI b.vy = R at h1 ⊢
              generalize lz * vcgI b.wy = W at h1 ⊢
              have hS2 : S2 * (W * S2⁻¹) = W := by
                rw [CReal.mul_comm W S2⁻¹, ← CReal.mul_assoc, CReal.mul_inv_cancel hs2Ne,
                  CReal.one_mul]
              grind
            have hdz : (vcgI (b.frameScale : Int) * vcgI (b.frameScale : Int)) *
                (p.2.2 - axPt.2.2) =
                lx * vcgI b.uz + ly * vcgI b.vz := by
              dsimp only [axPt]; rw [CReal.div_eq_mul_inv]
              have h1 := hDecomp.1.2.2; dsimp only [lx, ly, lz] at h1 ⊢
              clear hSh0 hSh1 hAxisSh hAxIn hAxEq hInB hRawB hRest ht0 ht1 hlo hhi hSpan hDecomp
                hdx hdy hu hv hw huv hvw hwu
              generalize vcgI (b.frameScale : Int) * vcgI (b.frameScale : Int) = S2 at h1 hs2Ne ⊢
              generalize lx * vcgI b.uz + ly * vcgI b.vz = R at h1 ⊢
              generalize lz * vcgI b.wz = W at h1 ⊢
              have hS2 : S2 * (W * S2⁻¹) = W := by
                rw [CReal.mul_comm W S2⁻¹, ← CReal.mul_assoc, CReal.mul_inv_cancel hs2Ne,
                  CReal.one_mul]
              grind
            have hSum : (vcgI (b.frameScale : Int) * vcgI (b.frameScale : Int)) *
                (vcgI (b.frameScale : Int) * vcgI (b.frameScale : Int)) *
                ((p.1 - axPt.1) * (p.1 - axPt.1) + (p.2.1 - axPt.2.1) * (p.2.1 - axPt.2.1) +
                 (p.2.2 - axPt.2.2) * (p.2.2 - axPt.2.2)) =
                (vcgI (b.frameScale : Int) * vcgI (b.frameScale : Int)) * (lx * lx + ly * ly) := by
              have hE : (lx * vcgI b.ux + ly * vcgI b.vx) * (lx * vcgI b.ux + ly * vcgI b.vx) +
                  (lx * vcgI b.uy + ly * vcgI b.vy) * (lx * vcgI b.uy + ly * vcgI b.vy) +
                  (lx * vcgI b.uz + ly * vcgI b.vz) * (lx * vcgI b.uz + ly * vcgI b.vz) =
                  (vcgI (b.frameScale : Int) * vcgI (b.frameScale : Int)) *
                    (lx * lx + ly * ly) := by
                have hSplit : ∀ X Y u1 u2 u3 v1 v2 v3 : CReal,
                    (X * u1 + Y * v1) * (X * u1 + Y * v1) +
                    (X * u2 + Y * v2) * (X * u2 + Y * v2) +
                    (X * u3 + Y * v3) * (X * u3 + Y * v3) =
                    X * X * (u1 * u1 + u2 * u2 + u3 * u3) +
                    Y * Y * (v1 * v1 + v2 * v2 + v3 * v3) +
                    (2 : CReal) * X * Y * (u1 * v1 + u2 * v2 + u3 * v3) := by
                  intros; grind
                rw [hSplit, hu, hv, huv]
                have h0 : vcgI 0 = (0 : CReal) := rfl; rw [h0]
                clear hSplit hdx hdy hdz hSh0 hSh1 hAxisSh hAxIn hAxEq hInB hRawB hRest ht0 ht1
                  hlo hhi hSpan hDecomp hu hv hw huv hvw hwu h0
                generalize lx = X; generalize ly = Y
                generalize vcgI (b.frameScale : Int) * vcgI (b.frameScale : Int) = S2; grind
              rw [← hE, ← hdx, ← hdy, ← hdz]
              clear hE hdx hdy hdz hSh0 hSh1 hAxisSh hAxIn hAxEq hInB hRawB hRest ht0 ht1 hlo hhi
                hSpan hDecomp hu hv hw huv hvw hwu
              generalize vcgI (b.frameScale : Int) * vcgI (b.frameScale : Int) = S2
              generalize p.1 - axPt.1 = d1; generalize p.2.1 - axPt.2.1 = d2
              generalize p.2.2 - axPt.2.2 = d3; grind
            rw [hSum]
            have hRad : lx * lx + ly * ly ≤
                (vcgI (b.frameScale : Int) * vcgI b.r1) *
                (vcgI (b.frameScale : Int) * vcgI b.r1) := by
              have h1 := hRawB.1
              change lx * lx + ly * ly -
                (vcgI (b.frameScale : Int) * vcgI b.r1) *
                (vcgI (b.frameScale : Int) * vcgI b.r1) ≤ (0 : CReal) at h1
              clear hSum hdx hdy hdz hSh0 hSh1 hAxisSh hAxIn hAxEq hInB hRawB hRest ht0 ht1 hlo hhi
                hSpan hDecomp hu hv hw huv hvw hwu
              generalize lx * lx + ly * ly = L at h1 ⊢
              generalize (vcgI (b.frameScale : Int) * vcgI b.r1) *
                (vcgI (b.frameScale : Int) * vcgI b.r1) = R at h1 ⊢; grind
            have hR : vcgI b.r1 * vcgI b.r1 ≤ vcgI (b.r1 + eps) * vcgI (b.r1 + eps) := by
              rw [vcgI_add]
              have hr : (0 : CReal) ≤ vcgI b.r1 := (vcgI_le_iff 0 b.r1).mpr (by omega)
              have he : (0 : CReal) ≤ vcgI eps := (vcgI_le_iff 0 eps).mpr heps0
              have := vcg_mul_nonneg he
                (by grind : (0 : CReal) ≤ vcgI b.r1 + vcgI b.r1 + vcgI eps)
              grind
            have h1 := CReal.mul_le_mul_of_nonneg_left hRad (vcg_mul_nonneg hsb.1 hsb.1)
            have h2 := CReal.mul_le_mul_of_nonneg_left hR hs4.1
            clear hSum hdx hdy hdz hSh0 hSh1 hAxisSh hAxIn hAxEq hInB hRest ht0 ht1 hlo hhi hSpan
              hDecomp hRad hR; grind
          exact vcg_ball_from_shrunk haV ((vcgI_le_iff 0 _).mpr (by omega)) hAxIn hDist
        · simp only [hFast, ↓reduceIte] at hRest
          have hBB := vcg_cyl_cone_in_bbox hbB hbO hKind hRest.1 hRest.2.2.1
            hRest.2.2.2.2.2.2.2.1 hInB
          exact vcg_all8_to_bbox haV heps0 hRest.2.2.2.2.2.2.2.2
            hBB.1 hBB.2.1 hBB.2.2.1 hBB.2.2.2.1 hBB.2.2.2.2.1 hBB.2.2.2.2.2

/-! ## 2. Exact `BrepPbtArena` Limb Push & BSP Plane Promotion Round-Trip -/

/-- Exact 2-limb `int64_t` round-trip (`vkCad3dPbtPushI64` / `vkCad3dPbtEvalNum`) and monotonic
prefix invariance under subsequent arena appends. -/
public theorem vkCad3d_pbt_push_i64_exact (limbs : List Nat) (v : Int) (hv : vkCad3dInI64 v) :
    let (l', n) := vkCad3dPbtPushI64 limbs v
    l'.length = limbs.length + n.len ∧ n.off = limbs.length ∧ n.len ≤ 2 ∧
    (∀ extra : List Nat, vkCad3dPbtEvalNum (l' ++ extra) n = v) ∧
    (∀ prev : VkCad3dPbtNumModel, prev.off + prev.len ≤ limbs.length →
      vkCad3dPbtEvalNum l' prev = vkCad3dPbtEvalNum limbs prev) := by
  unfold vkCad3dPbtPushI64 vkCad3dPbtLimbsOfI64 vkCad3dInI64 at *
  have hPref : ∀ (a b : List Nat) (prev : VkCad3dPbtNumModel),
      prev.off + prev.len ≤ a.length →
      vkCad3dPbtEvalNum (a ++ b) prev = vkCad3dPbtEvalNum a prev := by
    intro a b prev hle
    unfold vkCad3dPbtEvalNum
    by_cases h0 : prev.len = 0
    · simp [h0]
    · by_cases h1 : prev.len = 1
      · simp only [h1, ↓reduceIte]
        have hAt : (a ++ b).getD prev.off 0 = a.getD prev.off 0 := by
          rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
            List.getElem?_append_left (by omega)]
        rw [hAt]
      · simp only [h0, h1, ↓reduceIte]
        have hAt0 : (a ++ b).getD prev.off 0 = a.getD prev.off 0 := by
          rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
            List.getElem?_append_left (by omega)]
        have hAt1 : (a ++ b).getD (prev.off + 1) 0 = a.getD (prev.off + 1) 0 := by
          rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
            List.getElem?_append_left (by omega)]
        rw [hAt0, hAt1]
  by_cases hz : v = 0
  · subst hz; simp only [↓reduceIte, List.append_nil, List.length_nil, Nat.add_zero]
    exact ⟨by simp, by simp, by simp, fun extra => by unfold vkCad3dPbtEvalNum; simp,
      fun prev _ => by simp⟩
  · simp only [hz, ↓reduceIte]
    have hMagLt : Int.natAbs v < 2 ^ 64 := by omega
    by_cases hHi : Int.natAbs v / 2 ^ 32 = 0
    · simp only [hHi, ↓reduceIte, List.length_append, List.length_cons, List.length_nil]
      refine ⟨trivial, trivial, by omega, fun extra => ?_, fun prev hle => hPref _ _ prev hle⟩
      unfold vkCad3dPbtEvalNum; dsimp only
      have hAt : ((limbs ++ [Int.natAbs v % 2 ^ 32]) ++ extra).getD limbs.length 0 =
          Int.natAbs v % 2 ^ 32 := by
        rw [List.append_assoc, List.getD_eq_getElem?_getD,
          List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]; rfl
      rw [hAt]; simp only [Nat.zero_add, Nat.one_ne_zero, ↓reduceIte]; split <;> omega
    · simp only [hHi, ↓reduceIte, List.length_append, List.length_cons, List.length_nil]
      refine ⟨trivial, trivial, by omega, fun extra => ?_, fun prev hle => hPref _ _ prev hle⟩
      unfold vkCad3dPbtEvalNum; dsimp only
      have hAt0 : ((limbs ++ [Int.natAbs v % 2 ^ 32, Int.natAbs v / 2 ^ 32]) ++ extra).getD
          limbs.length 0 = Int.natAbs v % 2 ^ 32 := by
        rw [List.append_assoc, List.getD_eq_getElem?_getD,
          List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]; rfl
      have hAt1 : ((limbs ++ [Int.natAbs v % 2 ^ 32, Int.natAbs v / 2 ^ 32]) ++ extra).getD
          (limbs.length + 1) 0 = Int.natAbs v / 2 ^ 32 := by
        rw [List.append_assoc, List.getD_eq_getElem?_getD,
          List.getElem?_append_right (by omega : limbs.length ≤ limbs.length + 1),
          Nat.add_sub_cancel_left]; rfl
      rw [hAt0, hAt1]; simp only [Nat.zero_add, Nat.reduceEqDiff, ↓reduceIte]; split <;> omega

/-- Exact BSP plane promotion soundness: every internal node promoted by `vkCad3dPromoteNodesAux`
records a `BrepPbtHomPlane` whose limbs evaluate to the exact original `(a, b, c, d)` integers! -/
public theorem vkCad3d_promote_nodes_eval_exact
    (nodes : List VkCad3dBspNodeModel) (limbs : List Nat) (planes : List VkCad3dPbtPlaneModel)
    (l' : List Nat) (pl' : List VkCad3dPbtPlaneModel) (pnds : List VkCad3dPbtBspNodeModel)
    (hI64 : ∀ nd ∈ nodes, vkCad3dInI64 nd.a ∧ vkCad3dInI64 nd.b ∧
      vkCad3dInI64 nd.c ∧ vkCad3dInI64 nd.d)
    (hOk : vkCad3dPromoteNodesAux limbs planes nodes = some (l', pl', pnds)) :
    pnds.length = nodes.length ∧
    (∃ extraL, l' = limbs ++ extraL) ∧ (∃ extraP, pl' = planes ++ extraP) ∧
    ∀ (i : Nat) (hi : i < nodes.length) (hi2 : i < pnds.length),
      (nodes[i]'hi).isLeaf = 0 →
      let pid := (pnds[i]'hi2).planeId
      ∃ (hp : pid < pl'.length),
        let pl := pl'[pid]'hp
        vkCad3dPbtEvalNum l' pl.a = (nodes[i]'hi).a ∧
        vkCad3dPbtEvalNum l' pl.b = (nodes[i]'hi).b ∧
        vkCad3dPbtEvalNum l' pl.c = (nodes[i]'hi).c ∧
        vkCad3dPbtEvalNum l' pl.d = (nodes[i]'hi).d := by
  induction nodes generalizing limbs planes l' pl' pnds with
  | nil =>
      simp only [vkCad3dPromoteNodesAux, Option.some.injEq, Prod.mk.injEq] at hOk
      obtain ⟨rfl, rfl, rfl⟩ := hOk
      exact ⟨rfl, ⟨[], by simp⟩, ⟨[], by simp⟩, fun _ hi => by simp at hi⟩
  | cons nd rest ih =>
      have hNd := hI64 nd (List.mem_cons_self ..)
      have hRs : ∀ x ∈ rest, vkCad3dInI64 x.a ∧ vkCad3dInI64 x.b ∧
          vkCad3dInI64 x.c ∧ vkCad3dInI64 x.d := fun x hx => hI64 x (List.mem_cons_of_mem nd hx)
      unfold vkCad3dPromoteNodesAux at hOk
      by_cases hL1 : nd.isLeaf = 1
      · simp only [hL1, ↓reduceIte] at hOk
        by_cases hS : nd.solid ≤ 1
        · simp only [hS, ↓reduceIte] at hOk
          cases hRec : vkCad3dPromoteNodesAux limbs planes rest with
          | none => rw [hRec] at hOk; cases hOk
          | some tr =>
              rcases tr with ⟨lR, plR, nsR⟩
              rw [hRec] at hOk; simp only [Option.some.injEq, Prod.mk.injEq] at hOk
              obtain ⟨rfl, rfl, rfl⟩ := hOk
              obtain ⟨hLen, hEL, hEP, hAll⟩ := ih limbs planes lR plR nsR hRs hRec
              refine ⟨by simp [hLen], hEL, hEP, fun i hi hi2 h0 => ?_⟩
              cases i with
              | zero => simp [hL1] at h0
              | succ k =>
                  exact hAll k (Nat.lt_of_succ_lt_succ hi) (Nat.lt_of_succ_lt_succ hi2) h0
        · simp only [hS, ↓reduceIte] at hOk; cases hOk
      · simp only [hL1, ↓reduceIte] at hOk
        by_cases hL0 : nd.isLeaf = 0
        · simp only [hL0, ↓reduceIte] at hOk
          rcases hpa : vkCad3dPbtPushI64 limbs nd.a with ⟨l1, na⟩
          rcases hpb : vkCad3dPbtPushI64 l1 nd.b with ⟨l2, nb⟩
          rcases hpc : vkCad3dPbtPushI64 l2 nd.c with ⟨l3, nc⟩
          rcases hpd : vkCad3dPbtPushI64 l3 nd.d with ⟨l4, ndd⟩
          rw [hpa, hpb, hpc, hpd] at hOk; dsimp only at hOk
          let pl : VkCad3dPbtPlaneModel := { a := na, b := nb, c := nc, d := ndd }
          cases hRec : vkCad3dPromoteNodesAux l4 (planes ++ [pl]) rest with
          | none => rw [hRec] at hOk; cases hOk
          | some tr =>
              rcases tr with ⟨lR, plR, nsR⟩
              rw [hRec] at hOk; simp only [Option.some.injEq, Prod.mk.injEq] at hOk
              obtain ⟨rfl, rfl, rfl⟩ := hOk
              obtain ⟨hLen, ⟨eL, rfl⟩, ⟨eP, rfl⟩, hAll⟩ :=
                ih l4 (planes ++ [pl]) lR plR nsR hRs hRec
              have hA := vkCad3d_pbt_push_i64_exact limbs nd.a hNd.1; rw [hpa] at hA
              have hB := vkCad3d_pbt_push_i64_exact l1 nd.b hNd.2.1; rw [hpb] at hB
              have hC := vkCad3d_pbt_push_i64_exact l2 nd.c hNd.2.2.1; rw [hpc] at hC
              have hD := vkCad3d_pbt_push_i64_exact l3 nd.d hNd.2.2.2; rw [hpd] at hD
              have hS1 : ∃ s1, l1 = limbs ++ s1 := by
                unfold vkCad3dPbtPushI64 at hpa; exact ⟨_, (Prod.mk.inj hpa).1.symm⟩
              have hS2 : ∃ s2, l2 = l1 ++ s2 := by
                unfold vkCad3dPbtPushI64 at hpb; exact ⟨_, (Prod.mk.inj hpb).1.symm⟩
              have hS3 : ∃ s3, l3 = l2 ++ s3 := by
                unfold vkCad3dPbtPushI64 at hpc; exact ⟨_, (Prod.mk.inj hpc).1.symm⟩
              have hS4 : ∃ s4, l4 = l3 ++ s4 := by
                unfold vkCad3dPbtPushI64 at hpd; exact ⟨_, (Prod.mk.inj hpd).1.symm⟩
              obtain ⟨s1, rfl⟩ := hS1; obtain ⟨s2, rfl⟩ := hS2
              obtain ⟨s3, rfl⟩ := hS3; obtain ⟨s4, rfl⟩ := hS4
              refine ⟨by simp [hLen],
                ⟨s1 ++ s2 ++ s3 ++ s4 ++ eL, by simp [List.append_assoc]⟩,
                ⟨pl :: eP, by simp [List.append_assoc]⟩, fun i hi hi2 h0 => ?_⟩
              cases i with
              | zero =>
                  refine ⟨by simp, ?_⟩
                  have hPlAt : ((planes ++ [pl]) ++ eP)[planes.length]'(by simp) = pl := by
                    rw [List.getElem_append_left (by simp),
                      List.getElem_append_right (Nat.le_refl _)]; simp
                  simp only [List.getElem_cons_zero] at hPlAt ⊢
                  rw [hPlAt]; dsimp only [pl]
                  exact ⟨by simpa [List.append_assoc] using hA.2.2.2.1 (s2 ++ s3 ++ s4 ++ eL),
                    by simpa [List.append_assoc] using hB.2.2.2.1 (s3 ++ s4 ++ eL),
                    by simpa [List.append_assoc] using hC.2.2.2.1 (s4 ++ eL),
                    by simpa [List.append_assoc] using hD.2.2.2.1 eL⟩
              | succ k =>
                  exact hAll k (Nat.lt_of_succ_lt_succ hi) (Nat.lt_of_succ_lt_succ hi2) h0
        · simp only [hL0, ↓reduceIte] at hOk; cases hOk

/-! ## 3. Exact 2D Line/Arc/Circle Non-Intersection & Loop Simplicity Soundness -/

private theorem vcg_line_circle_disjoint {ln ci : VkCad3dSeg2DModel} {p : CReal × CReal}
    (hLnN : ln.x0 ≠ ln.x1 ∨ ln.y0 ≠ ln.y1)
    (hOnLn : ∃ t : CReal, (0 : CReal) ≤ t ∧ t ≤ (1 : CReal) ∧
      p.1 = vcgI ln.x0 + t * (vcgI ln.x1 - vcgI ln.x0) ∧
      p.2 = vcgI ln.y0 + t * (vcgI ln.y1 - vcgI ln.y0))
    (hOnCi : (p.1 - vcgI ci.cx) * (p.1 - vcgI ci.cx) +
      (p.2 - vcgI ci.cy) * (p.2 - vcgI ci.cy) = vcgI ci.r * vcgI ci.r)
    (hOk :
      let dx := ln.x1 - ln.x0; let dy := ln.y1 - ln.y0
      let fx := ln.x0 - ci.cx; let fy := ln.y0 - ci.cy
      let aq := dx * dx + dy * dy; let bq := fx * dx + fy * dy
      let cq := fx * fx + fy * fy - ci.r * ci.r
      (if bq * bq < aq * cq then true
       else if cq < 0 && aq + 2 * bq + cq < 0 then true
       else if (cq ≤ 0 && 0 ≤ aq + 2 * bq + cq) || (0 ≤ cq && aq + 2 * bq + cq ≤ 0) ||
               (0 < cq && 0 < aq + 2 * bq + cq && bq < 0 && -bq < aq) then false
       else true) = true) :
    False := by
  obtain ⟨t, ht0, ht1, hpx, hpy⟩ := hOnLn
  let dx := ln.x1 - ln.x0; let dy := ln.y1 - ln.y0
  let fx := ln.x0 - ci.cx; let fy := ln.y0 - ci.cy
  let aq := dx * dx + dy * dy; let bq := fx * dx + fy * dy
  let cq := fx * fx + fy * fy - ci.r * ci.r
  have haqPos : 0 < aq := by
    dsimp only [aq, dx, dy]
    rcases hLnN with h | h
    · have h1 : 0 < (ln.x1 - ln.x0) * (ln.x1 - ln.x0) := by
        by_cases hp : 0 < ln.x1 - ln.x0
        · exact Int.mul_pos hp hp
        · have hn : 0 < -(ln.x1 - ln.x0) := by omega
          have := Int.mul_pos hn hn; grind
      have h2 : 0 ≤ (ln.y1 - ln.y0) * (ln.y1 - ln.y0) := by
        by_cases hp : 0 ≤ ln.y1 - ln.y0
        · exact Int.mul_nonneg hp hp
        · have := Int.mul_nonneg (by omega : 0 ≤ -(ln.y1 - ln.y0))
            (by omega : 0 ≤ -(ln.y1 - ln.y0)); grind
      omega
    · have h1 : 0 ≤ (ln.x1 - ln.x0) * (ln.x1 - ln.x0) := by
        by_cases hp : 0 ≤ ln.x1 - ln.x0
        · exact Int.mul_nonneg hp hp
        · have := Int.mul_nonneg (by omega : 0 ≤ -(ln.x1 - ln.x0))
            (by omega : 0 ≤ -(ln.x1 - ln.x0)); grind
      have h2 : 0 < (ln.y1 - ln.y0) * (ln.y1 - ln.y0) := by
        by_cases hp : 0 < ln.y1 - ln.y0
        · exact Int.mul_pos hp hp
        · have hn : 0 < -(ln.y1 - ln.y0) := by omega
          have := Int.mul_pos hn hn; grind
      omega
  have hQuad : vcgI aq * (t * t) + (2 : CReal) * vcgI bq * t + vcgI cq = 0 := by
    dsimp only [aq, bq, cq, dx, dy, fx, fy]
    simp only [vcgI_add, vcgI_sub, vcgI_mul]; simp only [vcgI] at hpx hpy hOnCi ⊢; grind
  have haqR : (0 : CReal) < vcgI aq := (vcgI_lt_iff 0 aq).mpr haqPos
  by_cases hDisc : bq * bq < aq * cq
  · have hD : (0 : CReal) < vcgI aq * vcgI cq - vcgI bq * vcgI bq := by
      have := (vcgI_lt_iff _ _).mpr hDisc; simp only [vcgI_mul] at this; grind
    have hSq := vcg_sq_nonneg (vcgI aq * t + vcgI bq)
    have hEq : vcgI aq * (vcgI aq * (t * t) + (2 : CReal) * vcgI bq * t + vcgI cq) =
        (vcgI aq * t + vcgI bq) * (vcgI aq * t + vcgI bq) +
        (vcgI aq * vcgI cq - vcgI bq * vcgI bq) := by grind
    rw [hQuad] at hEq; grind
  · dsimp only [aq, bq, cq, dx, dy, fx, fy] at hDisc
    simp only [hDisc, ↓reduceIte] at hOk
    by_cases hNeg2 : (cq < 0 && aq + 2 * bq + cq < 0) = true
    · have h0 : vcgI cq < 0 := (vcgI_lt_iff _ _).mpr (by simp at hNeg2; exact hNeg2.1)
      have h1 : vcgI aq + (2 : CReal) * vcgI bq + vcgI cq < 0 := by
        have := (vcgI_lt_iff _ 0).mpr (by simp at hNeg2; exact hNeg2.2)
        have h2 : vcgI 2 = (2 : CReal) := rfl
        simp only [vcgI_add, vcgI_mul, h2] at this; exact this
      have hConv : vcgI aq * (t * t) + (2 : CReal) * vcgI bq * t + vcgI cq =
          (1 - t) * vcgI cq + t * (vcgI aq + (2 : CReal) * vcgI bq + vcgI cq) -
          vcgI aq * (t * (1 - t)) := by grind
      have hNN := vcg_mul_nonneg haqR.1 (vcg_mul_nonneg ht0 (by grind : (0 : CReal) ≤ 1 - t))
      by_cases htZ : t = 0
      · subst htZ; grind
      · have htp : (0 : CReal) < t := ⟨ht0, fun h => htZ h.symm⟩
        have t1 := vcg_mul_nonneg (by grind : (0 : CReal) ≤ 1 - t)
          (by grind : (0 : CReal) ≤ -vcgI cq)
        have t2 := vcg_mul_pos htp
          (by grind : (0 : CReal) < -(vcgI aq + (2 : CReal) * vcgI bq + vcgI cq))
        grind
    · dsimp only [aq, bq, cq, dx, dy, fx, fy] at hNeg2
      simp only [hNeg2, Bool.false_eq_true, ↓reduceIte] at hOk
      have hNoHit : ¬ ((cq ≤ 0 ∧ 0 ≤ aq + 2 * bq + cq) ∨
          (0 ≤ cq ∧ aq + 2 * bq + cq ≤ 0) ∨
          (0 < cq ∧ 0 < aq + 2 * bq + cq ∧ bq < 0 ∧ -bq < aq)) := by
        intro h; split at hOk
        · cases hOk
        · rename_i hN; apply hN
          dsimp only [aq, bq, cq, dx, dy, fx, fy] at h
          simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
          omega
      have hcPos : 0 < cq := by
        apply Classical.byContradiction; intro hle
        by_cases h1 : 0 ≤ aq + 2 * bq + cq
        · exact hNoHit (Or.inl ⟨by omega, h1⟩)
        · have hc1 : cq < 0 := by omega
          have hc2 : aq + 2 * bq + cq < 0 := by omega
          dsimp only [aq, bq, cq, dx, dy, fx, fy] at hc1 hc2
          exact hNeg2 (by simp [hc1, hc2])
      have hf1Pos : 0 < aq + 2 * bq + cq := by
        apply Classical.byContradiction; intro hle
        exact hNoHit (Or.inr (Or.inl ⟨by omega, by omega⟩))
      have hOut : 0 ≤ bq ∨ aq ≤ -bq := by
        apply Classical.byContradiction; intro h
        exact hNoHit (Or.inr (Or.inr ⟨hcPos, hf1Pos, by omega, by omega⟩))
      rcases hOut with hbp | hbn
      · have h1 := vcg_mul_nonneg haqR.1 (vcg_sq_nonneg t)
        have h2 := vcg_mul_nonneg (vcg_mul_nonneg (by grind : (0 : CReal) ≤ 2)
          ((vcgI_le_iff 0 bq).mpr hbp)) ht0
        have h3 : (0 : CReal) < vcgI cq := (vcgI_lt_iff 0 cq).mpr hcPos
        clear hNoHit hpx hpy; grind
      · let s := 1 - t
        have hs0 : (0 : CReal) ≤ s := by dsimp only [s]; grind
        have hRe : vcgI aq * (t * t) + (2 : CReal) * vcgI bq * t + vcgI cq =
            vcgI aq * (s * s) + (2 : CReal) * (-(vcgI aq + vcgI bq)) * s +
            (vcgI aq + (2 : CReal) * vcgI bq + vcgI cq) := by
          dsimp only [s]; clear hNoHit hpx hpy; grind
        have h1 := vcg_mul_nonneg haqR.1 (vcg_sq_nonneg s)
        have hNegB : (0 : CReal) ≤ -(vcgI aq + vcgI bq) := by
          have h := (vcgI_le_iff (aq + bq) 0).mpr (by omega)
          rw [vcgI_add] at h
          have h0 : vcgI 0 = (0 : CReal) := rfl; rw [h0] at h
          have h1 := CReal.add_le_add_right (-(vcgI aq + vcgI bq)) h
          rwa [CReal.add_neg_cancel, CReal.zero_add] at h1
        have h2 := vcg_mul_nonneg (vcg_mul_nonneg (by grind : (0 : CReal) ≤ 2) hNegB) hs0
        have h3 : (0 : CReal) < vcgI aq + (2 : CReal) * vcgI bq + vcgI cq := by
          have := (vcgI_lt_iff 0 _).mpr hf1Pos
          have h2c : vcgI 2 = (2 : CReal) := rfl
          simp only [vcgI_add, vcgI_mul, h2c] at this; exact this
        have h12 : (0 : CReal) ≤
            vcgI aq * (s * s) + (2 : CReal) * (-(vcgI aq + vcgI bq)) * s := by
          have := CReal.add_le_add_right ((2 : CReal) * (-(vcgI aq + vcgI bq)) * s) h1
          rw [CReal.zero_add] at this; exact CReal.le_trans h2 this
        have hSumP : (0 : CReal) <
            vcgI aq * (s * s) + (2 : CReal) * (-(vcgI aq + vcgI bq)) * s +
            (vcgI aq + (2 : CReal) * vcgI bq + vcgI cq) := by
          have hle := CReal.add_le_add_right (vcgI aq + (2 : CReal) * vcgI bq + vcgI cq) h12
          rw [CReal.zero_add] at hle
          exact ⟨CReal.le_trans h3.1 hle, fun heq => h3.2 (CReal.le_antisymm h3.1 (heq ▸ hle))⟩
        rw [← hRe] at hSumP; exact hSumP.2 hQuad.symm

/-- Exact `CReal²` disjointness of non-adjacent segment pairs accepted by `vkCad3dSeg2dPairOk`. -/
public theorem vkCad3d_seg2d_pair_ok_disjoint {a b : VkCad3dSeg2DModel} {two : Bool}
    (haN : a.kind = vkCad3dSegLine → (a.x0 ≠ a.x1 ∨ a.y0 ≠ a.y1))
    (hbN : b.kind = vkCad3dSegLine → (b.x0 ≠ b.x1 ∨ b.y0 ≠ b.y1))
    (haR : a.kind ≠ vkCad3dSegLine → 0 < a.r)
    (hbR : b.kind ≠ vkCad3dSegLine → 0 < b.r)
    (hOk : vkCad3dSeg2dPairOk a b false two = true) :
    ∀ p : CReal × CReal, ¬ (vkCad3dSeg2dSet2 a p ∧ vkCad3dSeg2dSet2 b p) := by
  intro p ⟨hA, hB⟩
  unfold vkCad3dSeg2dPairOk at hOk
  unfold vkCad3dSeg2dSet2 at hA hB
  by_cases hLa : a.kind = vkCad3dSegLine
  · by_cases hLb : b.kind = vkCad3dSegLine
    · simp only [hLa, hLb, beq_self_eq_true, Bool.and_self, ↓reduceIte] at hOk hA hB
      obtain ⟨t, ht0, ht1, hpxA, hpyA⟩ := hA
      obtain ⟨u, hu0, hu1, hpxB, hpyB⟩ := hB
      let adx := a.x1 - a.x0; let ady := a.y1 - a.y0
      let bdx := b.x1 - b.x0; let bdy := b.y1 - b.y0
      let o1 := adx * (b.y0 - a.y0) - ady * (b.x0 - a.x0)
      let o2 := adx * (b.y1 - a.y0) - ady * (b.x1 - a.x0)
      let o3 := bdx * (a.y0 - b.y0) - bdy * (a.x0 - b.x0)
      let o4 := bdx * (a.y1 - b.y0) - bdy * (a.x1 - b.x0)
      have hComb1 : (1 - u) * vcgI o1 + u * vcgI o2 = 0 := by
        dsimp only [o1, o2, adx, ady]
        simp only [vcgI_sub, vcgI_mul]; simp only [vcgI] at hpxA hpyA hpxB hpyB ⊢; grind
      have hComb2 : (1 - t) * vcgI o3 + t * vcgI o4 = 0 := by
        dsimp only [o3, o4, bdx, bdy]
        simp only [vcgI_sub, vcgI_mul]; simp only [vcgI] at hpxA hpyA hpxB hpyB ⊢; grind
      have hBoxA : vcgI (min a.x0 a.x1) ≤ p.1 ∧ p.1 ≤ vcgI (max a.x0 a.x1) ∧
          vcgI (min a.y0 a.y1) ≤ p.2 ∧ p.2 ≤ vcgI (max a.y0 a.y1) := by
        have h1 : ∀ z0 z1 : Int, vcgI (min z0 z1) ≤ vcgI z0 + t * (vcgI z1 - vcgI z0) ∧
            vcgI z0 + t * (vcgI z1 - vcgI z0) ≤ vcgI (max z0 z1) := fun z0 z1 => by
          by_cases hle : z0 ≤ z1
          · rw [Int.min_eq_left hle, Int.max_eq_right hle]
            have h := (vcgI_le_iff z0 z1).mpr hle
            have a1 := vcg_mul_nonneg ht0 (by grind : (0 : CReal) ≤ vcgI z1 - vcgI z0)
            have a2 := vcg_mul_nonneg (by grind : (0 : CReal) ≤ 1 - t)
              (by grind : (0 : CReal) ≤ vcgI z1 - vcgI z0)
            exact ⟨by grind, by grind⟩
          · rw [Int.min_eq_right (by omega), Int.max_eq_left (by omega)]
            have h := (vcgI_le_iff z1 z0).mpr (by omega)
            have a1 := vcg_mul_nonneg ht0 (by grind : (0 : CReal) ≤ vcgI z0 - vcgI z1)
            have a2 := vcg_mul_nonneg (by grind : (0 : CReal) ≤ 1 - t)
              (by grind : (0 : CReal) ≤ vcgI z0 - vcgI z1)
            exact ⟨by grind, by grind⟩
        rw [hpxA, hpyA]; exact ⟨(h1 _ _).1, (h1 _ _).2, (h1 _ _).1, (h1 _ _).2⟩
      have hBoxB : vcgI (min b.x0 b.x1) ≤ p.1 ∧ p.1 ≤ vcgI (max b.x0 b.x1) ∧
          vcgI (min b.y0 b.y1) ≤ p.2 ∧ p.2 ≤ vcgI (max b.y0 b.y1) := by
        have h1 : ∀ z0 z1 : Int, vcgI (min z0 z1) ≤ vcgI z0 + u * (vcgI z1 - vcgI z0) ∧
            vcgI z0 + u * (vcgI z1 - vcgI z0) ≤ vcgI (max z0 z1) := fun z0 z1 => by
          by_cases hle : z0 ≤ z1
          · rw [Int.min_eq_left hle, Int.max_eq_right hle]
            have h := (vcgI_le_iff z0 z1).mpr hle
            have a1 := vcg_mul_nonneg hu0 (by grind : (0 : CReal) ≤ vcgI z1 - vcgI z0)
            have a2 := vcg_mul_nonneg (by grind : (0 : CReal) ≤ 1 - u)
              (by grind : (0 : CReal) ≤ vcgI z1 - vcgI z0)
            exact ⟨by grind, by grind⟩
          · rw [Int.min_eq_right (by omega), Int.max_eq_left (by omega)]
            have h := (vcgI_le_iff z1 z0).mpr (by omega)
            have a1 := vcg_mul_nonneg hu0 (by grind : (0 : CReal) ≤ vcgI z0 - vcgI z1)
            have a2 := vcg_mul_nonneg (by grind : (0 : CReal) ≤ 1 - u)
              (by grind : (0 : CReal) ≤ vcgI z0 - vcgI z1)
            exact ⟨by grind, by grind⟩
        rw [hpxB, hpyB]; exact ⟨(h1 _ _).1, (h1 _ _).2, (h1 _ _).1, (h1 _ _).2⟩
      by_cases hStr : (((o1 < 0 && o2 > 0) || (o1 > 0 && o2 < 0)) &&
          ((o3 < 0 && o4 > 0) || (o3 > 0 && o4 < 0))) = true
      · dsimp only [o1, o2, o3, o4, adx, ady, bdx, bdy] at hStr
        simp only [hStr, ↓reduceIte] at hOk; cases hOk
      · dsimp only [o1, o2, o3, o4, adx, ady, bdx, bdy] at hStr
        simp only [hStr, Bool.false_eq_true, ↓reduceIte] at hOk
        by_cases hCol : (o1 == 0 && o2 == 0) = true
        · dsimp only [o1, o2, adx, ady] at hCol
          simp only [hCol, ↓reduceIte, Bool.not_eq_true',
            decide_eq_false_iff_not] at hOk
          have h1 : min b.x0 b.x1 ≤ max a.x0 a.x1 :=
            (vcgI_le_iff _ _).mp (CReal.le_trans hBoxB.1 hBoxA.2.1)
          have h2 : min a.x0 a.x1 ≤ max b.x0 b.x1 :=
            (vcgI_le_iff _ _).mp (CReal.le_trans hBoxA.1 hBoxB.2.1)
          have h3 : min b.y0 b.y1 ≤ max a.y0 a.y1 :=
            (vcgI_le_iff _ _).mp (CReal.le_trans hBoxB.2.2.1 hBoxA.2.2.2)
          have h4 : min a.y0 a.y1 ≤ max b.y0 b.y1 :=
            (vcgI_le_iff _ _).mp (CReal.le_trans hBoxA.2.2.1 hBoxB.2.2.2)
          exact hOk ⟨h1, h2, h3, h4⟩
        · dsimp only [o1, o2, adx, ady] at hCol
          simp only [hCol, Bool.false_eq_true, ↓reduceIte] at hOk
          have hEndFalse : ¬ (
              (o1 = 0 ∧ min a.x0 a.x1 ≤ b.x0 ∧ b.x0 ≤ max a.x0 a.x1 ∧
                min a.y0 a.y1 ≤ b.y0 ∧ b.y0 ≤ max a.y0 a.y1) ∨
              (o2 = 0 ∧ min a.x0 a.x1 ≤ b.x1 ∧ b.x1 ≤ max a.x0 a.x1 ∧
                min a.y0 a.y1 ≤ b.y1 ∧ b.y1 ≤ max a.y0 a.y1) ∨
              (o3 = 0 ∧ min b.x0 b.x1 ≤ a.x0 ∧ a.x0 ≤ max b.x0 b.x1 ∧
                min b.y0 b.y1 ≤ a.y0 ∧ a.y0 ≤ max b.y0 b.y1) ∨
              (o4 = 0 ∧ min b.x0 b.x1 ≤ a.x1 ∧ a.x1 ≤ max b.x0 b.x1 ∧
                min b.y0 b.y1 ≤ a.y1 ∧ a.y1 ≤ max b.y0 b.y1)) := by
            intro hor; split at hOk
            · cases hOk
            · rename_i hNo; apply hNo
              dsimp only [o1, o2, o3, o4, adx, ady, bdx, bdy] at hor
              rcases hor with ⟨h1, h2, h3, h4, h5⟩ | ⟨h1, h2, h3, h4, h5⟩ |
                  ⟨h1, h2, h3, h4, h5⟩ | ⟨h1, h2, h3, h4, h5⟩ <;>
                simp [h1, h2, h3, h4, h5]
          have hNotCol12 : ¬ (o1 = 0 ∧ o2 = 0) := fun ⟨h1, h2⟩ => by
            dsimp only [o1, o2, adx, ady] at h1 h2; exact hCol (by simp [h1, h2])
          have hNotCol34 : ¬ (o3 = 0 ∧ o4 = 0) := by
            rintro ⟨h3, h4⟩
            have hCross : bdx * ady - bdy * adx = 0 := by dsimp only [o3, o4, adx, ady] at *; grind
            have hbdNe : bdx ≠ 0 ∨ bdy ≠ 0 := by
              rcases hbN hLb with h | h <;> (dsimp only [bdx, bdy]; omega)
            have h12 : o1 = 0 ∧ o2 = 0 := by
              rcases hbdNe with hx | hy
              · have h1 : bdx * o1 = 0 := by dsimp only [o1, o3, adx, ady, bdx, bdy] at *; grind
                have h2 : bdx * o2 = 0 := by dsimp only [o2, o3, adx, ady, bdx, bdy] at *; grind
                exact ⟨(Int.mul_eq_zero.mp h1).resolve_left hx,
                  (Int.mul_eq_zero.mp h2).resolve_left hx⟩
              · have h1 : bdy * o1 = 0 := by dsimp only [o1, o3, adx, ady, bdx, bdy] at *; grind
                have h2 : bdy * o2 = 0 := by dsimp only [o2, o3, adx, ady, bdx, bdy] at *; grind
                exact ⟨(Int.mul_eq_zero.mp h1).resolve_left hy,
                  (Int.mul_eq_zero.mp h2).resolve_left hy⟩
            exact hNotCol12 h12
          have hPairCont : ∀ (w1 w2 : Int) (s : CReal), (0 : CReal) ≤ s → s ≤ (1 : CReal) →
              (1 - s) * vcgI w1 + s * vcgI w2 = 0 → ¬ (w1 = 0 ∧ w2 = 0) →
              ¬ ((w1 < 0 ∧ w2 > 0) ∨ (w1 > 0 ∧ w2 < 0)) →
              (w1 = 0 ∧ s = 0) ∨ (w2 = 0 ∧ s = 1) := by
            intro w1 w2 s hs0 hs1 hEq hNZ hNotOpp
            by_cases h1 : w1 = 0
            · have h2 : w2 ≠ 0 := fun h => hNZ ⟨h1, h⟩
              rw [h1] at hEq; have h0 : vcgI 0 = (0 : CReal) := rfl
              rw [h0] at hEq
              have hNeR : vcgI w2 ≠ 0 := fun hz =>
                h2 ((vcgI_le_iff w2 0).mp (hz ▸ CReal.le_refl _) |> fun a =>
                  (vcgI_le_iff 0 w2).mp (hz.symm ▸ CReal.le_refl _) |> fun b => by omega)
              have hsEq : s * vcgI w2 = 0 := by grind
              exact Or.inl ⟨h1, (CReal.mul_eq_zero_iff.mp hsEq).resolve_right hNeR⟩
            · by_cases h2 : w2 = 0
              · rw [h2] at hEq; have h0 : vcgI 0 = (0 : CReal) := rfl; rw [h0] at hEq
                have hNeR : vcgI w1 ≠ 0 := fun hz =>
                  h1 ((vcgI_le_iff w1 0).mp (hz ▸ CReal.le_refl _) |> fun a =>
                    (vcgI_le_iff 0 w1).mp (hz.symm ▸ CReal.le_refl _) |> fun b => by omega)
                have hsEq : (1 - s) * vcgI w1 = 0 := by grind
                have := (CReal.mul_eq_zero_iff.mp hsEq).resolve_right hNeR
                exact Or.inr ⟨h2, by grind⟩
              · by_cases hp1 : 0 < w1
                · have hp2 : 0 < w2 := by omega
                  have hr1 : (0 : CReal) < vcgI w1 := (vcgI_lt_iff 0 w1).mpr hp1
                  have hr2 : (0 : CReal) < vcgI w2 := (vcgI_lt_iff 0 w2).mpr hp2
                  by_cases hsZ : s = 0
                  · subst hsZ; grind
                  · have hsp : (0 : CReal) < s := ⟨hs0, fun h => hsZ h.symm⟩
                    have t1 := vcg_mul_nonneg (by grind : (0 : CReal) ≤ 1 - s) hr1.1
                    have t2 := vcg_mul_pos hsp hr2
                    have hSumPos : (0 : CReal) < (1 - s) * vcgI w1 + s * vcgI w2 := by
                      have hle := CReal.add_le_add_right (s * vcgI w2) t1
                      rw [CReal.zero_add] at hle
                      exact ⟨CReal.le_trans t2.1 hle, fun heq =>
                        t2.2 (CReal.le_antisymm t2.1 (heq ▸ hle))⟩
                    exact False.elim (hSumPos.2 hEq.symm)
                · have hn1 : w1 < 0 := by omega
                  have hn2 : w2 < 0 := by omega
                  have hr1 : (0 : CReal) < -vcgI w1 := by
                    have h := (vcgI_lt_iff w1 0).mpr hn1
                    have h0 : vcgI 0 = (0 : CReal) := rfl; rw [h0] at h
                    have := CReal.add_le_add_right (-vcgI w1) h.1
                    rw [CReal.add_neg_cancel, CReal.zero_add] at this
                    exact ⟨this, fun heq => h.2 (by
                      have := congrArg (· + vcgI w1) heq
                      rwa [CReal.zero_add, CReal.neg_add_cancel] at this)⟩
                  have hr2 : (0 : CReal) < -vcgI w2 := by
                    have h := (vcgI_lt_iff w2 0).mpr hn2
                    have h0 : vcgI 0 = (0 : CReal) := rfl; rw [h0] at h
                    have := CReal.add_le_add_right (-vcgI w2) h.1
                    rw [CReal.add_neg_cancel, CReal.zero_add] at this
                    exact ⟨this, fun heq => h.2 (by
                      have := congrArg (· + vcgI w2) heq
                      rwa [CReal.zero_add, CReal.neg_add_cancel] at this)⟩
                  by_cases hsZ : s = 0
                  · subst hsZ; grind
                  · have hsp : (0 : CReal) < s := ⟨hs0, fun h => hsZ h.symm⟩
                    have t1 := vcg_mul_nonneg (by grind : (0 : CReal) ≤ 1 - s) hr1.1
                    have t2 := vcg_mul_pos hsp hr2
                    have hSumPos : (0 : CReal) < (1 - s) * (-vcgI w1) + s * (-vcgI w2) := by
                      have hle := CReal.add_le_add_right (s * (-vcgI w2)) t1
                      rw [CReal.zero_add] at hle
                      exact ⟨CReal.le_trans t2.1 hle, fun heq =>
                        t2.2 (CReal.le_antisymm t2.1 (heq ▸ hle))⟩
                    have hZ : (1 - s) * (-vcgI w1) + s * (-vcgI w2) = 0 := by
                      rw [vcg_mul_neg, vcg_mul_neg]
                      have : -((1 - s) * vcgI w1 + s * vcgI w2) = 0 := by
                        rw [hEq]
                        exact CReal.add_neg_cancel 0 |> fun h => by rwa [CReal.zero_add] at h
                      clear hSumPos t1 t2 hEndFalse hComb1 hComb2 hBoxA hBoxB hpxA hpyA hpxB hpyB
                        hNotCol12 hNotCol34 hOk hStr hCol hEq; grind
                    exact False.elim (hSumPos.2 hZ.symm)
          have hNotBothOpp : ¬ ((o1 < 0 ∧ o2 > 0) ∨ (o1 > 0 ∧ o2 < 0)) ∨
              ¬ ((o3 < 0 ∧ o4 > 0) ∨ (o3 > 0 ∧ o4 < 0)) := by
            apply Classical.byContradiction; intro h
            have h1 : (o1 < 0 ∧ o2 > 0) ∨ (o1 > 0 ∧ o2 < 0) :=
              Classical.byContradiction (fun hn => h (Or.inl hn))
            have h2 : (o3 < 0 ∧ o4 > 0) ∨ (o3 > 0 ∧ o4 < 0) :=
              Classical.byContradiction (fun hn => h (Or.inr hn))
            dsimp only [o1, o2, o3, o4, adx, ady, bdx, bdy] at h1 h2
            exact hStr (by
              simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq]
              omega)
          rcases hNotBothOpp with hNo12 | hNo34
          · rcases hPairCont o1 o2 u hu0 hu1 hComb1 hNotCol12 hNo12 with ⟨ho1, huZ⟩ | ⟨ho2, hu1'⟩
            · subst huZ; rw [CReal.mul_comm 0, CReal.mul_zero, CReal.add_zero] at hpxB hpyB
              rw [hpxB, hpyB] at hBoxA
              exact hEndFalse (Or.inl ⟨ho1, (vcgI_le_iff _ _).mp hBoxA.1,
                (vcgI_le_iff _ _).mp hBoxA.2.1, (vcgI_le_iff _ _).mp hBoxA.2.2.1,
                (vcgI_le_iff _ _).mp hBoxA.2.2.2⟩)
            · subst hu1'
              have hx : p.1 = vcgI b.x1 := by rw [hpxB]; simp only [vcgI]; grind
              have hy : p.2 = vcgI b.y1 := by rw [hpyB]; simp only [vcgI]; grind
              rw [hx, hy] at hBoxA
              exact hEndFalse (Or.inr (Or.inl ⟨ho2, (vcgI_le_iff _ _).mp hBoxA.1,
                (vcgI_le_iff _ _).mp hBoxA.2.1, (vcgI_le_iff _ _).mp hBoxA.2.2.1,
                (vcgI_le_iff _ _).mp hBoxA.2.2.2⟩))
          · rcases hPairCont o3 o4 t ht0 ht1 hComb2 hNotCol34 hNo34 with ⟨ho3, htZ⟩ | ⟨ho4, ht1'⟩
            · subst htZ; rw [CReal.mul_comm 0, CReal.mul_zero, CReal.add_zero] at hpxA hpyA
              rw [hpxA, hpyA] at hBoxB
              exact hEndFalse (Or.inr (Or.inr (Or.inl ⟨ho3, (vcgI_le_iff _ _).mp hBoxB.1,
                (vcgI_le_iff _ _).mp hBoxB.2.1, (vcgI_le_iff _ _).mp hBoxB.2.2.1,
                (vcgI_le_iff _ _).mp hBoxB.2.2.2⟩)))
            · subst ht1'
              have hx : p.1 = vcgI a.x1 := by rw [hpxA]; simp only [vcgI]; grind
              have hy : p.2 = vcgI a.y1 := by rw [hpyA]; simp only [vcgI]; grind
              rw [hx, hy] at hBoxB
              exact hEndFalse (Or.inr (Or.inr (Or.inr ⟨ho4, (vcgI_le_iff _ _).mp hBoxB.1,
                (vcgI_le_iff _ _).mp hBoxB.2.1, (vcgI_le_iff _ _).mp hBoxB.2.2.1,
                (vcgI_le_iff _ _).mp hBoxB.2.2.2⟩)))
    · -- Line a vs Arc/Circle b
      have hLbB : (b.kind == vkCad3dSegLine) = false := beq_false_of_ne hLb
      simp only [hLa, hLb, hLbB, beq_self_eq_true, Bool.and_false, Bool.true_or,
        Bool.false_eq_true, ↓reduceIte] at hOk hA hB
      exact vcg_line_circle_disjoint (haN hLa) hA hB hOk
  · by_cases hLb : b.kind = vkCad3dSegLine
    · -- Arc/Circle a vs Line b (symmetric to above!)
      have hLaB : (a.kind == vkCad3dSegLine) = false := beq_false_of_ne hLa
      simp only [hLa, hLaB, hLb, beq_self_eq_true, Bool.false_and, Bool.or_true,
        Bool.false_eq_true, ↓reduceIte] at hOk hA hB
      exact vcg_line_circle_disjoint (hbN hLb) hB hA hOk
    · -- Arc/Circle a vs Arc/Circle b
      have hLaB : (a.kind == vkCad3dSegLine) = false := beq_false_of_ne hLa
      have hLbB : (b.kind == vkCad3dSegLine) = false := beq_false_of_ne hLb
      simp only [hLa, hLaB, hLb, hLbB, Bool.and_false, Bool.or_false,
        Bool.false_eq_true, ↓reduceIte] at hOk hA hB
      have hDisj : (b.cx - a.cx) * (b.cx - a.cx) + (b.cy - a.cy) * (b.cy - a.cy) >
          (a.r + b.r) * (a.r + b.r) ∨
          (b.cx - a.cx) * (b.cx - a.cx) + (b.cy - a.cy) * (b.cy - a.cy) <
          (a.r - b.r) * (a.r - b.r) := by
        split at hOk
        · rename_i h; simp at h; exact h
        · cases hOk
      have hCS := vcg_cs2 (p.1 - vcgI a.cx) (p.2 - vcgI a.cy) (p.1 - vcgI b.cx) (p.2 - vcgI b.cy)
      rw [show (p.1 - vcgI a.cx) * (p.1 - vcgI a.cx) + (p.2 - vcgI a.cy) * (p.2 - vcgI a.cy) =
          vcgI a.r * vcgI a.r from hA,
        show (p.1 - vcgI b.cx) * (p.1 - vcgI b.cx) + (p.2 - vcgI b.cy) * (p.2 - vcgI b.cy) =
          vcgI b.r * vcgI b.r from hB] at hCS
      have hDot := vcg_abs_le_of_sq_le
        (vcg_mul_nonneg ((vcgI_le_iff 0 a.r).mpr (by have := haR hLa; omega))
          ((vcgI_le_iff 0 b.r).mpr (by have := hbR hLb; omega)))
        (by have : (vcgI a.r * vcgI a.r) * (vcgI b.r * vcgI b.r) =
              (vcgI a.r * vcgI b.r) * (vcgI a.r * vcgI b.r) := by grind
            exact this ▸ hCS)
      have hD2Eq : (vcgI b.cx - vcgI a.cx) * (vcgI b.cx - vcgI a.cx) +
          (vcgI b.cy - vcgI a.cy) * (vcgI b.cy - vcgI a.cy) =
          vcgI a.r * vcgI a.r + vcgI b.r * vcgI b.r -
          (2 : CReal) * ((p.1 - vcgI a.cx) * (p.1 - vcgI b.cx) +
            (p.2 - vcgI a.cy) * (p.2 - vcgI b.cy)) := by grind
      rcases hDisj with hGt | hLt
      · have hR := (vcgI_lt_iff _ _).mpr hGt
        simp only [vcgI_add, vcgI_sub, vcgI_mul] at hR; grind
      · have hR := (vcgI_lt_iff _ _).mpr hLt
        simp only [vcgI_add, vcgI_sub, vcgI_mul] at hR; grind

/-- **Gap-4a 2D Loop Simplicity Exact `CReal²` Soundness**:
every multi-loop configuration accepted by `VkCad3dLoops2DSimple` has:
1. Closed, non-degenerate loops with exact outer/hole classification, and
2. Exact `CReal²` pairwise disjointness between EVERY pair of non-adjacent segments (both within
   the same loop and across distinct loops)! -/
public theorem vkCad3d_check_2d_loop_simple_sound
    {loops : List VkCad3dLoop2DModel} {segs : List VkCad3dSeg2DModel} {reqPosArea : Nat}
    (hSimp : VkCad3dLoops2DSimple loops segs reqPosArea) :
    (∀ (l : Nat) (hl : l < loops.length),
      let lp := loops[l]'hl
      1 ≤ lp.segCount ∧ lp.segStart + lp.segCount ≤ segs.length ∧
      ∀ k, k < lp.segCount →
        let s := segs.getD (lp.segStart + k) default
        (s.kind = vkCad3dSegCircle → lp.segCount = 1 ∧ 0 < s.r ∧ s.x0 = s.x1 ∧ s.y0 = s.y1) ∧
        (s.kind ≠ vkCad3dSegCircle →
          2 ≤ lp.segCount ∧ (s.x0 ≠ s.x1 ∨ s.y0 ≠ s.y1) ∧
          let nk := if k + 1 = lp.segCount then 0 else k + 1
          s.x1 = (segs.getD (lp.segStart + nk) default).x0 ∧
          s.y1 = (segs.getD (lp.segStart + nk) default).y0)) ∧
    ∀ (i j : Nat) (hi : i < segs.length) (hj : j < segs.length), i < j →
      let sa := segs[i]'hi; let sb := segs[j]'hj
      let lp := loops.getD sa.loopId default
      let adj := sa.loopId = sb.loopId ∧ 2 ≤ lp.segCount ∧
        (i - lp.segStart + 1 = j - lp.segStart ∨
         (i = lp.segStart ∧ j - lp.segStart + 1 = lp.segCount))
      ¬ adj → ∀ p : CReal × CReal, ¬ (vkCad3dSeg2dSet2 sa p ∧ vkCad3dSeg2dSet2 sb p) := by
  have hSegProp : ∀ (idx : Nat) (hidx : idx < segs.length),
      ∃ (l : Nat) (hl : l < loops.length) (k : Nat),
        k < (loops[l]'hl).segCount ∧ idx = (loops[l]'hl).segStart + k := by
    have hLoopSum := hSimp.2.2.2.2.2.1
    have hLoopP := hSimp.2.2.2.2.2.2.1
    have hTake : ∀ n (hn : n ≤ loops.length) (idx : Nat),
        idx < (loops.take n).foldl (fun a x => a + x.segCount) 0 →
        ∃ (l : Nat) (hl : l < loops.length) (k : Nat),
          k < (loops[l]'hl).segCount ∧ idx = (loops[l]'hl).segStart + k := by
      intro n; induction n with
      | zero => intro _ _ hlt; simp at hlt
      | succ m ih =>
          intro hm idx hlt
          have hSplit : loops.take (m + 1) = loops.take m ++ [loops[m]'(by omega)] :=
            List.take_add_one (l := loops) (i := m) ▸ by
              rw [List.getElem?_eq_getElem (by omega)]; rfl
          rw [hSplit, List.foldl_append, List.foldl_cons, List.foldl_nil] at hlt
          by_cases hltm : idx < (loops.take m).foldl (fun a x => a + x.segCount) 0
          · exact ih (by omega) idx hltm
          · have hmP := hLoopP m (by omega)
            refine ⟨m, by omega, idx - (loops.take m).foldl (fun a x => a + x.segCount) 0,
              by omega, ?_⟩
            rw [hmP.1]; omega
    intro idx hidx
    exact hTake loops.length (Nat.le_refl _) idx (by rwa [List.take_length, hLoopSum])
  refine ⟨fun l hl => ?_, fun i j hi hj hij hNotAdj p => ?_⟩
  · have hL := hSimp.2.2.2.2.2.2.1 l hl
    refine ⟨hL.2.1, hL.2.2.1, fun k hk => ?_⟩
    have hS := hL.2.2.2.2.2.1 k hk
    exact ⟨fun hc => let h := hS.2.2.2.2.2.2.2.2.2.1 hc; ⟨h.1, h.2.1, h.2.2.2.1, h.2.2.2.2.1⟩,
      fun hnc => let h := hS.2.2.2.2.2.2.2.2.2.2 hnc; ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1⟩⟩
  · have hPair := hSimp.2.2.2.2.2.2.2.1 i j hi hj hij
    dsimp only at hPair
    have hAdjF : decide ((segs[i]'hi).loopId = (segs[j]'hj).loopId ∧
        2 ≤ (loops.getD (segs[i]'hi).loopId default).segCount ∧
        (i - (loops.getD (segs[i]'hi).loopId default).segStart + 1 =
          j - (loops.getD (segs[i]'hi).loopId default).segStart ∨
         (i = (loops.getD (segs[i]'hi).loopId default).segStart ∧
          j - (loops.getD (segs[i]'hi).loopId default).segStart + 1 =
          (loops.getD (segs[i]'hi).loopId default).segCount))) = false :=
      decide_eq_false hNotAdj
    rw [hAdjF] at hPair
    have hNondegen : ∀ (idx : Nat) (hidx : idx < segs.length),
        ((segs[idx]'hidx).kind = vkCad3dSegLine →
          (segs[idx]'hidx).x0 ≠ (segs[idx]'hidx).x1 ∨
          (segs[idx]'hidx).y0 ≠ (segs[idx]'hidx).y1) ∧
        ((segs[idx]'hidx).kind ≠ vkCad3dSegLine → 0 < (segs[idx]'hidx).r) := by
      intro idx hidx
      obtain ⟨l, hl, k, hk, hEq⟩ := hSegProp idx hidx
      have hS := (hSimp.2.2.2.2.2.2.1 l hl).2.2.2.2.2.1 k hk
      have hGet : segs.getD ((loops[l]'hl).segStart + k) default = segs[idx]'hidx := by
        rw [← hEq, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hidx]; rfl
      rw [hGet] at hS
      refine ⟨fun hLn => (hS.2.2.2.2.2.2.2.2.2.2 (by rw [hLn]; decide)).2.1, fun hNL => ?_⟩
      by_cases hCi : (segs[idx]'hidx).kind = vkCad3dSegCircle
      · exact (hS.2.2.2.2.2.2.2.2.2.1 hCi).2.1
      · have hArc : (segs[idx]'hidx).kind = vkCad3dSegArc := by
          have hK := hS.2.1; unfold vkCad3dSegLine vkCad3dSegArc vkCad3dSegCircle at *; omega
        exact ((hS.2.2.2.2.2.2.2.2.2.2 hCi).2.2.2.2 hArc).1
    exact vkCad3d_seg2d_pair_ok_disjoint (hNondegen i hi).1 (hNondegen j hj).1
      (hNondegen i hi).2 (hNondegen j hj).2 hPair p

/-! ## 4. 100% `#assert_std3` Guard on Every Public Declaration -/

#assert_std3 vkCad3d_check_convex_containment_sound
#assert_std3 vkCad3d_pbt_push_i64_exact
#assert_std3 vkCad3d_promote_nodes_eval_exact
#assert_std3 vkCad3d_seg2d_pair_ok_disjoint
#assert_std3 vkCad3d_check_2d_loop_simple_sound

end LeanQbe.T.Examples.BRep.Proofs
