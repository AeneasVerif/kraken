/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Flint.Ref.Real
public import LeanQbe.T.Examples.BRep.Ref.Set3
public import LeanQbe.T.Examples.BRep.Ref.AnalyticTotal
public import LeanQbe.T.Examples.BRep.Ref.VKernelAnalyticBool
public import LeanQbe.T.Examples.BRep.Ref.VKernelCad3D
public import LeanQbe.T.Examples.BRep.Proofs.VKernelCad3DAutonomousCurvedMath
import LeanQbe.T.Examples.BRep.Proofs.VKernelCad3DCoreMath
import LeanQbe.T.Examples.BRep.Proofs.VKernelCad3DAutonomousCoreMath
import LeanQbe.T.Examples.BRep.Proofs.VKernelCad3DAutonomousDelineabilityMath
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
# Infinite Parametric Capped Vertical Cylinder Family for Autonomous 3D Collins CAD
  (`BRep/Proofs/VKernelCad3DAutonomousCylMath.lean`)

Zero-Mathlib (`<= std3`, `0 sorry`, `0` ISA imports, `100% #assert_std3`):
Proves UNCONDITIONALLY in `CReal³` that for ALL integer cap heights
`-100 ≤ zA0 < zA1 ≤ 100` and `-100 ≤ zB0 < zB1 ≤ 100`, the genuinely curved capped vertical
circular cylinders `Cyl(5, [zA0, zA1])` vs `Cyl(3, [zB0, zB1])` satisfy
`VkCad3dAutoCurvedPairValid`, yielding full autonomous `SetEq3` + `AtotalCadWf` + 2-chain flux
conservation across ALL Boolean operations `op ∈ {0, 1, 2}` (`UNION`, `INTER`, `DIFF`) with
ZERO caller-supplied fibers or z-root tables!
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.BRep.Proofs

open LeanQbe.T.Examples.Flint.Ref
open LeanQbe.T.Examples.Flint.Proofs
open LeanQbe.T.Examples.BRep.Ref

/-! ## 0. Local `CReal` Ordered-Field Plumbing -/

private noncomputable def vkAutoCylPow (x : CReal) : Nat → CReal
  | 0 => (1 : CReal)
  | n + 1 => x * vkAutoCylPow x n

private noncomputable def vkAutoCylZPow (x : CReal) : Int → CReal
  | .ofNat n => vkAutoCylPow x n
  | .negSucc n => (vkAutoCylPow x (n + 1))⁻¹

private theorem vcyl_lt_iff {a b : CReal} : a < b ↔ a ≤ b ∧ ¬ b ≤ a :=
  ⟨fun ⟨h1, h2⟩ => ⟨h1, fun hba => h2 (CReal.le_antisymm h1 hba)⟩,
   fun ⟨h1, h2⟩ => ⟨h1, fun heq => h2 (heq ▸ CReal.le_refl _)⟩⟩

private theorem vcyl_inv_one : (1 : CReal)⁻¹ = (1 : CReal) := by
  have h := CReal.mul_inv_cancel (x := (1 : CReal)) CReal.one_ne_zero
  rwa [CReal.one_mul] at h

private theorem vcyl_inv_inv (a : CReal) : (a⁻¹)⁻¹ = a := by
  by_cases ha : a = 0
  · subst ha; rw [CReal.inv_zero, CReal.inv_zero]
  · have hne : a⁻¹ ≠ 0 := fun h0 => by
      have h1 := CReal.mul_inv_cancel ha; rw [h0, CReal.mul_zero] at h1
      exact CReal.one_ne_zero h1.symm
    have h2 := congrArg (a * ·) (CReal.mul_inv_cancel hne)
    rw [← CReal.mul_assoc, CReal.mul_inv_cancel ha, CReal.one_mul, CReal.mul_one] at h2
    exact h2

private theorem vcyl_zpow_neg (a : CReal) (n : Int) :
    vkAutoCylZPow a (-n) = (vkAutoCylZPow a n)⁻¹ := by
  cases n with
  | ofNat k => cases k with | zero => exact vcyl_inv_one.symm | succ _ => rfl
  | negSucc j => exact (vcyl_inv_inv (vkAutoCylPow a (j + 1))).symm

private noncomputable local instance : Pow CReal Nat := ⟨vkAutoCylPow⟩
private noncomputable local instance : Pow CReal Int := ⟨vkAutoCylZPow⟩

private noncomputable local instance : Lean.Grind.Field CReal where
  nsmul := ⟨fun (n : Nat) (a : CReal) => (n : CReal) * a⟩
  zsmul := ⟨fun (i : Int) (a : CReal) => (i : CReal) * a⟩
  add_assoc := CReal.add_assoc; add_comm := CReal.add_comm; add_zero := CReal.add_zero
  neg_add_cancel := CReal.neg_add_cancel; sub_eq_add_neg := CReal.sub_eq_add_neg
  mul_assoc := CReal.mul_assoc; mul_comm := CReal.mul_comm; mul_one := CReal.mul_one
  one_mul := CReal.one_mul; left_distrib := CReal.mul_add; right_distrib := CReal.add_mul
  zero_mul := CReal.zero_mul; mul_zero := CReal.mul_zero; pow_zero _ := rfl
  pow_succ a n := CReal.mul_comm a (vkAutoCylPow a n)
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
  zpow_succ a n := by rw [← Int.natCast_add_one]; exact CReal.mul_comm a (vkAutoCylPow a n)
  zpow_neg := vcyl_zpow_neg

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

private local instance : Std.LawfulOrderLT CReal where lt_iff _ _ := vcyl_lt_iff

private local instance : Lean.Grind.OrderedAdd CReal where
  add_le_left_iff {a b} c := ⟨CReal.add_le_add_right c, fun h => by
    have h' := CReal.add_le_add_right (-c) h
    rwa [CReal.add_assoc, CReal.add_neg_cancel, CReal.add_zero,
      CReal.add_assoc, CReal.add_neg_cancel, CReal.add_zero] at h'⟩

private local instance : Lean.Grind.OrderedRing CReal where
  zero_lt_one := vca_zero_lt_one
  mul_lt_mul_of_pos_left := vca_mul_lt_left
  mul_lt_mul_of_pos_right := vca_mul_lt_right

/-! ## 1. Capped Vertical Cylinder Geometry, Validity, & Autonomous Root Helpers -/

private theorem vcyl_surf_eval (id : Nat) (r : Int) (p : Pt3) :
    vkabSurfEvalReal (vkCad3dAutoVertCylSurf id r) p =
      p.1 * p.1 + p.2.1 * p.2.1 - CReal.ofRat (r : Rat) * CReal.ofRat (r : Rat) := by
  unfold vkabSurfEvalReal vkCad3dAutoVertCylSurf vkabSurfPlane vkabSurfCylinder
  simp only [show (1 : Nat) ≠ 0 by decide, ↓reduceIte]
  change ((p.1 - (0 : CReal)) * (1 : CReal) + (p.2.1 - (0 : CReal)) * (0 : CReal) +
      (p.2.2 - (0 : CReal)) * (0 : CReal)) *
    ((p.1 - (0 : CReal)) * (1 : CReal) + (p.2.1 - (0 : CReal)) * (0 : CReal) +
      (p.2.2 - (0 : CReal)) * (0 : CReal)) +
    ((p.1 - (0 : CReal)) * (0 : CReal) + (p.2.1 - (0 : CReal)) * (1 : CReal) +
      (p.2.2 - (0 : CReal)) * (0 : CReal)) *
    ((p.1 - (0 : CReal)) * (0 : CReal) + (p.2.1 - (0 : CReal)) * (1 : CReal) +
      (p.2.2 - (0 : CReal)) * (0 : CReal)) -
    ((1 : CReal) * CReal.ofRat (r : Rat)) * ((1 : CReal) * CReal.ofRat (r : Rat)) = _
  grind

private theorem vcyl_hplane_eval (id : Nat) (cz wz : Int) (p : Pt3) :
    vkabSurfEvalReal (vkCad3dAutoHorizPlaneSurf id cz wz) p =
      (p.2.2 - CReal.ofRat (cz : Rat)) * CReal.ofRat (wz : Rat) := by
  unfold vkabSurfEvalReal vkCad3dAutoHorizPlaneSurf vkabSurfPlane
  simp only [↓reduceIte]
  change (p.1 - (0 : CReal)) * (0 : CReal) + (p.2.1 - (0 : CReal)) * (0 : CReal) +
    (p.2.2 - CReal.ofRat (cz : Rat)) * CReal.ofRat (wz : Rat) = _
  grind

private theorem vcyl_capped_in (r z0 z1 : Int) (p : Pt3)
    (hRad : p.1 * p.1 + p.2.1 * p.2.1 < CReal.ofRat (r : Rat) * CReal.ofRat (r : Rat))
    (hzLo : CReal.ofRat (z0 : Rat) < p.2.2) (hzHi : p.2.2 < CReal.ofRat (z1 : Rat)) :
    vkabSolidSet3 (vkCad3dAutoCappedCylSolid r z0 z1) p := by
  let s0 := vkCad3dAutoVertCylSurf 0 r
  let s1 := vkCad3dAutoHorizPlaneSurf 1 z0 (-1)
  let s2 := vkCad3dAutoHorizPlaneSurf 2 z1 1
  have hNeg0 : vkabSurfEvalReal s0 p < (0 : CReal) := by rw [vcyl_surf_eval]; grind
  have hNeg1 : vkabSurfEvalReal s1 p < (0 : CReal) := by
    rw [vcyl_hplane_eval, show CReal.ofRat ((-1 : Int) : Rat) = -(1 : CReal) from
      CReal.ofRat_neg 1]; grind
  have hNeg2 : vkabSurfEvalReal s2 p < (0 : CReal) := by
    rw [vcyl_hplane_eval, show CReal.ofRat ((1 : Int) : Rat) = (1 : CReal) from rfl]; grind
  obtain ⟨r0, hr0, hB0⟩ := vkCad3d_contAt_neg_ball (vkCad3d_surf_cont_at s0 p) hNeg0
  obtain ⟨r1, hr1, hB1⟩ := vkCad3d_contAt_neg_ball (vkCad3d_surf_cont_at s1 p) hNeg1
  obtain ⟨r2, hr2, hB2⟩ := vkCad3d_contAt_neg_ball (vkCad3d_surf_cont_at s2 p) hNeg2
  obtain ⟨r01, hr01, h01a, h01b⟩ := vcc_min_pos hr0 hr1
  obtain ⟨ρ, hρ, hρa, hρb⟩ := vcc_min_pos hr01 hr2
  have hSubBall : ∀ {a b : CReal}, (0 : CReal) < a → a ≤ b →
      ∀ q, Ball p a q → Ball p b q := fun ha hab q hq => by
    unfold Ball at hq ⊢
    have hsq := CReal.le_trans (CReal.mul_le_mul_of_nonneg_left hab ha.1)
      (CReal.mul_le_mul_of_nonneg_right hab (CReal.le_trans ha.1 hab))
    grind
  change Regularize _ p; intro eps heps
  refine ⟨p, by unfold Ball distSq; have := vcc_mul_pos heps heps; grind, ρ, hρ, fun q hq => ?_⟩
  unfold vkCad3dAutoCappedCylSolid vkabSolidRawSet3Aux
  simp only [↓reduceIte, List.length_cons, List.length_nil, List.getD_eq_getElem?_getD,
    List.nil_append, List.getElem?_cons_zero, Option.getD_some]
  exact ⟨⟨(hB0 q (hSubBall hρ (CReal.le_trans hρa h01a) q hq)).1,
          (hB1 q (hSubBall hρ (CReal.le_trans hρa h01b) q hq)).1⟩,
         (hB2 q (hSubBall hρ hρb q hq)).1⟩

private theorem vcyl_capped_out (r z0 z1 : Int) (p : Pt3)
    (hOut : CReal.ofRat (r : Rat) * CReal.ofRat (r : Rat) < p.1 * p.1 + p.2.1 * p.2.1 ∨
      p.2.2 < CReal.ofRat (z0 : Rat) ∨ CReal.ofRat (z1 : Rat) < p.2.2) :
    ¬ vkabSolidSet3 (vkCad3dAutoCappedCylSolid r z0 z1) p := by
  let s0 := vkCad3dAutoVertCylSurf 0 r
  let s1 := vkCad3dAutoHorizPlaneSurf 1 z0 (-1)
  let s2 := vkCad3dAutoHorizPlaneSurf 2 z1 1
  intro hMem
  have hPick : ∀ (ρ : CReal), (0 : CReal) < ρ → ∃ q : Pt3, Ball p ρ q ∧
      vkabSurfEvalReal s0 q ≤ (0 : CReal) ∧ vkabSurfEvalReal s1 q ≤ (0 : CReal) ∧
      vkabSurfEvalReal s2 q ≤ (0 : CReal) := by
    intro ρ hρ; obtain ⟨q, hqB, ρ', hρ', hSub⟩ := hMem ρ hρ
    have hq := hSub q (by unfold Ball distSq; have := vcc_mul_pos hρ' hρ'; grind)
    unfold vkCad3dAutoCappedCylSolid vkabSolidRawSet3Aux at hq
    simp only [↓reduceIte, List.length_cons, List.length_nil, List.getD_eq_getElem?_getD,
      List.nil_append, List.getElem?_cons_zero, Option.getD_some] at hq
    exact ⟨q, hqB, hq.1.1, hq.1.2, hq.2⟩
  rcases hOut with hR | hZ0 | hZ1
  · have hPos : (0 : CReal) < vkabSurfEvalReal s0 p := by rw [vcyl_surf_eval]; grind
    obtain ⟨ρ, hρ, hB⟩ := vkCad3d_contAt_pos_ball (vkCad3d_surf_cont_at s0 p) hPos
    obtain ⟨q, hqB, h0, _, _⟩ := hPick ρ hρ; exact (vcyl_lt_iff.mp (hB q hqB)).2 h0
  · have hPos : (0 : CReal) < vkabSurfEvalReal s1 p := by
      rw [vcyl_hplane_eval, show CReal.ofRat ((-1 : Int) : Rat) = -(1 : CReal) from
        CReal.ofRat_neg 1]; grind
    obtain ⟨ρ, hρ, hB⟩ := vkCad3d_contAt_pos_ball (vkCad3d_surf_cont_at s1 p) hPos
    obtain ⟨q, hqB, _, h1, _⟩ := hPick ρ hρ; exact (vcyl_lt_iff.mp (hB q hqB)).2 h1
  · have hPos : (0 : CReal) < vkabSurfEvalReal s2 p := by
      rw [vcyl_hplane_eval, show CReal.ofRat ((1 : Int) : Rat) = (1 : CReal) from rfl]; grind
    obtain ⟨ρ, hρ, hB⟩ := vkCad3d_contAt_pos_ball (vkCad3d_surf_cont_at s2 p) hPos
    obtain ⟨q, hqB, _, _, h2⟩ := hPick ρ hρ; exact (vcyl_lt_iff.mp (hB q hqB)).2 h2

private theorem vcyl_surf_valid (r z0 z1 : Int)
    (hr0 : 0 < r) (hrB : r ≤ 100) (hz0 : -100 ≤ z0) (hz0u : z0 ≤ 100)
    (hz1 : -100 ≤ z1) (hz1u : z1 ≤ 100) :
    VkCad3dSolidDescValid (vkCad3dAutoCappedCylSolid r z0 z1) ∧
    (∀ s ∈ (vkCad3dAutoCappedCylSolid r z0 z1).surfs,
      VkabSurfValid s ∧ s.surfId < 2 ^ 32 ∧ vkCad3dAutoSurfSupported s = true) := by
  have hS0 : VkabSurfValid (vkCad3dAutoVertCylSurf 0 r) :=
    ⟨by dsimp [vkCad3dAutoVertCylSurf]; decide, by dsimp [vkCad3dAutoVertCylSurf]; decide,
     by dsimp [vkCad3dAutoVertCylSurf]; decide, by dsimp [vkCad3dAutoVertCylSurf]; decide,
     by unfold vkabInCoord vkabCoordBound; dsimp [vkCad3dAutoVertCylSurf]; omega,
     by unfold vkabInCoord vkabCoordBound; dsimp [vkCad3dAutoVertCylSurf]; omega,
     by unfold vkabInCoord vkabCoordBound; dsimp [vkCad3dAutoVertCylSurf]; omega,
     by unfold vkabInFrame vkabFrameScaleMaxI; dsimp [vkCad3dAutoVertCylSurf]; omega,
     by unfold vkabInFrame vkabFrameScaleMaxI; dsimp [vkCad3dAutoVertCylSurf]; omega,
     by unfold vkabInFrame vkabFrameScaleMaxI; dsimp [vkCad3dAutoVertCylSurf]; omega,
     by unfold vkabInFrame vkabFrameScaleMaxI; dsimp [vkCad3dAutoVertCylSurf]; omega,
     by unfold vkabInFrame vkabFrameScaleMaxI; dsimp [vkCad3dAutoVertCylSurf]; omega,
     by unfold vkabInFrame vkabFrameScaleMaxI; dsimp [vkCad3dAutoVertCylSurf]; omega,
     by unfold vkabInFrame vkabFrameScaleMaxI; dsimp [vkCad3dAutoVertCylSurf]; omega,
     by unfold vkabInFrame vkabFrameScaleMaxI; dsimp [vkCad3dAutoVertCylSurf]; omega,
     by unfold vkabInFrame vkabFrameScaleMaxI; dsimp [vkCad3dAutoVertCylSurf]; omega,
     by unfold vkabInCoord vkabCoordBound; dsimp [vkCad3dAutoVertCylSurf]; omega,
     by unfold vkabInCoord vkabCoordBound; dsimp [vkCad3dAutoVertCylSurf]; omega,
     by dsimp [vkCad3dAutoVertCylSurf], by dsimp [vkCad3dAutoVertCylSurf],
     by dsimp [vkCad3dAutoVertCylSurf], by dsimp [vkCad3dAutoVertCylSurf],
     by dsimp [vkCad3dAutoVertCylSurf], by dsimp [vkCad3dAutoVertCylSurf],
     by dsimp [vkCad3dAutoVertCylSurf],
     ⟨fun _ => hr0, fun h => absurd h (by dsimp [vkCad3dAutoVertCylSurf]; decide),
      fun h => absurd h (by dsimp [vkCad3dAutoVertCylSurf]; decide)⟩⟩
  have hS1 : VkabSurfValid (vkCad3dAutoHorizPlaneSurf 1 z0 (-1)) :=
    ⟨by dsimp [vkCad3dAutoHorizPlaneSurf]; decide, by dsimp [vkCad3dAutoHorizPlaneSurf]; decide,
     by dsimp [vkCad3dAutoHorizPlaneSurf]; decide, by dsimp [vkCad3dAutoHorizPlaneSurf]; decide,
     by unfold vkabInCoord vkabCoordBound; dsimp [vkCad3dAutoHorizPlaneSurf]; omega,
     by unfold vkabInCoord vkabCoordBound; dsimp [vkCad3dAutoHorizPlaneSurf]; omega,
     by unfold vkabInCoord vkabCoordBound; dsimp [vkCad3dAutoHorizPlaneSurf]; omega,
     by unfold vkabInFrame vkabFrameScaleMaxI; dsimp [vkCad3dAutoHorizPlaneSurf]; omega,
     by unfold vkabInFrame vkabFrameScaleMaxI; dsimp [vkCad3dAutoHorizPlaneSurf]; omega,
     by unfold vkabInFrame vkabFrameScaleMaxI; dsimp [vkCad3dAutoHorizPlaneSurf]; omega,
     by unfold vkabInFrame vkabFrameScaleMaxI; dsimp [vkCad3dAutoHorizPlaneSurf]; omega,
     by unfold vkabInFrame vkabFrameScaleMaxI; dsimp [vkCad3dAutoHorizPlaneSurf]; omega,
     by unfold vkabInFrame vkabFrameScaleMaxI; dsimp [vkCad3dAutoHorizPlaneSurf]; omega,
     by unfold vkabInFrame vkabFrameScaleMaxI; dsimp [vkCad3dAutoHorizPlaneSurf]; omega,
     by unfold vkabInFrame vkabFrameScaleMaxI; dsimp [vkCad3dAutoHorizPlaneSurf]; omega,
     by unfold vkabInFrame vkabFrameScaleMaxI; dsimp [vkCad3dAutoHorizPlaneSurf]; omega,
     by unfold vkabInCoord vkabCoordBound; dsimp [vkCad3dAutoHorizPlaneSurf]; omega,
     by unfold vkabInCoord vkabCoordBound; dsimp [vkCad3dAutoHorizPlaneSurf]; omega,
     by dsimp [vkCad3dAutoHorizPlaneSurf], by dsimp [vkCad3dAutoHorizPlaneSurf],
     by dsimp [vkCad3dAutoHorizPlaneSurf], by dsimp [vkCad3dAutoHorizPlaneSurf],
     by dsimp [vkCad3dAutoHorizPlaneSurf], by dsimp [vkCad3dAutoHorizPlaneSurf],
     by dsimp [vkCad3dAutoHorizPlaneSurf],
     ⟨fun h => absurd h (by dsimp [vkCad3dAutoHorizPlaneSurf]; decide),
      fun h => absurd h (by dsimp [vkCad3dAutoHorizPlaneSurf]; decide),
      fun h => absurd h (by dsimp [vkCad3dAutoHorizPlaneSurf]; decide)⟩⟩
  have hS2 : VkabSurfValid (vkCad3dAutoHorizPlaneSurf 2 z1 1) :=
    ⟨by dsimp [vkCad3dAutoHorizPlaneSurf]; decide, by dsimp [vkCad3dAutoHorizPlaneSurf]; decide,
     by dsimp [vkCad3dAutoHorizPlaneSurf]; decide, by dsimp [vkCad3dAutoHorizPlaneSurf]; decide,
     by unfold vkabInCoord vkabCoordBound; dsimp [vkCad3dAutoHorizPlaneSurf]; omega,
     by unfold vkabInCoord vkabCoordBound; dsimp [vkCad3dAutoHorizPlaneSurf]; omega,
     by unfold vkabInCoord vkabCoordBound; dsimp [vkCad3dAutoHorizPlaneSurf]; omega,
     by unfold vkabInFrame vkabFrameScaleMaxI; dsimp [vkCad3dAutoHorizPlaneSurf]; omega,
     by unfold vkabInFrame vkabFrameScaleMaxI; dsimp [vkCad3dAutoHorizPlaneSurf]; omega,
     by unfold vkabInFrame vkabFrameScaleMaxI; dsimp [vkCad3dAutoHorizPlaneSurf]; omega,
     by unfold vkabInFrame vkabFrameScaleMaxI; dsimp [vkCad3dAutoHorizPlaneSurf]; omega,
     by unfold vkabInFrame vkabFrameScaleMaxI; dsimp [vkCad3dAutoHorizPlaneSurf]; omega,
     by unfold vkabInFrame vkabFrameScaleMaxI; dsimp [vkCad3dAutoHorizPlaneSurf]; omega,
     by unfold vkabInFrame vkabFrameScaleMaxI; dsimp [vkCad3dAutoHorizPlaneSurf]; omega,
     by unfold vkabInFrame vkabFrameScaleMaxI; dsimp [vkCad3dAutoHorizPlaneSurf]; omega,
     by unfold vkabInFrame vkabFrameScaleMaxI; dsimp [vkCad3dAutoHorizPlaneSurf]; omega,
     by unfold vkabInCoord vkabCoordBound; dsimp [vkCad3dAutoHorizPlaneSurf]; omega,
     by unfold vkabInCoord vkabCoordBound; dsimp [vkCad3dAutoHorizPlaneSurf]; omega,
     by dsimp [vkCad3dAutoHorizPlaneSurf], by dsimp [vkCad3dAutoHorizPlaneSurf],
     by dsimp [vkCad3dAutoHorizPlaneSurf], by dsimp [vkCad3dAutoHorizPlaneSurf],
     by dsimp [vkCad3dAutoHorizPlaneSurf], by dsimp [vkCad3dAutoHorizPlaneSurf],
     by dsimp [vkCad3dAutoHorizPlaneSurf],
     ⟨fun h => absurd h (by dsimp [vkCad3dAutoHorizPlaneSurf]; decide),
      fun h => absurd h (by dsimp [vkCad3dAutoHorizPlaneSurf]; decide),
      fun h => absurd h (by dsimp [vkCad3dAutoHorizPlaneSurf]; decide)⟩⟩
  refine ⟨⟨by simp [vkCad3dAutoCappedCylSolid],
    by unfold vkCad3dAutoCappedCylSolid; simp only [List.length_cons, List.length_nil]; decide,
    by simp [vkCad3dAutoCappedCylSolid],
    by unfold vkCad3dAutoCappedCylSolid; simp only [List.length_cons, List.length_nil]; decide,
    fun i hi => ?_⟩, fun s hs => ?_⟩
  · have hi5 : i < 5 := by simpa [vkCad3dAutoCappedCylSolid] using hi
    have hc : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 := by omega
    rcases hc with rfl | rfl | rfl | rfl | rfl
    · exact ⟨by simp [vkCad3dAutoCappedCylSolid, VkCad3dCsgNodeValid, vkabCsgLeaf], fun _ => hS0⟩
    · exact ⟨by simp [vkCad3dAutoCappedCylSolid, VkCad3dCsgNodeValid, vkabCsgLeaf], fun _ => hS1⟩
    · exact ⟨by simp [vkCad3dAutoCappedCylSolid, VkCad3dCsgNodeValid, vkabCsgLeaf, vkabCsgInter],
        fun h => by simp [vkCad3dAutoCappedCylSolid, vkabCsgLeaf, vkabCsgInter] at h⟩
    · exact ⟨by simp [vkCad3dAutoCappedCylSolid, VkCad3dCsgNodeValid, vkabCsgLeaf], fun _ => hS2⟩
    · exact ⟨by simp [vkCad3dAutoCappedCylSolid, VkCad3dCsgNodeValid, vkabCsgLeaf, vkabCsgInter],
        fun h => by simp [vkCad3dAutoCappedCylSolid, vkabCsgLeaf, vkabCsgInter] at h⟩
  · unfold vkCad3dAutoCappedCylSolid at hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl | rfl
    · exact ⟨hS0, by simp [vkCad3dAutoVertCylSurf],
        by simp [vkCad3dAutoVertCylSurf, vkCad3dAutoSurfSupported, vkabSurfCylinder,
          vkabSurfTorus, vkabSurfCone]⟩
    · exact ⟨hS1, by simp [vkCad3dAutoHorizPlaneSurf],
        by simp [vkCad3dAutoHorizPlaneSurf, vkCad3dAutoSurfSupported, vkabSurfPlane,
          vkabSurfTorus, vkabSurfCone]⟩
    · exact ⟨hS2, by simp [vkCad3dAutoHorizPlaneSurf],
        by simp [vkCad3dAutoHorizPlaneSurf, vkCad3dAutoSurfSupported, vkabSurfPlane,
          vkabSurfTorus, vkabSurfCone]⟩

private theorem vcyl_floorDiv_2mul (z : Int) : vkCad3dFloorDiv (2 * z) 2 = z := by
  have h := vkCad3d_floor_div_exact (2 * z) (by decide : 0 < 2)
  have h1 : vkCad3dFloorDiv (2 * z) 2 * 2 ≤ 2 * z := h.2.1
  have h2 : 2 * z < (vkCad3dFloorDiv (2 * z) 2 + 1) * 2 := h.2.2
  omega

private theorem vcyl_cellZ (r z0 z1 sx sy : Int)
    (hz0 : -100 ≤ z0) (hz0u : z0 ≤ 100) (hz1 : -100 ≤ z1) (hz1u : z1 ≤ 100) :
    vkCad3dCollectCellZ (vkCad3dAutoCappedCylSolid r z0 z1) sx sy =
      [{ zVal := z0, surfId := 1 }, { zVal := z1, surfId := 2 }] := by
  have hB0 : -vkCad3dZRootBound ≤ z0 ∧ z0 ≤ vkCad3dZRootBound := by
    unfold vkCad3dZRootBound; omega
  have hB1 : -vkCad3dZRootBound ≤ z1 ∧ z1 ≤ vkCad3dZRootBound := by
    unfold vkCad3dZRootBound; omega
  unfold vkCad3dCollectCellZ vkCad3dAutoCappedCylSolid vkCad3dNodeSlabCellZ
  simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, vkabCsgLeaf, vkabCsgInter,
    show (0 : Nat) ≠ 1 by decide, show (2 : Nat) ≠ 0 by decide,
    and_false, false_and, ↓reduceIte]
  unfold vkCad3dSurfCellZ vkCad3dAutoVertCylSurf vkCad3dAutoHorizPlaneSurf vkabSurfPlane
    vkabSurfCylinder vkabSurfSphere
  simp only [show (1 : Nat) ≠ 0 by decide, show (1 : Nat) ≠ 3 by decide,
    show ¬ (0 : Int) < 0 by decide,
    show (2 : Int) * (-1) < 0 by decide, show ¬ ((2 : Int) * 1 < 0) by decide,
    Int.mul_zero, Int.add_zero, Int.sub_zero, ↓reduceIte, List.nil_append]
  have hN0 : -(2 * z0 * -1) = 2 * z0 := by grind
  have hN1 : 2 * z1 * 1 = 2 * z1 := by grind
  have hD0 : (-(2 * (-1 : Int))).natAbs = 2 := by decide
  have hD1 : ((2 : Int) * 1).natAbs = 2 := by decide
  rw [hN0, hN1, hD0, hD1, vcyl_floorDiv_2mul z0, vcyl_floorDiv_2mul z1]
  unfold vkCad3dPushZRootIfIn
  simp only [hB0, hB1, and_self, ↓reduceIte]
  rw [ite_eq_left (by decide), ite_eq_left (by decide)]; rfl

private theorem vcyl_fibers_eq (zA0 zA1 zB0 zB1 : Int) :
    let solA := vkCad3dAutoCappedCylSolid 5 zA0 zA1
    let solB := vkCad3dAutoCappedCylSolid 3 zB0 zB1
    let evs := vkCad3dSortDedupEvents (vkCad3dCollectXEvents solA solB [])
    vkCad3dBuildAutonomousFibers solA solB evs = vccSphFibers := by
  dsimp only
  have hRawEq : vkCad3dCollectXEvents (vkCad3dAutoCappedCylSolid 5 zA0 zA1)
      (vkCad3dAutoCappedCylSolid 3 zB0 zB1) [] =
      vkCad3dCollectXEvents (vkCad3dAutoCappedCylSolid 5 0 1)
        (vkCad3dAutoCappedCylSolid 3 0 1) [] := rfl
  have hFyA : ∀ sx, vkCad3dCollectFiberY (vkCad3dAutoCappedCylSolid 5 zA0 zA1) sx =
      vkCad3dCollectFiberY (vkCad3dAutoCappedCylSolid 5 0 1) sx := fun _ => rfl
  have hFyB : ∀ sx, vkCad3dCollectFiberY (vkCad3dAutoCappedCylSolid 3 zB0 zB1) sx =
      vkCad3dCollectFiberY (vkCad3dAutoCappedCylSolid 3 0 1) sx := fun _ => rfl
  have hFibEq : vkCad3dBuildAutonomousFibers (vkCad3dAutoCappedCylSolid 5 zA0 zA1)
      (vkCad3dAutoCappedCylSolid 3 zB0 zB1)
      (vkCad3dSortDedupEvents (vkCad3dCollectXEvents (vkCad3dAutoCappedCylSolid 5 zA0 zA1)
        (vkCad3dAutoCappedCylSolid 3 zB0 zB1) [])) =
      vkCad3dBuildAutonomousFibers (vkCad3dAutoCappedCylSolid 5 0 1)
        (vkCad3dAutoCappedCylSolid 3 0 1)
        (vkCad3dSortDedupEvents (vkCad3dCollectXEvents (vkCad3dAutoCappedCylSolid 5 0 1)
          (vkCad3dAutoCappedCylSolid 3 0 1) [])) := by
    unfold vkCad3dBuildAutonomousFibers; rw [hRawEq]
    have hNe : (vkCad3dSortDedupI64 (vkCad3dExtractXInts (vkCad3dSortDedupEvents
        (vkCad3dCollectXEvents (vkCad3dAutoCappedCylSolid 5 0 1)
          (vkCad3dAutoCappedCylSolid 3 0 1) [])))).isEmpty = false := by decide +kernel
    simp only [hNe, Bool.false_eq_true, ↓reduceIte]
    apply List.map_congr_left; intro f _; split
    · rfl
    · rw [hFyA, hFyB]
  rw [hFibEq]; decide +kernel

private theorem vcyl_csg_eval_nz (r z0 z1 : Int) (pt : VkCad3dRatPt3Model)
    (hRad : (pt.xQ * pt.xQ + pt.yQ * pt.yQ) - (pt.q : Int) * (pt.q : Int) * (r * r) ≠ 0)
    (hz0 : pt.zQ ≠ (pt.q : Int) * z0) (hz1 : pt.zQ ≠ (pt.q : Int) * z1) :
    vkCad3dClassifyCsgQ (vkCad3dAutoCappedCylSolid r z0 z1) pt ≠ 0 := by
  have hS0 : vkCad3dIntSign (vkCad3dSurfEvalRawQ (vkCad3dAutoVertCylSurf 0 r)
      pt.xQ pt.yQ pt.zQ pt.q) ≠ 0 := by
    have hRaw : vkCad3dSurfEvalRawQ (vkCad3dAutoVertCylSurf 0 r) pt.xQ pt.yQ pt.zQ pt.q =
        (pt.xQ * pt.xQ + pt.yQ * pt.yQ) - (pt.q : Int) * (pt.q : Int) * (r * r) := by
      unfold vkCad3dSurfEvalRawQ vkCad3dSurfLocalQ vkCad3dAutoVertCylSurf vkabSurfPlane
        vkabSurfCylinder
      simp only [show (1 : Nat) ≠ 0 by decide, ↓reduceIte]; grind
    rw [hRaw]; unfold vkCad3dIntSign; split; omega; split <;> omega
  have hS1 : vkCad3dIntSign (vkCad3dSurfEvalRawQ (vkCad3dAutoHorizPlaneSurf 1 z0 (-1))
      pt.xQ pt.yQ pt.zQ pt.q) ≠ 0 := by
    have hRaw : vkCad3dSurfEvalRawQ (vkCad3dAutoHorizPlaneSurf 1 z0 (-1)) pt.xQ pt.yQ pt.zQ pt.q =
        -(pt.zQ - (pt.q : Int) * z0) := by
      unfold vkCad3dSurfEvalRawQ vkCad3dSurfLocalQ vkCad3dAutoHorizPlaneSurf vkabSurfPlane
      simp only [↓reduceIte]; grind
    rw [hRaw]; unfold vkCad3dIntSign; split; omega; split <;> omega
  have hS2 : vkCad3dIntSign (vkCad3dSurfEvalRawQ (vkCad3dAutoHorizPlaneSurf 2 z1 1)
      pt.xQ pt.yQ pt.zQ pt.q) ≠ 0 := by
    have hRaw : vkCad3dSurfEvalRawQ (vkCad3dAutoHorizPlaneSurf 2 z1 1) pt.xQ pt.yQ pt.zQ pt.q =
        pt.zQ - (pt.q : Int) * z1 := by
      unfold vkCad3dSurfEvalRawQ vkCad3dSurfLocalQ vkCad3dAutoHorizPlaneSurf vkabSurfPlane
      simp only [↓reduceIte]; grind
    rw [hRaw]; unfold vkCad3dIntSign; split; omega; split <;> omega
  unfold vkCad3dClassifyCsgQ vkCad3dAutoCappedCylSolid
  simp only [vkCad3dEvalCsgAuxQ, vkCad3dEvalCsgNodeStepQ, vkCad3dSurfEvalSignQ,
    vkabCsgLeaf, vkabCsgUnion, vkabCsgInter,
    List.length_cons, List.length_nil, List.getD_eq_getElem?_getD,
    List.nil_append, List.cons_append,
    List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some,
    show (2 : Nat) ≠ 0 by decide, show (2 : Nat) ≠ 1 by decide, ↓reduceIte]
  generalize vkCad3dIntSign (vkCad3dSurfEvalRawQ (vkCad3dAutoVertCylSurf 0 r)
      pt.xQ pt.yQ pt.zQ pt.q) = a at hS0 ⊢
  generalize vkCad3dIntSign (vkCad3dSurfEvalRawQ (vkCad3dAutoHorizPlaneSurf 1 z0 (-1))
      pt.xQ pt.yQ pt.zQ pt.q) = b at hS1 ⊢
  generalize vkCad3dIntSign (vkCad3dSurfEvalRawQ (vkCad3dAutoHorizPlaneSurf 2 z1 1)
      pt.xQ pt.yQ pt.zQ pt.q) = c at hS2 ⊢
  split <;> split <;> omega

private theorem vcyl_zroots_side (zRoots : List VkCad3dZRootModel) (m : Nat) (u v cut : CReal)
    (hm : m ≤ zRoots.length) (hmem : ∃ r ∈ zRoots, CReal.ofRat (r.zVal : Rat) = cut)
    (huL : ∀ (_ : 0 < m) (hlt : m - 1 < zRoots.length),
      CReal.ofRat ((zRoots[m - 1]'hlt).zVal : Rat) < u)
    (huH : ∀ (h : m < zRoots.length), u < CReal.ofRat ((zRoots[m]'h).zVal : Rat))
    (hvL : ∀ (_ : 0 < m) (hlt : m - 1 < zRoots.length),
      CReal.ofRat ((zRoots[m - 1]'hlt).zVal : Rat) < v)
    (hvH : ∀ (h : m < zRoots.length), v < CReal.ofRat ((zRoots[m]'h).zVal : Rat))
    (hinc : ∀ a b (ha : a < zRoots.length) (hb : b < zRoots.length), a < b →
      (zRoots[a]'ha).zVal < (zRoots[b]'hb).zVal) :
    (u < cut ↔ v < cut) ∧ (cut < u ↔ cut < v) ∧ u ≠ cut := by
  obtain ⟨r, hr, rfl⟩ := hmem
  obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hr
  rcases Nat.lt_or_ge k m with hlt | hge
  · have hle : CReal.ofRat ((zRoots[k]'hk).zVal : Rat) ≤
        CReal.ofRat ((zRoots[m - 1]'(by omega)).zVal : Rat) := by
      by_cases he : k = m - 1
      · subst he; exact CReal.le_refl _
      · exact ((vca_ofRat_lt_iff _ _).mpr (Rat.intCast_lt_intCast.mpr
          (hinc k (m - 1) hk (by omega) (by omega)))).1
    have h1 := huL (by omega) (by omega); have h2 := hvL (by omega) (by omega)
    exact ⟨by grind, by grind, by grind⟩
  · have hle : CReal.ofRat ((zRoots[m]'(by omega)).zVal : Rat) ≤
        CReal.ofRat ((zRoots[k]'hk).zVal : Rat) := by
      by_cases he : m = k
      · subst he; exact CReal.le_refl _
      · exact ((vca_ofRat_lt_iff _ _).mpr (Rat.intCast_lt_intCast.mpr
          (hinc m k (by omega) hk (by omega)))).1
    have h1 := huH (by omega); have h2 := hvH (by omega)
    exact ⟨by grind, by grind, by grind⟩

/-! ## 2. Modular Lift, Bounds, & Delineability Helpers for Capped Vertical Cylinders -/

private theorem vcyl_lift_all_some (zA0 zA1 zB0 zB1 : Int)
    (hA0 : -100 ≤ zA0) (hAA : zA0 < zA1) (hA1 : zA1 ≤ 100)
    (hB0 : -100 ≤ zB0) (hBB : zB0 < zB1) (hB1 : zB1 ≤ 100) :
    let solA := vkCad3dAutoCappedCylSolid 5 zA0 zA1
    let solB := vkCad3dAutoCappedCylSolid 3 zB0 zB1
    let base0 := (vkCad3dBuildBase2D vccSphFibers).1
    let samps := (vkCad3dBuildBase2D vccSphFibers).2
    let zStacks := samps.map (vkCad3dSolveZStackAuto solA solB)
    ∃ base1 cells, vkCad3dLiftAllStacks solA solB base0 samps zStacks = some (base1, cells) := by
  let solA := vkCad3dAutoCappedCylSolid 5 zA0 zA1
  let solB := vkCad3dAutoCappedCylSolid 3 zB0 zB1
  let base0 := (vkCad3dBuildBase2D vccSphFibers).1
  let samps := (vkCad3dBuildBase2D vccSphFibers).2
  let zStacks := samps.map (vkCad3dSolveZStackAuto solA solB)
  let rawZ : List VkCad3dZRootModel :=
    [{ zVal := zA0, surfId := 1 }, { zVal := zA1, surfId := 2 },
     { zVal := zB0, surfId := 1 }, { zVal := zB1, surfId := 2 }]
  let zRoots := vkCad3dSortDedupZRoots rawZ
  have hZStrict := vkCad3d_sort_dedup_zroots_strict rawZ
  have hZMemA0 : ∃ r ∈ zRoots, r.zVal = zA0 :=
    (hZStrict.2.2.1 zA0).mpr ⟨{ zVal := zA0, surfId := 1 }, by simp [rawZ], rfl⟩
  have hZMemA1 : ∃ r ∈ zRoots, r.zVal = zA1 :=
    (hZStrict.2.2.1 zA1).mpr ⟨{ zVal := zA1, surfId := 2 }, by simp [rawZ], rfl⟩
  have hZMemB0 : ∃ r ∈ zRoots, r.zVal = zB0 :=
    (hZStrict.2.2.1 zB0).mpr ⟨{ zVal := zB0, surfId := 1 }, by simp [rawZ], rfl⟩
  have hZMemB1 : ∃ r ∈ zRoots, r.zVal = zB1 :=
    (hZStrict.2.2.1 zB1).mpr ⟨{ zVal := zB1, surfId := 2 }, by simp [rawZ], rfl⟩
  have hSolveZ : ∀ sm : VkCad3dBaseSample2DModel,
      (vkCad3dSolveZStackAuto solA solB sm).roots = if sm.dim2 < 2 then [] else zRoots := by
    intro sm; unfold vkCad3dSolveZStackAuto; split
    · rfl
    · rw [vcyl_cellZ 5 zA0 zA1 _ _ hA0 (by omega) (by omega) hA1,
        vcyl_cellZ 3 zB0 zB1 _ _ hB0 (by omega) (by omega) hB1]; rfl
  have hSampRadNz : ∀ (b : Nat) (hb : b < samps.length), (samps[b]'hb).dim2 = 2 →
      let sm := samps[b]'hb
      sm.q = 2 ∧
      (sm.sxQ * sm.sxQ + sm.syQ * sm.syQ) - 4 * 25 ≠ 0 ∧
      (sm.sxQ * sm.sxQ + sm.syQ * sm.syQ) - 4 * 9 ≠ 0 := by
    have hB : ((List.range samps.length).all fun b =>
        let sm := samps.getD b default
        !(decide (sm.dim2 = 2)) ||
        decide (sm.q = 2 ∧ (sm.sxQ * sm.sxQ + sm.syQ * sm.syQ) - 100 ≠ 0 ∧
          (sm.sxQ * sm.sxQ + sm.syQ * sm.syQ) - 36 ≠ 0)) = true := by decide +kernel
    intro b hb hd2
    have h1 := List.all_eq_true.mp hB b (List.mem_range.mpr hb)
    rw [vca_getD_eq_getElem samps b hb] at h1
    simp only [hd2, decide_true, Bool.not_true, Bool.false_or] at h1
    exact of_decide_eq_true h1
  have hLenBS : base0.length = samps.length := by decide +kernel
  have hOneOk : ∀ (b cur : Nat), b < base0.length →
      ∃ cs, vkCad3dLiftOneStack solA solB (samps.getD b default) (zStacks.getD b default) b cur =
        some cs := by
    intro b cur hb
    have hbs : b < samps.length := by omega
    have hbz : b < zStacks.length := by simp [zStacks]; omega
    have hZsEq : (zStacks.getD b default).roots =
        if (samps[b]'hbs).dim2 < 2 then [] else zRoots := by
      rw [vca_getD_eq_getElem zStacks b hbz]; simp only [zStacks, List.getElem_map]
      exact hSolveZ _
    have hAux : ∀ (rem k : Nat), k + rem = 2 * (zStacks.getD b default).roots.length + 1 →
        ∃ cs, vkCad3dLiftOneStackAux solA solB (samps.getD b default)
          (zStacks.getD b default).roots b cur k rem = some cs := by
      intro rem; induction rem with
      | zero => intro _ _; exact ⟨[], rfl⟩
      | succ m ih =>
        intro k hkm; obtain ⟨tl, htl⟩ := ih (k + 1) (by omega)
        have hCellSome : ∃ cl, vkCad3dLiftOneCell solA solB (samps.getD b default)
            (zStacks.getD b default).roots b cur k = some cl := by
          unfold vkCad3dLiftOneCell; dsimp only
          by_cases hk0 : k = 0
          · simp only [hk0, ↓reduceIte]; exact ⟨_, rfl⟩
          · by_cases hkL : k + 1 = 2 * (zStacks.getD b default).roots.length + 1
            · simp only [hk0, hkL, ↓reduceIte]; exact ⟨_, rfl⟩
            · by_cases hkO : k % 2 = 1
              · simp only [hk0, hkL, hkO, ↓reduceIte]; exact ⟨_, rfl⟩
              · simp only [hk0, hkL, hkO, ↓reduceIte]
                have hRpos : 0 < (zStacks.getD b default).roots.length := by omega
                have hkLt : k + 1 < 2 * (zStacks.getD b default).roots.length + 1 := by omega
                have hdNotLt : ¬ (samps[b]'hbs).dim2 < 2 := by
                  intro hlt; rw [hZsEq, ite_eq_left hlt] at hRpos; simp at hRpos
                have hdLe2 : (samps[b]'hbs).dim2 ≤ 2 := by
                  have hAll2 : ((List.range samps.length).all fun i =>
                      decide ((samps.getD i default).dim2 ≤ 2)) = true := by decide +kernel
                  have := of_decide_eq_true (List.all_eq_true.mp hAll2 b (List.mem_range.mpr hbs))
                  rwa [vca_getD_eq_getElem samps b hbs] at this
                have hd2 : (samps[b]'hbs).dim2 = 2 := by omega
                have hREq : (zStacks.getD b default).roots = zRoots := by
                  rw [hZsEq, ite_eq_right hdNotLt]
                have hSmG : samps.getD b default = samps[b]'hbs := vca_getD_eq_getElem samps b hbs
                have hRad := hSampRadNz b hbs hd2
                have hIdx1 : k / 2 - 1 < zRoots.length := by rw [← hREq]; omega
                have hIdx2 : k / 2 < zRoots.length := by rw [← hREq]; omega
                have hZInc : ∀ i j (hi : i < zRoots.length) (hj : j < zRoots.length), i < j →
                    (zRoots[i]'hi).zVal < (zRoots[j]'hj).zVal := hZStrict.2.2.2
                have hMidNe : ∀ z : Int, (∃ r ∈ zRoots, r.zVal = z) →
                    (zRoots.getD (k / 2 - 1) default).zVal + (zRoots.getD (k / 2) default).zVal ≠
                      2 * z := by
                  intro z ⟨r, hr, hz⟩; subst hz
                  obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hr
                  rw [vca_getD_eq_getElem zRoots (k / 2 - 1) hIdx1,
                      vca_getD_eq_getElem zRoots (k / 2) hIdx2]
                  have hLt12 := hZInc (k / 2 - 1) (k / 2) hIdx1 hIdx2 (by omega)
                  rcases Nat.lt_or_ge j (k / 2) with hjL | hjG
                  · have hle : (zRoots[j]'hj).zVal ≤ (zRoots[k / 2 - 1]'hIdx1).zVal := by
                      by_cases he : j = k / 2 - 1
                      · subst he; exact Int.le_refl _
                      · exact Int.le_of_lt (hZInc j (k / 2 - 1) hj hIdx1 (by omega))
                    omega
                  · have hle : (zRoots[k / 2]'hIdx2).zVal ≤ (zRoots[j]'hj).zVal := by
                      by_cases he : k / 2 = j
                      · subst he; exact Int.le_refl _
                      · exact Int.le_of_lt (hZInc (k / 2) j hIdx2 hj (by omega))
                    omega
                rw [hREq, hSmG]
                have hNzA := vcyl_csg_eval_nz 5 zA0 zA1
                  { xQ := (samps[b]'hbs).sxQ, yQ := (samps[b]'hbs).syQ,
                    zQ := (zRoots.getD (k / 2 - 1) default).zVal +
                          (zRoots.getD (k / 2) default).zVal, q := 2 }
                  (by have := hRad.2.1; grind) (hMidNe zA0 hZMemA0) (hMidNe zA1 hZMemA1)
                have hNzB := vcyl_csg_eval_nz 3 zB0 zB1
                  { xQ := (samps[b]'hbs).sxQ, yQ := (samps[b]'hbs).syQ,
                    zQ := (zRoots.getD (k / 2 - 1) default).zVal +
                          (zRoots.getD (k / 2) default).zVal, q := 2 }
                  (by have := hRad.2.2; grind) (hMidNe zB0 hZMemB0) (hMidNe zB1 hZMemB1)
                rw [ite_eq_right (fun h => h.elim hNzA hNzB)]; exact ⟨_, rfl⟩
        obtain ⟨cl, hcl⟩ := hCellSome
        exact ⟨cl :: tl, by unfold vkCad3dLiftOneStackAux; rw [hcl, htl]⟩
    exact hAux (2 * (zStacks.getD b default).roots.length + 1) 0 (Nat.zero_add _)
  have hAll : ∀ (rem b cur : Nat), b + rem = base0.length →
      ∃ b1 c1, vkCad3dLiftAllStacksAux solA solB base0 samps zStacks b cur rem = some (b1, c1) := by
    intro rem; induction rem with
    | zero => intro _ _ _; exact ⟨[], [], rfl⟩
    | succ r ih =>
      intro b cur hbr; obtain ⟨cs, hcs⟩ := hOneOk b cur (by omega)
      obtain ⟨b1, c1, hrec⟩ := ih (b + 1) (cur + cs.length) (by omega)
      exact ⟨_, _, by
        unfold vkCad3dLiftAllStacksAux; dsimp only; rw [hcs]; dsimp only; rw [hrec]⟩
  exact hAll base0.length 0 0 (Nat.zero_add _)

private theorem vcyl_lift_all_meta {solA solB : VkabSolidDescModel}
    {base0 : List AtotalBaseCell2DModel} {samps : List VkCad3dBaseSample2DModel}
    {zStacks : List VkCad3dZStackInModel} :
    ∀ (rem b cur : Nat) (b1 : List AtotalBaseCell2DModel) (c1 : List AtotalCadCell3Model),
      b + rem = base0.length →
      vkCad3dLiftAllStacksAux solA solB base0 samps zStacks b cur rem = some (b1, c1) →
      b1.length = rem ∧ (∀ x ∈ b1, cur ≤ x.stackFirst) ∧
      (∀ j (hj : j < b1.length) (hbj : b + j < base0.length),
        (b1[j]'hj).dim2 = (base0[b + j]'hbj).dim2 ∧
        (b1[j]'hj).stackLen = 2 * (zStacks.getD (b + j) default).roots.length + 1) ∧
      (∀ j (hj : j < b1.length) k (_hk : k < (b1[j]'hj).stackLen)
        (hck : (b1[j]'hj).stackFirst - cur + k < c1.length),
        vkCad3dLiftOneCell solA solB (samps.getD (b + j) default)
          (zStacks.getD (b + j) default).roots (b + j) (b1[j]'hj).stackFirst k =
          some (c1[(b1[j]'hj).stackFirst - cur + k]'hck))
  | 0, _, _, _, _, _, h => by
    simp [vkCad3dLiftAllStacksAux] at h; rcases h with ⟨rfl, rfl⟩
    exact ⟨rfl, fun _ hx => by simp at hx, fun _ hj _ => by simp at hj, fun _ hj => by simp at hj⟩
  | r + 1, b, cur, b1, c1, hbr, h => by
    unfold vkCad3dLiftAllStacksAux at h; dsimp only at h
    cases h1 : vkCad3dLiftOneStack solA solB (samps.getD b default)
        (zStacks.getD b default) b cur with
    | none => rw [h1] at h; cases h
    | some cs =>
      rw [h1] at h; dsimp only at h
      cases h2 : vkCad3dLiftAllStacksAux solA solB base0 samps zStacks
          (b + 1) (cur + cs.length) r with
      | none => rw [h2] at h; cases h
      | some pr =>
        rw [h2] at h; dsimp only at h; simp only [Option.some.injEq] at h; rcases h with ⟨rfl, rfl⟩
        have hCsLen := vca_lift_stack_len solA solB (samps.getD b default)
          (zStacks.getD b default).roots b cur _ 0 cs h1
        have hrec := vcyl_lift_all_meta r (b + 1) (cur + cs.length) pr.1 pr.2 (by omega) h2
        refine ⟨by simp [hrec.1], ?_, ?_, ?_⟩
        · intro x hx; rcases List.mem_cons.mp hx with rfl | hxr
          · exact Nat.le_refl _
          · have := hrec.2.1 x hxr; omega
        · intro j hj hbj; cases j with
          | zero =>
            simp only [List.getElem_cons_zero, Nat.add_zero]
            exact ⟨by rw [vca_getD_eq_getElem base0 b (by omega)], hCsLen⟩
          | succ j' =>
            simp only [List.getElem_cons_succ]
            simpa [Nat.add_assoc, Nat.add_comm 1 j'] using
              hrec.2.2.1 j' (by simp at hj; omega) (by omega)
        · intro j hj k hk hck; cases j with
          | zero =>
            simp only [List.getElem_cons_zero, Nat.add_zero, Nat.sub_self, Nat.zero_add] at hk hck ⊢
            rw [List.getElem_append_left hk]
            have hOne : ∀ (rm k0 : Nat) (out : List AtotalCadCell3Model),
                vkCad3dLiftOneStackAux solA solB (samps.getD b default)
                  (zStacks.getD b default).roots b cur k0 rm = some out →
                ∀ idx (hi : idx < out.length),
                  vkCad3dLiftOneCell solA solB (samps.getD b default)
                    (zStacks.getD b default).roots b cur (k0 + idx) = some (out[idx]'hi) := by
              intro rm; induction rm with
              | zero => intro _ _ ho _ hi; simp [vkCad3dLiftOneStackAux] at ho; subst ho; simp at hi
              | succ m ihm =>
                intro k0 out ho; unfold vkCad3dLiftOneStackAux at ho
                cases hc' : vkCad3dLiftOneCell solA solB (samps.getD b default)
                    (zStacks.getD b default).roots b cur k0 with
                | none => rw [hc'] at ho; cases ho
                | some c' =>
                  rw [hc'] at ho
                  cases hr' : vkCad3dLiftOneStackAux solA solB (samps.getD b default)
                      (zStacks.getD b default).roots b cur (k0 + 1) m with
                  | none => rw [hr'] at ho; cases ho
                  | some rs' =>
                    rw [hr'] at ho; simp only [Option.some.injEq] at ho; subst ho
                    intro idx hi; cases idx with
                    | zero => simpa using hc'
                    | succ i' =>
                      simpa [Nat.add_assoc, Nat.add_comm 1 i'] using
                        ihm (k0 + 1) rs' hr' i' (by simp at hi; omega)
            simpa using hOne _ 0 cs h1 k hk
          | succ j' =>
            simp only [List.getElem_cons_succ] at hk hck ⊢
            have hGe := hrec.2.1 _ (List.getElem_mem (by simp at hj; omega : j' < pr.1.length))
            have hRecC := hrec.2.2.2 j' (by simp at hj; omega) k hk (by simp at hck; omega)
            have hAt : (cs ++ pr.2)[(pr.1[j']'(by simp at hj; omega)).stackFirst - cur + k]'hck =
                pr.2[(pr.1[j']'(by simp at hj; omega)).stackFirst - (cur + cs.length) + k]'(
                  by simp at hck; omega) := by
              rw [List.getElem_append_right (by omega)]; congr 1; omega
            rw [hAt]; simpa [Nat.add_assoc, Nat.add_comm 1 j'] using hRecC

private theorem vcyl_complex_bounds {solA solB : VkabSolidDescModel}
    {zStacks : List VkCad3dZStackInModel} {base1 : List AtotalBaseCell2DModel}
    {cells : List AtotalCadCell3Model}
    (hZLe : ∀ b < (vkCad3dBuildBase2D vccSphFibers).1.length,
      (zStacks.getD b default).roots.length ≤ 4)
    (hLiftEq : vkCad3dLiftAllStacks solA solB (vkCad3dBuildBase2D vccSphFibers).1
      (vkCad3dBuildBase2D vccSphFibers).2 zStacks = some (base1, cells)) :
    let (adjs, sheets) := vkCad3dBuildAdjsAndSheets base1 cells [] []
    cells.length ≤ atotalMaxCells ∧ adjs.length ≤ atotalMaxAdjs ∧
      sheets.length ≤ atotalMaxSheets := by
  let base0 := (vkCad3dBuildBase2D vccSphFibers).1
  let samps := (vkCad3dBuildBase2D vccSphFibers).2
  have hLiftBnd : ∀ (rem b cur : Nat) (b1 : List AtotalBaseCell2DModel)
      (c1 : List AtotalCadCell3Model), b + rem = base0.length →
      vkCad3dLiftAllStacksAux solA solB base0 samps zStacks b cur rem = some (b1, c1) →
      b1.length = rem ∧ c1.length ≤ rem * 9 ∧ ∀ x ∈ b1, x.stackLen ≤ 9 := by
    intro rem; induction rem with
    | zero =>
      intro _ _ b1 c1 _ h; unfold vkCad3dLiftAllStacksAux at h
      simp only [Option.some.injEq, Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl⟩
      exact ⟨rfl, Nat.zero_le _, fun _ hx => by simp at hx⟩
    | succ r ih =>
      intro b cur b1 c1 hbr h; unfold vkCad3dLiftAllStacksAux at h; dsimp only at h
      cases h1 : vkCad3dLiftOneStack solA solB (samps.getD b default)
          (zStacks.getD b default) b cur with
      | none => rw [h1] at h; cases h
      | some cs =>
        rw [h1] at h; dsimp only at h
        cases h2 : vkCad3dLiftAllStacksAux solA solB base0 samps zStacks
            (b + 1) (cur + cs.length) r with
        | none => rw [h2] at h; cases h
        | some pr =>
          rw [h2] at h; dsimp only at h; simp only [Option.some.injEq, Prod.mk.injEq] at h
          rcases h with ⟨rfl, rfl⟩
          have hCsLen := vca_lift_stack_len solA solB (samps.getD b default)
            (zStacks.getD b default).roots b cur _ 0 cs h1
          have hRb := hZLe b (by change b < base0.length; omega)
          have hrec := ih (b + 1) (cur + cs.length) pr.1 pr.2 (by omega) h2
          refine ⟨by simp [hrec.1], ?_, fun x hx => ?_⟩
          · rw [List.length_append, hCsLen]
            have hMul : (r + 1) * 9 = r * 9 + 9 := by grind
            omega
          rcases List.mem_cons.mp hx with rfl | hxr
          · dsimp only; omega
          · exact hrec.2.2 x hxr
  have hLP := hLiftBnd base0.length 0 0 base1 cells (Nat.zero_add _) hLiftEq
  have hBase35 : base0.length = 35 := by decide +kernel
  have hAdLe : (base1.flatMap vkCad3dSecAdjsForBase).length ≤ base1.length * 8 := by
    have hG : ∀ l : List AtotalBaseCell2DModel, (∀ bc ∈ l, bc.stackLen ≤ 9) →
        (l.flatMap vkCad3dSecAdjsForBase).length ≤ l.length * 8 := by
      intro l; induction l with
      | nil => intro _; simp
      | cons a r ih =>
        intro ha; simp only [List.flatMap_cons, List.length_append, List.length_cons]
        have h1 := ih (fun x hx => ha x (List.mem_cons_of_mem a hx))
        have ha0 := ha a (List.mem_cons_self ..)
        have hSec : (vkCad3dSecAdjsForBase a).length ≤ 8 := by
          unfold vkCad3dSecAdjsForBase; split
          · simp only [List.length_flatMap, List.length_cons, List.length_nil]
            have hSum2 : ∀ n : Nat, ((List.range n).map fun _ => 0 + 1 + 1).sum = 2 * n := by
              intro n; induction n with
              | zero => simp
              | succ m ihm =>
                rw [List.range_succ, List.map_append, List.sum_append]; simp [ihm]; omega
            rw [hSum2]; omega
          · simp
        omega
    exact hG base1 hLP.2.2
  have hShLe : (vkCad3dBuildSecSheetsAux cells base1 0).length ≤ base1.length * 4 := by
    have hG : ∀ (l : List AtotalBaseCell2DModel) (st : Nat), (∀ bc ∈ l, bc.stackLen ≤ 9) →
        (vkCad3dBuildSecSheetsAux cells l st).length ≤ l.length * 4 := by
      intro l; induction l with
      | nil => intro _ _; simp [vkCad3dBuildSecSheetsAux]
      | cons a r ih =>
        intro st ha; simp only [vkCad3dBuildSecSheetsAux, List.length_append, List.length_cons]
        have h1 := ih (st + (vkCad3dSecSheetsForBase cells a st).length)
          (fun x hx => ha x (List.mem_cons_of_mem a hx))
        have ha0 := ha a (List.mem_cons_self ..)
        have hSec : (vkCad3dSecSheetsForBase cells a st).length ≤ 4 := by
          unfold vkCad3dSecSheetsForBase; split <;> simp <;> omega
        omega
    exact hG base1 0 hLP.2.2
  dsimp only [vkCad3dBuildAdjsAndSheets]
  simp only [List.map_nil, List.append_nil, List.length_nil, List.range_zero]
  refine ⟨by unfold atotalMaxCells; omega, by unfold atotalMaxAdjs; omega,
    by unfold atotalMaxSheets; omega⟩

private theorem vcyl_base53_samp_classify (b0 : Nat)
    (hbs0 : b0 < (vkCad3dBuildBase2D vccSphFibers).2.length)
    (hSmDim2 : ((vkCad3dBuildBase2D vccSphFibers).2[b0]'hbs0).dim2 = 2) :
    let samps := (vkCad3dBuildBase2D vccSphFibers).2
    let sm := samps[b0]'hbs0
    vkCad3dOpenBaseRegion vccXEv53 vccYSec53 sm.fiberIdx sm.yPos
      (CReal.ofRat (sm.sxQ : Rat) / (2 : CReal))
      (CReal.ofRat (sm.syQ : Rat) / (2 : CReal)) ∧
    ((∀ x y, vkCad3dOpenBaseRegion vccXEv53 vccYSec53 sm.fiberIdx sm.yPos x y →
        (25 : CReal) < x * x + y * y) ∨
     (∀ x y, vkCad3dOpenBaseRegion vccXEv53 vccYSec53 sm.fiberIdx sm.yPos x y →
        (9 : CReal) < x * x + y * y ∧ x * x + y * y < (25 : CReal)) ∨
     (∀ x y, vkCad3dOpenBaseRegion vccXEv53 vccYSec53 sm.fiberIdx sm.yPos x y →
        x * x + y * y < (9 : CReal))) := by
  let samps := (vkCad3dBuildBase2D vccSphFibers).2
  have hMetaS : ((List.range samps.length).all fun i =>
      let sm := samps.getD i default
      !(decide (sm.dim2 = 2)) ||
      (decide ((sm.fiberIdx = 0 ∧ sm.yPos = 0 ∧ sm.sxQ = -12 ∧ sm.syQ = 0) ∨
        (sm.fiberIdx = 10 ∧ sm.yPos = 0 ∧ sm.sxQ = 12 ∧ sm.syQ = 0) ∨
        (sm.fiberIdx = 2 ∧ sm.yPos = 0 ∧ sm.sxQ = -8 ∧ sm.syQ = -8) ∨
        (sm.fiberIdx = 2 ∧ sm.yPos = 2 ∧ sm.sxQ = -8 ∧ sm.syQ = 0) ∨
        (sm.fiberIdx = 2 ∧ sm.yPos = 4 ∧ sm.sxQ = -8 ∧ sm.syQ = 8) ∨
        (sm.fiberIdx = 8 ∧ sm.yPos = 0 ∧ sm.sxQ = 8 ∧ sm.syQ = -8) ∨
        (sm.fiberIdx = 8 ∧ sm.yPos = 2 ∧ sm.sxQ = 8 ∧ sm.syQ = 0) ∨
        (sm.fiberIdx = 8 ∧ sm.yPos = 4 ∧ sm.sxQ = 8 ∧ sm.syQ = 8)) ||
       decide ((sm.fiberIdx = 4 ∧ sm.yPos = 0 ∧ sm.sxQ = -3 ∧ sm.syQ = -12) ∨
        (sm.fiberIdx = 4 ∧ sm.yPos = 2 ∧ sm.sxQ = -3 ∧ sm.syQ = -8) ∨
        (sm.fiberIdx = 4 ∧ sm.yPos = 4 ∧ sm.sxQ = -3 ∧ sm.syQ = 0) ∨
        (sm.fiberIdx = 4 ∧ sm.yPos = 6 ∧ sm.sxQ = -3 ∧ sm.syQ = 8) ∨
        (sm.fiberIdx = 4 ∧ sm.yPos = 8 ∧ sm.sxQ = -3 ∧ sm.syQ = 12)) ||
       decide ((sm.fiberIdx = 6 ∧ sm.yPos = 0 ∧ sm.sxQ = 3 ∧ sm.syQ = -12) ∨
        (sm.fiberIdx = 6 ∧ sm.yPos = 2 ∧ sm.sxQ = 3 ∧ sm.syQ = -8) ∨
        (sm.fiberIdx = 6 ∧ sm.yPos = 4 ∧ sm.sxQ = 3 ∧ sm.syQ = 0) ∨
        (sm.fiberIdx = 6 ∧ sm.yPos = 6 ∧ sm.sxQ = 3 ∧ sm.syQ = 8) ∨
        (sm.fiberIdx = 6 ∧ sm.yPos = 8 ∧ sm.sxQ = 3 ∧ sm.syQ = 12)))) = true := by decide +kernel
  have h1 := List.all_eq_true.mp hMetaS b0 (List.mem_range.mpr hbs0)
  rw [vca_getD_eq_getElem samps b0 hbs0] at h1
  have hDimEq : (samps[b0]'hbs0).dim2 = 2 := hSmDim2
  simp only [hDimEq, decide_true, Bool.not_true, Bool.false_or, Bool.or_eq_true] at h1
  have hCases := h1.elim (fun h => h.elim (fun h1' => Or.inl (of_decide_eq_true h1'))
    (fun h2' => Or.inr (Or.inl (of_decide_eq_true h2'))))
    (fun h3' => Or.inr (Or.inr (of_decide_eq_true h3')))
  dsimp only
  rcases hCases with (⟨hf, hj, hsx, hsy⟩ | ⟨hf, hj, hsx, hsy⟩ | ⟨hf, hj, hsx, hsy⟩ |
      ⟨hf, hj, hsx, hsy⟩ | ⟨hf, hj, hsx, hsy⟩ | ⟨hf, hj, hsx, hsy⟩ | ⟨hf, hj, hsx, hsy⟩ |
      ⟨hf, hj, hsx, hsy⟩) | (⟨hf, hj, hsx, hsy⟩ | ⟨hf, hj, hsx, hsy⟩ | ⟨hf, hj, hsx, hsy⟩ |
      ⟨hf, hj, hsx, hsy⟩ | ⟨hf, hj, hsx, hsy⟩) | (⟨hf, hj, hsx, hsy⟩ | ⟨hf, hj, hsx, hsy⟩ |
      ⟨hf, hj, hsx, hsy⟩ | ⟨hf, hj, hsx, hsy⟩ | ⟨hf, hj, hsx, hsy⟩) <;>
    rw [hf, hj, hsx, hsy]
  · exact ⟨vcc_sample_in_base53_f0, Or.inl fun _ _ hR => vcc_base53_outer (Or.inl ⟨rfl, rfl⟩) hR⟩
  · exact ⟨vcc_sample_in_base53_f10, Or.inl fun _ _ hR =>
      vcc_base53_outer (Or.inr (Or.inl ⟨rfl, rfl⟩)) hR⟩
  · exact ⟨vcc_sample_in_base53_f2 0 (-8) (Or.inl ⟨rfl, rfl⟩), Or.inl fun _ _ hR =>
      vcc_base53_outer (Or.inr (Or.inr (Or.inl ⟨rfl, Or.inl rfl⟩))) hR⟩
  · exact ⟨vcc_sample_in_base53_f2 2 0 (Or.inr (Or.inl ⟨rfl, rfl⟩)), Or.inr (Or.inl fun _ _ hR =>
      vcc_base53_annulus (Or.inl ⟨rfl, rfl⟩) hR)⟩
  · exact ⟨vcc_sample_in_base53_f2 4 8 (Or.inr (Or.inr ⟨rfl, rfl⟩)), Or.inl fun _ _ hR =>
      vcc_base53_outer (Or.inr (Or.inr (Or.inl ⟨rfl, Or.inr rfl⟩))) hR⟩
  · exact ⟨vcc_sample_in_base53_f8 0 (-8) (Or.inl ⟨rfl, rfl⟩), Or.inl fun _ _ hR =>
      vcc_base53_outer (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, Or.inl rfl⟩)))) hR⟩
  · exact ⟨vcc_sample_in_base53_f8 2 0 (Or.inr (Or.inl ⟨rfl, rfl⟩)), Or.inr (Or.inl fun _ _ hR =>
      vcc_base53_annulus (Or.inr (Or.inl ⟨rfl, rfl⟩)) hR)⟩
  · exact ⟨vcc_sample_in_base53_f8 4 8 (Or.inr (Or.inr ⟨rfl, rfl⟩)), Or.inl fun _ _ hR =>
      vcc_base53_outer (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, Or.inr rfl⟩)))) hR⟩
  · exact ⟨vcc_sample_in_base53_f46 4 (-3) 0 (-12) (Or.inl ⟨rfl, rfl⟩) (Or.inl ⟨rfl, rfl⟩),
      Or.inl fun _ _ hR =>
        vcc_base53_outer (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, Or.inl rfl⟩))))) hR⟩
  · exact ⟨vcc_sample_in_base53_f46 4 (-3) 2 (-8) (Or.inl ⟨rfl, rfl⟩) (Or.inr (Or.inl ⟨rfl, rfl⟩)),
      Or.inr (Or.inl fun _ _ hR =>
        vcc_base53_annulus (Or.inr (Or.inr (Or.inl ⟨rfl, Or.inl rfl⟩))) hR)⟩
  · exact ⟨vcc_sample_in_base53_f46 4 (-3) 4 0 (Or.inl ⟨rfl, rfl⟩)
        (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))),
      Or.inr (Or.inr fun _ _ hR => vcc_base53_core (Or.inl ⟨rfl, rfl⟩) hR)⟩
  · exact ⟨vcc_sample_in_base53_f46 4 (-3) 6 8 (Or.inl ⟨rfl, rfl⟩)
        (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))),
      Or.inr (Or.inl fun _ _ hR =>
        vcc_base53_annulus (Or.inr (Or.inr (Or.inl ⟨rfl, Or.inr rfl⟩))) hR)⟩
  · exact ⟨vcc_sample_in_base53_f46 4 (-3) 8 12 (Or.inl ⟨rfl, rfl⟩)
        (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩)))),
      Or.inl fun _ _ hR =>
        vcc_base53_outer (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, Or.inr rfl⟩))))) hR⟩
  · exact ⟨vcc_sample_in_base53_f46 6 3 0 (-12) (Or.inr ⟨rfl, rfl⟩) (Or.inl ⟨rfl, rfl⟩),
      Or.inl fun _ _ hR =>
        vcc_base53_outer (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, Or.inl rfl⟩))))) hR⟩
  · exact ⟨vcc_sample_in_base53_f46 6 3 2 (-8) (Or.inr ⟨rfl, rfl⟩) (Or.inr (Or.inl ⟨rfl, rfl⟩)),
      Or.inr (Or.inl fun _ _ hR =>
        vcc_base53_annulus (Or.inr (Or.inr (Or.inr ⟨rfl, Or.inl rfl⟩))) hR)⟩
  · exact ⟨vcc_sample_in_base53_f46 6 3 4 0 (Or.inr ⟨rfl, rfl⟩)
        (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))),
      Or.inr (Or.inr fun _ _ hR => vcc_base53_core (Or.inr ⟨rfl, rfl⟩) hR)⟩
  · exact ⟨vcc_sample_in_base53_f46 6 3 6 8 (Or.inr ⟨rfl, rfl⟩)
        (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))),
      Or.inr (Or.inl fun _ _ hR =>
        vcc_base53_annulus (Or.inr (Or.inr (Or.inr ⟨rfl, Or.inr rfl⟩))) hR)⟩
  · exact ⟨vcc_sample_in_base53_f46 6 3 8 12 (Or.inr ⟨rfl, rfl⟩)
        (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩)))),
      Or.inl fun _ _ hR =>
        vcc_base53_outer (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, Or.inr rfl⟩))))) hR⟩

private theorem vcyl_find_cell_in_wf {base1 : List AtotalBaseCell2DModel}
    {cells : List AtotalCadCell3Model} {adjs : List AtotalCadAdjModel}
    (hWf : AtotalCadWf base1 cells adjs) {c : Nat} (hc : c < cells.length) :
    ∃ (b0 : Nat) (hb0 : b0 < base1.length) (k0 : Nat),
      k0 < (base1[b0]'hb0).stackLen ∧ c = (base1[b0]'hb0).stackFirst + k0 := by
  have hBaseWf := hWf.2.2.2.2.2.1; have hSum := hWf.2.2.2.2.2.2.1
  have hFind : ∀ n (_hn : n ≤ base1.length), c < atotalStackPrefixSum base1 n →
      ∃ (b : Nat) (hb : b < base1.length) (k : Nat),
        k < (base1[b]'hb).stackLen ∧ c = (base1[b]'hb).stackFirst + k := by
    intro n; induction n with
    | zero => intro _ hlt; simp [atotalStackPrefixSum] at hlt
    | succ m ih =>
      intro hm hlt; have hmLt : m < base1.length := by omega
      have hStep : atotalStackPrefixSum base1 (m + 1) =
          atotalStackPrefixSum base1 m + (base1[m]'hmLt).stackLen := by
        change atotalStackPrefixSum base1 m +
            (match base1[m]? with | none => 0 | some b => b.stackLen) = _
        rw [List.getElem?_eq_getElem hmLt]
      rw [hStep] at hlt
      by_cases hltm : c < atotalStackPrefixSum base1 m
      · exact ih (by omega) hltm
      · have hsf := (hBaseWf m hmLt).2.2.2.1
        exact ⟨m, hmLt, c - atotalStackPrefixSum base1 m, by omega, by rw [hsf]; omega⟩
  exact hFind base1.length (Nat.le_refl _) (by rw [hSum]; exact hc)


/-- Parametric delineability for capped vertical cylinders (`base0, samps, zStacks` passed as
opaque parameters so `whnf` never unfolds `vccSphFibers`). -/
private theorem vcyl_capped_delin
    {zA0 zA1 zB0 zB1 : Int} {zRoots : List VkCad3dZRootModel}
    {base0 base1 : List AtotalBaseCell2DModel} {samps : List VkCad3dBaseSample2DModel}
    {zStacks : List VkCad3dZStackInModel} {cells : List AtotalCadCell3Model}
    {adjs : List AtotalCadAdjModel} {sheets : List AtotalSheetModel}
    {zSecCyl : Nat → List (CReal × CReal → CReal)}
    (hZPos : 0 < zRoots.length)
    (hZInc : ∀ i j (hi : i < zRoots.length) (hj : j < zRoots.length), i < j →
      (zRoots[i]'hi).zVal < (zRoots[j]'hj).zVal)
    (hZMemA0 : ∃ r ∈ zRoots, r.zVal = zA0) (hZMemA1 : ∃ r ∈ zRoots, r.zVal = zA1)
    (hZMemB0 : ∃ r ∈ zRoots, r.zVal = zB0) (hZMemB1 : ∃ r ∈ zRoots, r.zVal = zB1)
    (hLenBS : base0.length = samps.length)
    (hB0Dim : ∀ b (hb0 : b < base0.length) (hbs : b < samps.length),
      (base0[b]'hb0).dim2 = (samps[b]'hbs).dim2)
    (hZAt : ∀ b (hbs : b < samps.length),
      (zStacks.getD b default).roots = if (samps[b]'hbs).dim2 < 2 then [] else zRoots)
    (hZSec : ∀ b, zSecCyl b =
      if (samps.getD b default).dim2 < 2 then []
      else zRoots.map fun (r : VkCad3dZRootModel) (_ : CReal × CReal) => CReal.ofRat (r.zVal : Rat))
    (hSampCl : ∀ b (hbs : b < samps.length), (samps[b]'hbs).dim2 = 2 →
      let sm := samps[b]'hbs
      vkCad3dOpenBaseRegion vccXEv53 vccYSec53 sm.fiberIdx sm.yPos
        (CReal.ofRat (sm.sxQ : Rat) / (2 : CReal))
        (CReal.ofRat (sm.syQ : Rat) / (2 : CReal)) ∧
      ((∀ x y, vkCad3dOpenBaseRegion vccXEv53 vccYSec53 sm.fiberIdx sm.yPos x y →
          (25 : CReal) < x * x + y * y) ∨
       (∀ x y, vkCad3dOpenBaseRegion vccXEv53 vccYSec53 sm.fiberIdx sm.yPos x y →
          (9 : CReal) < x * x + y * y ∧ x * x + y * y < (25 : CReal)) ∨
       (∀ x y, vkCad3dOpenBaseRegion vccXEv53 vccYSec53 sm.fiberIdx sm.yPos x y →
          x * x + y * y < (9 : CReal))))
    (hLiftEq : vkCad3dLiftAllStacks (vkCad3dAutoCappedCylSolid 5 zA0 zA1)
      (vkCad3dAutoCappedCylSolid 3 zB0 zB1) base0 samps zStacks = some (base1, cells))
    (hWf : AtotalCadWf base1 cells adjs) :
    let solA := vkCad3dAutoCappedCylSolid 5 zA0 zA1
    let solB := vkCad3dAutoCappedCylSolid 3 zB0 zB1
    let cx : VkCad3dComplexModel :=
      { base := base1, samples := samps, cells3 := cells, adjs := adjs, sheets := sheets }
    VkCad3dDelineable solA solB cx (vkCad3dCellRegion vccXEv53 vccYSec53 zSecCyl cx) := by
  let solA := vkCad3dAutoCappedCylSolid 5 zA0 zA1
  let solB := vkCad3dAutoCappedCylSolid 3 zB0 zB1
  let cx : VkCad3dComplexModel :=
    { base := base1, samples := samps, cells3 := cells, adjs := adjs, sheets := sheets }
  have hM := vcyl_lift_all_meta base0.length 0 0 base1 cells (Nat.zero_add _) hLiftEq
  dsimp only
  intro c hc hOp
  let cl := cells[c]'hc; let bc := base1.getD cl.baseId default
  obtain ⟨b0, hb0', k0, hk0, hEq0⟩ := vcyl_find_cell_in_wf hWf hc
  have hCP := (hWf.2.2.2.2.2.1 b0 hb0').2.2.2.2.2.2.2.2.2.2.2 k0 hk0 (by rw [← hEq0]; exact hc)
  have hCEq : cells[(base1[b0]'hb0').stackFirst + k0]'(by rw [← hEq0]; exact hc) = cl := by
    congr 1; exact hEq0.symm
  rw [hCEq] at hCP
  have hbEq : cl.baseId = b0 := hCP.2.1; have hspEq : cl.stackPos = k0 := hCP.2.2.1
  have hbcEq : bc = base1[b0]'hb0' := by
    dsimp only [bc]; rw [hbEq]; exact vca_getD_eq_getElem base1 b0 hb0'
  have hb00 : b0 < base0.length := hM.1 ▸ hb0'
  have hbs0 : b0 < samps.length := hLenBS ▸ hb00
  have hSmDim2 : (samps[b0]'hbs0).dim2 = 2 := by
    have h1 : (base1[b0]'hb0').dim2 = 2 := by
      have hBE : base1[cl.baseId]'hOp.2.1 = base1[b0]'hb0' := by congr 1
      rw [← hBE]; exact hOp.2.2.1
    have h2 := (hM.2.2.1 b0 hb0' (by omega)).1
    have hE : base0[0 + b0]'(by omega) = base0[b0]'hb00 := by congr 1; omega
    rw [hE] at h2; have := hB0Dim b0 hb00 hbs0; omega
  have hSmD : (samps.getD b0 default).dim2 = 2 := by
    rw [vca_getD_eq_getElem samps b0 hbs0]; exact hSmDim2
  have hNotLt2 : ¬ (samps.getD b0 default).dim2 < 2 := by rw [hSmD]; decide
  have hNotLt2' : ¬ (samps[b0]'hbs0).dim2 < 2 := by rw [hSmDim2]; decide
  have hZSecEq : zSecCyl cl.baseId = zRoots.map fun r _ => CReal.ofRat (r.zVal : Rat) := by
    rw [hbEq, hZSec b0]; simp only [hNotLt2, ↓reduceIte]
  have hREq : (zStacks.getD b0 default).roots = zRoots := by
    rw [hZAt b0 hbs0]; simp [hNotLt2']
  have hBcStackLen : bc.stackLen = 2 * zRoots.length + 1 := by
    have h1 := (hM.2.2.1 b0 hb0' ((Nat.zero_add b0).symm ▸ hb00)).2
    simp only [Nat.zero_add] at h1; rw [hbcEq, h1, hREq]
  constructor
  · intro hUnb p hp
    obtain ⟨_, _, _, _, _, hzLo, hzHi⟩ := hp; rw [hZSecEq] at hzLo hzHi
    rcases hUnb with h0 | h0
    · have hlt := hzHi (by rw [h0, Nat.zero_div, List.length_map]; exact hZPos)
      simp only [List.getElem_map] at hlt
      rw [vca_getElem_congr zRoots (i := cl.stackPos / 2) (j := 0)
        (by rw [h0, Nat.zero_div]; exact hZPos) hZPos (by rw [h0])] at hlt
      have hMinLe : ∀ z : Int, (∃ r ∈ zRoots, r.zVal = z) →
          CReal.ofRat ((zRoots[0]'hZPos).zVal : Rat) ≤ CReal.ofRat (z : Rat) := by
        intro z ⟨r, hr, hz⟩; subst hz; obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hr
        by_cases hk0 : k = 0
        · subst hk0; exact CReal.le_refl _
        · exact ((vca_ofRat_lt_iff _ _).mpr (Rat.intCast_lt_intCast.mpr
            (hZInc 0 k hZPos hk (by omega)))).1
      have hLA := hMinLe zA0 hZMemA0; have hLB := hMinLe zB0 hZMemB0
      exact ⟨vcyl_capped_out 5 zA0 zA1 p (Or.inr (Or.inl (by grind))),
        vcyl_capped_out 3 zB0 zB1 p (Or.inr (Or.inl (by grind)))⟩
    · have hSpVal : cl.stackPos = 2 * zRoots.length := by
        have : cl.stackPos + 1 = 2 * zRoots.length + 1 := h0.trans hBcStackLen; omega
      have hDiv : cl.stackPos / 2 = zRoots.length := by
        rw [hSpVal]; exact Nat.mul_div_right _ (by decide)
      have hgt := hzLo (by rw [hDiv]; exact hZPos)
        (by rw [List.length_map, hDiv]; exact Nat.sub_lt hZPos Nat.zero_lt_one)
      simp only [List.getElem_map] at hgt
      rw [vca_getElem_congr zRoots (i := cl.stackPos / 2 - 1) (j := zRoots.length - 1)
        (by rw [hDiv]; exact Nat.sub_lt hZPos Nat.zero_lt_one) (Nat.sub_lt hZPos Nat.zero_lt_one)
        (congrArg (· - 1) hDiv)] at hgt
      have hLeMax : ∀ z : Int, (∃ r ∈ zRoots, r.zVal = z) →
          CReal.ofRat (z : Rat) ≤
            CReal.ofRat
              ((zRoots[zRoots.length - 1]'(Nat.sub_lt hZPos Nat.zero_lt_one)).zVal : Rat) := by
        intro z ⟨r, hr, hz⟩; subst hz; obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hr
        by_cases hkL : k = zRoots.length - 1
        · subst hkL; exact CReal.le_refl _
        · exact ((vca_ofRat_lt_iff _ _).mpr (Rat.intCast_lt_intCast.mpr
            (hZInc k (zRoots.length - 1) hk (Nat.sub_lt hZPos Nat.zero_lt_one) (by omega)))).1
      have hHA := hLeMax zA1 hZMemA1; have hHB := hLeMax zB1 hZMemB1
      exact ⟨vcyl_capped_out 5 zA0 zA1 p (Or.inr (Or.inr (by grind))),
        vcyl_capped_out 3 zB0 zB1 p (Or.inr (Or.inr (by grind)))⟩
  · rintro ⟨hPos, hLt⟩
    have hLtZ : cl.stackPos + 1 < 2 * zRoots.length + 1 := by rw [← hBcStackLen]; exact hLt
    have hSec0 : cl.isSection = 0 := hOp.2.2.2
    have hEven : cl.stackPos % 2 = 0 := by rw [hspEq, ← hCP.2.2.2.1]; exact hSec0
    have hOne := hM.2.2.2 b0 hb0' k0 hk0 (by rw [Nat.sub_zero, ← hEq0]; exact hc)
    simp only [Nat.zero_add, Nat.sub_zero] at hOne; rw [hCEq, hREq] at hOne
    have hk0Pos : 0 < k0 := hspEq ▸ hPos
    have hk0LtZ : k0 + 1 < 2 * zRoots.length + 1 := hspEq ▸ hLtZ
    have hk0Ev : k0 % 2 = 0 := hspEq ▸ hEven
    obtain ⟨hIdx1, hIdx2, hIdx3⟩ := vca_mid_idx_lt k0 zRoots.length hk0Pos hk0Ev hk0LtZ
    have hZLoHi : cl.zLo = (zRoots[k0 / 2 - 1]'hIdx1).zVal ∧
        cl.zHi = (zRoots[k0 / 2]'hIdx2).zVal := by
      unfold vkCad3dLiftOneCell at hOne; dsimp only at hOne
      simp only [show k0 ≠ 0 by omega, show k0 + 1 ≠ 2 * zRoots.length + 1 by omega,
        show k0 % 2 ≠ 1 by omega, ↓reduceIte] at hOne
      split at hOne
      · cases hOne
      · simp only [Option.some.injEq] at hOne; rw [← hOne]; dsimp only
        rw [vca_getD_eq_getElem zRoots (k0 / 2 - 1) hIdx1,
            vca_getD_eq_getElem zRoots (k0 / 2) hIdx2]
        exact ⟨rfl, rfl⟩
    have hMidZ := vca_half_between _ _ (hZInc (k0 / 2 - 1) (k0 / 2) hIdx1 hIdx2 hIdx3)
    rw [← hZLoHi.1, ← hZLoHi.2] at hMidZ
    have hBaseClassify := hSampCl b0 hbs0 hSmDim2
    let sm := samps.getD cl.baseId default
    let p0 := vkCad3dRatPt3ToPt3 { xQ := sm.sxQ, yQ := sm.syQ, zQ := cl.zLo + cl.zHi, q := 2 }
    have hbCl : cl.baseId < samps.length := hbEq.symm ▸ hbs0
    have hSmCl : samps[cl.baseId]'hbCl = samps[b0]'hbs0 := vca_getElem_congr samps hbCl hbs0 hbEq
    have hSmGD : sm = samps[b0]'hbs0 := by
      dsimp only [sm]; rw [hbEq]; exact vca_getD_eq_getElem samps b0 hbs0
    have hP0Eq : p0 = (CReal.ofRat ((samps[b0]'hbs0).sxQ : Rat) / (2 : CReal),
        CReal.ofRat ((samps[b0]'hbs0).syQ : Rat) / (2 : CReal),
        CReal.ofRat ((cl.zLo + cl.zHi : Int) : Rat) / (2 : CReal)) := by
      dsimp only [p0]; rw [hSmGD]; exact vca_ratPt3_q2 _ _ _ 2 rfl
    have hP0In : vkCad3dCellRegion vccXEv53 vccYSec53 zSecCyl cx c p0 := by
      refine ⟨hc, hbCl, hSec0, by rw [hSmCl]; exact hSmDim2,
        by rw [hSmCl, hP0Eq]; exact hBaseClassify.1, ?_, ?_⟩
      · intro _ hlt'
        have hltZ : cl.stackPos / 2 - 1 < zRoots.length := by
          rw [hZSecEq, List.length_map] at hlt'; exact hlt'
        rw [vca_getElem_map_eq hZSecEq _ hlt' hltZ,
          vca_getElem_congr zRoots (i := cl.stackPos / 2 - 1) (j := k0 / 2 - 1)
            hltZ hIdx1 (by rw [hspEq]), hP0Eq]
        dsimp only; rw [← hZLoHi.1]; exact hMidZ.1
      · intro hhi'
        have hhiZ : cl.stackPos / 2 < zRoots.length := by
          rw [hZSecEq, List.length_map] at hhi'; exact hhi'
        rw [vca_getElem_map_eq hZSecEq _ hhi' hhiZ,
          vca_getElem_congr zRoots (i := cl.stackPos / 2) (j := k0 / 2)
            hhiZ hIdx2 (by rw [hspEq]), hP0Eq]
        dsimp only; rw [← hZLoHi.2]; exact hMidZ.2
    have hZSide : ∀ (p : Pt3), vkCad3dCellRegion vccXEv53 vccYSec53 zSecCyl cx c p →
        ∀ (z : Int), (∃ r ∈ zRoots, r.zVal = z) →
          (p.2.2 < CReal.ofRat (z : Rat) ↔ p0.2.2 < CReal.ofRat (z : Rat)) ∧
          (CReal.ofRat (z : Rat) < p.2.2 ↔ CReal.ofRat (z : Rat) < p0.2.2) ∧
          p.2.2 ≠ CReal.ofRat (z : Rat) := by
      intro p hp z ⟨r, hr, hz⟩; subst hz
      obtain ⟨_, _, _, _, _, hzL1, hzH1⟩ := hp; obtain ⟨_, _, _, _, _, hzL0, hzH0⟩ := hP0In
      exact vcyl_zroots_side zRoots (cl.stackPos / 2) p.2.2 p0.2.2 (CReal.ofRat (r.zVal : Rat))
        (by omega) ⟨r, hr, rfl⟩
        (fun h1 h2 => by
          have h := hzL1 h1 (by rw [hZSecEq, List.length_map]; exact h2)
          rwa [vca_getElem_map_eq hZSecEq _ _ h2] at h)
        (fun h2 => by
          have h := hzH1 (by rw [hZSecEq, List.length_map]; exact h2)
          rwa [vca_getElem_map_eq hZSecEq _ _ h2] at h)
        (fun h1 h2 => by
          have h := hzL0 h1 (by rw [hZSecEq, List.length_map]; exact h2)
          rwa [vca_getElem_map_eq hZSecEq _ _ h2] at h)
        (fun h2 => by
          have h := hzH0 (by rw [hZSecEq, List.length_map]; exact h2)
          rwa [vca_getElem_map_eq hZSecEq _ _ h2] at h)
        hZInc
    have hOneCylIff : ∀ (r z0 z1 : Int),
        (∃ r0 ∈ zRoots, r0.zVal = z0) → (∃ r1 ∈ zRoots, r1.zVal = z1) →
        (∀ p : Pt3, vkCad3dCellRegion vccXEv53 vccYSec53 zSecCyl cx c p →
          p.1 * p.1 + p.2.1 * p.2.1 < CReal.ofRat (r : Rat) * CReal.ofRat (r : Rat)) ∨
        (∀ p : Pt3, vkCad3dCellRegion vccXEv53 vccYSec53 zSecCyl cx c p →
          CReal.ofRat (r : Rat) * CReal.ofRat (r : Rat) < p.1 * p.1 + p.2.1 * p.2.1) →
        ∀ p : Pt3, vkCad3dCellRegion vccXEv53 vccYSec53 zSecCyl cx c p →
          (vkabSolidSet3 (vkCad3dAutoCappedCylSolid r z0 z1) p ↔
           vkabSolidSet3 (vkCad3dAutoCappedCylSolid r z0 z1) p0) ∧
          ∀ s ∈ (vkCad3dAutoCappedCylSolid r z0 z1).surfs,
            vkabSurfEvalReal s p ≠ (0 : CReal) := by
      intro r z0 z1 hm0 hm1 hRadSign p hp
      have hS0 := hZSide p hp z0 hm0; have hS1 := hZSide p hp z1 hm1
      have hNzSurfs : ∀ s ∈ (vkCad3dAutoCappedCylSolid r z0 z1).surfs,
          vkabSurfEvalReal s p ≠ (0 : CReal) := by
        intro s hs; unfold vkCad3dAutoCappedCylSolid at hs
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
        rcases hs with rfl | rfl | rfl
        · rw [vcyl_surf_eval]
          rcases hRadSign with hIn | hOut
          · have := hIn p hp; grind
          · have := hOut p hp; grind
        · rw [vcyl_hplane_eval, show CReal.ofRat ((-1 : Int) : Rat) = -(1 : CReal) from
            CReal.ofRat_neg 1]
          have := hS0.2.2; grind
        · rw [vcyl_hplane_eval, show CReal.ofRat ((1 : Int) : Rat) = (1 : CReal) from rfl]
          have := hS1.2.2; grind
      refine ⟨?_, hNzSurfs⟩
      rcases hRadSign with hRadIn | hRadOut
      · by_cases hZIn : CReal.ofRat (z0 : Rat) < p0.2.2 ∧ p0.2.2 < CReal.ofRat (z1 : Rat)
        · have hInP := vcyl_capped_in r z0 z1 p (hRadIn p hp)
            (hS0.2.1.mpr hZIn.1) (hS1.1.mpr hZIn.2)
          have hIn0 := vcyl_capped_in r z0 z1 p0 (hRadIn p0 hP0In) hZIn.1 hZIn.2
          exact ⟨fun _ => hIn0, fun _ => hInP⟩
        · have hOut0 : p0.2.2 < CReal.ofRat (z0 : Rat) ∨ CReal.ofRat (z1 : Rat) < p0.2.2 := by
            have hNe0 := (hZSide p0 hP0In z0 hm0).2.2
            have hNe1 := (hZSide p0 hP0In z1 hm1).2.2; grind
          have hOutP : p.2.2 < CReal.ofRat (z0 : Rat) ∨ CReal.ofRat (z1 : Rat) < p.2.2 :=
            hOut0.elim (fun h => Or.inl (hS0.1.mpr h)) (fun h => Or.inr (hS1.2.1.mpr h))
          exact ⟨fun h => absurd h (vcyl_capped_out r z0 z1 p (Or.inr hOutP)),
            fun h => absurd h (vcyl_capped_out r z0 z1 p0 (Or.inr hOut0))⟩
      · exact ⟨fun h => absurd h (vcyl_capped_out r z0 z1 p (Or.inl (hRadOut p hp))),
          fun h => absurd h (vcyl_capped_out r z0 z1 p0 (Or.inl (hRadOut p0 hP0In)))⟩
    have hRadA : (∀ p : Pt3, vkCad3dCellRegion vccXEv53 vccYSec53 zSecCyl cx c p →
          p.1 * p.1 + p.2.1 * p.2.1 <
            CReal.ofRat ((5 : Int) : Rat) * CReal.ofRat ((5 : Int) : Rat)) ∨
        (∀ p : Pt3, vkCad3dCellRegion vccXEv53 vccYSec53 zSecCyl cx c p →
          CReal.ofRat ((5 : Int) : Rat) * CReal.ofRat ((5 : Int) : Rat) <
            p.1 * p.1 + p.2.1 * p.2.1) := by
      rw [vcc_rat_sq5_i]
      rcases hBaseClassify.2 with hOut | hAnn | hCor
      · exact Or.inr fun p ⟨_, _, _, _, hB, _, _⟩ => hOut p.1 p.2.1 (by rwa [← hSmCl])
      · exact Or.inl fun p ⟨_, _, _, _, hB, _, _⟩ => (hAnn p.1 p.2.1 (by rwa [← hSmCl])).2
      · exact Or.inl fun p ⟨_, _, _, _, hB, _, _⟩ => by
          have := hCor p.1 p.2.1 (by rwa [← hSmCl]); grind
    have hRadB : (∀ p : Pt3, vkCad3dCellRegion vccXEv53 vccYSec53 zSecCyl cx c p →
          p.1 * p.1 + p.2.1 * p.2.1 <
            CReal.ofRat ((3 : Int) : Rat) * CReal.ofRat ((3 : Int) : Rat)) ∨
        (∀ p : Pt3, vkCad3dCellRegion vccXEv53 vccYSec53 zSecCyl cx c p →
          CReal.ofRat ((3 : Int) : Rat) * CReal.ofRat ((3 : Int) : Rat) <
            p.1 * p.1 + p.2.1 * p.2.1) := by
      rw [vcc_rat_sq3_i]
      rcases hBaseClassify.2 with hOut | hAnn | hCor
      · exact Or.inr fun p ⟨_, _, _, _, hB, _, _⟩ => by
          have := hOut p.1 p.2.1 (by rwa [← hSmCl]); grind
      · exact Or.inr fun p ⟨_, _, _, _, hB, _, _⟩ => (hAnn p.1 p.2.1 (by rwa [← hSmCl])).1
      · exact Or.inl fun p ⟨_, _, _, _, hB, _, _⟩ => hCor p.1 p.2.1 (by rwa [← hSmCl])
    have hA := hOneCylIff 5 zA0 zA1 hZMemA0 hZMemA1 hRadA
    have hB := hOneCylIff 3 zB0 zB1 hZMemB0 hZMemB1 hRadB
    exact ⟨hP0In, fun p hp => ⟨(hA p hp).1, (hB p hp).1⟩,
      fun s hs p hp => (hA p hp).2 s hs, fun s hs p hp => (hB p hp).2 s hs⟩

/-! ## 3. Flagship Unconditional Parametric Capped Cylinder Theorems -/

public section

/-- **1. Unconditional Infinite Parametric Curved Cylinder Pair Validity
(`vkCad3d_autonomous_capped_cyl_pair_valid`)**:
For **ANY** integer cap heights `-100 ≤ zA0 < zA1 ≤ 100` and `-100 ≤ zB0 < zB1 ≤ 100`,
the genuinely curved capped vertical circular cylinders `Cyl(5, [zA0, zA1])` vs `Cyl(3, [zB0, zB1])`
satisfy `VkCad3dAutoCurvedPairValid` UNCONDITIONALLY in `CReal³`! -/
theorem vkCad3d_autonomous_capped_cyl_pair_valid (zA0 zA1 zB0 zB1 : Int)
    (hA0 : -100 ≤ zA0) (hAA : zA0 < zA1) (hA1 : zA1 ≤ 100)
    (hB0 : -100 ≤ zB0) (hBB : zB0 < zB1) (hB1 : zB1 ≤ 100) :
    VkCad3dAutoCurvedPairValid
      (vkCad3dAutoCappedCylSolid 5 zA0 zA1)
      (vkCad3dAutoCappedCylSolid 3 zB0 zB1) := by
  let solA := vkCad3dAutoCappedCylSolid 5 zA0 zA1
  let solB := vkCad3dAutoCappedCylSolid 3 zB0 zB1
  have hVA := vcyl_surf_valid 5 zA0 zA1 (by decide) (by decide) hA0 (by omega) (by omega) hA1
  have hVB := vcyl_surf_valid 3 zB0 zB1 (by decide) (by decide) hB0 (by omega) (by omega) hB1
  have hRawEq : vkCad3dCollectXEvents solA solB [] =
      vkCad3dCollectXEvents (vkCad3dAutoCappedCylSolid 5 0 1)
        (vkCad3dAutoCappedCylSolid 3 0 1) [] := rfl
  have hRawAll : ∀ e ∈ vkCad3dCollectXEvents solA solB [], vkCad3dRatEventValid e := by
    rw [hRawEq]
    have hB : (vkCad3dCollectXEvents (vkCad3dAutoCappedCylSolid 5 0 1)
        (vkCad3dAutoCappedCylSolid 3 0 1) []).all (fun e =>
        decide (1 ≤ e.den ∧ e.den ≤ vkCad3dMaxDen ∧
          -vkCad3dMaxNum ≤ e.num ∧ e.num ≤ vkCad3dMaxNum)) = true := by decide +kernel
    intro e he; unfold vkCad3dRatEventValid; exact of_decide_eq_true (List.all_eq_true.mp hB e he)
  have hFibEq := vcyl_fibers_eq zA0 zA1 zB0 zB1
  have hFibV : VkCad3dFibersValid vccSphFibers :=
    vkCad3d_autonomous_concentric_spheres_valid.2.2.2.2.2.2.2.2.2.2.1
  let rawZ : List VkCad3dZRootModel :=
    [{ zVal := zA0, surfId := 1 }, { zVal := zA1, surfId := 2 },
     { zVal := zB0, surfId := 1 }, { zVal := zB1, surfId := 2 }]
  let zRoots := vkCad3dSortDedupZRoots rawZ
  have hZStrict := vkCad3d_sort_dedup_zroots_strict rawZ
  have hZLenLe4 : zRoots.length ≤ 4 := hZStrict.1
  have hZInc : ∀ i j (hi : i < zRoots.length) (hj : j < zRoots.length), i < j →
      (zRoots[i]'hi).zVal < (zRoots[j]'hj).zVal := hZStrict.2.2.2
  have hZMemA0 : ∃ r ∈ zRoots, r.zVal = zA0 :=
    (hZStrict.2.2.1 zA0).mpr ⟨{ zVal := zA0, surfId := 1 }, by simp [rawZ], rfl⟩
  have hZMemA1 : ∃ r ∈ zRoots, r.zVal = zA1 :=
    (hZStrict.2.2.1 zA1).mpr ⟨{ zVal := zA1, surfId := 2 }, by simp [rawZ], rfl⟩
  have hZMemB0 : ∃ r ∈ zRoots, r.zVal = zB0 :=
    (hZStrict.2.2.1 zB0).mpr ⟨{ zVal := zB0, surfId := 1 }, by simp [rawZ], rfl⟩
  have hZMemB1 : ∃ r ∈ zRoots, r.zVal = zB1 :=
    (hZStrict.2.2.1 zB1).mpr ⟨{ zVal := zB1, surfId := 2 }, by simp [rawZ], rfl⟩
  have hZPos : 0 < zRoots.length := by
    obtain ⟨r, hr, _⟩ := hZMemA0; exact List.length_pos_of_mem hr
  have hZInB : ∀ r ∈ zRoots, vkCad3dInZRoot r.zVal ∧ r.surfId < 2 ^ 32 := by
    intro r hr; have hIn := hZStrict.2.1 r hr
    simp only [rawZ, List.mem_cons, List.not_mem_nil, or_false] at hIn
    unfold vkCad3dInZRoot vkCad3dZRootBound
    rcases hIn with rfl | rfl | rfl | rfl <;> exact ⟨by dsimp only; omega, by dsimp only; decide⟩
  have hSolveZ : ∀ sm : VkCad3dBaseSample2DModel,
      (vkCad3dSolveZStackAuto solA solB sm).roots = if sm.dim2 < 2 then [] else zRoots := by
    intro sm; unfold vkCad3dSolveZStackAuto; split
    · rfl
    · rw [vcyl_cellZ 5 zA0 zA1 _ _ hA0 (by omega) (by omega) hA1,
        vcyl_cellZ 3 zB0 zB1 _ _ hB0 (by omega) (by omega) hB1]; rfl
  let base0 := (vkCad3dBuildBase2D vccSphFibers).1
  let samps := (vkCad3dBuildBase2D vccSphFibers).2
  let zStacks := samps.map (vkCad3dSolveZStackAuto solA solB)
  have hLenBS : base0.length = samps.length := by decide +kernel
  have hZValAll : ∀ (b : Nat) (hb : b < zStacks.length), VkCad3dZStackValid (zStacks[b]'hb) := by
    intro b hb
    have hAt : (zStacks[b]'hb).roots = if (samps[b]'(by simpa [zStacks] using hb)).dim2 < 2
        then [] else zRoots := by simp only [zStacks, List.getElem_map]; exact hSolveZ _
    refine ⟨by rw [hAt]; split; simp; unfold vkCad3dMaxZRoots; omega, fun i hi => ?_⟩
    rw [hAt] at hi
    by_cases hd : (samps[b]'(by simpa [zStacks] using hb)).dim2 < 2
    · simp [hd] at hi
    · have hi' : i < zRoots.length := by simpa [hd] using hi
      have hEqR : (zStacks[b]'hb).roots = zRoots := by simpa [hd] using hAt
      have hGet : (zStacks[b]'hb).roots[i]'(by rw [hEqR]; exact hi') = zRoots[i]'hi' := by
        generalize hL : (zStacks[b]'hb).roots = l at hEqR ⊢; subst hEqR; rfl
      rw [hGet]
      refine ⟨(hZInB _ (List.getElem_mem hi')).1, (hZInB _ (List.getElem_mem hi')).2, fun hp => ?_⟩
      have hGetP : (zStacks[b]'hb).roots[i - 1]'(by rw [hEqR]; omega) = zRoots[i - 1]'(by omega) :=
        by generalize hL : (zStacks[b]'hb).roots = l at hEqR ⊢; subst hEqR; rfl
      rw [hGetP]; exact hZInc (i - 1) i (by omega) hi' (by omega)
  obtain ⟨base1, cells, hLiftEq⟩ := vcyl_lift_all_some zA0 zA1 zB0 zB1 hA0 hAA hA1 hB0 hBB hB1
  let adjs := (vkCad3dBuildAdjsAndSheets base1 cells [] []).1
  let sheets := (vkCad3dBuildAdjsAndSheets base1 cells [] []).2
  let cx : VkCad3dComplexModel :=
    { base := base1, samples := samps, cells3 := cells, adjs := adjs, sheets := sheets }
  let zSecCyl : Nat → List (CReal × CReal → CReal) := fun b =>
    if (samps.getD b default).dim2 < 2 then []
    else zRoots.map fun (r : VkCad3dZRootModel) (_ : CReal × CReal) => CReal.ofRat (r.zVal : Rat)
  let wCyl : VkCad3dFiberGeomWitness solA solB vccSphFibers zStacks :=
    { xEv := vccXEv53, ySec := vccYSec53, zSec := zSecCyl
      hxLen := by decide +kernel, hxInc := vccXEv53_inc
      hyLen := fun f hf => by
        have h11 : f < 11 := by
          have hL : vccSphFibers.length = 11 := by decide +kernel
          omega
        have hAll : ((List.range 11).all fun k =>
            decide ((vccSphFibers.getD k default).yVals.length =
              if k = 2 ∨ k = 8 then 2 else if k = 4 ∨ k = 6 then 4 else 0)) = true := by
          decide +kernel
        have hEq := of_decide_eq_true (List.all_eq_true.mp hAll f (List.mem_range.mpr h11))
        rw [vca_getD_eq_getElem vccSphFibers f hf] at hEq; rw [hEq]
        match f with | 2 | 8 | 4 | 6 | 0 | 1 | 3 | 5 | 7 | 9 | 10 => rfl | _ + 11 => omega
      hyCont := fun f j hf hfe hj x hx ε hε =>
        vccYSec53_cont f j (by
          have hL : vccSphFibers.length = 11 := by decide +kernel
          omega) hfe hj x hx ε hε
      hyInc := fun f i j hf hfe hi hj x hx hij =>
        vccYSec53_inc f i j (by
          have hL : vccSphFibers.length = 11 := by decide +kernel
          omega) hfe hi hj x hx hij
      hzLen := fun b hb => by
        have hbs : b < samps.length := by simpa [zStacks] using hb
        dsimp only [zSecCyl]; rw [vca_getD_eq_getElem samps b hbs]
        simp only [zStacks, List.getElem_map, hSolveZ]
        by_cases hd : (samps[b]'hbs).dim2 < 2 <;> simp [hd]
      hzCont := fun b k _ hk _ _ hdim _ ε hε =>
        ⟨(1 : CReal), vca_zero_lt_one, fun _ _ _ _ => by
          have hge2 : ¬ (samps.getD b default).dim2 < 2 := by
            have hd2 : (samps.getD b default).dim2 = 2 := hdim; omega
          have hZeq : zSecCyl b = zRoots.map fun r _ => CReal.ofRat (r.zVal : Rat) := by
            dsimp only [zSecCyl]; simp only [hge2, ↓reduceIte]
          have hk' : k < zRoots.length := by
            have h1 := hk; rw [hZeq, List.length_map] at h1; exact h1
          rw [vca_getElem_map_eq hZeq k hk hk', CReal.sub_self, CReal.mul_zero]
          have := vca_mul_lt_left hε hε; rwa [CReal.mul_zero] at this⟩
      hzInc := fun b i j _ hi hj _ _ hdim _ hij => by
        have hge2 : ¬ (samps.getD b default).dim2 < 2 := by
          have hd2 : (samps.getD b default).dim2 = 2 := hdim; omega
        have hZeq : zSecCyl b = zRoots.map fun r _ => CReal.ofRat (r.zVal : Rat) := by
          dsimp only [zSecCyl]; simp only [hge2, ↓reduceIte]
        have hi' : i < zRoots.length := by have h1 := hi; rw [hZeq, List.length_map] at h1; exact h1
        have hj' : j < zRoots.length := by have h1 := hj; rw [hZeq, List.length_map] at h1; exact h1
        rw [vca_getElem_map_eq hZeq i hi hi', vca_getElem_map_eq hZeq j hj hj']
        exact (vca_ofRat_lt_iff _ _).mpr
          (Rat.intCast_lt_intCast.mpr (hZInc i j hi' hj' hij)) }
  have hBnds := vcyl_complex_bounds (fun b hb => by
    have hbz : b < zStacks.length := by
      simp only [zStacks, List.length_map]; change b < base0.length at hb; omega
    rw [vca_getD_eq_getElem zStacks b hbz]; simp only [zStacks, List.getElem_map, hSolveZ]
    split; simp; exact hZLenLe4) hLiftEq
  have hBuildCx : vkCad3dBuildComplex solA solB vccSphFibers zStacks [] [] = some cx := by
    unfold vkCad3dBuildComplex; dsimp only [base0, samps]; rw [hLiftEq]
  have hAutoEq : vkCad3dBuildComplexAuto solA solB [] = some cx := by
    unfold vkCad3dBuildComplexAuto
    have hSA : vkCad3dAutoSolidSupported solA = true :=
      List.all_eq_true.mpr fun s hs => (hVA.2 s hs).2.2
    have hSB : vkCad3dAutoSolidSupported solB = true :=
      List.all_eq_true.mpr fun s hs => (hVB.2 s hs).2.2
    have hFne : vccSphFibers.isEmpty = false := by decide +kernel
    change (if !vkCad3dAutoSolidSupported solA || !vkCad3dAutoSolidSupported solB then none
      else if (vkCad3dBuildAutonomousFibers solA solB
        (vkCad3dSortDedupEvents (vkCad3dCollectXEvents solA solB []))).isEmpty then none
      else _) = some cx
    rw [hSA, hSB, hFibEq, hFne]; simpa using hBuildCx
  have hZLenEq : zStacks.length = base0.length := by simp [zStacks, hLenBS]
  have hWf := (vkCad3d_build_complex_wf hFibV hZLenEq hZValAll hVA.1 hVB.1 hBuildCx
    hBnds.1 hBnds.2.1 hBnds.2.2 ⟨by simp, fun _ ha => by simp at ha⟩
    ⟨by simp, fun _ hs => by simp at hs⟩).1
  have hB0Dim : ∀ b (hb0 : b < base0.length) (hbs : b < samps.length),
      (base0[b]'hb0).dim2 = (samps[b]'hbs).dim2 := by
    have hAllD : ((List.range base0.length).all fun i =>
        decide ((base0.getD i default).dim2 = (samps.getD i default).dim2)) = true := by
      decide +kernel
    intro b hb0 hbs
    have := of_decide_eq_true (List.all_eq_true.mp hAllD b (List.mem_range.mpr hb0))
    rwa [vca_getD_eq_getElem base0 b hb0, vca_getD_eq_getElem samps b hbs] at this
  have hDelin := vcyl_capped_delin (sheets := sheets) hZPos hZInc hZMemA0 hZMemA1 hZMemB0 hZMemB1
    hLenBS hB0Dim
    (fun b hbs => by
      rw [vca_map_getD_eq samps (vkCad3dSolveZStackAuto solA solB) b hbs,
        vca_getD_eq_getElem samps b hbs]
      exact hSolveZ _)
    (fun _ => rfl) vcyl_base53_samp_classify hLiftEq hWf
  refine ⟨hVA.1, hVB.1, by simp [vkCad3dAutoCappedCylSolid, vkCad3dMaxSurfsProj],
    by simp [vkCad3dAutoCappedCylSolid, vkCad3dMaxSurfsProj], hVA.2, hVB.2,
    by rw [hRawEq]; decide +kernel, by rw [hRawEq]; decide +kernel, hRawAll,
    by rw [hRawEq]; decide +kernel, by rw [hFibEq]; exact hFibV,
    by rw [hFibEq]; exact hZValAll,
    fun cx' h' => by rw [hAutoEq, Option.some.injEq] at h'; subst h'; exact hBnds, ?_⟩
  unfold VkCad3dAutoCurvedDelineable; dsimp only; rw [hFibEq]
  exact ⟨base1, cells, hLiftEq, wCyl, hDelin⟩

/-- **2. Unconditional Infinite Parametric Capped Cylinder `SetEq3` Theorem
(`vkCad3d_autonomous_capped_cyl_set3`)**:
For ALL `-100 ≤ zA0 < zA1 ≤ 100`, `-100 ≤ zB0 < zB1 ≤ 100`, and ALL `op ≤ 2` (`UNION`, `INTER`,
`DIFF`), the autonomous 3D Collins CAD pipeline succeeds and certifies exact Requicha `SetEq3` +
2-chain flux conservation on the curved capped cylinders `Cyl(5, [zA0, zA1])` vs
`Cyl(3, [zB0, zB1])`! -/
theorem vkCad3d_autonomous_capped_cyl_set3 (zA0 zA1 zB0 zB1 : Int) (op : Nat)
    (hA0 : -100 ≤ zA0) (hAA : zA0 < zA1) (hA1 : zA1 ≤ 100)
    (hB0 : -100 ≤ zB0) (hBB : zB0 < zB1) (hB1 : zB1 ≤ 100) (hop : op ≤ 2) :
    let solA := vkCad3dAutoCappedCylSolid 5 zA0 zA1
    let solB := vkCad3dAutoCappedCylSolid 3 zB0 zB1
    let evs := vkCad3dSortDedupEvents (vkCad3dCollectXEvents solA solB [])
    let fibers := vkCad3dBuildAutonomousFibers solA solB evs
    let samps := (vkCad3dBuildBase2D fibers).2
    let zStacks := samps.map (vkCad3dSolveZStackAuto solA solB)
    ∃ (cx : VkCad3dComplexModel) (res : AtotalPipelineResult)
      (w : VkCad3dFiberGeomWitness solA solB fibers zStacks),
      vkCad3dBuildComplexAuto solA solB [] = some cx ∧
      vkCad3dBuildAutonomous solA solB [] op = some res ∧
      AtotalCadWf cx.base cx.cells3 cx.adjs ∧
      SetEq3 (atotalKeptSolidSet3 cx.base res.cells3 (vkCad3dCellRegion w.xEv w.ySec w.zSec cx))
        (RegOp (atotalOpOfNat op) (vkabSolidSet3 solA) (vkabSolidSet3 solB)) ∧
      (∀ fluxFn : Nat → CReal,
        atotalTotalCellsFlux res.cells3 fluxFn cx.sheets =
          atotalTotalBoundaryFlux fluxFn res.bndFaces) :=
  vkCad3d_autonomous_curved_delineable_total_and_sound
    (vkCad3d_autonomous_capped_cyl_pair_valid zA0 zA1 zB0 zB1 hA0 hAA hA1 hB0 hBB hB1) hop

/-! ## 4. 100% `#assert_std3` Guard on Every Public Declaration -/

#assert_std3 vkCad3d_autonomous_capped_cyl_pair_valid
#assert_std3 vkCad3d_autonomous_capped_cyl_set3

end

end LeanQbe.T.Examples.BRep.Proofs
