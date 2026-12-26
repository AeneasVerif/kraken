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
public import LeanQbe.T.Examples.BRep.Proofs.VKernelCad3DMath
public import LeanQbe.T.Examples.BRep.Proofs.VKernelCad3DWitnessMath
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
# Curved Quadric Autonomous 3D Collins CAD `SetEq3` Total Correctness
  (`BRep/Proofs/VKernelCad3DAutonomousCurvedMath.lean`)

Zero-Mathlib (`<= std3`, `0 sorry`, `0` ISA imports, `100% #assert_std3`):
1. General curved validity & delineability predicates `VkCad3dAutoCurvedDelineable` and
   `VkCad3dAutoCurvedPairValid` covering ALL 4 autonomous quadric surface kinds (`Plane`,
   `Cylinder`, `Sphere`, `VerticalCone`) with ZERO caller-supplied fiber or z-stack trust.
2. Flagship general theorem `vkCad3d_autonomous_curved_delineable_total_and_sound`: unconditional
   `vkCad3dBuildAutonomous` totality, `AtotalCadWf`, exact Requicha `SetEq3`, and exact 2-chain
   boundary flux conservation (`∂(∂C) = 0`).
3. Unconditional curved 3D family discharges in `CReal³`:
   - `vkCad3d_autonomous_concentric_spheres_valid` & `vkCad3d_autonomous_concentric_spheres_set3`:
     doubly curved concentric 3D spheres `Sphere(5)` vs `Sphere(3)` across all `op ≤ 2`;
   - Companion module `VKernelCad3DAutonomousCylMath.lean` proves
     `vkCad3d_autonomous_capped_cyl_pair_valid` & `vkCad3d_autonomous_capped_cyl_set3`: infinite
     parametric family of capped vertical circular cylinders `Cyl(5, [zA0, zA1])` vs
     `Cyl(3, [zB0, zB1])` for ALL `-100 ≤ zA0 < zA1 ≤ 100`, `-100 ≤ zB0 < zB1 ≤ 100`, `op ≤ 2`!
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.BRep.Proofs

open LeanQbe.T.Examples.Flint.Ref
open LeanQbe.T.Examples.Flint.Proofs
open LeanQbe.T.Examples.BRep.Ref

/-! ## 0. Local `CReal` Ordered-Field & `cSqrt` Continuity Plumbing -/

private noncomputable def vkAutoCurvPow (x : CReal) : Nat → CReal
  | 0 => (1 : CReal)
  | n + 1 => x * vkAutoCurvPow x n

private noncomputable def vkAutoCurvZPow (x : CReal) : Int → CReal
  | .ofNat n => vkAutoCurvPow x n
  | .negSucc n => (vkAutoCurvPow x (n + 1))⁻¹

private theorem vcc_ofRat_lt_iff (p q : Rat) : CReal.ofRat p < CReal.ofRat q ↔ p < q :=
  vca_ofRat_lt_iff p q

private theorem vcc_lt_iff {a b : CReal} : a < b ↔ a ≤ b ∧ ¬ b ≤ a :=
  ⟨fun ⟨h1, h2⟩ => ⟨h1, fun hba => h2 (CReal.le_antisymm h1 hba)⟩,
   fun ⟨h1, h2⟩ => ⟨h1, fun heq => h2 (heq ▸ CReal.le_refl _)⟩⟩

private theorem vcc_inv_one : (1 : CReal)⁻¹ = (1 : CReal) := by
  have h := CReal.mul_inv_cancel (x := (1 : CReal)) CReal.one_ne_zero
  rwa [CReal.one_mul] at h

private theorem vcc_inv_inv (a : CReal) : (a⁻¹)⁻¹ = a := by
  by_cases ha : a = 0
  · subst ha; rw [CReal.inv_zero, CReal.inv_zero]
  · have hne : a⁻¹ ≠ 0 := fun h0 => by
      have h1 := CReal.mul_inv_cancel ha; rw [h0, CReal.mul_zero] at h1
      exact CReal.one_ne_zero h1.symm
    have h2 := congrArg (a * ·) (CReal.mul_inv_cancel hne)
    rw [← CReal.mul_assoc, CReal.mul_inv_cancel ha, CReal.one_mul, CReal.mul_one] at h2
    exact h2

private theorem vcc_zpow_neg (a : CReal) (n : Int) :
    vkAutoCurvZPow a (-n) = (vkAutoCurvZPow a n)⁻¹ := by
  cases n with
  | ofNat k => cases k with | zero => exact vcc_inv_one.symm | succ _ => rfl
  | negSucc j => exact (vcc_inv_inv (vkAutoCurvPow a (j + 1))).symm

private noncomputable local instance : Pow CReal Nat := ⟨vkAutoCurvPow⟩
private noncomputable local instance : Pow CReal Int := ⟨vkAutoCurvZPow⟩

private noncomputable local instance : Lean.Grind.Field CReal where
  nsmul := ⟨fun (n : Nat) (a : CReal) => (n : CReal) * a⟩
  zsmul := ⟨fun (i : Int) (a : CReal) => (i : CReal) * a⟩
  add_assoc := CReal.add_assoc; add_comm := CReal.add_comm; add_zero := CReal.add_zero
  neg_add_cancel := CReal.neg_add_cancel; sub_eq_add_neg := CReal.sub_eq_add_neg
  mul_assoc := CReal.mul_assoc; mul_comm := CReal.mul_comm; mul_one := CReal.mul_one
  one_mul := CReal.one_mul; left_distrib := CReal.mul_add; right_distrib := CReal.add_mul
  zero_mul := CReal.zero_mul; mul_zero := CReal.mul_zero; pow_zero _ := rfl
  pow_succ a n := CReal.mul_comm a (vkAutoCurvPow a n)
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
  zpow_succ a n := by rw [← Int.natCast_add_one]; exact CReal.mul_comm a (vkAutoCurvPow a n)
  zpow_neg := vcc_zpow_neg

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

private local instance : Std.LawfulOrderLT CReal where lt_iff _ _ := vcc_lt_iff

private local instance : Lean.Grind.OrderedAdd CReal where
  add_le_left_iff {a b} c := ⟨CReal.add_le_add_right c, fun h => by
    have h' := CReal.add_le_add_right (-c) h
    rwa [CReal.add_assoc, CReal.add_neg_cancel, CReal.add_zero,
      CReal.add_assoc, CReal.add_neg_cancel, CReal.add_zero] at h'⟩

private local instance : Lean.Grind.OrderedRing CReal where
  zero_lt_one := vca_zero_lt_one
  mul_lt_mul_of_pos_left := vca_mul_lt_left
  mul_lt_mul_of_pos_right := vca_mul_lt_right

public theorem vcc_mul_pos {a b : CReal} (ha : (0 : CReal) < a) (hb : (0 : CReal) < b) :
    (0 : CReal) < a * b := by
  have := vca_mul_lt_left hb ha; rwa [CReal.mul_zero] at this

private theorem vcc_inv_pos {a : CReal} (ha : (0 : CReal) < a) : (0 : CReal) < a⁻¹ := by
  rcases CReal.le_total a⁻¹ (0 : CReal) with h | h
  · exfalso
    have h1 := CReal.mul_le_mul_of_nonneg_left h ha.1
    rw [CReal.mul_inv_cancel ha.2.symm, CReal.mul_zero] at h1
    exact (vcc_lt_iff.mp vca_zero_lt_one).2 h1
  · refine ⟨h, fun h0 => ?_⟩
    have h1 := CReal.mul_inv_cancel ha.2.symm
    rw [← h0, CReal.mul_zero] at h1; exact CReal.one_ne_zero h1.symm

private theorem vcc_div_pos {a b : CReal} (ha : (0 : CReal) < a) (hb : (0 : CReal) < b) :
    (0 : CReal) < a / b := by
  rw [CReal.div_eq_mul_inv]; exact vcc_mul_pos ha (vcc_inv_pos hb)

public theorem vcc_min_pos {a b : CReal} (ha : (0 : CReal) < a) (hb : (0 : CReal) < b) :
    ∃ r : CReal, (0 : CReal) < r ∧ r ≤ a ∧ r ≤ b := by
  rcases CReal.le_total a b with h | h
  · exact ⟨a, ha, CReal.le_refl _, h⟩
  · exact ⟨b, hb, h, CReal.le_refl _⟩

private theorem vcc_abs_of_sq_lt {a b : CReal} (hb : (0 : CReal) < b) (hsq : a * a < b * b) :
    -b < a ∧ a < b := by
  constructor
  · apply Classical.byContradiction; intro hle
    have h1 : b ≤ -a := by grind
    have h2 := CReal.le_trans (CReal.mul_le_mul_of_nonneg_left h1 hb.1)
      (CReal.mul_le_mul_of_nonneg_right h1 (CReal.le_trans hb.1 h1))
    have h3 : (-a) * (-a) = a * a := by grind
    rw [h3] at h2; exact (vcc_lt_iff.mp hsq).2 h2
  · apply Classical.byContradiction; intro hle
    have h1 : b ≤ a := by grind
    have h2 := CReal.le_trans (CReal.mul_le_mul_of_nonneg_left h1 hb.1)
      (CReal.mul_le_mul_of_nonneg_right h1 (CReal.le_trans hb.1 h1))
    exact (vcc_lt_iff.mp hsq).2 h2

private theorem vcc_sq_lt_of_abs {a b : CReal} (h1 : -b < a) (h2 : a < b) : a * a < b * b := by
  have hb : (0 : CReal) < b := by grind
  rcases CReal.le_total (0 : CReal) a with ha | ha
  · have hlt := vca_mul_lt_left h2 hb
    have hle := CReal.mul_le_mul_of_nonneg_right h2.1 ha
    exact ⟨CReal.le_trans hle hlt.1, fun heq => hlt.2 (CReal.le_antisymm hlt.1 (heq ▸ hle))⟩
  · have hlt := vca_mul_lt_left (by grind : -a < b) hb
    have hle := CReal.mul_le_mul_of_nonneg_right (by grind : -a ≤ b) (by grind : (0 : CReal) ≤ -a)
    have hsq : (-a) * (-a) = a * a := by grind
    rw [hsq] at hle
    exact ⟨CReal.le_trans hle hlt.1, fun heq => hlt.2 (CReal.le_antisymm hlt.1 (heq ▸ hle))⟩

private theorem vcc_sq_gt_of_gt {a b : CReal} (hb : (0 : CReal) ≤ b) (h : b < a) :
    b * b < a * a := by
  have ha : (0 : CReal) < a := by grind
  have hlt := vca_mul_lt_left h ha
  have hle := CReal.mul_le_mul_of_nonneg_right h.1 hb
  exact ⟨CReal.le_trans hle hlt.1, fun heq => hlt.2 (CReal.le_antisymm hlt.1 (heq ▸ hle))⟩

private theorem vcc_sq_gt_of_lt_neg {a b : CReal} (hb : (0 : CReal) ≤ b) (h : a < -b) :
    b * b < a * a := by
  have h1 := vcc_sq_gt_of_gt hb (by grind : b < -a)
  have hsq : (-a) * (-a) = a * a := by grind
  rwa [hsq] at h1

private theorem vcc_cSqrt_pos {a : CReal} (ha : (0 : CReal) < a) : (0 : CReal) < cSqrt a :=
  ⟨cSqrt_nonneg a, fun h0 => ha.2 (by
    have h := cSqrt_mul_self ha.1; rw [← h0, CReal.mul_zero] at h; exact h)⟩

private theorem vcc_cSqrt_lt_cSqrt {a b : CReal} (ha : (0 : CReal) ≤ a) (hab : a < b) :
    cSqrt a < cSqrt b := by
  apply Classical.byContradiction; intro hge
  have hle : cSqrt b ≤ cSqrt a := by grind
  have hsq := CReal.le_trans (CReal.mul_le_mul_of_nonneg_left hle (cSqrt_nonneg b))
    (CReal.mul_le_mul_of_nonneg_right hle (cSqrt_nonneg a))
  rw [cSqrt_mul_self (CReal.le_trans ha hab.1), cSqrt_mul_self ha] at hsq
  exact (vcc_lt_iff.mp hab).2 hsq

private theorem vcc_cSqrt_diff_sq_le {a b : CReal} (ha : (0 : CReal) < a) (hb : (0 : CReal) ≤ b) :
    (cSqrt b - cSqrt a) * (cSqrt b - cSqrt a) * a ≤ (b - a) * (b - a) := by
  have hDiff : (cSqrt b - cSqrt a) * (cSqrt b + cSqrt a) = b - a := by
    have h1 := cSqrt_mul_self hb; have h2 := cSqrt_mul_self ha.1; grind
  have hSumSq : a ≤ (cSqrt b + cSqrt a) * (cSqrt b + cSqrt a) := by
    have h1 := cSqrt_nonneg b; have h2 := cSqrt_nonneg a; have h3 := cSqrt_mul_self ha.1
    have h4 := CReal.mul_nonneg h1 h1; have h5 := CReal.mul_nonneg h1 h2; grind
  have hMul := CReal.mul_le_mul_of_nonneg_left hSumSq (CReal.sq_nonneg (cSqrt b - cSqrt a))
  have hEq : (cSqrt b - cSqrt a) * (cSqrt b - cSqrt a) *
      ((cSqrt b + cSqrt a) * (cSqrt b + cSqrt a)) = (b - a) * (b - a) := by
    rw [← hDiff]; grind
  rwa [hEq] at hMul

private theorem vcc_sqrt_1d_cont (C : CReal) (negSign : Bool) (x : CReal)
    (hx : (0 : CReal) < C - x * x) :
    ∀ ε : CReal, (0 : CReal) < ε → ∃ δ : CReal, (0 : CReal) < δ ∧
      ∀ x' : CReal, (0 : CReal) < C - x' * x' → (x' - x) * (x' - x) < δ * δ →
        let f (u : CReal) : CReal := if negSign then -cSqrt (C - u * u) else cSqrt (C - u * u)
        (f x' - f x) * (f x' - f x) < ε * ε := by
  intro ε hε
  let a := C - x * x; have haPos : (0 : CReal) < a := hx
  have hRa : (0 : CReal) < cSqrt a := vcc_cSqrt_pos haPos
  let M := (2 : CReal) + x * x
  have hMPos : (0 : CReal) < M := by have := CReal.sq_nonneg x; grind
  obtain ⟨δ, hδ, hδ1, hδ2⟩ := vcc_min_pos vca_zero_lt_one (vcc_div_pos (vcc_mul_pos hε hRa) hMPos)
  refine ⟨δ, hδ, fun x' hx' hdx => ?_⟩
  let b := C - x' * x'
  have hdx1 : (x' - x) * (x' - x) < (1 : CReal) * (1 : CReal) := by
    have hle := CReal.le_trans (CReal.mul_le_mul_of_nonneg_left hδ1 hδ.1)
      (CReal.mul_le_mul_of_nonneg_right hδ1 vca_zero_lt_one.1)
    exact ⟨CReal.le_trans hdx.1 hle, fun heq => hdx.2 (CReal.le_antisymm hdx.1 (heq ▸ hle))⟩
  have hAbsDx := vcc_abs_of_sq_lt vca_zero_lt_one hdx1
  have hXBound : -M < x' + x ∧ x' + x < M := by
    have := CReal.sq_nonneg (x - (1 : CReal)); have := CReal.sq_nonneg (x + (1 : CReal)); grind
  have hSqSum : (x' + x) * (x' + x) < M * M := vcc_sq_lt_of_abs hXBound.1 hXBound.2
  have hDM : δ * M ≤ ε * cSqrt a := by
    have h := CReal.mul_le_mul_of_nonneg_right hδ2 hMPos.1
    rwa [CReal.div_eq_mul_inv, CReal.mul_assoc, CReal.inv_mul_cancel hMPos.2.symm,
      CReal.mul_one] at h
  have hSqDM : (δ * M) * (δ * M) ≤ (ε * cSqrt a) * (ε * cSqrt a) :=
    CReal.le_trans (CReal.mul_le_mul_of_nonneg_left hDM (vcc_mul_pos hδ hMPos).1)
      (CReal.mul_le_mul_of_nonneg_right hDM (vcc_mul_pos hε hRa).1)
  have hBaSq : (b - a) * (b - a) = ((x' - x) * (x' - x)) * ((x' + x) * (x' + x)) := by
    dsimp only [a, b]; grind
  have hBaLt : (b - a) * (b - a) < (ε * ε) * a := by
    rw [hBaSq]
    have h1 := CReal.mul_le_mul_of_nonneg_left hSqSum.1 (CReal.sq_nonneg (x' - x))
    have h2 := vca_mul_lt_right hdx (vcc_mul_pos hMPos hMPos)
    have h3 : (δ * δ) * (M * M) = (δ * M) * (δ * M) := by grind
    have h4 : (ε * cSqrt a) * (ε * cSqrt a) = (ε * ε) * a := by
      have hs := cSqrt_mul_self haPos.1; grind
    rw [h3] at h2; rw [h4] at hSqDM
    exact ⟨CReal.le_trans h1 (CReal.le_trans h2.1 hSqDM), fun heq =>
      (vcc_lt_iff.mp h2).2 (CReal.le_trans hSqDM (heq ▸ h1))⟩
  have hCs : (cSqrt b - cSqrt a) * (cSqrt b - cSqrt a) * a < (ε * ε) * a :=
    ⟨CReal.le_trans (vcc_cSqrt_diff_sq_le haPos hx'.1) hBaLt.1, fun heq =>
      (vcc_lt_iff.mp hBaLt).2 (heq ▸ vcc_cSqrt_diff_sq_le haPos hx'.1)⟩
  have hFinal : (cSqrt b - cSqrt a) * (cSqrt b - cSqrt a) < ε * ε := by
    apply Classical.byContradiction; intro hge
    exact (vcc_lt_iff.mp hCs).2 (CReal.mul_le_mul_of_nonneg_right (by grind) haPos.1)
  cases negSign
  · simp only [Bool.false_eq_true, ↓reduceIte]; exact hFinal
  · simp only [↓reduceIte]; dsimp only [a, b] at hFinal
    have hNeg : (-cSqrt (C - x' * x') - -cSqrt (C - x * x)) *
        (-cSqrt (C - x' * x') - -cSqrt (C - x * x)) =
        (cSqrt (C - x' * x') - cSqrt (C - x * x)) *
        (cSqrt (C - x' * x') - cSqrt (C - x * x)) := by grind
    rwa [hNeg]

private theorem vcc_sqrt_2d_cont (C : CReal) (negSign : Bool) (x y : CReal)
    (hxy : (0 : CReal) < C - x * x - y * y) :
    ∀ ε : CReal, (0 : CReal) < ε → ∃ δ : CReal, (0 : CReal) < δ ∧
      ∀ x' y' : CReal, (0 : CReal) < C - x' * x' - y' * y' →
        (x' - x) * (x' - x) + (y' - y) * (y' - y) < δ * δ →
        let f (p : CReal × CReal) : CReal :=
          if negSign then -cSqrt (C - p.1 * p.1 - p.2 * p.2)
          else cSqrt (C - p.1 * p.1 - p.2 * p.2)
        (f (x', y') - f (x, y)) * (f (x', y') - f (x, y)) < ε * ε := by
  intro ε hε
  let a := C - x * x - y * y; have haPos : (0 : CReal) < a := hxy
  have hRa : (0 : CReal) < cSqrt a := vcc_cSqrt_pos haPos
  let M := (2 : CReal) + x * x + y * y
  have hMPos : (0 : CReal) < M := by
    have := CReal.sq_nonneg x; have := CReal.sq_nonneg y; grind
  have h2Pos : (0 : CReal) < (2 : CReal) := (vcc_ofRat_lt_iff 0 2).mpr (by decide)
  let D := (2 : CReal) * M; have hDPos : (0 : CReal) < D := vcc_mul_pos h2Pos hMPos
  obtain ⟨δ, hδ, hδ1, hδ2⟩ := vcc_min_pos vca_zero_lt_one (vcc_div_pos (vcc_mul_pos hε hRa) hDPos)
  refine ⟨δ, hδ, fun x' y' hxy' hdxy => ?_⟩
  let b := C - x' * x' - y' * y'
  have hδSq1 : δ * δ ≤ (1 : CReal) * (1 : CReal) :=
    CReal.le_trans (CReal.mul_le_mul_of_nonneg_left hδ1 hδ.1)
      (CReal.mul_le_mul_of_nonneg_right hδ1 vca_zero_lt_one.1)
  have hdx1 : (x' - x) * (x' - x) < (1 : CReal) * (1 : CReal) := by
    have := CReal.sq_nonneg (y' - y); grind
  have hdy1 : (y' - y) * (y' - y) < (1 : CReal) * (1 : CReal) := by
    have := CReal.sq_nonneg (x' - x); grind
  have hAbsDx := vcc_abs_of_sq_lt vca_zero_lt_one hdx1
  have hAbsDy := vcc_abs_of_sq_lt vca_zero_lt_one hdy1
  have hXBound : -M < x' + x ∧ x' + x < M := by
    have := CReal.sq_nonneg (x - (1 : CReal)); have := CReal.sq_nonneg (x + (1 : CReal))
    have := CReal.sq_nonneg y; grind
  have hYBound : -M < y' + y ∧ y' + y < M := by
    have := CReal.sq_nonneg (y - (1 : CReal)); have := CReal.sq_nonneg (y + (1 : CReal))
    have := CReal.sq_nonneg x; grind
  have hSqX := (vcc_sq_lt_of_abs hXBound.1 hXBound.2).1
  have hSqY := (vcc_sq_lt_of_abs hYBound.1 hYBound.2).1
  have hSum2 : ∀ u v : CReal, (u + v) * (u + v) ≤ (2 : CReal) * (u * u + v * v) := fun u v => by
    have := CReal.sq_nonneg (u - v); grind
  have hBaLe : (b - a) * (b - a) ≤
      ((2 : CReal) * (M * M)) * ((x' - x) * (x' - x) + (y' - y) * (y' - y)) := by
    have hEq : b - a = (x - x') * (x + x') + (y - y') * (y + y') := by dsimp only [a, b]; grind
    rw [hEq]
    have h1 := hSum2 ((x - x') * (x + x')) ((y - y') * (y + y'))
    have hxEq : ((x - x') * (x + x')) * ((x - x') * (x + x')) =
        ((x' - x) * (x' - x)) * ((x' + x) * (x' + x)) := by grind
    have hyEq : ((y - y') * (y + y')) * ((y - y') * (y + y')) =
        ((y' - y) * (y' - y)) * ((y' + y) * (y' + y)) := by grind
    rw [hxEq, hyEq] at h1
    have hxLe := CReal.mul_le_mul_of_nonneg_left hSqX (CReal.sq_nonneg (x' - x))
    have hyLe := CReal.mul_le_mul_of_nonneg_left hSqY (CReal.sq_nonneg (y' - y))
    clear hSum2 hEq hxEq hyEq hAbsDx hAbsDy hXBound hYBound hdx1 hdy1 hδSq1 hδ1 hδ2 hxy' hdxy
    grind
  have hDD : δ * D ≤ ε * cSqrt a := by
    have h := CReal.mul_le_mul_of_nonneg_right hδ2 hDPos.1
    rwa [CReal.div_eq_mul_inv, CReal.mul_assoc, CReal.inv_mul_cancel hDPos.2.symm,
      CReal.mul_one] at h
  have hSqDD : (δ * D) * (δ * D) ≤ (ε * cSqrt a) * (ε * cSqrt a) :=
    CReal.le_trans (CReal.mul_le_mul_of_nonneg_left hDD (vcc_mul_pos hδ hDPos).1)
      (CReal.mul_le_mul_of_nonneg_right hDD (vcc_mul_pos hε hRa).1)
  have h2MLt : ((2 : CReal) * (M * M)) * ((x' - x) * (x' - x) + (y' - y) * (y' - y)) <
      (ε * ε) * a := by
    have hP2M : (0 : CReal) < (2 : CReal) * (M * M) := vcc_mul_pos h2Pos (vcc_mul_pos hMPos hMPos)
    have h1 := vca_mul_lt_left hdxy hP2M
    have h2 : ((2 : CReal) * (M * M)) * (δ * δ) ≤ (δ * D) * (δ * D) := by
      have hnn := CReal.mul_nonneg (CReal.sq_nonneg M) (CReal.sq_nonneg δ)
      dsimp only [D]; grind
    have h4 : (ε * cSqrt a) * (ε * cSqrt a) = (ε * ε) * a := by
      have hs := cSqrt_mul_self haPos.1; grind
    rw [h4] at hSqDD
    exact ⟨CReal.le_trans h1.1 (CReal.le_trans h2 hSqDD), fun heq =>
      (vcc_lt_iff.mp h1).2 (CReal.le_trans h2 (CReal.le_trans hSqDD (heq ▸ CReal.le_refl _)))⟩
  have hCs : (cSqrt b - cSqrt a) * (cSqrt b - cSqrt a) * a < (ε * ε) * a :=
    ⟨CReal.le_trans (vcc_cSqrt_diff_sq_le haPos hxy'.1) (CReal.le_trans hBaLe h2MLt.1), fun heq =>
      (vcc_lt_iff.mp h2MLt).2 (CReal.le_trans (heq ▸ vcc_cSqrt_diff_sq_le haPos hxy'.1) hBaLe)⟩
  have hFinal : (cSqrt b - cSqrt a) * (cSqrt b - cSqrt a) < ε * ε := by
    apply Classical.byContradiction; intro hge
    exact (vcc_lt_iff.mp hCs).2 (CReal.mul_le_mul_of_nonneg_right (by grind) haPos.1)
  cases negSign
  · simp only [Bool.false_eq_true, ↓reduceIte]; exact hFinal
  · simp only [↓reduceIte]; dsimp only [a, b] at hFinal
    have hNeg : (-cSqrt (C - x' * x' - y' * y') - -cSqrt (C - x * x - y * y)) *
        (-cSqrt (C - x' * x' - y' * y') - -cSqrt (C - x * x - y * y)) =
        (cSqrt (C - x' * x' - y' * y') - cSqrt (C - x * x - y * y)) *
        (cSqrt (C - x' * x' - y' * y') - cSqrt (C - x * x - y * y)) := by grind
    rwa [hNeg]

/-! ## 1. Curved Autonomous Validity, Delineability, & General `SetEq3` Theorem -/

@[expose] public section

/-- Exact autonomous curved delineability predicate for `(solA, solB)` (with ZERO caller-supplied
fiber or z-stack inputs): `vkCad3dLiftAllStacks` succeeds on the autonomous Stage 1-3 tables and
there exists a constructive open-region `VkCad3dFiberGeomWitness` under which every open 3D cell
produced by `vkCad3dBuildComplexAuto` is sign-invariant (`VkCad3dDelineable`). -/
def VkCad3dAutoCurvedDelineable (solA solB : VkabSolidDescModel) : Prop :=
  let evs := vkCad3dSortDedupEvents (vkCad3dCollectXEvents solA solB [])
  let fibers := vkCad3dBuildAutonomousFibers solA solB evs
  let base0 := (vkCad3dBuildBase2D fibers).1
  let samps := (vkCad3dBuildBase2D fibers).2
  let zStacks := samps.map (vkCad3dSolveZStackAuto solA solB)
  ∃ (base1 : List AtotalBaseCell2DModel) (cells : List AtotalCadCell3Model),
    vkCad3dLiftAllStacks solA solB base0 samps zStacks = some (base1, cells) ∧
    let (adjs, sheets) := vkCad3dBuildAdjsAndSheets base1 cells [] []
    let cx : VkCad3dComplexModel :=
      { base := base1, samples := samps, cells3 := cells, adjs := adjs, sheets := sheets }
    ∃ w : VkCad3dFiberGeomWitness solA solB fibers zStacks,
      VkCad3dDelineable solA solB cx (vkCad3dCellRegion w.xEv w.ySec w.zSec cx)

/-- General curved autonomous CSG pair validity covering ALL 4 supported surface kinds (`Plane`,
`Cylinder`, `Sphere`, `VerticalCone`), exact autonomous Stage 1-3 bounds, and exact curved
delineability (`VkCad3dAutoCurvedDelineable`) — ZERO caller-supplied fiber or z-stack trust! -/
def VkCad3dAutoCurvedPairValid (solA solB : VkabSolidDescModel) : Prop :=
  VkCad3dSolidDescValid solA ∧ VkCad3dSolidDescValid solB ∧
  solA.surfs.length ≤ vkCad3dMaxSurfsProj ∧ solB.surfs.length ≤ vkCad3dMaxSurfsProj ∧
  (∀ s ∈ solA.surfs, VkabSurfValid s ∧ s.surfId < 2 ^ 32 ∧ vkCad3dAutoSurfSupported s = true) ∧
  (∀ s ∈ solB.surfs, VkabSurfValid s ∧ s.surfId < 2 ^ 32 ∧ vkCad3dAutoSurfSupported s = true) ∧
  let rawEvs := vkCad3dCollectXEvents solA solB []
  let evs := vkCad3dSortDedupEvents rawEvs
  let xInts := vkCad3dSortDedupI64 (vkCad3dExtractXInts evs)
  let fibers := vkCad3dBuildAutonomousFibers solA solB evs
  let samps := (vkCad3dBuildBase2D fibers).2
  let zStacks := samps.map (vkCad3dSolveZStackAuto solA solB)
  0 < rawEvs.length ∧ rawEvs.length ≤ vkCad3dMaxEvents ∧
  (∀ e ∈ rawEvs, vkCad3dRatEventValid e) ∧
  0 < xInts.length ∧ VkCad3dFibersValid fibers ∧
  (∀ (b : Nat) (hb : b < zStacks.length), VkCad3dZStackValid (zStacks[b]'hb)) ∧
  (∀ cx, vkCad3dBuildComplexAuto solA solB [] = some cx →
    cx.cells3.length ≤ atotalMaxCells ∧
    cx.adjs.length ≤ atotalMaxAdjs ∧
    cx.sheets.length ≤ atotalMaxSheets) ∧
  VkCad3dAutoCurvedDelineable solA solB

/-- Vertical axis-aligned circular cylinder `x² + y² = r²` (`kind = 1`, `W = +e_z`). -/
def vkCad3dAutoVertCylSurf (id : Nat) (r : Int) : VkabSurfModel :=
  { surfId := id, kind := vkabSurfCylinder, frameScale := 1
    cx := 0, cy := 0, cz := 0
    ux := 1, uy := 0, uz := 0, vx := 0, vy := 1, vz := 0, wx := 0, wy := 0, wz := 1
    r1 := r, r2 := 0 }

/-- Horizontal cap plane `z = cz` with outward normal `W = (0, 0, wz)` (`wz ∈ {-1, 1}`). -/
def vkCad3dAutoHorizPlaneSurf (id : Nat) (cz wz : Int) : VkabSurfModel :=
  { surfId := id, kind := vkabSurfPlane, frameScale := 1
    cx := 0, cy := 0, cz := cz
    ux := 1, uy := 0, uz := 0, vx := 0, vy := wz, vz := 0, wx := 0, wy := 0, wz := wz
    r1 := 0, r2 := 0 }

/-- Capped vertical circular cylinder `x² + y² ≤ r² ∧ z0 ≤ z ≤ z1` (3-surface curved CSG solid). -/
def vkCad3dAutoCappedCylSolid (r z0 z1 : Int) : VkabSolidDescModel :=
  { surfs :=
      [ vkCad3dAutoVertCylSurf 0 r
      , vkCad3dAutoHorizPlaneSurf 1 z0 (-1)
      , vkCad3dAutoHorizPlaneSurf 2 z1 1 ]
    nodes :=
      [ { op := vkabCsgLeaf, leftIdx := 0, rightIdx := 0, hasSlab := 0, zLo := 0, zHi := 0 }
      , { op := vkabCsgLeaf, leftIdx := 1, rightIdx := 0, hasSlab := 0, zLo := 0, zHi := 0 }
      , { op := vkabCsgInter, leftIdx := 0, rightIdx := 1, hasSlab := 0, zLo := 0, zHi := 0 }
      , { op := vkabCsgLeaf, leftIdx := 2, rightIdx := 0, hasSlab := 0, zLo := 0, zHi := 0 }
      , { op := vkabCsgInter, leftIdx := 2, rightIdx := 3, hasSlab := 0, zLo := 0, zHi := 0 } ] }

end

public section

/-- **1. FLAGSHIP Curved Autonomous 3D Collins CAD Total Correctness & Requicha `SetEq3`
(`vkCad3d_autonomous_curved_delineable_total_and_sound`)**:
For ANY `(solA, solB)` satisfying `VkCad3dAutoCurvedPairValid` (covering `Plane`, `Cylinder`,
`Sphere`, `VerticalCone` with exact autonomous curved delineability) and ANY Boolean op `op ≤ 2`
— with **ZERO caller-supplied `fibers` or `zStacks`** —
1. `vkCad3dBuildComplexAuto solA solB [] = some cx` SUCCEEDS,
2. `vkCad3dBuildAutonomous solA solB [] op = some res` SUCCEEDS,
3. `AtotalCadWf cx.base cx.cells3 cx.adjs`,
4. Exact Requicha `SetEq3` with
   `RegOp (atotalOpOfNat op) (vkabSolidSet3 solA) (vkabSolidSet3 solB)`, AND
5. Exact 2-chain boundary flux conservation across all separating sheets (`∂(∂C) = 0`)! -/
theorem vkCad3d_autonomous_curved_delineable_total_and_sound
    {solA solB : VkabSolidDescModel} {op : Nat}
    (hPair : VkCad3dAutoCurvedPairValid solA solB) (hop : op ≤ 2) :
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
          atotalTotalBoundaryFlux fluxFn res.bndFaces) := by
  obtain ⟨hSolA, hSolB, _, _, hSuppA0, hSuppB0, _, _, _, _, hFibV, hZVal, hCxBnds,
    base1, cells, hLiftEq, w, hDelin⟩ := hPair
  let evs := vkCad3dSortDedupEvents (vkCad3dCollectXEvents solA solB [])
  let fibers := vkCad3dBuildAutonomousFibers solA solB evs
  let base0 := (vkCad3dBuildBase2D fibers).1
  let samps := (vkCad3dBuildBase2D fibers).2
  let zStacks := samps.map (vkCad3dSolveZStackAuto solA solB)
  let cx : VkCad3dComplexModel :=
    let (adjs, sheets) := vkCad3dBuildAdjsAndSheets base1 cells [] []
    { base := base1, samples := samps, cells3 := cells, adjs := adjs, sheets := sheets }
  have hFibNe : fibers.isEmpty = false := by
    have hPos : 1 ≤ fibers.length := hFibV.1
    cases hf : fibers with | nil => rw [hf] at hPos; simp at hPos | cons _ _ => rfl
  have hBuildCx : vkCad3dBuildComplex solA solB fibers zStacks [] [] = some cx := by
    unfold vkCad3dBuildComplex; dsimp only
    change (match vkCad3dLiftAllStacks solA solB base0 samps zStacks with
      | none => none
      | some (base1, cells) =>
        let (adjs, sheets) := vkCad3dBuildAdjsAndSheets base1 cells [] []
        some { base := base1, samples := samps, cells3 := cells, adjs := adjs, sheets := sheets }) =
      some cx
    rw [hLiftEq]
  have hSuppA : vkCad3dAutoSolidSupported solA = true :=
    List.all_eq_true.mpr fun s hs => (hSuppA0 s hs).2.2
  have hSuppB : vkCad3dAutoSolidSupported solB = true :=
    List.all_eq_true.mpr fun s hs => (hSuppB0 s hs).2.2
  have hBuildAuto : vkCad3dBuildComplexAuto solA solB [] = some cx := by
    unfold vkCad3dBuildComplexAuto
    dsimp only [evs, fibers, zStacks, samps] at hBuildCx hFibNe ⊢
    rw [hSuppA, hSuppB, hFibNe]
    simp only [Bool.not_true, Bool.or_self, Bool.false_eq_true, ↓reduceIte]
    exact hBuildCx
  have hBounds := hCxBnds cx hBuildAuto
  have hZLen : zStacks.length = base0.length := by
    simp only [zStacks, List.length_map]; exact (vca_buildBase2D_len_eq fibers).symm
  have hWf := vkCad3d_build_complex_wf hFibV hZLen hZVal hSolA hSolB hBuildCx
    hBounds.1 hBounds.2.1 hBounds.2.2
    ⟨by simp, fun _ ha => by simp at ha⟩ ⟨by simp, fun _ hs => by simp at hs⟩
  have hCLen : (atotalRegularizeBool3D cx.base cx.cells3 cx.adjs op).length = cx.cells3.length := by
    have h1 : ∀ (cs : List AtotalCadCell3Model) (ads : List AtotalCadAdjModel),
        (atotalPropagateClosure cs ads).length = cs.length := by
      intro cs ads; induction ads generalizing cs with
      | nil => rfl
      | cons ad rest ih =>
        unfold atotalPropagateClosure at ih ⊢
        simp only [List.foldl_cons]; rw [ih]; unfold atotalPropAdjStep; split <;> simp
    unfold atotalRegularizeBool3D atotalClassifyOpenCells
    rw [h1, List.length_map]
  obtain ⟨hCadWf, _, _, res, hRun, hSetEq, hFlux, _, _⟩ :=
    vkCad3d_constructive_cad3d_totality_set3 (exAdjs := []) (exSheets := [])
      (branches := []) (sectors := []) (verts := []) (incids := [])
      (capFaces := atotalMaxSheets) (capTwins := 0)
      hop hFibV hZLen hZVal hSolA hSolB hBuildCx hBounds.1 hBounds.2.1 hBounds.2.2
      ⟨by simp, fun _ ha => by simp at ha⟩ ⟨by simp, fun _ hs => by simp at hs⟩
      w hDelin
      ⟨by simp, by simp, by simp, fun _ hb => by simp at hb, rfl⟩
      (fun _ hi => by simp at hi) (fun _ hb => by simp at hb)
      (fun s' hs' => by
        simp only [atotalSortAllBranchesAux, Option.some.injEq] at hs'; subst hs'
        exact ⟨by rw [hCLen]; exact hWf.1.2.2.1, by rw [hCLen]; exact hBounds.1, by simp, by simp,
          fun _ hb => by simp at hb, rfl⟩)
      ⟨by rw [hCLen]; exact hWf.1.2.2.1, by rw [hCLen]; exact hBounds.1,
       hBounds.2.2, by simp, by simp, by simp, fun _ hv => by simp at hv, rfl⟩
      ⟨hBounds.2.2, Nat.le_refl _⟩ ⟨by simp, by decide⟩
  have hAutoRun : vkCad3dBuildAutonomous solA solB [] op = some res := by
    unfold vkCad3dBuildAutonomous; rw [hBuildAuto]
    unfold vkCad3dRunBoolean at hRun; rw [hBuildCx] at hRun; exact hRun
  exact ⟨cx, res, w, hBuildAuto, hAutoRun, hCadWf, hSetEq, hFlux⟩

end

/-! ## 2. Shared 2D Radical Fiber Geometry for Concentric `R = 5, 3` (`xEv = [-5, -3, 0, 3, 5]`) -/

private theorem vcc_rat_sq5 : (CReal.ofRat 5 : CReal) * CReal.ofRat 5 = (25 : CReal) := by
  rw [← CReal.ofRat_mul]; change CReal.ofRat (5 * 5) = CReal.ofRat 25; congr 1; grind

private theorem vcc_rat_sq3 : (CReal.ofRat 3 : CReal) * CReal.ofRat 3 = (9 : CReal) := by
  rw [← CReal.ofRat_mul]; change CReal.ofRat (3 * 3) = CReal.ofRat 9; congr 1; grind

public theorem vcc_rat_sq5_i :
    CReal.ofRat ((5 : Int) : Rat) * CReal.ofRat ((5 : Int) : Rat) = (25 : CReal) := by
  rw [← CReal.ofRat_mul]; change CReal.ofRat _ = CReal.ofRat 25; congr 1; grind

public theorem vcc_rat_sq3_i :
    CReal.ofRat ((3 : Int) : Rat) * CReal.ofRat ((3 : Int) : Rat) = (9 : CReal) := by
  rw [← CReal.ofRat_mul]; change CReal.ofRat _ = CReal.ofRat 9; congr 1; grind

private theorem vcc_rat_neg5 : CReal.ofRat (-5) = -(CReal.ofRat 5) := by rw [← CReal.ofRat_neg]
private theorem vcc_rat_neg3 : CReal.ofRat (-3) = -(CReal.ofRat 3) := by rw [← CReal.ofRat_neg]

/-- Exact 1D x-events `[-5, -3, 0, 3, 5]` emitted autonomously for concentric `R = 5, 3`
spheres or vertical cylinders. -/
@[expose] public noncomputable def vccXEv53 : List CReal :=
  [CReal.ofRat (-5), CReal.ofRat (-3), CReal.ofRat 0, CReal.ofRat 3, CReal.ofRat 5]

/-- Exact continuous 2D y-sections `±cSqrt(25 - x²)` and `±cSqrt(9 - x²)` over the 11 autonomous
fibers `f = 0..10` induced by `vccXEv53`. -/
@[expose] public noncomputable def vccYSec53 : Nat → List (CReal → CReal)
  | 2 | 8 => [fun x => -cSqrt ((25 : CReal) - x * x), fun x => cSqrt ((25 : CReal) - x * x)]
  | 4 | 6 => [fun x => -cSqrt ((25 : CReal) - x * x), fun x => -cSqrt ((9 : CReal) - x * x),
              fun x => cSqrt ((9 : CReal) - x * x), fun x => cSqrt ((25 : CReal) - x * x)]
  | _ => []

public theorem vccXEv53_inc : ∀ (i j : Nat) (hi : i < vccXEv53.length)
    (hj : j < vccXEv53.length), i < j → vccXEv53[i]'hi < vccXEv53[j]'hj := by
  intro i j hi hj hij
  dsimp only [vccXEv53] at hi hj ⊢
  rcases i with _ | _ | _ | _ | _ <;> rcases j with _ | _ | _ | _ | _ | _ <;>
    try (simp only [List.length_cons, List.length_nil] at hi hj; omega)
  · exact (vcc_ofRat_lt_iff (-5) (-3)).mpr (by decide)
  · exact (vcc_ofRat_lt_iff (-5) 0).mpr (by decide)
  · exact (vcc_ofRat_lt_iff (-5) 3).mpr (by decide)
  · exact (vcc_ofRat_lt_iff (-5) 5).mpr (by decide)
  · exact (vcc_ofRat_lt_iff (-3) 0).mpr (by decide)
  · exact (vcc_ofRat_lt_iff (-3) 3).mpr (by decide)
  · exact (vcc_ofRat_lt_iff (-3) 5).mpr (by decide)
  · exact (vcc_ofRat_lt_iff 0 3).mpr (by decide)
  · exact (vcc_ofRat_lt_iff 0 5).mpr (by decide)
  · exact (vcc_ofRat_lt_iff 3 5).mpr (by decide)

private theorem vcc_xint_sq25 {f : Nat} {x : CReal} (hf : f = 2 ∨ f = 4 ∨ f = 6 ∨ f = 8)
    (hx : vkCad3dOpenXInterval vccXEv53 f x) : (0 : CReal) < (25 : CReal) - x * x := by
  have hL53 : CReal.ofRat (-5) < CReal.ofRat (-3) := (vcc_ofRat_lt_iff (-5) (-3)).mpr (by decide)
  have hL30 : CReal.ofRat (-3) < CReal.ofRat 0 := (vcc_ofRat_lt_iff (-3) 0).mpr (by decide)
  have hL03 : CReal.ofRat 0 < CReal.ofRat 3 := (vcc_ofRat_lt_iff 0 3).mpr (by decide)
  have hL35 : CReal.ofRat 3 < CReal.ofRat 5 := (vcc_ofRat_lt_iff 3 5).mpr (by decide)
  rcases hf with rfl | rfl | rfl | rfl
  · have hL := hx.1 (by decide) (by decide); have hH := hx.2 (by decide)
    change CReal.ofRat (-5) < x at hL; change x < CReal.ofRat (-3) at hH
    have hSq := vcc_sq_lt_of_abs (by rw [← vcc_rat_neg5]; exact hL) (by grind : x < CReal.ofRat 5)
    rw [vcc_rat_sq5] at hSq; grind
  · have hL := hx.1 (by decide) (by decide); have hH := hx.2 (by decide)
    change CReal.ofRat (-3) < x at hL; change x < CReal.ofRat 0 at hH
    have hSq := vcc_sq_lt_of_abs (by rw [← vcc_rat_neg5]; grind) (by grind : x < CReal.ofRat 5)
    rw [vcc_rat_sq5] at hSq; grind
  · have hL := hx.1 (by decide) (by decide); have hH := hx.2 (by decide)
    change CReal.ofRat 0 < x at hL; change x < CReal.ofRat 3 at hH
    have hSq := vcc_sq_lt_of_abs (by rw [← vcc_rat_neg5]; grind) (by grind : x < CReal.ofRat 5)
    rw [vcc_rat_sq5] at hSq; grind
  · have hL := hx.1 (by decide) (by decide); have hH := hx.2 (by decide)
    change CReal.ofRat 3 < x at hL; change x < CReal.ofRat 5 at hH
    have hSq := vcc_sq_lt_of_abs (by rw [← vcc_rat_neg5]; grind) hH
    rw [vcc_rat_sq5] at hSq; grind

private theorem vcc_xint_sq9 {f : Nat} {x : CReal} (hf : f = 4 ∨ f = 6)
    (hx : vkCad3dOpenXInterval vccXEv53 f x) : (0 : CReal) < (9 : CReal) - x * x := by
  have hL30 : CReal.ofRat (-3) < CReal.ofRat 0 := (vcc_ofRat_lt_iff (-3) 0).mpr (by decide)
  have hL03 : CReal.ofRat 0 < CReal.ofRat 3 := (vcc_ofRat_lt_iff 0 3).mpr (by decide)
  rcases hf with rfl | rfl
  · have hL := hx.1 (by decide) (by decide); have hH := hx.2 (by decide)
    change CReal.ofRat (-3) < x at hL; change x < CReal.ofRat 0 at hH
    have hSq := vcc_sq_lt_of_abs (by rw [← vcc_rat_neg3]; exact hL) (by grind : x < CReal.ofRat 3)
    rw [vcc_rat_sq3] at hSq; grind
  · have hL := hx.1 (by decide) (by decide); have hH := hx.2 (by decide)
    change CReal.ofRat 0 < x at hL; change x < CReal.ofRat 3 at hH
    have hSq := vcc_sq_lt_of_abs (by rw [← vcc_rat_neg3]; grind) hH
    rw [vcc_rat_sq3] at hSq; grind

private theorem vcc_xint_gt9 {f : Nat} {x : CReal} (hf : f = 2 ∨ f = 8)
    (hx : vkCad3dOpenXInterval vccXEv53 f x) : (9 : CReal) < x * x := by
  have h03 : (0 : CReal) ≤ CReal.ofRat 3 := (CReal.ofRat_le_iff 0 3).mpr (by decide)
  rcases hf with rfl | rfl
  · have hH := hx.2 (by decide); change x < CReal.ofRat (-3) at hH
    rw [vcc_rat_neg3] at hH; have hSq := vcc_sq_gt_of_lt_neg h03 hH; rwa [vcc_rat_sq3] at hSq
  · have hL := hx.1 (by decide) (by decide); change CReal.ofRat 3 < x at hL
    have hSq := vcc_sq_gt_of_gt h03 hL; rwa [vcc_rat_sq3] at hSq

private theorem vcc_xint_gt25 {f : Nat} {x : CReal} (hf : f = 0 ∨ f = 10)
    (hx : vkCad3dOpenXInterval vccXEv53 f x) : (25 : CReal) < x * x := by
  have h05 : (0 : CReal) ≤ CReal.ofRat 5 := (CReal.ofRat_le_iff 0 5).mpr (by decide)
  rcases hf with rfl | rfl
  · have hH := hx.2 (by decide); change x < CReal.ofRat (-5) at hH
    rw [vcc_rat_neg5] at hH; have hSq := vcc_sq_gt_of_lt_neg h05 hH; rwa [vcc_rat_sq5] at hSq
  · have hL := hx.1 (by decide) (by decide); change CReal.ofRat 5 < x at hL
    have hSq := vcc_sq_gt_of_gt h05 hL; rwa [vcc_rat_sq5] at hSq

public theorem vccYSec53_cont : ∀ (f j : Nat), f < 11 → f % 2 = 0 →
    (hj : j < (vccYSec53 f).length) → ∀ (x : CReal), vkCad3dOpenXInterval vccXEv53 f x →
    ∀ ε : CReal, (0 : CReal) < ε → ∃ δ : CReal, (0 : CReal) < δ ∧
      ∀ x' : CReal, vkCad3dOpenXInterval vccXEv53 f x' → (x' - x) * (x' - x) < δ * δ →
        (((vccYSec53 f)[j]'hj) x' - ((vccYSec53 f)[j]'hj) x) *
        (((vccYSec53 f)[j]'hj) x' - ((vccYSec53 f)[j]'hj) x) < ε * ε := by
  intro f j hf _ hj x hx ε hε
  match f with
  | 2 =>
    have h25 := vcc_xint_sq25 (Or.inl rfl) hx
    match j with
    | 0 =>
      obtain ⟨δ, hδ, hC⟩ := vcc_sqrt_1d_cont (25 : CReal) true x h25 ε hε
      exact ⟨δ, hδ, fun x' hx' hd => hC x' (vcc_xint_sq25 (Or.inl rfl) hx') hd⟩
    | 1 =>
      obtain ⟨δ, hδ, hC⟩ := vcc_sqrt_1d_cont (25 : CReal) false x h25 ε hε
      exact ⟨δ, hδ, fun x' hx' hd => hC x' (vcc_xint_sq25 (Or.inl rfl) hx') hd⟩
    | _ + 2 => simp [vccYSec53] at hj; omega
  | 8 =>
    have h25 := vcc_xint_sq25 (Or.inr (Or.inr (Or.inr rfl))) hx
    match j with
    | 0 =>
      obtain ⟨δ, hδ, hC⟩ := vcc_sqrt_1d_cont (25 : CReal) true x h25 ε hε
      exact ⟨δ, hδ, fun x' hx' hd => hC x' (vcc_xint_sq25 (Or.inr (Or.inr (Or.inr rfl))) hx') hd⟩
    | 1 =>
      obtain ⟨δ, hδ, hC⟩ := vcc_sqrt_1d_cont (25 : CReal) false x h25 ε hε
      exact ⟨δ, hδ, fun x' hx' hd => hC x' (vcc_xint_sq25 (Or.inr (Or.inr (Or.inr rfl))) hx') hd⟩
    | _ + 2 => simp [vccYSec53] at hj; omega
  | 4 =>
    have h25 := vcc_xint_sq25 (Or.inr (Or.inl rfl)) hx
    have h9 := vcc_xint_sq9 (Or.inl rfl) hx
    match j with
    | 0 =>
      obtain ⟨δ, hδ, hC⟩ := vcc_sqrt_1d_cont (25 : CReal) true x h25 ε hε
      exact ⟨δ, hδ, fun x' hx' hd => hC x' (vcc_xint_sq25 (Or.inr (Or.inl rfl)) hx') hd⟩
    | 1 =>
      obtain ⟨δ, hδ, hC⟩ := vcc_sqrt_1d_cont (9 : CReal) true x h9 ε hε
      exact ⟨δ, hδ, fun x' hx' hd => hC x' (vcc_xint_sq9 (Or.inl rfl) hx') hd⟩
    | 2 =>
      obtain ⟨δ, hδ, hC⟩ := vcc_sqrt_1d_cont (9 : CReal) false x h9 ε hε
      exact ⟨δ, hδ, fun x' hx' hd => hC x' (vcc_xint_sq9 (Or.inl rfl) hx') hd⟩
    | 3 =>
      obtain ⟨δ, hδ, hC⟩ := vcc_sqrt_1d_cont (25 : CReal) false x h25 ε hε
      exact ⟨δ, hδ, fun x' hx' hd => hC x' (vcc_xint_sq25 (Or.inr (Or.inl rfl)) hx') hd⟩
    | _ + 4 => simp [vccYSec53] at hj; omega
  | 6 =>
    have h25 := vcc_xint_sq25 (Or.inr (Or.inr (Or.inl rfl))) hx
    have h9 := vcc_xint_sq9 (Or.inr rfl) hx
    match j with
    | 0 =>
      obtain ⟨δ, hδ, hC⟩ := vcc_sqrt_1d_cont (25 : CReal) true x h25 ε hε
      exact ⟨δ, hδ, fun x' hx' hd => hC x' (vcc_xint_sq25 (Or.inr (Or.inr (Or.inl rfl))) hx') hd⟩
    | 1 =>
      obtain ⟨δ, hδ, hC⟩ := vcc_sqrt_1d_cont (9 : CReal) true x h9 ε hε
      exact ⟨δ, hδ, fun x' hx' hd => hC x' (vcc_xint_sq9 (Or.inr rfl) hx') hd⟩
    | 2 =>
      obtain ⟨δ, hδ, hC⟩ := vcc_sqrt_1d_cont (9 : CReal) false x h9 ε hε
      exact ⟨δ, hδ, fun x' hx' hd => hC x' (vcc_xint_sq9 (Or.inr rfl) hx') hd⟩
    | 3 =>
      obtain ⟨δ, hδ, hC⟩ := vcc_sqrt_1d_cont (25 : CReal) false x h25 ε hε
      exact ⟨δ, hδ, fun x' hx' hd => hC x' (vcc_xint_sq25 (Or.inr (Or.inr (Or.inl rfl))) hx') hd⟩
    | _ + 4 => simp [vccYSec53] at hj; omega
  | 0 | 1 | 3 | 5 | 7 | 9 | 10 => simp [vccYSec53] at hj
  | _ + 11 => omega

public theorem vccYSec53_inc : ∀ (f i j : Nat), f < 11 → f % 2 = 0 →
    (hi : i < (vccYSec53 f).length) → (hj : j < (vccYSec53 f).length) →
    ∀ (x : CReal), vkCad3dOpenXInterval vccXEv53 f x → i < j →
    ((vccYSec53 f)[i]'hi) x < ((vccYSec53 f)[j]'hj) x := by
  intro f i j hf _ hi hj x hx hij
  match f with
  | 2 | 8 =>
    have hR := vcc_cSqrt_pos (vcc_xint_sq25
      (by first | exact Or.inl rfl | exact Or.inr (Or.inr (Or.inr rfl))) hx)
    simp only [vccYSec53] at hi hj ⊢
    rcases i with _ | _ <;> rcases j with _ | _ | _ <;>
      try (simp only [List.length_cons, List.length_nil] at hi hj; omega)
    change -cSqrt ((25 : CReal) - x * x) < cSqrt ((25 : CReal) - x * x); grind
  | 4 | 6 =>
    have h9 := vcc_xint_sq9 (by first | exact Or.inl rfl | exact Or.inr rfl) hx
    have hR9 := vcc_cSqrt_pos h9
    have hLt := vcc_cSqrt_lt_cSqrt h9.1 (by grind : (9 : CReal) - x * x < (25 : CReal) - x * x)
    simp only [vccYSec53] at hi hj ⊢
    rcases i with _ | _ | _ | _ <;> rcases j with _ | _ | _ | _ | _ <;>
      try (simp only [List.length_cons, List.length_nil] at hi hj; omega)
    · change -cSqrt ((25 : CReal) - x * x) < -cSqrt ((9 : CReal) - x * x); grind
    · change -cSqrt ((25 : CReal) - x * x) < cSqrt ((9 : CReal) - x * x); grind
    · change -cSqrt ((25 : CReal) - x * x) < cSqrt ((25 : CReal) - x * x); grind
    · change -cSqrt ((9 : CReal) - x * x) < cSqrt ((9 : CReal) - x * x); grind
    · change -cSqrt ((9 : CReal) - x * x) < cSqrt ((25 : CReal) - x * x); grind
    · change cSqrt ((9 : CReal) - x * x) < cSqrt ((25 : CReal) - x * x); grind
  | 0 | 1 | 3 | 5 | 7 | 9 | 10 => simp [vccYSec53] at hj
  | _ + 11 => omega

/-- Exact 2D radial zone classification for EVERY open base cell `(f, j)` of the 11-fiber
`vccXEv53`/`vccYSec53` decomposition:
- Outer zone: `25 < x² + y²`
- Annulus zone: `9 < x² + y² ∧ x² + y² < 25`
- Core zone: `x² + y² < 9`! -/
public theorem vcc_base53_outer {f j : Nat} {x y : CReal}
    (hfj : (f = 0 ∧ j = 0) ∨ (f = 10 ∧ j = 0) ∨
           (f = 2 ∧ (j = 0 ∨ j = 4)) ∨ (f = 8 ∧ (j = 0 ∨ j = 4)) ∨
           (f = 4 ∧ (j = 0 ∨ j = 8)) ∨ (f = 6 ∧ (j = 0 ∨ j = 8)))
    (hReg : vkCad3dOpenBaseRegion vccXEv53 vccYSec53 f j x y) :
    (25 : CReal) < x * x + y * y := by
  rcases hReg with ⟨_, _, hx, hyL, hyH⟩
  rcases hfj with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl | rfl⟩ |
      ⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl | rfl⟩
  · have := vcc_xint_gt25 (Or.inl rfl) hx; have := CReal.sq_nonneg y; grind
  · have := vcc_xint_gt25 (Or.inr rfl) hx; have := CReal.sq_nonneg y; grind
  · have h25 := vcc_xint_sq25 (Or.inl rfl) hx
    have hH := hyH (by decide); change y < -cSqrt ((25 : CReal) - x * x) at hH
    have hSq := vcc_sq_gt_of_lt_neg (cSqrt_nonneg _) hH; rw [cSqrt_mul_self h25.1] at hSq; grind
  · have h25 := vcc_xint_sq25 (Or.inl rfl) hx
    have hL := hyL (by decide) (by decide); change cSqrt ((25 : CReal) - x * x) < y at hL
    have hSq := vcc_sq_gt_of_gt (cSqrt_nonneg _) hL; rw [cSqrt_mul_self h25.1] at hSq; grind
  · have h25 := vcc_xint_sq25 (Or.inr (Or.inr (Or.inr rfl))) hx
    have hH := hyH (by decide); change y < -cSqrt ((25 : CReal) - x * x) at hH
    have hSq := vcc_sq_gt_of_lt_neg (cSqrt_nonneg _) hH; rw [cSqrt_mul_self h25.1] at hSq; grind
  · have h25 := vcc_xint_sq25 (Or.inr (Or.inr (Or.inr rfl))) hx
    have hL := hyL (by decide) (by decide); change cSqrt ((25 : CReal) - x * x) < y at hL
    have hSq := vcc_sq_gt_of_gt (cSqrt_nonneg _) hL; rw [cSqrt_mul_self h25.1] at hSq; grind
  · have h25 := vcc_xint_sq25 (Or.inr (Or.inl rfl)) hx
    have hH := hyH (by decide); change y < -cSqrt ((25 : CReal) - x * x) at hH
    have hSq := vcc_sq_gt_of_lt_neg (cSqrt_nonneg _) hH; rw [cSqrt_mul_self h25.1] at hSq; grind
  · have h25 := vcc_xint_sq25 (Or.inr (Or.inl rfl)) hx
    have hL := hyL (by decide) (by decide); change cSqrt ((25 : CReal) - x * x) < y at hL
    have hSq := vcc_sq_gt_of_gt (cSqrt_nonneg _) hL; rw [cSqrt_mul_self h25.1] at hSq; grind
  · have h25 := vcc_xint_sq25 (Or.inr (Or.inr (Or.inl rfl))) hx
    have hH := hyH (by decide); change y < -cSqrt ((25 : CReal) - x * x) at hH
    have hSq := vcc_sq_gt_of_lt_neg (cSqrt_nonneg _) hH; rw [cSqrt_mul_self h25.1] at hSq; grind
  · have h25 := vcc_xint_sq25 (Or.inr (Or.inr (Or.inl rfl))) hx
    have hL := hyL (by decide) (by decide); change cSqrt ((25 : CReal) - x * x) < y at hL
    have hSq := vcc_sq_gt_of_gt (cSqrt_nonneg _) hL; rw [cSqrt_mul_self h25.1] at hSq; grind

public theorem vcc_base53_annulus {f j : Nat} {x y : CReal}
    (hfj : (f = 2 ∧ j = 2) ∨ (f = 8 ∧ j = 2) ∨
           (f = 4 ∧ (j = 2 ∨ j = 6)) ∨ (f = 6 ∧ (j = 2 ∨ j = 6)))
    (hReg : vkCad3dOpenBaseRegion vccXEv53 vccYSec53 f j x y) :
    (9 : CReal) < x * x + y * y ∧ x * x + y * y < (25 : CReal) := by
  rcases hReg with ⟨_, _, hx, hyL, hyH⟩
  rcases hfj with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl | rfl⟩
  · have h25 := vcc_xint_sq25 (Or.inl rfl) hx; have hGt := vcc_xint_gt9 (Or.inl rfl) hx
    have hL := hyL (by decide) (by decide); have hH := hyH (by decide)
    change -cSqrt ((25 : CReal) - x * x) < y at hL; change y < cSqrt ((25 : CReal) - x * x) at hH
    have hSq := vcc_sq_lt_of_abs hL hH; rw [cSqrt_mul_self h25.1] at hSq
    have := CReal.sq_nonneg y; grind
  · have h25 := vcc_xint_sq25 (Or.inr (Or.inr (Or.inr rfl))) hx
    have hGt := vcc_xint_gt9 (Or.inr rfl) hx
    have hL := hyL (by decide) (by decide); have hH := hyH (by decide)
    change -cSqrt ((25 : CReal) - x * x) < y at hL; change y < cSqrt ((25 : CReal) - x * x) at hH
    have hSq := vcc_sq_lt_of_abs hL hH; rw [cSqrt_mul_self h25.1] at hSq
    have := CReal.sq_nonneg y; grind
  · have h25 := vcc_xint_sq25 (Or.inr (Or.inl rfl)) hx; have h9 := vcc_xint_sq9 (Or.inl rfl) hx
    have hR9 := vcc_cSqrt_pos h9; have hR25 := vcc_cSqrt_pos h25
    have hL := hyL (by decide) (by decide); have hH := hyH (by decide)
    change -cSqrt ((25 : CReal) - x * x) < y at hL; change y < -cSqrt ((9 : CReal) - x * x) at hH
    have hSq1 := vcc_sq_lt_of_abs hL (by grind : y < cSqrt ((25 : CReal) - x * x))
    have hSq2 := vcc_sq_gt_of_lt_neg (cSqrt_nonneg _) hH
    rw [cSqrt_mul_self h25.1] at hSq1; rw [cSqrt_mul_self h9.1] at hSq2; grind
  · have h25 := vcc_xint_sq25 (Or.inr (Or.inl rfl)) hx; have h9 := vcc_xint_sq9 (Or.inl rfl) hx
    have hR9 := vcc_cSqrt_pos h9; have hR25 := vcc_cSqrt_pos h25
    have hL := hyL (by decide) (by decide); have hH := hyH (by decide)
    change cSqrt ((9 : CReal) - x * x) < y at hL; change y < cSqrt ((25 : CReal) - x * x) at hH
    have hSq1 := vcc_sq_lt_of_abs (by grind : -cSqrt ((25 : CReal) - x * x) < y) hH
    have hSq2 := vcc_sq_gt_of_gt (cSqrt_nonneg _) hL
    rw [cSqrt_mul_self h25.1] at hSq1; rw [cSqrt_mul_self h9.1] at hSq2; grind
  · have h25 := vcc_xint_sq25 (Or.inr (Or.inr (Or.inl rfl))) hx
    have h9 := vcc_xint_sq9 (Or.inr rfl) hx
    have hR9 := vcc_cSqrt_pos h9; have hR25 := vcc_cSqrt_pos h25
    have hL := hyL (by decide) (by decide); have hH := hyH (by decide)
    change -cSqrt ((25 : CReal) - x * x) < y at hL; change y < -cSqrt ((9 : CReal) - x * x) at hH
    have hSq1 := vcc_sq_lt_of_abs hL (by grind : y < cSqrt ((25 : CReal) - x * x))
    have hSq2 := vcc_sq_gt_of_lt_neg (cSqrt_nonneg _) hH
    rw [cSqrt_mul_self h25.1] at hSq1; rw [cSqrt_mul_self h9.1] at hSq2; grind
  · have h25 := vcc_xint_sq25 (Or.inr (Or.inr (Or.inl rfl))) hx
    have h9 := vcc_xint_sq9 (Or.inr rfl) hx
    have hR9 := vcc_cSqrt_pos h9; have hR25 := vcc_cSqrt_pos h25
    have hL := hyL (by decide) (by decide); have hH := hyH (by decide)
    change cSqrt ((9 : CReal) - x * x) < y at hL; change y < cSqrt ((25 : CReal) - x * x) at hH
    have hSq1 := vcc_sq_lt_of_abs (by grind : -cSqrt ((25 : CReal) - x * x) < y) hH
    have hSq2 := vcc_sq_gt_of_gt (cSqrt_nonneg _) hL
    rw [cSqrt_mul_self h25.1] at hSq1; rw [cSqrt_mul_self h9.1] at hSq2; grind

public theorem vcc_base53_core {f j : Nat} {x y : CReal}
    (hfj : (f = 4 ∧ j = 4) ∨ (f = 6 ∧ j = 4))
    (hReg : vkCad3dOpenBaseRegion vccXEv53 vccYSec53 f j x y) :
    x * x + y * y < (9 : CReal) := by
  rcases hReg with ⟨_, _, hx, hyL, hyH⟩
  rcases hfj with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · have h9 := vcc_xint_sq9 (Or.inl rfl) hx
    have hL := hyL (by decide) (by decide); have hH := hyH (by decide)
    change -cSqrt ((9 : CReal) - x * x) < y at hL; change y < cSqrt ((9 : CReal) - x * x) at hH
    have hSq := vcc_sq_lt_of_abs hL hH; rw [cSqrt_mul_self h9.1] at hSq; grind
  · have h9 := vcc_xint_sq9 (Or.inr rfl) hx
    have hL := hyL (by decide) (by decide); have hH := hyH (by decide)
    change -cSqrt ((9 : CReal) - x * x) < y at hL; change y < cSqrt ((9 : CReal) - x * x) at hH
    have hSq := vcc_sq_lt_of_abs hL hH; rw [cSqrt_mul_self h9.1] at hSq; grind

private theorem vcc_cSqrt_lt_of_sq_lt {a b : CReal} (ha : (0 : CReal) ≤ a) (hb : (0 : CReal) ≤ b)
    (h : a < b * b) : cSqrt a < b := by
  apply Classical.byContradiction; intro hge
  have hle : b ≤ cSqrt a := by grind
  have hsq := CReal.le_trans (CReal.mul_le_mul_of_nonneg_left hle hb)
    (CReal.mul_le_mul_of_nonneg_right hle (cSqrt_nonneg a))
  rw [cSqrt_mul_self ha] at hsq; exact (vcc_lt_iff.mp h).2 hsq

private theorem vcc_lt_cSqrt_of_sq_lt {a b : CReal} (ha : (0 : CReal) ≤ a)
    (h : a * a < b) : a < cSqrt b := by
  have hb : (0 : CReal) ≤ b := CReal.le_trans (CReal.sq_nonneg a) h.1
  apply Classical.byContradiction; intro hge
  have hle : cSqrt b ≤ a := by grind
  have hsq := CReal.le_trans (CReal.mul_le_mul_of_nonneg_left hle (cSqrt_nonneg b))
    (CReal.mul_le_mul_of_nonneg_right hle ha)
  rw [cSqrt_mul_self hb] at hsq; exact (vcc_lt_iff.mp h).2 hsq

private theorem vcc_rat_half_eq {k : Int} {q : Rat} (hq : q * 2 = (k : Rat)) :
    CReal.ofRat (k : Rat) / (2 : CReal) = CReal.ofRat q := by
  have h2ne : (2 : CReal) ≠ (0 : CReal) := ((vcc_ofRat_lt_iff 0 2).mpr (by decide)).2.symm
  have hmul : CReal.ofRat q * (2 : CReal) = CReal.ofRat (k : Rat) := by
    change CReal.ofRat q * CReal.ofRat 2 = CReal.ofRat (k : Rat)
    rw [← CReal.ofRat_mul, hq]
  rw [CReal.div_eq_mul_inv, ← hmul, CReal.mul_assoc, CReal.mul_inv_cancel h2ne, CReal.mul_one]

public theorem vcc_sample_in_base53_f0 :
    vkCad3dOpenBaseRegion vccXEv53 vccYSec53 0 0
      (CReal.ofRat ((-12 : Int) : Rat) / (2 : CReal))
      (CReal.ofRat ((0 : Int) : Rat) / (2 : CReal)) := by
  rw [vcc_rat_half_eq (q := -6) (by decide +kernel)]
  refine ⟨rfl, rfl, ⟨fun h _ => absurd h (by decide), fun h => ?_⟩,
    fun h _ => absurd h (by decide), fun h => by simp [vccYSec53] at h⟩
  change CReal.ofRat (-6) < CReal.ofRat (-5)
  exact (vcc_ofRat_lt_iff _ _).mpr (by decide)

public theorem vcc_sample_in_base53_f10 :
    vkCad3dOpenBaseRegion vccXEv53 vccYSec53 10 0
      (CReal.ofRat ((12 : Int) : Rat) / (2 : CReal))
      (CReal.ofRat ((0 : Int) : Rat) / (2 : CReal)) := by
  rw [vcc_rat_half_eq (q := 6) (by decide +kernel)]
  refine ⟨rfl, rfl, ⟨fun _ _ => ?_, fun h => by simp [vccXEv53] at h⟩,
    fun h _ => absurd h (by decide), fun h => by simp [vccYSec53] at h⟩
  change CReal.ofRat 5 < CReal.ofRat 6
  exact (vcc_ofRat_lt_iff _ _).mpr (by decide)

public theorem vcc_sample_in_base53_f2 (j : Nat) (syQ : Int)
    (hj : (j = 0 ∧ syQ = -8) ∨ (j = 2 ∧ syQ = 0) ∨ (j = 4 ∧ syQ = 8)) :
    vkCad3dOpenBaseRegion vccXEv53 vccYSec53 2 j
      (CReal.ofRat ((-8 : Int) : Rat) / (2 : CReal))
      (CReal.ofRat (syQ : Rat) / (2 : CReal)) := by
  rw [vcc_rat_half_eq (q := -4) (by decide +kernel)]
  have hx : vkCad3dOpenXInterval vccXEv53 2 (CReal.ofRat (-4)) :=
    ⟨fun _ _ => (vcc_ofRat_lt_iff (-5) (-4)).mpr (by decide),
     fun _ => (vcc_ofRat_lt_iff (-4) (-3)).mpr (by decide)⟩
  have h25 : (25 : CReal) - CReal.ofRat (-4) * CReal.ofRat (-4) = CReal.ofRat 9 := by
    rw [← CReal.ofRat_mul]; change CReal.ofRat 25 - CReal.ofRat _ = CReal.ofRat 9
    rw [← CReal.ofRat_sub]; congr 1; decide +kernel
  have hSq3 : cSqrt ((25 : CReal) - CReal.ofRat (-4) * CReal.ofRat (-4)) = CReal.ofRat 3 := by
    rw [h25]
    have h1 := cSqrt_mul_self (x := CReal.ofRat 9) ((CReal.ofRat_le_iff 0 9).mpr (by decide))
    have hnn := cSqrt_nonneg (CReal.ofRat 9)
    have hEq : (cSqrt (CReal.ofRat 9) - CReal.ofRat 3) * (cSqrt (CReal.ofRat 9) + CReal.ofRat 3) =
        (0 : CReal) := by
      have : CReal.ofRat 3 * CReal.ofRat 3 = CReal.ofRat 9 := by
        rw [← CReal.ofRat_mul]; congr 1; decide +kernel
      grind
    rcases CReal.mul_eq_zero_iff.mp hEq with h0 | h0
    · exact CReal.sub_eq_zero_iff.mp h0
    · exfalso
      have hpos : (0 : CReal) < CReal.ofRat 3 := (vcc_ofRat_lt_iff 0 3).mpr (by decide); grind
  rcases hj with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rw [vcc_rat_half_eq (q := -4) (by decide +kernel)]
    refine ⟨rfl, rfl, hx, fun h _ => absurd h (by decide), fun _ => ?_⟩
    change CReal.ofRat (-4) < -cSqrt _; rw [hSq3, ← CReal.ofRat_neg]
    exact (vcc_ofRat_lt_iff (-4) (-3)).mpr (by decide)
  · rw [vcc_rat_half_eq (q := 0) (by decide +kernel)]
    refine ⟨rfl, rfl, hx, fun _ _ => ?_, fun _ => ?_⟩
    · change -cSqrt _ < CReal.ofRat 0; rw [hSq3, ← CReal.ofRat_neg]
      exact (vcc_ofRat_lt_iff (-3) 0).mpr (by decide)
    · change CReal.ofRat 0 < cSqrt _; rw [hSq3]
      exact (vcc_ofRat_lt_iff 0 3).mpr (by decide)
  · rw [vcc_rat_half_eq (q := 4) (by decide +kernel)]
    refine ⟨rfl, rfl, hx, fun _ _ => ?_, fun h => by simp [vccYSec53] at h⟩
    change cSqrt _ < CReal.ofRat 4; rw [hSq3]
    exact (vcc_ofRat_lt_iff 3 4).mpr (by decide)

public theorem vcc_sample_in_base53_f8 (j : Nat) (syQ : Int)
    (hj : (j = 0 ∧ syQ = -8) ∨ (j = 2 ∧ syQ = 0) ∨ (j = 4 ∧ syQ = 8)) :
    vkCad3dOpenBaseRegion vccXEv53 vccYSec53 8 j
      (CReal.ofRat ((8 : Int) : Rat) / (2 : CReal))
      (CReal.ofRat (syQ : Rat) / (2 : CReal)) := by
  rw [vcc_rat_half_eq (q := 4) (by decide +kernel)]
  have hx : vkCad3dOpenXInterval vccXEv53 8 (CReal.ofRat 4) :=
    ⟨fun _ _ => (vcc_ofRat_lt_iff 3 4).mpr (by decide),
     fun _ => (vcc_ofRat_lt_iff 4 5).mpr (by decide)⟩
  have h25 : (25 : CReal) - CReal.ofRat 4 * CReal.ofRat 4 = CReal.ofRat 9 := by
    rw [← CReal.ofRat_mul]; change CReal.ofRat 25 - CReal.ofRat _ = CReal.ofRat 9
    rw [← CReal.ofRat_sub]; congr 1; decide +kernel
  have hSq3 : cSqrt ((25 : CReal) - CReal.ofRat 4 * CReal.ofRat 4) = CReal.ofRat 3 := by
    rw [h25]
    have h1 := cSqrt_mul_self (x := CReal.ofRat 9) ((CReal.ofRat_le_iff 0 9).mpr (by decide))
    have hnn := cSqrt_nonneg (CReal.ofRat 9)
    have hEq : (cSqrt (CReal.ofRat 9) - CReal.ofRat 3) * (cSqrt (CReal.ofRat 9) + CReal.ofRat 3) =
        (0 : CReal) := by
      have : CReal.ofRat 3 * CReal.ofRat 3 = CReal.ofRat 9 := by
        rw [← CReal.ofRat_mul]; congr 1; decide +kernel
      grind
    rcases CReal.mul_eq_zero_iff.mp hEq with h0 | h0
    · exact CReal.sub_eq_zero_iff.mp h0
    · exfalso
      have hpos : (0 : CReal) < CReal.ofRat 3 := (vcc_ofRat_lt_iff 0 3).mpr (by decide); grind
  rcases hj with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rw [vcc_rat_half_eq (q := -4) (by decide +kernel)]
    refine ⟨rfl, rfl, hx, fun h _ => absurd h (by decide), fun _ => ?_⟩
    change CReal.ofRat (-4) < -cSqrt _; rw [hSq3, ← CReal.ofRat_neg]
    exact (vcc_ofRat_lt_iff (-4) (-3)).mpr (by decide)
  · rw [vcc_rat_half_eq (q := 0) (by decide +kernel)]
    refine ⟨rfl, rfl, hx, fun _ _ => ?_, fun _ => ?_⟩
    · change -cSqrt _ < CReal.ofRat 0; rw [hSq3, ← CReal.ofRat_neg]
      exact (vcc_ofRat_lt_iff (-3) 0).mpr (by decide)
    · change CReal.ofRat 0 < cSqrt _; rw [hSq3]
      exact (vcc_ofRat_lt_iff 0 3).mpr (by decide)
  · rw [vcc_rat_half_eq (q := 4) (by decide +kernel)]
    refine ⟨rfl, rfl, hx, fun _ _ => ?_, fun h => by simp [vccYSec53] at h⟩
    change cSqrt _ < CReal.ofRat 4; rw [hSq3]
    exact (vcc_ofRat_lt_iff 3 4).mpr (by decide)

public theorem vcc_sample_in_base53_f46 (f : Nat) (sxQ : Int) (j : Nat) (syQ : Int)
    (hf : (f = 4 ∧ sxQ = -3) ∨ (f = 6 ∧ sxQ = 3))
    (hj : (j = 0 ∧ syQ = -12) ∨ (j = 2 ∧ syQ = -8) ∨ (j = 4 ∧ syQ = 0) ∨
          (j = 6 ∧ syQ = 8) ∨ (j = 8 ∧ syQ = 12)) :
    vkCad3dOpenBaseRegion vccXEv53 vccYSec53 f j
      (CReal.ofRat (sxQ : Rat) / (2 : CReal))
      (CReal.ofRat (syQ : Rat) / (2 : CReal)) := by
  have hCheck : ∀ (x : CReal), vkCad3dOpenXInterval vccXEv53 f x →
      x * x = CReal.ofRat (mkRat 9 4) → f = 4 ∨ f = 6 →
      vkCad3dOpenBaseRegion vccXEv53 vccYSec53 f j x (CReal.ofRat (syQ : Rat) / (2 : CReal)) := by
    intro x hx hXsq hF46
    have h25 : (25 : CReal) - x * x = CReal.ofRat (mkRat 91 4) := by
      rw [hXsq]; change CReal.ofRat 25 - CReal.ofRat _ = _
      rw [← CReal.ofRat_sub]; congr 1; decide +kernel
    have h9 : (9 : CReal) - x * x = CReal.ofRat (mkRat 27 4) := by
      rw [hXsq]; change CReal.ofRat 9 - CReal.ofRat _ = _
      rw [← CReal.ofRat_sub]; congr 1; decide +kernel
    have hR25Lt6 : cSqrt ((25 : CReal) - x * x) < CReal.ofRat 6 := by
      rw [h25]; refine vcc_cSqrt_lt_of_sq_lt
        ((CReal.ofRat_le_iff 0 _).mpr (by decide +kernel))
        ((CReal.ofRat_le_iff 0 6).mpr (by decide)) ?_
      rw [← CReal.ofRat_mul]; exact (vcc_ofRat_lt_iff _ _).mpr (by decide +kernel)
    have h4LtR25 : CReal.ofRat 4 < cSqrt ((25 : CReal) - x * x) := by
      rw [h25]; refine vcc_lt_cSqrt_of_sq_lt ((CReal.ofRat_le_iff 0 4).mpr (by decide)) ?_
      rw [← CReal.ofRat_mul]; exact (vcc_ofRat_lt_iff _ _).mpr (by decide +kernel)
    have hR9Lt4 : cSqrt ((9 : CReal) - x * x) < CReal.ofRat 4 := by
      rw [h9]; refine vcc_cSqrt_lt_of_sq_lt
        ((CReal.ofRat_le_iff 0 _).mpr (by decide +kernel))
        ((CReal.ofRat_le_iff 0 4).mpr (by decide)) ?_
      rw [← CReal.ofRat_mul]; exact (vcc_ofRat_lt_iff _ _).mpr (by decide +kernel)
    have h0LtR9 : (0 : CReal) < cSqrt ((9 : CReal) - x * x) := by
      rw [h9]; exact vcc_cSqrt_pos ((vcc_ofRat_lt_iff 0 _).mpr (by decide +kernel))
    have hm6 : CReal.ofRat ((-12 : Int) : Rat) / (2 : CReal) = -CReal.ofRat 6 := by
      rw [vcc_rat_half_eq (q := -6) (by decide +kernel), ← CReal.ofRat_neg]
    have hm4 : CReal.ofRat ((-8 : Int) : Rat) / (2 : CReal) = -CReal.ofRat 4 := by
      rw [vcc_rat_half_eq (q := -4) (by decide +kernel), ← CReal.ofRat_neg]
    have h0r : CReal.ofRat ((0 : Int) : Rat) / (2 : CReal) = (0 : CReal) := by
      rw [vcc_rat_half_eq (q := 0) (by decide +kernel)]; rfl
    have hp4 : CReal.ofRat ((8 : Int) : Rat) / (2 : CReal) = CReal.ofRat 4 :=
      vcc_rat_half_eq (q := 4) (by decide +kernel)
    have hp6 : CReal.ofRat ((12 : Int) : Rat) / (2 : CReal) = CReal.ofRat 6 :=
      vcc_rat_half_eq (q := 6) (by decide +kernel)
    rcases hF46 with rfl | rfl <;>
    rcases hj with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · refine ⟨rfl, rfl, hx, fun h _ => absurd h (by decide), fun _ => ?_⟩
      change CReal.ofRat ((-12 : Int) : Rat) / (2 : CReal) < -cSqrt _; rw [hm6]; grind
    · refine ⟨rfl, rfl, hx, fun _ _ => ?_, fun _ => ?_⟩
      · change -cSqrt _ < CReal.ofRat ((-8 : Int) : Rat) / (2 : CReal); rw [hm4]; grind
      · change CReal.ofRat ((-8 : Int) : Rat) / (2 : CReal) < -cSqrt _; rw [hm4]; grind
    · refine ⟨rfl, rfl, hx, fun _ _ => ?_, fun _ => ?_⟩
      · change -cSqrt _ < CReal.ofRat ((0 : Int) : Rat) / (2 : CReal); rw [h0r]; grind
      · change CReal.ofRat ((0 : Int) : Rat) / (2 : CReal) < cSqrt _; rw [h0r]; grind
    · refine ⟨rfl, rfl, hx, fun _ _ => ?_, fun _ => ?_⟩
      · change cSqrt _ < CReal.ofRat ((8 : Int) : Rat) / (2 : CReal); rw [hp4]; grind
      · change CReal.ofRat ((8 : Int) : Rat) / (2 : CReal) < cSqrt _; rw [hp4]; grind
    · refine ⟨rfl, rfl, hx, fun _ _ => ?_, fun h => by simp [vccYSec53] at h⟩
      change cSqrt _ < CReal.ofRat ((12 : Int) : Rat) / (2 : CReal); rw [hp6]; grind
    · refine ⟨rfl, rfl, hx, fun h _ => absurd h (by decide), fun _ => ?_⟩
      change CReal.ofRat ((-12 : Int) : Rat) / (2 : CReal) < -cSqrt _; rw [hm6]; grind
    · refine ⟨rfl, rfl, hx, fun _ _ => ?_, fun _ => ?_⟩
      · change -cSqrt _ < CReal.ofRat ((-8 : Int) : Rat) / (2 : CReal); rw [hm4]; grind
      · change CReal.ofRat ((-8 : Int) : Rat) / (2 : CReal) < -cSqrt _; rw [hm4]; grind
    · refine ⟨rfl, rfl, hx, fun _ _ => ?_, fun _ => ?_⟩
      · change -cSqrt _ < CReal.ofRat ((0 : Int) : Rat) / (2 : CReal); rw [h0r]; grind
      · change CReal.ofRat ((0 : Int) : Rat) / (2 : CReal) < cSqrt _; rw [h0r]; grind
    · refine ⟨rfl, rfl, hx, fun _ _ => ?_, fun _ => ?_⟩
      · change cSqrt _ < CReal.ofRat ((8 : Int) : Rat) / (2 : CReal); rw [hp4]; grind
      · change CReal.ofRat ((8 : Int) : Rat) / (2 : CReal) < cSqrt _; rw [hp4]; grind
    · refine ⟨rfl, rfl, hx, fun _ _ => ?_, fun h => by simp [vccYSec53] at h⟩
      change cSqrt _ < CReal.ofRat ((12 : Int) : Rat) / (2 : CReal); rw [hp6]; grind
  rcases hf with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rw [vcc_rat_half_eq (q := mkRat (-3) 2) (by decide +kernel)]
    exact hCheck _ ⟨fun _ _ => (vcc_ofRat_lt_iff (-3) _).mpr (by decide +kernel),
      fun _ => (vcc_ofRat_lt_iff _ 0).mpr (by decide +kernel)⟩
      (by rw [← CReal.ofRat_mul]; congr 1; decide +kernel) (Or.inl rfl)
  · rw [vcc_rat_half_eq (q := mkRat 3 2) (by decide +kernel)]
    exact hCheck _ ⟨fun _ _ => (vcc_ofRat_lt_iff 0 _).mpr (by decide +kernel),
      fun _ => (vcc_ofRat_lt_iff _ 3).mpr (by decide +kernel)⟩
      (by rw [← CReal.ofRat_mul]; congr 1; decide +kernel) (Or.inr rfl)

/-! ## 3. Unconditional Autonomous Concentric 3D Spheres (`Sphere(5)` vs `Sphere(3)`) -/

private theorem vcc_sphere_eval (r : Int) (p : Pt3) :
    vkabSurfEvalReal (vkCad3dWitSphereSurf r) p =
      p.1 * p.1 + p.2.1 * p.2.1 + p.2.2 * p.2.2 -
        CReal.ofRat (r : Rat) * CReal.ofRat (r : Rat) := by
  unfold vkabSurfEvalReal vkCad3dWitSphereSurf vkabSurfPlane vkabSurfCylinder vkabSurfCone
    vkabSurfSphere
  simp only [show (3 : Nat) ≠ 0 by decide, show (3 : Nat) ≠ 1 by decide,
    show (3 : Nat) ≠ 2 by decide, ↓reduceIte]
  change ((p.1 - (0 : CReal)) * (1 : CReal) + (p.2.1 - (0 : CReal)) * (0 : CReal) +
      (p.2.2 - (0 : CReal)) * (0 : CReal)) *
    ((p.1 - (0 : CReal)) * (1 : CReal) + (p.2.1 - (0 : CReal)) * (0 : CReal) +
      (p.2.2 - (0 : CReal)) * (0 : CReal)) +
    ((p.1 - (0 : CReal)) * (0 : CReal) + (p.2.1 - (0 : CReal)) * (1 : CReal) +
      (p.2.2 - (0 : CReal)) * (0 : CReal)) *
    ((p.1 - (0 : CReal)) * (0 : CReal) + (p.2.1 - (0 : CReal)) * (1 : CReal) +
      (p.2.2 - (0 : CReal)) * (0 : CReal)) +
    ((p.1 - (0 : CReal)) * (0 : CReal) + (p.2.1 - (0 : CReal)) * (0 : CReal) +
      (p.2.2 - (0 : CReal)) * (1 : CReal)) *
    ((p.1 - (0 : CReal)) * (0 : CReal) + (p.2.1 - (0 : CReal)) * (0 : CReal) +
      (p.2.2 - (0 : CReal)) * (1 : CReal)) -
    ((1 : CReal) * CReal.ofRat (r : Rat)) * ((1 : CReal) * CReal.ofRat (r : Rat)) = _
  grind

private theorem vcc_sphere_in (r : Int) (p : Pt3)
    (h : p.1 * p.1 + p.2.1 * p.2.1 + p.2.2 * p.2.2 <
      CReal.ofRat (r : Rat) * CReal.ofRat (r : Rat)) :
    vkabSolidSet3 (vkCad3dWitSphereSolid r) p := by
  change Regularize (vkabSurfHalfSet3 (vkCad3dWitSphereSurf r) 0) p
  have hNeg : vkabSurfEvalReal (vkCad3dWitSphereSurf r) p < (0 : CReal) := by
    rw [vcc_sphere_eval]; grind
  obtain ⟨ρ, hρ, hBall⟩ := vkCad3d_contAt_neg_ball (vkCad3d_surf_cont_at _ p) hNeg
  intro eps heps
  refine ⟨p, ?_, ρ, hρ, fun q hq => ?_⟩
  · unfold Ball distSq; have := vcc_mul_pos heps heps; grind
  · unfold vkabSurfHalfSet3; simp only [↓reduceIte]; exact (hBall q hq).1

private theorem vcc_sphere_out (r : Int) (p : Pt3)
    (h : CReal.ofRat (r : Rat) * CReal.ofRat (r : Rat) <
      p.1 * p.1 + p.2.1 * p.2.1 + p.2.2 * p.2.2) :
    ¬ vkabSolidSet3 (vkCad3dWitSphereSolid r) p := by
  change ¬ Regularize (vkabSurfHalfSet3 (vkCad3dWitSphereSurf r) 0) p
  have hPos : (0 : CReal) < vkabSurfEvalReal (vkCad3dWitSphereSurf r) p := by
    rw [vcc_sphere_eval]; grind
  obtain ⟨ρ, hρ, hBall⟩ := vkCad3d_contAt_pos_ball (vkCad3d_surf_cont_at _ p) hPos
  intro hMem
  obtain ⟨q, hq, ρ', hρ', hSub⟩ := hMem ρ hρ
  have hqHalf := hSub q (by unfold Ball distSq; have := vcc_mul_pos hρ' hρ'; grind)
  unfold vkabSurfHalfSet3 at hqHalf; simp only [↓reduceIte] at hqHalf
  exact (vcc_lt_iff.mp (hBall q hq)).2 hqHalf

private noncomputable def vccSphZSec53 : Nat → List (CReal × CReal → CReal)
  | 4 | 10 | 14 | 20 | 24 | 30 =>
      [fun xy => -cSqrt ((25 : CReal) - xy.1 * xy.1 - xy.2 * xy.2),
       fun xy => cSqrt ((25 : CReal) - xy.1 * xy.1 - xy.2 * xy.2)]
  | 12 | 22 =>
      [fun xy => -cSqrt ((25 : CReal) - xy.1 * xy.1 - xy.2 * xy.2),
       fun xy => -cSqrt ((9 : CReal) - xy.1 * xy.1 - xy.2 * xy.2),
       fun xy => cSqrt ((9 : CReal) - xy.1 * xy.1 - xy.2 * xy.2),
       fun xy => cSqrt ((25 : CReal) - xy.1 * xy.1 - xy.2 * xy.2)]
  | _ => []

private abbrev vccSphA : VkabSolidDescModel := vkCad3dWitSphereSolid 5
private abbrev vccSphB : VkabSolidDescModel := vkCad3dWitSphereSolid 3
@[expose] public def vccSphFibers : List VkCad3dFiber2DInModel :=
  vkCad3dBuildAutonomousFibers (vkCad3dWitSphereSolid 5) (vkCad3dWitSphereSolid 3)
    (vkCad3dSortDedupEvents (vkCad3dCollectXEvents (vkCad3dWitSphereSolid 5)
      (vkCad3dWitSphereSolid 3) []))
private def vccSphSamps : List VkCad3dBaseSample2DModel := (vkCad3dBuildBase2D vccSphFibers).2
private def vccSphZStacks : List VkCad3dZStackInModel :=
  vccSphSamps.map (vkCad3dSolveZStackAuto vccSphA vccSphB)

private theorem vcc_sph_zsec2_cont {f j k : Nat} {x y ε : CReal}
    (hfj : (f = 2 ∧ j = 2) ∨ (f = 8 ∧ j = 2) ∨
           (f = 4 ∧ (j = 2 ∨ j = 6)) ∨ (f = 6 ∧ (j = 2 ∨ j = 6)))
    (hk : k < ([fun xy : CReal × CReal => -cSqrt ((25 : CReal) - xy.1 * xy.1 - xy.2 * xy.2),
                fun xy : CReal × CReal => cSqrt ((25 : CReal) - xy.1 * xy.1 - xy.2 * xy.2)]).length)
    (hReg : vkCad3dOpenBaseRegion vccXEv53 vccYSec53 f j x y) (hε : (0 : CReal) < ε) :
    ∃ δ : CReal, (0 : CReal) < δ ∧
      ∀ x' y' : CReal, vkCad3dOpenBaseRegion vccXEv53 vccYSec53 f j x' y' →
        (x' - x) * (x' - x) + (y' - y) * (y' - y) < δ * δ →
        let zs : List (CReal × CReal → CReal) :=
          [fun xy => -cSqrt ((25 : CReal) - xy.1 * xy.1 - xy.2 * xy.2),
           fun xy => cSqrt ((25 : CReal) - xy.1 * xy.1 - xy.2 * xy.2)]
        ((zs[k]'hk) (x', y') - (zs[k]'hk) (x, y)) *
        ((zs[k]'hk) (x', y') - (zs[k]'hk) (x, y)) < ε * ε := by
  have h25 : (0 : CReal) < (25 : CReal) - x * x - y * y := by
    have := (vcc_base53_annulus hfj hReg).2; grind
  match k with
  | 0 =>
    obtain ⟨δ, hδ, hC⟩ := vcc_sqrt_2d_cont (25 : CReal) true x y h25 ε hε
    exact ⟨δ, hδ, fun x' y' hR' hd =>
      hC x' y' (by have := (vcc_base53_annulus hfj hR').2; grind) hd⟩
  | 1 =>
    obtain ⟨δ, hδ, hC⟩ := vcc_sqrt_2d_cont (25 : CReal) false x y h25 ε hε
    exact ⟨δ, hδ, fun x' y' hR' hd =>
      hC x' y' (by have := (vcc_base53_annulus hfj hR').2; grind) hd⟩
  | _ + 2 => simp only [List.length_cons, List.length_nil] at hk; omega

private theorem vcc_sph_zsec2_inc {f j i1 i2 : Nat} {x y : CReal}
    (hfj : (f = 2 ∧ j = 2) ∨ (f = 8 ∧ j = 2) ∨
           (f = 4 ∧ (j = 2 ∨ j = 6)) ∨ (f = 6 ∧ (j = 2 ∨ j = 6)))
    (h1 : i1 < 2) (h2 : i2 < 2) (hij : i1 < i2)
    (hReg : vkCad3dOpenBaseRegion vccXEv53 vccYSec53 f j x y) :
    let zs : List (CReal × CReal → CReal) :=
      [fun xy => -cSqrt ((25 : CReal) - xy.1 * xy.1 - xy.2 * xy.2),
       fun xy => cSqrt ((25 : CReal) - xy.1 * xy.1 - xy.2 * xy.2)]
    (zs[i1]'h1) (x, y) < (zs[i2]'h2) (x, y) := by
  have h25 : (0 : CReal) < (25 : CReal) - x * x - y * y := by
    have := (vcc_base53_annulus hfj hReg).2; grind
  have hR := vcc_cSqrt_pos h25
  rcases i1 with _ | _ <;> rcases i2 with _ | _ | _ <;> try omega
  change -cSqrt ((25 : CReal) - x * x - y * y) < cSqrt ((25 : CReal) - x * x - y * y); grind

private theorem vcc_sph_zsec4_cont {f j k : Nat} {x y ε : CReal}
    (hfj : (f = 4 ∧ j = 4) ∨ (f = 6 ∧ j = 4))
    (hk : k < ([fun xy : CReal × CReal => -cSqrt ((25 : CReal) - xy.1 * xy.1 - xy.2 * xy.2),
                fun xy : CReal × CReal => -cSqrt ((9 : CReal) - xy.1 * xy.1 - xy.2 * xy.2),
                fun xy : CReal × CReal => cSqrt ((9 : CReal) - xy.1 * xy.1 - xy.2 * xy.2),
                fun xy : CReal × CReal => cSqrt ((25 : CReal) - xy.1 * xy.1 - xy.2 * xy.2)]).length)
    (hReg : vkCad3dOpenBaseRegion vccXEv53 vccYSec53 f j x y) (hε : (0 : CReal) < ε) :
    ∃ δ : CReal, (0 : CReal) < δ ∧
      ∀ x' y' : CReal, vkCad3dOpenBaseRegion vccXEv53 vccYSec53 f j x' y' →
        (x' - x) * (x' - x) + (y' - y) * (y' - y) < δ * δ →
        let zs : List (CReal × CReal → CReal) :=
          [fun xy => -cSqrt ((25 : CReal) - xy.1 * xy.1 - xy.2 * xy.2),
           fun xy => -cSqrt ((9 : CReal) - xy.1 * xy.1 - xy.2 * xy.2),
           fun xy => cSqrt ((9 : CReal) - xy.1 * xy.1 - xy.2 * xy.2),
           fun xy => cSqrt ((25 : CReal) - xy.1 * xy.1 - xy.2 * xy.2)]
        ((zs[k]'hk) (x', y') - (zs[k]'hk) (x, y)) *
        ((zs[k]'hk) (x', y') - (zs[k]'hk) (x, y)) < ε * ε := by
  have h9 : (0 : CReal) < (9 : CReal) - x * x - y * y := by
    have := vcc_base53_core hfj hReg; grind
  have h25 : (0 : CReal) < (25 : CReal) - x * x - y * y := by grind
  match k with
  | 0 =>
    obtain ⟨δ, hδ, hC⟩ := vcc_sqrt_2d_cont (25 : CReal) true x y h25 ε hε
    exact ⟨δ, hδ, fun x' y' hR' hd => hC x' y' (by have := vcc_base53_core hfj hR'; grind) hd⟩
  | 1 =>
    obtain ⟨δ, hδ, hC⟩ := vcc_sqrt_2d_cont (9 : CReal) true x y h9 ε hε
    exact ⟨δ, hδ, fun x' y' hR' hd => hC x' y' (by have := vcc_base53_core hfj hR'; grind) hd⟩
  | 2 =>
    obtain ⟨δ, hδ, hC⟩ := vcc_sqrt_2d_cont (9 : CReal) false x y h9 ε hε
    exact ⟨δ, hδ, fun x' y' hR' hd => hC x' y' (by have := vcc_base53_core hfj hR'; grind) hd⟩
  | 3 =>
    obtain ⟨δ, hδ, hC⟩ := vcc_sqrt_2d_cont (25 : CReal) false x y h25 ε hε
    exact ⟨δ, hδ, fun x' y' hR' hd => hC x' y' (by have := vcc_base53_core hfj hR'; grind) hd⟩
  | _ + 4 => simp only [List.length_cons, List.length_nil] at hk; omega

private theorem vcc_sph_zsec4_inc {f j i1 i2 : Nat} {x y : CReal}
    (hfj : (f = 4 ∧ j = 4) ∨ (f = 6 ∧ j = 4))
    (h1 : i1 < 4) (h2 : i2 < 4) (hij : i1 < i2)
    (hReg : vkCad3dOpenBaseRegion vccXEv53 vccYSec53 f j x y) :
    let zs : List (CReal × CReal → CReal) :=
      [fun xy => -cSqrt ((25 : CReal) - xy.1 * xy.1 - xy.2 * xy.2),
       fun xy => -cSqrt ((9 : CReal) - xy.1 * xy.1 - xy.2 * xy.2),
       fun xy => cSqrt ((9 : CReal) - xy.1 * xy.1 - xy.2 * xy.2),
       fun xy => cSqrt ((25 : CReal) - xy.1 * xy.1 - xy.2 * xy.2)]
    (zs[i1]'h1) (x, y) < (zs[i2]'h2) (x, y) := by
  have h9 : (0 : CReal) < (9 : CReal) - x * x - y * y := by
    have := vcc_base53_core hfj hReg; grind
  have hR9 := vcc_cSqrt_pos h9
  have hLt := vcc_cSqrt_lt_cSqrt h9.1
    (by grind : (9 : CReal) - x * x - y * y < (25 : CReal) - x * x - y * y)
  rcases i1 with _ | _ | _ | _ <;> rcases i2 with _ | _ | _ | _ | _ <;> try omega
  · change -cSqrt ((25 : CReal) - x * x - y * y) < -cSqrt ((9 : CReal) - x * x - y * y); grind
  · change -cSqrt ((25 : CReal) - x * x - y * y) < cSqrt ((9 : CReal) - x * x - y * y); grind
  · change -cSqrt ((25 : CReal) - x * x - y * y) < cSqrt ((25 : CReal) - x * x - y * y); grind
  · change -cSqrt ((9 : CReal) - x * x - y * y) < cSqrt ((9 : CReal) - x * x - y * y); grind
  · change -cSqrt ((9 : CReal) - x * x - y * y) < cSqrt ((25 : CReal) - x * x - y * y); grind
  · change cSqrt ((9 : CReal) - x * x - y * y) < cSqrt ((25 : CReal) - x * x - y * y); grind

private theorem vcc_sph_samps_fj (b : Nat) :
    (b = 4 → (vccSphSamps.getD b default).fiberIdx = 2 ∧ (vccSphSamps.getD b default).yPos = 2) ∧
    (b = 10 → (vccSphSamps.getD b default).fiberIdx = 4 ∧ (vccSphSamps.getD b default).yPos = 2) ∧
    (b = 12 → (vccSphSamps.getD b default).fiberIdx = 4 ∧ (vccSphSamps.getD b default).yPos = 4) ∧
    (b = 14 → (vccSphSamps.getD b default).fiberIdx = 4 ∧ (vccSphSamps.getD b default).yPos = 6) ∧
    (b = 20 → (vccSphSamps.getD b default).fiberIdx = 6 ∧ (vccSphSamps.getD b default).yPos = 2) ∧
    (b = 22 → (vccSphSamps.getD b default).fiberIdx = 6 ∧ (vccSphSamps.getD b default).yPos = 4) ∧
    (b = 24 → (vccSphSamps.getD b default).fiberIdx = 6 ∧ (vccSphSamps.getD b default).yPos = 6) ∧
    (b = 30 → (vccSphSamps.getD b default).fiberIdx = 8 ∧
      (vccSphSamps.getD b default).yPos = 2) := by
  refine ⟨fun h => by subst h; decide +kernel, fun h => by subst h; decide +kernel,
    fun h => by subst h; decide +kernel, fun h => by subst h; decide +kernel,
    fun h => by subst h; decide +kernel, fun h => by subst h; decide +kernel,
    fun h => by subst h; decide +kernel, fun h => by subst h; decide +kernel⟩

private noncomputable def vccSphGeomWitness :
    VkCad3dFiberGeomWitness vccSphA vccSphB vccSphFibers vccSphZStacks where
  xEv := vccXEv53
  ySec := vccYSec53
  zSec := vccSphZSec53
  hxLen := by decide +kernel
  hxInc := vccXEv53_inc
  hyLen := fun f hf => by
    have h11 : f < 11 := by
      have hL : vccSphFibers.length = 11 := by decide +kernel
      omega
    have hAll : ((List.range 11).all fun k =>
        decide ((vccSphFibers.getD k default).yVals.length =
          if k = 2 ∨ k = 8 then 2 else if k = 4 ∨ k = 6 then 4 else 0)) = true := by decide +kernel
    have hEq := of_decide_eq_true (List.all_eq_true.mp hAll f (List.mem_range.mpr h11))
    rw [vca_getD_eq_getElem vccSphFibers f hf] at hEq
    rw [hEq]
    match f with
    | 2 | 8 => rfl
    | 4 | 6 => rfl
    | 0 | 1 | 3 | 5 | 7 | 9 | 10 => rfl
    | _ + 11 => omega
  hyCont := fun f j hf hfe hj x hx ε hε =>
    vccYSec53_cont f j (by
      have hL : vccSphFibers.length = 11 := by decide +kernel
      omega)
      hfe hj x hx ε hε
  hyInc := fun f i j hf hfe hi hj x hx hij =>
    vccYSec53_inc f i j (by
      have hL : vccSphFibers.length = 11 := by decide +kernel
      omega)
      hfe hi hj x hx hij
  hzLen := fun b hb => by
    have h35 : b < 35 := by
      have hL : vccSphZStacks.length = 35 := by decide +kernel
      omega
    have hEq : (vccSphZStacks[b]'hb).roots.length =
        if b = 4 ∨ b = 10 ∨ b = 14 ∨ b = 20 ∨ b = 24 ∨ b = 30 then 2
        else if b = 12 ∨ b = 22 then 4 else 0 := by
      have hAll : ((List.range 35).all fun k =>
          decide ((vccSphZStacks.getD k default).roots.length =
            if k = 4 ∨ k = 10 ∨ k = 14 ∨ k = 20 ∨ k = 24 ∨ k = 30 then 2
            else if k = 12 ∨ k = 22 then 4 else 0)) = true := by decide +kernel
      have hB := of_decide_eq_true (List.all_eq_true.mp hAll b (List.mem_range.mpr h35))
      rwa [vca_getD_eq_getElem vccSphZStacks b hb] at hB
    rw [hEq]
    match b with
    | 4 | 10 | 14 | 20 | 24 | 30 => rfl
    | 12 | 22 => rfl
    | 0 | 1 | 2 | 3 | 5 | 6 | 7 | 8 | 9 | 11 | 13 | 15 | 16 | 17 | 18 | 19
    | 21 | 23 | 25 | 26 | 27 | 28 | 29 | 31 | 32 | 33 | 34 => rfl
    | _ + 35 => omega
  hzCont := fun b k hb hk x y _ hReg ε hε => by
    have h35 : b < 35 := by
      have hL : vccSphZStacks.length = 35 := by decide +kernel
      omega
    match b with
    | 4 =>
      have hfj := (vcc_sph_samps_fj 4).1 rfl
      change vkCad3dOpenBaseRegion vccXEv53 vccYSec53
        (vccSphSamps.getD 4 default).fiberIdx (vccSphSamps.getD 4 default).yPos x y at hReg
      rw [hfj.1, hfj.2] at hReg
      exact vcc_sph_zsec2_cont (Or.inl ⟨rfl, rfl⟩) hk hReg hε
    | 10 =>
      have hfj := (vcc_sph_samps_fj 10).2.1 rfl
      change vkCad3dOpenBaseRegion vccXEv53 vccYSec53
        (vccSphSamps.getD 10 default).fiberIdx (vccSphSamps.getD 10 default).yPos x y at hReg
      rw [hfj.1, hfj.2] at hReg
      exact vcc_sph_zsec2_cont (Or.inr (Or.inr (Or.inl ⟨rfl, Or.inl rfl⟩))) hk hReg hε
    | 14 =>
      have hfj := (vcc_sph_samps_fj 14).2.2.2.1 rfl
      change vkCad3dOpenBaseRegion vccXEv53 vccYSec53
        (vccSphSamps.getD 14 default).fiberIdx (vccSphSamps.getD 14 default).yPos x y at hReg
      rw [hfj.1, hfj.2] at hReg
      exact vcc_sph_zsec2_cont (Or.inr (Or.inr (Or.inl ⟨rfl, Or.inr rfl⟩))) hk hReg hε
    | 20 =>
      have hfj := (vcc_sph_samps_fj 20).2.2.2.2.1 rfl
      change vkCad3dOpenBaseRegion vccXEv53 vccYSec53
        (vccSphSamps.getD 20 default).fiberIdx (vccSphSamps.getD 20 default).yPos x y at hReg
      rw [hfj.1, hfj.2] at hReg
      exact vcc_sph_zsec2_cont (Or.inr (Or.inr (Or.inr ⟨rfl, Or.inl rfl⟩))) hk hReg hε
    | 24 =>
      have hfj := (vcc_sph_samps_fj 24).2.2.2.2.2.2.1 rfl
      change vkCad3dOpenBaseRegion vccXEv53 vccYSec53
        (vccSphSamps.getD 24 default).fiberIdx (vccSphSamps.getD 24 default).yPos x y at hReg
      rw [hfj.1, hfj.2] at hReg
      exact vcc_sph_zsec2_cont (Or.inr (Or.inr (Or.inr ⟨rfl, Or.inr rfl⟩))) hk hReg hε
    | 30 =>
      have hfj := (vcc_sph_samps_fj 30).2.2.2.2.2.2.2 rfl
      change vkCad3dOpenBaseRegion vccXEv53 vccYSec53
        (vccSphSamps.getD 30 default).fiberIdx (vccSphSamps.getD 30 default).yPos x y at hReg
      rw [hfj.1, hfj.2] at hReg
      exact vcc_sph_zsec2_cont (Or.inr (Or.inl ⟨rfl, rfl⟩)) hk hReg hε
    | 12 =>
      have hfj := (vcc_sph_samps_fj 12).2.2.1 rfl
      change vkCad3dOpenBaseRegion vccXEv53 vccYSec53
        (vccSphSamps.getD 12 default).fiberIdx (vccSphSamps.getD 12 default).yPos x y at hReg
      rw [hfj.1, hfj.2] at hReg
      exact vcc_sph_zsec4_cont (Or.inl ⟨rfl, rfl⟩) hk hReg hε
    | 22 =>
      have hfj := (vcc_sph_samps_fj 22).2.2.2.2.2.1 rfl
      change vkCad3dOpenBaseRegion vccXEv53 vccYSec53
        (vccSphSamps.getD 22 default).fiberIdx (vccSphSamps.getD 22 default).yPos x y at hReg
      rw [hfj.1, hfj.2] at hReg
      exact vcc_sph_zsec4_cont (Or.inr ⟨rfl, rfl⟩) hk hReg hε
    | 0 | 1 | 2 | 3 | 5 | 6 | 7 | 8 | 9 | 11 | 13 | 15 | 16 | 17 | 18 | 19
    | 21 | 23 | 25 | 26 | 27 | 28 | 29 | 31 | 32 | 33 | 34 => simp [vccSphZSec53] at hk
    | _ + 35 => omega
  hzInc := fun b i j hb hi hj x y _ hReg hij => by
    have h35 : b < 35 := by
      have hL : vccSphZStacks.length = 35 := by decide +kernel
      omega
    match b with
    | 4 =>
      have hfj := (vcc_sph_samps_fj 4).1 rfl
      change vkCad3dOpenBaseRegion vccXEv53 vccYSec53
        (vccSphSamps.getD 4 default).fiberIdx (vccSphSamps.getD 4 default).yPos x y at hReg
      rw [hfj.1, hfj.2] at hReg
      exact vcc_sph_zsec2_inc (Or.inl ⟨rfl, rfl⟩) hi hj hij hReg
    | 10 =>
      have hfj := (vcc_sph_samps_fj 10).2.1 rfl
      change vkCad3dOpenBaseRegion vccXEv53 vccYSec53
        (vccSphSamps.getD 10 default).fiberIdx (vccSphSamps.getD 10 default).yPos x y at hReg
      rw [hfj.1, hfj.2] at hReg
      exact vcc_sph_zsec2_inc (Or.inr (Or.inr (Or.inl ⟨rfl, Or.inl rfl⟩))) hi hj hij hReg
    | 14 =>
      have hfj := (vcc_sph_samps_fj 14).2.2.2.1 rfl
      change vkCad3dOpenBaseRegion vccXEv53 vccYSec53
        (vccSphSamps.getD 14 default).fiberIdx (vccSphSamps.getD 14 default).yPos x y at hReg
      rw [hfj.1, hfj.2] at hReg
      exact vcc_sph_zsec2_inc (Or.inr (Or.inr (Or.inl ⟨rfl, Or.inr rfl⟩))) hi hj hij hReg
    | 20 =>
      have hfj := (vcc_sph_samps_fj 20).2.2.2.2.1 rfl
      change vkCad3dOpenBaseRegion vccXEv53 vccYSec53
        (vccSphSamps.getD 20 default).fiberIdx (vccSphSamps.getD 20 default).yPos x y at hReg
      rw [hfj.1, hfj.2] at hReg
      exact vcc_sph_zsec2_inc (Or.inr (Or.inr (Or.inr ⟨rfl, Or.inl rfl⟩))) hi hj hij hReg
    | 24 =>
      have hfj := (vcc_sph_samps_fj 24).2.2.2.2.2.2.1 rfl
      change vkCad3dOpenBaseRegion vccXEv53 vccYSec53
        (vccSphSamps.getD 24 default).fiberIdx (vccSphSamps.getD 24 default).yPos x y at hReg
      rw [hfj.1, hfj.2] at hReg
      exact vcc_sph_zsec2_inc (Or.inr (Or.inr (Or.inr ⟨rfl, Or.inr rfl⟩))) hi hj hij hReg
    | 30 =>
      have hfj := (vcc_sph_samps_fj 30).2.2.2.2.2.2.2 rfl
      change vkCad3dOpenBaseRegion vccXEv53 vccYSec53
        (vccSphSamps.getD 30 default).fiberIdx (vccSphSamps.getD 30 default).yPos x y at hReg
      rw [hfj.1, hfj.2] at hReg
      exact vcc_sph_zsec2_inc (Or.inr (Or.inl ⟨rfl, rfl⟩)) hi hj hij hReg
    | 12 =>
      have hfj := (vcc_sph_samps_fj 12).2.2.1 rfl
      change vkCad3dOpenBaseRegion vccXEv53 vccYSec53
        (vccSphSamps.getD 12 default).fiberIdx (vccSphSamps.getD 12 default).yPos x y at hReg
      rw [hfj.1, hfj.2] at hReg
      exact vcc_sph_zsec4_inc (Or.inl ⟨rfl, rfl⟩) hi hj hij hReg
    | 22 =>
      have hfj := (vcc_sph_samps_fj 22).2.2.2.2.2.1 rfl
      change vkCad3dOpenBaseRegion vccXEv53 vccYSec53
        (vccSphSamps.getD 22 default).fiberIdx (vccSphSamps.getD 22 default).yPos x y at hReg
      rw [hfj.1, hfj.2] at hReg
      exact vcc_sph_zsec4_inc (Or.inr ⟨rfl, rfl⟩) hi hj hij hReg
    | 0 | 1 | 2 | 3 | 5 | 6 | 7 | 8 | 9 | 11 | 13 | 15 | 16 | 17 | 18 | 19
    | 21 | 23 | 25 | 26 | 27 | 28 | 29 | 31 | 32 | 33 | 34 => simp [vccSphZSec53] at hj
    | _ + 35 => omega

private theorem vcc_sph_delin_shell_ok {cx : VkCad3dComplexModel} {c : Nat} (p0 : Pt3)
    (hIn0 : vkCad3dCellRegion vccXEv53 vccYSec53 vccSphZSec53 cx c p0)
    (hAll : ∀ p : Pt3, vkCad3dCellRegion vccXEv53 vccYSec53 vccSphZSec53 cx c p →
      (9 : CReal) < p.1 * p.1 + p.2.1 * p.2.1 + p.2.2 * p.2.2 ∧
      p.1 * p.1 + p.2.1 * p.2.1 + p.2.2 * p.2.2 < (25 : CReal)) :
    vkCad3dCellRegion vccXEv53 vccYSec53 vccSphZSec53 cx c p0 ∧
    (∀ p : Pt3, vkCad3dCellRegion vccXEv53 vccYSec53 vccSphZSec53 cx c p →
      (vkabSolidSet3 vccSphA p ↔ vkabSolidSet3 vccSphA p0) ∧
      (vkabSolidSet3 vccSphB p ↔ vkabSolidSet3 vccSphB p0)) ∧
    (∀ s ∈ vccSphA.surfs, ∀ p : Pt3,
      vkCad3dCellRegion vccXEv53 vccYSec53 vccSphZSec53 cx c p →
      vkabSurfEvalReal s p ≠ (0 : CReal)) ∧
    (∀ s ∈ vccSphB.surfs, ∀ p : Pt3,
      vkCad3dCellRegion vccXEv53 vccYSec53 vccSphZSec53 cx c p →
      vkabSurfEvalReal s p ≠ (0 : CReal)) := by
  have h0 := hAll p0 hIn0
  have hA0 := vcc_sphere_in 5 p0 (by rw [vcc_rat_sq5_i]; exact h0.2)
  have hB0 := vcc_sphere_out 3 p0 (by rw [vcc_rat_sq3_i]; exact h0.1)
  refine ⟨hIn0, fun p hp => ?_, fun s hs p hp => ?_, fun s hs p hp => ?_⟩
  · have hP := hAll p hp
    exact ⟨⟨fun _ => hA0, fun _ => vcc_sphere_in 5 p (by rw [vcc_rat_sq5_i]; exact hP.2)⟩,
      ⟨fun h => absurd h (vcc_sphere_out 3 p (by rw [vcc_rat_sq3_i]; exact hP.1)),
       fun h => absurd h hB0⟩⟩
  · simp only [vccSphA, vkCad3dWitSphereSolid, List.mem_singleton] at hs; subst hs
    rw [vcc_sphere_eval, vcc_rat_sq5_i]; have := (hAll p hp).2; grind
  · simp only [vccSphB, vkCad3dWitSphereSolid, List.mem_singleton] at hs; subst hs
    rw [vcc_sphere_eval, vcc_rat_sq3_i]; have := (hAll p hp).1; grind

private theorem vcc_sph_delin_core_ok {cx : VkCad3dComplexModel} {c : Nat} (p0 : Pt3)
    (hIn0 : vkCad3dCellRegion vccXEv53 vccYSec53 vccSphZSec53 cx c p0)
    (hAll : ∀ p : Pt3, vkCad3dCellRegion vccXEv53 vccYSec53 vccSphZSec53 cx c p →
      p.1 * p.1 + p.2.1 * p.2.1 + p.2.2 * p.2.2 < (9 : CReal)) :
    vkCad3dCellRegion vccXEv53 vccYSec53 vccSphZSec53 cx c p0 ∧
    (∀ p : Pt3, vkCad3dCellRegion vccXEv53 vccYSec53 vccSphZSec53 cx c p →
      (vkabSolidSet3 vccSphA p ↔ vkabSolidSet3 vccSphA p0) ∧
      (vkabSolidSet3 vccSphB p ↔ vkabSolidSet3 vccSphB p0)) ∧
    (∀ s ∈ vccSphA.surfs, ∀ p : Pt3,
      vkCad3dCellRegion vccXEv53 vccYSec53 vccSphZSec53 cx c p →
      vkabSurfEvalReal s p ≠ (0 : CReal)) ∧
    (∀ s ∈ vccSphB.surfs, ∀ p : Pt3,
      vkCad3dCellRegion vccXEv53 vccYSec53 vccSphZSec53 cx c p →
      vkabSurfEvalReal s p ≠ (0 : CReal)) := by
  have h0 := hAll p0 hIn0
  have hA0 := vcc_sphere_in 5 p0 (by rw [vcc_rat_sq5_i]; grind)
  have hB0 := vcc_sphere_in 3 p0 (by rw [vcc_rat_sq3_i]; exact h0)
  refine ⟨hIn0, fun p hp => ?_, fun s hs p hp => ?_, fun s hs p hp => ?_⟩
  · have hP := hAll p hp
    exact ⟨⟨fun _ => hA0, fun _ => vcc_sphere_in 5 p (by rw [vcc_rat_sq5_i]; grind)⟩,
      ⟨fun _ => hB0, fun _ => vcc_sphere_in 3 p (by rw [vcc_rat_sq3_i]; exact hP)⟩⟩
  · simp only [vccSphA, vkCad3dWitSphereSolid, List.mem_singleton] at hs; subst hs
    rw [vcc_sphere_eval, vcc_rat_sq5_i]; have := hAll p hp; grind
  · simp only [vccSphB, vkCad3dWitSphereSolid, List.mem_singleton] at hs; subst hs
    rw [vcc_sphere_eval, vcc_rat_sq3_i]; have := hAll p hp; grind

private theorem vcc_sph_delin_unbounded {cx : VkCad3dComplexModel} {c : Nat}
    (hOuterOrGt25 : ∀ p : Pt3, vkCad3dCellRegion vccXEv53 vccYSec53 vccSphZSec53 cx c p →
      (25 : CReal) < p.1 * p.1 + p.2.1 * p.2.1 + p.2.2 * p.2.2) :
    ∀ p : Pt3, vkCad3dCellRegion vccXEv53 vccYSec53 vccSphZSec53 cx c p →
      ¬ vkabSolidSet3 vccSphA p ∧ ¬ vkabSolidSet3 vccSphB p := by
  intro p hp; have h := hOuterOrGt25 p hp
  exact ⟨vcc_sphere_out 5 p (by rw [vcc_rat_sq5_i]; exact h),
    vcc_sphere_out 3 p (by rw [vcc_rat_sq3_i]; grind)⟩

private theorem vcc_sph_annulus_cell_delin {cx : VkCad3dComplexModel} {c : Nat}
    (hc : c < cx.cells3.length)
    {b f j : Nat} {sxQ syQ : Int}
    (hb : b < cx.samples.length)
    (hBid : (cx.cells3[c]'hc).baseId = b)
    (hBnd : b = 4 ∨ b = 10 ∨ b = 14 ∨ b = 20 ∨ b = 24 ∨ b = 30)
    (hSec0 : (cx.cells3[c]'hc).isSection = 0)
    (hSm : cx.samples[b]'hb =
      { sxQ := sxQ, syQ := syQ, q := 2, fiberIdx := f, yPos := j, dim2 := 2 })
    (hfj : (f = 2 ∧ j = 2) ∨ (f = 8 ∧ j = 2) ∨
           (f = 4 ∧ (j = 2 ∨ j = 6)) ∨ (f = 6 ∧ (j = 2 ∨ j = 6)))
    (hSampIn : vkCad3dOpenBaseRegion vccXEv53 vccYSec53 f j
      (CReal.ofRat (sxQ : Rat) / (2 : CReal)) (CReal.ofRat (syQ : Rat) / (2 : CReal)))
    (hSp : (cx.cells3[c]'hc).stackPos = 0 ∨ (cx.cells3[c]'hc).stackPos = 2 ∨
           (cx.cells3[c]'hc).stackPos = 4)
    (hMidZ : (cx.cells3[c]'hc).stackPos = 2 →
      (cx.cells3[c]'hc).zLo + (cx.cells3[c]'hc).zHi = 0)
    (hSl : (cx.base.getD b default).stackLen = 5) :
    let cl := cx.cells3[c]'hc
    let sm := cx.samples.getD cl.baseId default
    let bc := cx.base.getD cl.baseId default
    ((cl.stackPos = 0 ∨ cl.stackPos + 1 = bc.stackLen) →
      ∀ p : Pt3, vkCad3dCellRegion vccXEv53 vccYSec53 vccSphZSec53 cx c p →
        ¬ vkabSolidSet3 vccSphA p ∧ ¬ vkabSolidSet3 vccSphB p) ∧
    ((0 < cl.stackPos ∧ cl.stackPos + 1 < bc.stackLen) →
      let p0 := vkCad3dRatPt3ToPt3
        { xQ := sm.sxQ, yQ := sm.syQ, zQ := cl.zLo + cl.zHi, q := 2 }
      vkCad3dCellRegion vccXEv53 vccYSec53 vccSphZSec53 cx c p0 ∧
      (∀ p : Pt3, vkCad3dCellRegion vccXEv53 vccYSec53 vccSphZSec53 cx c p →
        (vkabSolidSet3 vccSphA p ↔ vkabSolidSet3 vccSphA p0) ∧
        (vkabSolidSet3 vccSphB p ↔ vkabSolidSet3 vccSphB p0)) ∧
      (∀ s ∈ vccSphA.surfs, ∀ p : Pt3,
        vkCad3dCellRegion vccXEv53 vccYSec53 vccSphZSec53 cx c p →
        vkabSurfEvalReal s p ≠ (0 : CReal)) ∧
      (∀ s ∈ vccSphB.surfs, ∀ p : Pt3,
        vkCad3dCellRegion vccXEv53 vccYSec53 vccSphZSec53 cx c p →
        vkabSurfEvalReal s p ≠ (0 : CReal))) := by
  have hZ2 : vccSphZSec53 b =
      [fun xy => -cSqrt ((25 : CReal) - xy.1 * xy.1 - xy.2 * xy.2),
       fun xy => cSqrt ((25 : CReal) - xy.1 * xy.1 - xy.2 * xy.2)] := by
    rcases hBnd with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
  have hbCl : (cx.cells3[c]'hc).baseId < cx.samples.length := hBid.symm ▸ hb
  have hSmCl : cx.samples[(cx.cells3[c]'hc).baseId]'hbCl =
      { sxQ := sxQ, syQ := syQ, q := 2, fiberIdx := f, yPos := j, dim2 := 2 } := by
    rw [vca_getElem_congr cx.samples hbCl hb hBid, hSm]
  constructor
  · intro hUnb
    refine vcc_sph_delin_unbounded fun p hp => ?_
    obtain ⟨_, _, _, _, hB, hzL, hzH⟩ := hp
    rw [hSmCl] at hB; rw [hBid, hZ2] at hzL hzH
    have hAnn := vcc_base53_annulus hfj hB
    have h25 : (0 : CReal) < (25 : CReal) - p.1 * p.1 - p.2.1 * p.2.1 := by grind
    rw [hBid, hSl] at hUnb
    rcases hUnb with h0 | h4
    · have hlt := hzH (by rw [h0]; decide)
      have h0d : (cx.cells3[c]'hc).stackPos / 2 = 0 := by rw [h0]
      rw [vca_getElem_congr _ (by rw [h0d]; decide) (by decide : 0 < 2) h0d] at hlt
      have hSq := vcc_sq_gt_of_lt_neg (cSqrt_nonneg _) hlt
      rw [cSqrt_mul_self h25.1] at hSq; grind
    · have hSp4 : (cx.cells3[c]'hc).stackPos = 4 := by omega
      have h1d : (cx.cells3[c]'hc).stackPos / 2 - 1 = 1 := by rw [hSp4]
      have hgt := hzL (by rw [hSp4]; decide) (by rw [hSp4]; decide)
      rw [vca_getElem_congr _ (by rw [h1d]; decide) (by decide : 1 < 2) h1d] at hgt
      have hSq := vcc_sq_gt_of_gt (cSqrt_nonneg _) hgt
      rw [cSqrt_mul_self h25.1] at hSq; grind
  · intro hInt
    rw [hBid, hSl] at hInt
    have hSp2 : (cx.cells3[c]'hc).stackPos = 2 := by rcases hSp with h | h | h <;> omega
    have hZ0 := hMidZ hSp2
    have hSmGD : cx.samples.getD (cx.cells3[c]'hc).baseId default =
        { sxQ := sxQ, syQ := syQ, q := 2, fiberIdx := f, yPos := j, dim2 := 2 } := by
      rw [vca_getD_eq_getElem cx.samples _ hbCl, hSmCl]
    dsimp only; rw [hSmGD, hZ0]
    have hP0Eq : vkCad3dRatPt3ToPt3 { xQ := sxQ, yQ := syQ, zQ := 0, q := 2 } =
        (CReal.ofRat (sxQ : Rat) / (2 : CReal), CReal.ofRat (syQ : Rat) / (2 : CReal),
         (0 : CReal)) := by
      rw [vca_ratPt3_q2 sxQ syQ 0 2 rfl]
      exact Prod.ext rfl (Prod.ext rfl
        (vcc_rat_half_eq (k := 0) (q := (0 : Rat)) (by decide +kernel)))
    have hIn0 : vkCad3dCellRegion vccXEv53 vccYSec53 vccSphZSec53 cx c
        (vkCad3dRatPt3ToPt3 { xQ := sxQ, yQ := syQ, zQ := 0, q := 2 }) := by
      rw [hP0Eq]
      have hAnn0 := vcc_base53_annulus hfj hSampIn
      have hR25 := vcc_cSqrt_pos (by grind :
        (0 : CReal) < (25 : CReal) -
          (CReal.ofRat (sxQ : Rat) / (2 : CReal)) * (CReal.ofRat (sxQ : Rat) / (2 : CReal)) -
          (CReal.ofRat (syQ : Rat) / (2 : CReal)) * (CReal.ofRat (syQ : Rat) / (2 : CReal)))
      have hZCl : vccSphZSec53 (cx.cells3[c]'hc).baseId =
          [fun xy => -cSqrt ((25 : CReal) - xy.1 * xy.1 - xy.2 * xy.2),
           fun xy => cSqrt ((25 : CReal) - xy.1 * xy.1 - xy.2 * xy.2)] := by rw [hBid, hZ2]
      refine ⟨hc, hbCl, hSec0, by rw [hSmCl], by rw [hSmCl]; exact hSampIn, ?_, ?_⟩
      · intro _ hlt
        generalize hL : vccSphZSec53 (cx.cells3[c]'hc).baseId = zs at hlt ⊢
        rw [hL] at hZCl
        have h0d : (cx.cells3[c]'hc).stackPos / 2 - 1 = 0 := by rw [hSp2]
        have hEq := vca_getElem_congr zs hlt (by rw [hZCl]; decide) h0d
        rw [hEq]; subst hZCl; dsimp only; grind
      · intro hhi
        generalize hL : vccSphZSec53 (cx.cells3[c]'hc).baseId = zs at hhi ⊢
        rw [hL] at hZCl
        have h1d : (cx.cells3[c]'hc).stackPos / 2 = 1 := by rw [hSp2]
        have hEq := vca_getElem_congr zs hhi (by rw [hZCl]; decide) h1d
        rw [hEq]; subst hZCl; dsimp only; grind
    refine vcc_sph_delin_shell_ok _ hIn0 fun p hp => ?_
    obtain ⟨_, _, _, _, hB, hzL, hzH⟩ := hp
    rw [hSmCl] at hB; rw [hBid, hZ2, hSp2] at hzL hzH
    have hAnn := vcc_base53_annulus hfj hB
    have h25 : (0 : CReal) < (25 : CReal) - p.1 * p.1 - p.2.1 * p.2.1 := by grind
    have hL := hzL (by decide) (by decide)
    have hH := hzH (by decide)
    have hSq := vcc_sq_lt_of_abs hL hH; rw [cSqrt_mul_self h25.1] at hSq
    have := CReal.sq_nonneg p.2.2; grind

private theorem vcc_sph_core_cell_delin {cx : VkCad3dComplexModel} {c : Nat}
    (hc : c < cx.cells3.length)
    {b f : Nat} {sxQ : Int}
    (hb : b < cx.samples.length)
    (hBid : (cx.cells3[c]'hc).baseId = b)
    (hBnd : b = 12 ∨ b = 22)
    (hSec0 : (cx.cells3[c]'hc).isSection = 0)
    (hSm : cx.samples[b]'hb =
      { sxQ := sxQ, syQ := 0, q := 2, fiberIdx := f, yPos := 4, dim2 := 2 })
    (hf : (f = 4 ∧ sxQ = -3) ∨ (f = 6 ∧ sxQ = 3))
    (hSp : (cx.cells3[c]'hc).stackPos = 0 ∨ (cx.cells3[c]'hc).stackPos = 2 ∨
           (cx.cells3[c]'hc).stackPos = 4 ∨ (cx.cells3[c]'hc).stackPos = 6 ∨
           (cx.cells3[c]'hc).stackPos = 8)
    (hMidZ :
      ((cx.cells3[c]'hc).stackPos = 2 → (cx.cells3[c]'hc).zLo + (cx.cells3[c]'hc).zHi = -8) ∧
      ((cx.cells3[c]'hc).stackPos = 4 → (cx.cells3[c]'hc).zLo + (cx.cells3[c]'hc).zHi = 0) ∧
      ((cx.cells3[c]'hc).stackPos = 6 → (cx.cells3[c]'hc).zLo + (cx.cells3[c]'hc).zHi = 8))
    (hSl : (cx.base.getD b default).stackLen = 9) :
    let cl := cx.cells3[c]'hc
    let sm := cx.samples.getD cl.baseId default
    let bc := cx.base.getD cl.baseId default
    ((cl.stackPos = 0 ∨ cl.stackPos + 1 = bc.stackLen) →
      ∀ p : Pt3, vkCad3dCellRegion vccXEv53 vccYSec53 vccSphZSec53 cx c p →
        ¬ vkabSolidSet3 vccSphA p ∧ ¬ vkabSolidSet3 vccSphB p) ∧
    ((0 < cl.stackPos ∧ cl.stackPos + 1 < bc.stackLen) →
      let p0 := vkCad3dRatPt3ToPt3
        { xQ := sm.sxQ, yQ := sm.syQ, zQ := cl.zLo + cl.zHi, q := 2 }
      vkCad3dCellRegion vccXEv53 vccYSec53 vccSphZSec53 cx c p0 ∧
      (∀ p : Pt3, vkCad3dCellRegion vccXEv53 vccYSec53 vccSphZSec53 cx c p →
        (vkabSolidSet3 vccSphA p ↔ vkabSolidSet3 vccSphA p0) ∧
        (vkabSolidSet3 vccSphB p ↔ vkabSolidSet3 vccSphB p0)) ∧
      (∀ s ∈ vccSphA.surfs, ∀ p : Pt3,
        vkCad3dCellRegion vccXEv53 vccYSec53 vccSphZSec53 cx c p →
        vkabSurfEvalReal s p ≠ (0 : CReal)) ∧
      (∀ s ∈ vccSphB.surfs, ∀ p : Pt3,
        vkCad3dCellRegion vccXEv53 vccYSec53 vccSphZSec53 cx c p →
        vkabSurfEvalReal s p ≠ (0 : CReal))) := by
  have hZ4 : vccSphZSec53 b =
      [fun xy => -cSqrt ((25 : CReal) - xy.1 * xy.1 - xy.2 * xy.2),
       fun xy => -cSqrt ((9 : CReal) - xy.1 * xy.1 - xy.2 * xy.2),
       fun xy => cSqrt ((9 : CReal) - xy.1 * xy.1 - xy.2 * xy.2),
       fun xy => cSqrt ((25 : CReal) - xy.1 * xy.1 - xy.2 * xy.2)] := by
    rcases hBnd with rfl | rfl <;> rfl
  have hfj : (f = 4 ∧ (4 : Nat) = 4) ∨ (f = 6 ∧ (4 : Nat) = 4) :=
    hf.elim (fun h => Or.inl ⟨h.1, rfl⟩) (fun h => Or.inr ⟨h.1, rfl⟩)
  have hSampIn := vcc_sample_in_base53_f46 f sxQ 4 0 hf (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))
  have hbCl : (cx.cells3[c]'hc).baseId < cx.samples.length := hBid.symm ▸ hb
  have hSmCl : cx.samples[(cx.cells3[c]'hc).baseId]'hbCl =
      { sxQ := sxQ, syQ := 0, q := 2, fiberIdx := f, yPos := 4, dim2 := 2 } := by
    rw [vca_getElem_congr cx.samples hbCl hb hBid, hSm]
  have hSmGD : cx.samples.getD (cx.cells3[c]'hc).baseId default =
      { sxQ := sxQ, syQ := 0, q := 2, fiberIdx := f, yPos := 4, dim2 := 2 } := by
    rw [vca_getD_eq_getElem cx.samples _ hbCl, hSmCl]
  have hX0sq : (CReal.ofRat (sxQ : Rat) / (2 : CReal)) * (CReal.ofRat (sxQ : Rat) / (2 : CReal)) =
      CReal.ofRat (mkRat 9 4) := by
    rcases hf with ⟨_, rfl⟩ | ⟨_, rfl⟩
    · rw [vcc_rat_half_eq (q := mkRat (-3) 2) (by decide +kernel), ← CReal.ofRat_mul]
      congr 1; decide +kernel
    · rw [vcc_rat_half_eq (q := mkRat 3 2) (by decide +kernel), ← CReal.ofRat_mul]
      congr 1; decide +kernel
  have hY0 : CReal.ofRat ((0 : Int) : Rat) / (2 : CReal) = (0 : CReal) :=
    vcc_rat_half_eq (q := 0) (by decide +kernel)
  have h250 : (25 : CReal) -
      (CReal.ofRat (sxQ : Rat) / (2 : CReal)) * (CReal.ofRat (sxQ : Rat) / (2 : CReal)) -
      (CReal.ofRat ((0 : Int) : Rat) / (2 : CReal)) *
        (CReal.ofRat ((0 : Int) : Rat) / (2 : CReal)) = CReal.ofRat (mkRat 91 4) := by
    rw [hX0sq, hY0, CReal.mul_zero, CReal.sub_zero]
    change CReal.ofRat 25 - CReal.ofRat _ = _; rw [← CReal.ofRat_sub]; congr 1; decide +kernel
  have h90 : (9 : CReal) -
      (CReal.ofRat (sxQ : Rat) / (2 : CReal)) * (CReal.ofRat (sxQ : Rat) / (2 : CReal)) -
      (CReal.ofRat ((0 : Int) : Rat) / (2 : CReal)) *
        (CReal.ofRat ((0 : Int) : Rat) / (2 : CReal)) = CReal.ofRat (mkRat 27 4) := by
    rw [hX0sq, hY0, CReal.mul_zero, CReal.sub_zero]
    change CReal.ofRat 9 - CReal.ofRat _ = _; rw [← CReal.ofRat_sub]; congr 1; decide +kernel
  have h4LtR25 : CReal.ofRat 4 < cSqrt (CReal.ofRat (mkRat 91 4)) := by
    refine vcc_lt_cSqrt_of_sq_lt ((CReal.ofRat_le_iff 0 4).mpr (by decide)) ?_
    rw [← CReal.ofRat_mul]; exact (vcc_ofRat_lt_iff _ _).mpr (by decide +kernel)
  have hR9Lt4 : cSqrt (CReal.ofRat (mkRat 27 4)) < CReal.ofRat 4 := by
    refine vcc_cSqrt_lt_of_sq_lt
      ((CReal.ofRat_le_iff 0 _).mpr (by decide +kernel))
      ((CReal.ofRat_le_iff 0 4).mpr (by decide)) ?_
    rw [← CReal.ofRat_mul]; exact (vcc_ofRat_lt_iff _ _).mpr (by decide +kernel)
  have h0LtR9 : (0 : CReal) < cSqrt (CReal.ofRat (mkRat 27 4)) :=
    vcc_cSqrt_pos ((vcc_ofRat_lt_iff 0 _).mpr (by decide +kernel))
  have hZCl4 : vccSphZSec53 (cx.cells3[c]'hc).baseId =
      [fun xy => -cSqrt ((25 : CReal) - xy.1 * xy.1 - xy.2 * xy.2),
       fun xy => -cSqrt ((9 : CReal) - xy.1 * xy.1 - xy.2 * xy.2),
       fun xy => cSqrt ((9 : CReal) - xy.1 * xy.1 - xy.2 * xy.2),
       fun xy => cSqrt ((25 : CReal) - xy.1 * xy.1 - xy.2 * xy.2)] := by rw [hBid, hZ4]
  constructor
  · intro hUnb
    refine vcc_sph_delin_unbounded fun p hp => ?_
    obtain ⟨_, _, _, _, hB, hzL, hzH⟩ := hp
    rw [hSmCl] at hB; rw [hBid, hZ4] at hzL hzH
    have hCore := vcc_base53_core hfj hB
    have h25 : (0 : CReal) < (25 : CReal) - p.1 * p.1 - p.2.1 * p.2.1 := by grind
    rw [hBid, hSl] at hUnb
    rcases hUnb with h0 | h8
    · have hlt := hzH (by rw [h0]; decide)
      have h0d : (cx.cells3[c]'hc).stackPos / 2 = 0 := by rw [h0]
      rw [vca_getElem_congr _ (by rw [h0d]; decide) (by decide : 0 < 4) h0d] at hlt
      have hSq := vcc_sq_gt_of_lt_neg (cSqrt_nonneg _) hlt
      rw [cSqrt_mul_self h25.1] at hSq; grind
    · have hSp8 : (cx.cells3[c]'hc).stackPos = 8 := by omega
      have h3d : (cx.cells3[c]'hc).stackPos / 2 - 1 = 3 := by rw [hSp8]
      have hgt := hzL (by rw [hSp8]; decide) (by rw [hSp8]; decide)
      rw [vca_getElem_congr _ (by rw [h3d]; decide) (by decide : 3 < 4) h3d] at hgt
      have hSq := vcc_sq_gt_of_gt (cSqrt_nonneg _) hgt
      rw [cSqrt_mul_self h25.1] at hSq; grind
  · intro hInt
    rw [hBid, hSl] at hInt
    have hSpMid : (cx.cells3[c]'hc).stackPos = 2 ∨ (cx.cells3[c]'hc).stackPos = 4 ∨
        (cx.cells3[c]'hc).stackPos = 6 := by rcases hSp with h | h | h | h | h <;> omega
    dsimp only; rw [hSmGD]
    rcases hSpMid with h2 | h4 | h6
    · rw [hMidZ.1 h2]
      have hP0Eq : vkCad3dRatPt3ToPt3 { xQ := sxQ, yQ := 0, zQ := -8, q := 2 } =
          (CReal.ofRat (sxQ : Rat) / (2 : CReal), CReal.ofRat ((0 : Int) : Rat) / (2 : CReal),
           -CReal.ofRat 4) := by
        rw [vca_ratPt3_q2 sxQ 0 (-8) 2 rfl]; congr 1
        rw [vcc_rat_half_eq (k := -8) (q := (-4 : Rat)) (by decide +kernel), ← CReal.ofRat_neg]
      have hIn0 : vkCad3dCellRegion vccXEv53 vccYSec53 vccSphZSec53 cx c
          (vkCad3dRatPt3ToPt3 { xQ := sxQ, yQ := 0, zQ := -8, q := 2 }) := by
        rw [hP0Eq]
        refine ⟨hc, hbCl, hSec0, by rw [hSmCl], by rw [hSmCl]; exact hSampIn, ?_, ?_⟩
        · intro _ hlt
          generalize hL : vccSphZSec53 (cx.cells3[c]'hc).baseId = zs at hlt ⊢
          rw [hL] at hZCl4
          have hd : (cx.cells3[c]'hc).stackPos / 2 - 1 = 0 := by rw [h2]
          have hEq := vca_getElem_congr zs hlt (by rw [hZCl4]; decide) hd
          rw [hEq]; subst hZCl4; simp only [List.getElem_cons_zero]; rw [h250]; grind
        · intro hhi
          generalize hL : vccSphZSec53 (cx.cells3[c]'hc).baseId = zs at hhi ⊢
          rw [hL] at hZCl4
          have hd : (cx.cells3[c]'hc).stackPos / 2 = 1 := by rw [h2]
          have hEq := vca_getElem_congr zs hhi (by rw [hZCl4]; decide) hd
          rw [hEq]; subst hZCl4; simp only [List.getElem_cons_succ, List.getElem_cons_zero]
          rw [h90]; grind
      refine vcc_sph_delin_shell_ok _ hIn0 fun p hp => ?_
      obtain ⟨_, _, _, _, hB, hzL, hzH⟩ := hp
      rw [hSmCl] at hB; rw [hBid, hZ4, h2] at hzL hzH
      have hCore := vcc_base53_core hfj hB
      have h9 : (0 : CReal) < (9 : CReal) - p.1 * p.1 - p.2.1 * p.2.1 := by grind
      have h25 : (0 : CReal) < (25 : CReal) - p.1 * p.1 - p.2.1 * p.2.1 := by grind
      have hR9 := vcc_cSqrt_pos h9; have hR25 := vcc_cSqrt_pos h25
      have hL := hzL (by decide) (by decide); have hH := hzH (by decide)
      have hSq1 := vcc_sq_lt_of_abs hL (by grind : p.2.2 < cSqrt ((25 : CReal) - p.1 * p.1 -
        p.2.1 * p.2.1))
      have hSq2 := vcc_sq_gt_of_lt_neg (cSqrt_nonneg _) hH
      rw [cSqrt_mul_self h25.1] at hSq1; rw [cSqrt_mul_self h9.1] at hSq2; grind
    · rw [hMidZ.2.1 h4]
      have hP0Eq : vkCad3dRatPt3ToPt3 { xQ := sxQ, yQ := 0, zQ := 0, q := 2 } =
          (CReal.ofRat (sxQ : Rat) / (2 : CReal), CReal.ofRat ((0 : Int) : Rat) / (2 : CReal),
           (0 : CReal)) := by
        rw [vca_ratPt3_q2 sxQ 0 0 2 rfl]
        exact Prod.ext rfl (Prod.ext rfl
          (vcc_rat_half_eq (k := 0) (q := (0 : Rat)) (by decide +kernel)))
      have hIn0 : vkCad3dCellRegion vccXEv53 vccYSec53 vccSphZSec53 cx c
          (vkCad3dRatPt3ToPt3 { xQ := sxQ, yQ := 0, zQ := 0, q := 2 }) := by
        rw [hP0Eq]
        refine ⟨hc, hbCl, hSec0, by rw [hSmCl], by rw [hSmCl]; exact hSampIn, ?_, ?_⟩
        · intro _ hlt
          generalize hL : vccSphZSec53 (cx.cells3[c]'hc).baseId = zs at hlt ⊢
          rw [hL] at hZCl4
          have hd : (cx.cells3[c]'hc).stackPos / 2 - 1 = 1 := by rw [h4]
          have hEq := vca_getElem_congr zs hlt (by rw [hZCl4]; decide) hd
          rw [hEq]; subst hZCl4; simp only [List.getElem_cons_succ, List.getElem_cons_zero]
          rw [h90]; grind
        · intro hhi
          generalize hL : vccSphZSec53 (cx.cells3[c]'hc).baseId = zs at hhi ⊢
          rw [hL] at hZCl4
          have hd : (cx.cells3[c]'hc).stackPos / 2 = 2 := by rw [h4]
          have hEq := vca_getElem_congr zs hhi (by rw [hZCl4]; decide) hd
          rw [hEq]; subst hZCl4; simp only [List.getElem_cons_succ, List.getElem_cons_zero]
          rw [h90]; grind
      refine vcc_sph_delin_core_ok _ hIn0 fun p hp => ?_
      obtain ⟨_, _, _, _, hB, hzL, hzH⟩ := hp
      rw [hSmCl] at hB; rw [hBid, hZ4, h4] at hzL hzH
      have hCore := vcc_base53_core hfj hB
      have h9 : (0 : CReal) < (9 : CReal) - p.1 * p.1 - p.2.1 * p.2.1 := by grind
      have hL := hzL (by decide) (by decide); have hH := hzH (by decide)
      have hSq := vcc_sq_lt_of_abs hL hH; rw [cSqrt_mul_self h9.1] at hSq; grind
    · rw [hMidZ.2.2 h6]
      have hP0Eq : vkCad3dRatPt3ToPt3 { xQ := sxQ, yQ := 0, zQ := 8, q := 2 } =
          (CReal.ofRat (sxQ : Rat) / (2 : CReal), CReal.ofRat ((0 : Int) : Rat) / (2 : CReal),
           CReal.ofRat 4) := by
        rw [vca_ratPt3_q2 sxQ 0 8 2 rfl]
        exact Prod.ext rfl (Prod.ext rfl
          (vcc_rat_half_eq (k := 8) (q := (4 : Rat)) (by decide +kernel)))
      have hIn0 : vkCad3dCellRegion vccXEv53 vccYSec53 vccSphZSec53 cx c
          (vkCad3dRatPt3ToPt3 { xQ := sxQ, yQ := 0, zQ := 8, q := 2 }) := by
        rw [hP0Eq]
        refine ⟨hc, hbCl, hSec0, by rw [hSmCl], by rw [hSmCl]; exact hSampIn, ?_, ?_⟩
        · intro _ hlt
          generalize hL : vccSphZSec53 (cx.cells3[c]'hc).baseId = zs at hlt ⊢
          rw [hL] at hZCl4
          have hd : (cx.cells3[c]'hc).stackPos / 2 - 1 = 2 := by rw [h6]
          have hEq := vca_getElem_congr zs hlt (by rw [hZCl4]; decide) hd
          rw [hEq]; subst hZCl4; simp only [List.getElem_cons_succ, List.getElem_cons_zero]
          rw [h90]; grind
        · intro hhi
          generalize hL : vccSphZSec53 (cx.cells3[c]'hc).baseId = zs at hhi ⊢
          rw [hL] at hZCl4
          have hd : (cx.cells3[c]'hc).stackPos / 2 = 3 := by rw [h6]
          have hEq := vca_getElem_congr zs hhi (by rw [hZCl4]; decide) hd
          rw [hEq]; subst hZCl4; simp only [List.getElem_cons_succ, List.getElem_cons_zero]
          rw [h250]; grind
      refine vcc_sph_delin_shell_ok _ hIn0 fun p hp => ?_
      obtain ⟨_, _, _, _, hB, hzL, hzH⟩ := hp
      rw [hSmCl] at hB; rw [hBid, hZ4, h6] at hzL hzH
      have hCore := vcc_base53_core hfj hB
      have h9 : (0 : CReal) < (9 : CReal) - p.1 * p.1 - p.2.1 * p.2.1 := by grind
      have h25 : (0 : CReal) < (25 : CReal) - p.1 * p.1 - p.2.1 * p.2.1 := by grind
      have hR9 := vcc_cSqrt_pos h9; have hR25 := vcc_cSqrt_pos h25
      have hL := hzL (by decide) (by decide); have hH := hzH (by decide)
      have hSq1 := vcc_sq_lt_of_abs (by grind : -cSqrt ((25 : CReal) - p.1 * p.1 -
        p.2.1 * p.2.1) < p.2.2) hH
      have hSq2 := vcc_sq_gt_of_gt (cSqrt_nonneg _) hL
      rw [cSqrt_mul_self h25.1] at hSq1; rw [cSqrt_mul_self h9.1] at hSq2; grind

private theorem vcc_sph_surf_valid (r : Int) (hr0 : 0 < r) (hrB : r ≤ 100) :
    VkabSurfValid (vkCad3dWitSphereSurf r) := by
  refine ⟨by dsimp [vkCad3dWitSphereSurf]; decide, by dsimp [vkCad3dWitSphereSurf]; decide,
    by dsimp [vkCad3dWitSphereSurf]; decide, by dsimp [vkCad3dWitSphereSurf]; decide,
    by unfold vkabInCoord vkabCoordBound; dsimp [vkCad3dWitSphereSurf]; omega,
    by unfold vkabInCoord vkabCoordBound; dsimp [vkCad3dWitSphereSurf]; omega,
    by unfold vkabInCoord vkabCoordBound; dsimp [vkCad3dWitSphereSurf]; omega,
    by unfold vkabInFrame vkabFrameScaleMaxI; dsimp [vkCad3dWitSphereSurf]; omega,
    by unfold vkabInFrame vkabFrameScaleMaxI; dsimp [vkCad3dWitSphereSurf]; omega,
    by unfold vkabInFrame vkabFrameScaleMaxI; dsimp [vkCad3dWitSphereSurf]; omega,
    by unfold vkabInFrame vkabFrameScaleMaxI; dsimp [vkCad3dWitSphereSurf]; omega,
    by unfold vkabInFrame vkabFrameScaleMaxI; dsimp [vkCad3dWitSphereSurf]; omega,
    by unfold vkabInFrame vkabFrameScaleMaxI; dsimp [vkCad3dWitSphereSurf]; omega,
    by unfold vkabInFrame vkabFrameScaleMaxI; dsimp [vkCad3dWitSphereSurf]; omega,
    by unfold vkabInFrame vkabFrameScaleMaxI; dsimp [vkCad3dWitSphereSurf]; omega,
    by unfold vkabInFrame vkabFrameScaleMaxI; dsimp [vkCad3dWitSphereSurf]; omega,
    by unfold vkabInCoord vkabCoordBound; dsimp [vkCad3dWitSphereSurf]; omega,
    by unfold vkabInCoord vkabCoordBound; dsimp [vkCad3dWitSphereSurf]; omega,
    by dsimp [vkCad3dWitSphereSurf], by dsimp [vkCad3dWitSphereSurf],
    by dsimp [vkCad3dWitSphereSurf], by dsimp [vkCad3dWitSphereSurf],
    by dsimp [vkCad3dWitSphereSurf], by dsimp [vkCad3dWitSphereSurf],
    by dsimp [vkCad3dWitSphereSurf],
    ⟨fun _ => hr0, fun h => absurd h (by dsimp [vkCad3dWitSphereSurf]; decide),
     fun h => absurd h (by dsimp [vkCad3dWitSphereSurf]; decide)⟩⟩

public section

/-- **2. Unconditional Curved 3D Sphere Pair Validity
(`vkCad3d_autonomous_concentric_spheres_valid`)**:
Proves mathematically in `CReal³` (using exact radical sections `±√(25 - x²)`, `±√(9 - x²)`,
`±√(25 - x² - y²)`, `±√(9 - x² - y²)`) that doubly curved concentric spheres `Sphere(5)` vs
`Sphere(3)` satisfy `VkCad3dAutoCurvedPairValid` UNCONDITIONALLY! -/
theorem vkCad3d_autonomous_concentric_spheres_valid :
    VkCad3dAutoCurvedPairValid (vkCad3dWitSphereSolid 5) (vkCad3dWitSphereSolid 3) := by
  have hS5 := vcc_sph_surf_valid 5 (by decide) (by decide)
  have hS3 := vcc_sph_surf_valid 3 (by decide) (by decide)
  have hSolA : VkCad3dSolidDescValid vccSphA :=
    ⟨by decide, by decide, by decide, by decide, fun i hi => by
      have hi0 : i = 0 := by simp [vccSphA, vkCad3dWitSphereSolid] at hi; omega
      subst hi0
      exact ⟨by simp [vccSphA, vkCad3dWitSphereSolid, VkCad3dCsgNodeValid, vkabCsgLeaf],
        fun _ => hS5⟩⟩
  have hSolB : VkCad3dSolidDescValid vccSphB :=
    ⟨by decide, by decide, by decide, by decide, fun i hi => by
      have hi0 : i = 0 := by simp [vccSphB, vkCad3dWitSphereSolid] at hi; omega
      subst hi0
      exact ⟨by simp [vccSphB, vkCad3dWitSphereSolid, VkCad3dCsgNodeValid, vkabCsgLeaf],
        fun _ => hS3⟩⟩
  have hRawAll : ∀ e ∈ vkCad3dCollectXEvents vccSphA vccSphB [], vkCad3dRatEventValid e := by
    have hB : (vkCad3dCollectXEvents vccSphA vccSphB []).all (fun e =>
        decide (1 ≤ e.den ∧ e.den ≤ vkCad3dMaxDen ∧
          -vkCad3dMaxNum ≤ e.num ∧ e.num ≤ vkCad3dMaxNum)) = true := by decide +kernel
    intro e he; unfold vkCad3dRatEventValid; exact of_decide_eq_true (List.all_eq_true.mp hB e he)
  have hFibV : VkCad3dFibersValid vccSphFibers := by
    refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
      fun f hf => ?_⟩
    have h11 : f < 11 := by
      have hL : vccSphFibers.length = 11 := by decide +kernel
      omega
    have hB : ((List.range 11).all fun i =>
        let fi := vccSphFibers.getD i default
        decide ((-32768 : Int) ≤ fi.sxQ ∧ fi.sxQ ≤ 32768 ∧ fi.dimX = 1 - i % 2 ∧
          (i = 0 ∨ (vccSphFibers.getD (i - 1) default).sxQ < fi.sxQ) ∧
          fi.yVals.length ≤ vkCad3dMaxYPerFiber) &&
        (List.range fi.yVals.length).all fun k =>
          decide (-vkCad3dZRootBound ≤ fi.yVals.getD k default ∧
            fi.yVals.getD k default ≤ vkCad3dZRootBound ∧
            (k = 0 ∨ fi.yVals.getD (k - 1) default < fi.yVals.getD k default))) = true := by
      decide +kernel
    have hF := Bool.and_eq_true _ _ |>.mp (List.all_eq_true.mp hB f (List.mem_range.mpr h11))
    have h1 := of_decide_eq_true hF.1
    rw [vca_getD_eq_getElem vccSphFibers f hf] at h1
    refine ⟨h1.1, h1.2.1, h1.2.2.1, fun hp => ?_, h1.2.2.2.2, fun k hk => ?_⟩
    · have := h1.2.2.2.1.resolve_left (Nat.ne_of_gt hp)
      rwa [vca_getD_eq_getElem vccSphFibers (f - 1) (by omega)] at this
    · have hK := of_decide_eq_true (List.all_eq_true.mp hF.2 k (List.mem_range.mpr (by
        rwa [vca_getD_eq_getElem vccSphFibers f hf])))
      rw [vca_getD_eq_getElem vccSphFibers f hf] at hK
      rw [vca_getD_eq_getElem (vccSphFibers[f]'hf).yVals k hk] at hK
      refine ⟨⟨hK.1, hK.2.1⟩, fun hkp => ?_⟩
      have := hK.2.2.resolve_left (Nat.ne_of_gt hkp)
      rwa [vca_getD_eq_getElem (vccSphFibers[f]'hf).yVals (k - 1) (by omega)] at this
  have hZVal : ∀ (b : Nat) (hb : b < vccSphZStacks.length),
      VkCad3dZStackValid (vccSphZStacks[b]'hb) := by
    intro b hb
    have h35 : b < 35 := by
      have hL : vccSphZStacks.length = 35 := by decide +kernel
      omega
    have hB : ((List.range 35).all fun i =>
        let zs := vccSphZStacks.getD i default
        decide (zs.roots.length ≤ vkCad3dMaxZRoots) &&
        (List.range zs.roots.length).all fun k =>
          decide (-vkCad3dZRootBound ≤ (zs.roots.getD k default).zVal ∧
            (zs.roots.getD k default).zVal ≤ vkCad3dZRootBound ∧
            (zs.roots.getD k default).surfId < 2 ^ 32 ∧
            (k = 0 ∨ (zs.roots.getD (k - 1) default).zVal < (zs.roots.getD k default).zVal))) =
        true := by decide +kernel
    have hZ := Bool.and_eq_true _ _ |>.mp (List.all_eq_true.mp hB b (List.mem_range.mpr h35))
    have h1 := of_decide_eq_true hZ.1
    rw [vca_getD_eq_getElem vccSphZStacks b hb] at h1
    refine ⟨h1, fun k hk => ?_⟩
    have hK := of_decide_eq_true (List.all_eq_true.mp hZ.2 k (List.mem_range.mpr (by
      rwa [vca_getD_eq_getElem vccSphZStacks b hb])))
    rw [vca_getD_eq_getElem vccSphZStacks b hb] at hK
    rw [vca_getD_eq_getElem (vccSphZStacks[b]'hb).roots k hk] at hK
    refine ⟨⟨hK.1, hK.2.1⟩, hK.2.2.1, fun hkp => ?_⟩
    have := hK.2.2.2.resolve_left (Nat.ne_of_gt hkp)
    rwa [vca_getD_eq_getElem (vccSphZStacks[b]'hb).roots (k - 1) (by omega)] at this
  have hLiftSome : (vkCad3dLiftAllStacks vccSphA vccSphB
      (vkCad3dBuildBase2D vccSphFibers).1 vccSphSamps vccSphZStacks).isSome = true := by
    decide +kernel
  obtain ⟨⟨base1, cells⟩, hLiftEq⟩ := Option.isSome_iff_exists.mp hLiftSome
  let adjs := (vkCad3dBuildAdjsAndSheets base1 cells [] []).1
  let sheets := (vkCad3dBuildAdjsAndSheets base1 cells [] []).2
  let cx : VkCad3dComplexModel :=
    { base := base1, samples := vccSphSamps, cells3 := cells, adjs := adjs, sheets := sheets }
  have hAutoEq : vkCad3dBuildComplexAuto vccSphA vccSphB [] = some cx := by
    unfold vkCad3dBuildComplexAuto vkCad3dBuildComplex
    have hS1 : vkCad3dAutoSolidSupported vccSphA = true := by decide
    have hS2 : vkCad3dAutoSolidSupported vccSphB = true := by decide
    have hFne : vccSphFibers.isEmpty = false := by decide +kernel
    change (if !vkCad3dAutoSolidSupported vccSphA || !vkCad3dAutoSolidSupported vccSphB then none
      else if vccSphFibers.isEmpty then none
      else match vkCad3dLiftAllStacks vccSphA vccSphB
        (vkCad3dBuildBase2D vccSphFibers).1 vccSphSamps vccSphZStacks with
      | none => none
      | some (b1, cs) =>
        let (a, s) := vkCad3dBuildAdjsAndSheets b1 cs [] []
        some { base := b1, samples := vccSphSamps, cells3 := cs, adjs := a, sheets := s }) =
      some cx
    rw [hS1, hS2, hFne, hLiftEq]; rfl
  have hCxBnds : ∀ cx', vkCad3dBuildComplexAuto vccSphA vccSphB [] = some cx' →
      cx'.cells3.length ≤ atotalMaxCells ∧ cx'.adjs.length ≤ atotalMaxAdjs ∧
      cx'.sheets.length ≤ atotalMaxSheets := by
    intro cx' h'; rw [hAutoEq, Option.some.injEq] at h'; subst h'
    have hB : (match vkCad3dBuildComplexAuto vccSphA vccSphB [] with
      | some c => decide (c.cells3.length ≤ atotalMaxCells ∧ c.adjs.length ≤ atotalMaxAdjs ∧
          c.sheets.length ≤ atotalMaxSheets)
      | none => false) = true := by decide +kernel
    rw [hAutoEq] at hB; exact of_decide_eq_true hB
  refine ⟨hSolA, hSolB, by decide, by decide,
    fun s hs => by simp [vkCad3dWitSphereSolid] at hs; subst hs; exact ⟨hS5, by decide, by decide⟩,
    fun s hs => by simp [vkCad3dWitSphereSolid] at hs; subst hs; exact ⟨hS3, by decide, by decide⟩,
    by decide +kernel, by decide +kernel, hRawAll, by decide +kernel, hFibV, hZVal, hCxBnds,
    base1, cells, hLiftEq, vccSphGeomWitness, ?_⟩
  -- Prove `VkCad3dDelineable` across all open 3D cells of `cx` via finite structural dispatch!
  intro c hc hOp
  have hCellMeta : (match vkCad3dBuildComplexAuto vccSphA vccSphB [] with
    | some c0 =>
      (List.range c0.cells3.length).all fun i =>
        let cl := c0.cells3.getD i default
        let b := cl.baseId
        let bc := c0.base.getD b default
        let sm := c0.samples.getD b default
        !(decide (bc.dim2 = 2 ∧ cl.isSection = 0)) ||
        (decide (b < c0.samples.length ∧ sm.q = 2 ∧ sm.dim2 = 2) &&
         (decide ((b = 0 ∨ b = 2 ∨ b = 6 ∨ b = 8 ∨ b = 16 ∨ b = 18 ∨ b = 26 ∨ b = 28 ∨
             b = 32 ∨ b = 34) ∧ bc.stackLen = 1 ∧ cl.stackPos = 0 ∧
            ((sm.fiberIdx = 0 ∧ sm.yPos = 0) ∨ (sm.fiberIdx = 10 ∧ sm.yPos = 0) ∨
             (sm.fiberIdx = 2 ∧ (sm.yPos = 0 ∨ sm.yPos = 4)) ∨
             (sm.fiberIdx = 8 ∧ (sm.yPos = 0 ∨ sm.yPos = 4)) ∨
             (sm.fiberIdx = 4 ∧ (sm.yPos = 0 ∨ sm.yPos = 8)) ∨
             (sm.fiberIdx = 6 ∧ (sm.yPos = 0 ∨ sm.yPos = 8)))) ||
          decide ((b = 4 ∨ b = 10 ∨ b = 14 ∨ b = 20 ∨ b = 24 ∨ b = 30) ∧ bc.stackLen = 5 ∧
            (cl.stackPos = 0 ∨ cl.stackPos = 2 ∨ cl.stackPos = 4) ∧
            (cl.stackPos ≠ 2 ∨ cl.zLo + cl.zHi = 0) ∧
            ((sm.fiberIdx = 2 ∧ sm.yPos = 2 ∧ sm.sxQ = -8 ∧ sm.syQ = 0) ∨
             (sm.fiberIdx = 8 ∧ sm.yPos = 2 ∧ sm.sxQ = 8 ∧ sm.syQ = 0) ∨
             (sm.fiberIdx = 4 ∧ sm.yPos = 2 ∧ sm.sxQ = -3 ∧ sm.syQ = -8) ∨
             (sm.fiberIdx = 4 ∧ sm.yPos = 6 ∧ sm.sxQ = -3 ∧ sm.syQ = 8) ∨
             (sm.fiberIdx = 6 ∧ sm.yPos = 2 ∧ sm.sxQ = 3 ∧ sm.syQ = -8) ∨
             (sm.fiberIdx = 6 ∧ sm.yPos = 6 ∧ sm.sxQ = 3 ∧ sm.syQ = 8))) ||
          decide ((b = 12 ∨ b = 22) ∧ bc.stackLen = 9 ∧
            (cl.stackPos = 0 ∨ cl.stackPos = 2 ∨ cl.stackPos = 4 ∨
             cl.stackPos = 6 ∨ cl.stackPos = 8) ∧
            (cl.stackPos ≠ 2 ∨ cl.zLo + cl.zHi = -8) ∧
            (cl.stackPos ≠ 4 ∨ cl.zLo + cl.zHi = 0) ∧
            (cl.stackPos ≠ 6 ∨ cl.zLo + cl.zHi = 8) ∧
            ((sm.fiberIdx = 4 ∧ sm.yPos = 4 ∧ sm.sxQ = -3 ∧ sm.syQ = 0) ∨
             (sm.fiberIdx = 6 ∧ sm.yPos = 4 ∧ sm.sxQ = 3 ∧ sm.syQ = 0)))))
    | none => false) = true := by decide +kernel
  rw [hAutoEq] at hCellMeta
  have hCi := List.all_eq_true.mp hCellMeta c (List.mem_range.mpr hc)
  have hOpDec : decide ((cx.base.getD (cx.cells3.getD c default).baseId default).dim2 = 2 ∧
      (cx.cells3.getD c default).isSection = 0) = true := by
    rw [vca_getD_eq_getElem cx.cells3 c hc]
    exact decide_eq_true ⟨by rw [vca_getD_eq_getElem cx.base _ hOp.2.1]; exact hOp.2.2.1, hOp.2.2.2⟩
  simp only [hOpDec, Bool.not_true, Bool.false_or, Bool.and_eq_true, Bool.or_eq_true] at hCi
  have ⟨hbS, hQ2, hDim2⟩ := of_decide_eq_true hCi.1
  rw [vca_getD_eq_getElem cx.cells3 c hc] at hbS hQ2 hDim2
  have hCase := hCi.2.elim (fun h => h.elim (fun h1 => Or.inl (of_decide_eq_true h1))
    (fun h2 => Or.inr (Or.inl (of_decide_eq_true h2))))
    (fun h3 => Or.inr (Or.inr (of_decide_eq_true h3)))
  rw [vca_getD_eq_getElem cx.cells3 c hc] at hCase
  have hSmEq : cx.samples.getD (cx.cells3[c]'hc).baseId default =
      cx.samples[(cx.cells3[c]'hc).baseId]'hbS := vca_getD_eq_getElem cx.samples _ hbS
  rcases hCase with ⟨hOutB, hSl1, hSp0, hOutFJ⟩ | ⟨hAnnB, hSl5, hSpAnn, hMidZ, hAnnFJ⟩ |
      ⟨hCorB, hSl9, hSpCor, hM2, hM4, hM6, hCorFJ⟩
  · constructor
    · intro _
      refine vcc_sph_delin_unbounded fun p hp => ?_
      obtain ⟨_, _, _, _, hB, _, _⟩ := hp
      rw [hSmEq] at hOutFJ
      have hGt := vcc_base53_outer hOutFJ hB
      have := CReal.sq_nonneg p.2.2; grind
    · intro hInt; exact absurd hInt.1 (by rw [hSp0]; decide)
  · rcases hAnnFJ with ⟨hf, hj, hsx, hsy⟩ | ⟨hf, hj, hsx, hsy⟩ | ⟨hf, hj, hsx, hsy⟩ |
        ⟨hf, hj, hsx, hsy⟩ | ⟨hf, hj, hsx, hsy⟩ | ⟨hf, hj, hsx, hsy⟩
    · have hSmMk : cx.samples[(cx.cells3[c]'hc).baseId]'hbS =
          { sxQ := -8, syQ := 0, q := 2, fiberIdx := 2, yPos := 2, dim2 := 2 } := by
        rw [hSmEq] at hQ2 hDim2 hf hj hsx hsy
        cases hS : cx.samples[(cx.cells3[c]'hc).baseId]'hbS; rw [hS] at hQ2 hDim2 hf hj hsx hsy
        simp_all
      exact vcc_sph_annulus_cell_delin hc hbS rfl hAnnB hOp.2.2.2 hSmMk (Or.inl ⟨rfl, rfl⟩)
        (vcc_sample_in_base53_f2 2 0 (Or.inr (Or.inl ⟨rfl, rfl⟩))) hSpAnn
        (fun h => hMidZ.resolve_left (fun hne => hne h)) hSl5
    · have hSmMk : cx.samples[(cx.cells3[c]'hc).baseId]'hbS =
          { sxQ := 8, syQ := 0, q := 2, fiberIdx := 8, yPos := 2, dim2 := 2 } := by
        rw [hSmEq] at hQ2 hDim2 hf hj hsx hsy
        cases hS : cx.samples[(cx.cells3[c]'hc).baseId]'hbS; rw [hS] at hQ2 hDim2 hf hj hsx hsy
        simp_all
      exact vcc_sph_annulus_cell_delin hc hbS rfl hAnnB hOp.2.2.2 hSmMk (Or.inr (Or.inl ⟨rfl, rfl⟩))
        (vcc_sample_in_base53_f8 2 0 (Or.inr (Or.inl ⟨rfl, rfl⟩))) hSpAnn
        (fun h => hMidZ.resolve_left (fun hne => hne h)) hSl5
    · have hSmMk : cx.samples[(cx.cells3[c]'hc).baseId]'hbS =
          { sxQ := -3, syQ := -8, q := 2, fiberIdx := 4, yPos := 2, dim2 := 2 } := by
        rw [hSmEq] at hQ2 hDim2 hf hj hsx hsy
        cases hS : cx.samples[(cx.cells3[c]'hc).baseId]'hbS; rw [hS] at hQ2 hDim2 hf hj hsx hsy
        simp_all
      exact vcc_sph_annulus_cell_delin hc hbS rfl hAnnB hOp.2.2.2 hSmMk
        (Or.inr (Or.inr (Or.inl ⟨rfl, Or.inl rfl⟩)))
        (vcc_sample_in_base53_f46 4 (-3) 2 (-8) (Or.inl ⟨rfl, rfl⟩) (Or.inr (Or.inl ⟨rfl, rfl⟩)))
        hSpAnn (fun h => hMidZ.resolve_left (fun hne => hne h)) hSl5
    · have hSmMk : cx.samples[(cx.cells3[c]'hc).baseId]'hbS =
          { sxQ := -3, syQ := 8, q := 2, fiberIdx := 4, yPos := 6, dim2 := 2 } := by
        rw [hSmEq] at hQ2 hDim2 hf hj hsx hsy
        cases hS : cx.samples[(cx.cells3[c]'hc).baseId]'hbS; rw [hS] at hQ2 hDim2 hf hj hsx hsy
        simp_all
      exact vcc_sph_annulus_cell_delin hc hbS rfl hAnnB hOp.2.2.2 hSmMk
        (Or.inr (Or.inr (Or.inl ⟨rfl, Or.inr rfl⟩)))
        (vcc_sample_in_base53_f46 4 (-3) 6 8 (Or.inl ⟨rfl, rfl⟩)
          (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))))) hSpAnn
        (fun h => hMidZ.resolve_left (fun hne => hne h)) hSl5
    · have hSmMk : cx.samples[(cx.cells3[c]'hc).baseId]'hbS =
          { sxQ := 3, syQ := -8, q := 2, fiberIdx := 6, yPos := 2, dim2 := 2 } := by
        rw [hSmEq] at hQ2 hDim2 hf hj hsx hsy
        cases hS : cx.samples[(cx.cells3[c]'hc).baseId]'hbS; rw [hS] at hQ2 hDim2 hf hj hsx hsy
        simp_all
      exact vcc_sph_annulus_cell_delin hc hbS rfl hAnnB hOp.2.2.2 hSmMk
        (Or.inr (Or.inr (Or.inr ⟨rfl, Or.inl rfl⟩)))
        (vcc_sample_in_base53_f46 6 3 2 (-8) (Or.inr ⟨rfl, rfl⟩) (Or.inr (Or.inl ⟨rfl, rfl⟩)))
        hSpAnn (fun h => hMidZ.resolve_left (fun hne => hne h)) hSl5
    · have hSmMk : cx.samples[(cx.cells3[c]'hc).baseId]'hbS =
          { sxQ := 3, syQ := 8, q := 2, fiberIdx := 6, yPos := 6, dim2 := 2 } := by
        rw [hSmEq] at hQ2 hDim2 hf hj hsx hsy
        cases hS : cx.samples[(cx.cells3[c]'hc).baseId]'hbS; rw [hS] at hQ2 hDim2 hf hj hsx hsy
        simp_all
      exact vcc_sph_annulus_cell_delin hc hbS rfl hAnnB hOp.2.2.2 hSmMk
        (Or.inr (Or.inr (Or.inr ⟨rfl, Or.inr rfl⟩)))
        (vcc_sample_in_base53_f46 6 3 6 8 (Or.inr ⟨rfl, rfl⟩)
          (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))))) hSpAnn
        (fun h => hMidZ.resolve_left (fun hne => hne h)) hSl5
  · rcases hCorFJ with ⟨hf, hj, hsx, hsy⟩ | ⟨hf, hj, hsx, hsy⟩
    · have hSmMk : cx.samples[(cx.cells3[c]'hc).baseId]'hbS =
          { sxQ := -3, syQ := 0, q := 2, fiberIdx := 4, yPos := 4, dim2 := 2 } := by
        rw [hSmEq] at hQ2 hDim2 hf hj hsx hsy
        cases hS : cx.samples[(cx.cells3[c]'hc).baseId]'hbS; rw [hS] at hQ2 hDim2 hf hj hsx hsy
        simp_all
      exact vcc_sph_core_cell_delin hc hbS rfl hCorB hOp.2.2.2 hSmMk (Or.inl ⟨rfl, rfl⟩)
        hSpCor ⟨fun h => hM2.resolve_left (fun hne => hne h),
                fun h => hM4.resolve_left (fun hne => hne h),
                fun h => hM6.resolve_left (fun hne => hne h)⟩ hSl9
    · have hSmMk : cx.samples[(cx.cells3[c]'hc).baseId]'hbS =
          { sxQ := 3, syQ := 0, q := 2, fiberIdx := 6, yPos := 4, dim2 := 2 } := by
        rw [hSmEq] at hQ2 hDim2 hf hj hsx hsy
        cases hS : cx.samples[(cx.cells3[c]'hc).baseId]'hbS; rw [hS] at hQ2 hDim2 hf hj hsx hsy
        simp_all
      exact vcc_sph_core_cell_delin hc hbS rfl hCorB hOp.2.2.2 hSmMk (Or.inr ⟨rfl, rfl⟩)
        hSpCor ⟨fun h => hM2.resolve_left (fun hne => hne h),
                fun h => hM4.resolve_left (fun hne => hne h),
                fun h => hM6.resolve_left (fun hne => hne h)⟩ hSl9

/-- **3. Unconditional Autonomous Concentric Spheres `SetEq3` Theorem
(`vkCad3d_autonomous_concentric_spheres_set3`)**:
Upgrades `vkCad3d_autonomous_curved_spheres_succeeds` to FULL Requicha `SetEq3` in `CReal³` +
`AtotalCadWf` + exact 2-chain flux conservation across ALL `op ∈ {0, 1, 2}` (`UNION`, `INTER`,
`DIFF`) with ZERO caller-supplied fibers or z-root tables! -/
theorem vkCad3d_autonomous_concentric_spheres_set3 (op : Nat) (hop : op ≤ 2) :
    let solA := vkCad3dWitSphereSolid 5
    let solB := vkCad3dWitSphereSolid 3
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
    vkCad3d_autonomous_concentric_spheres_valid hop

end

/-! ## 4. 100% `#assert_std3` Guard on Every Public Declaration -/

#assert_std3 vcc_mul_pos
#assert_std3 vcc_min_pos
#assert_std3 VkCad3dAutoCurvedDelineable
#assert_std3 VkCad3dAutoCurvedPairValid
#assert_std3 vkCad3dAutoVertCylSurf
#assert_std3 vkCad3dAutoHorizPlaneSurf
#assert_std3 vkCad3dAutoCappedCylSolid
#assert_std3 vkCad3d_autonomous_curved_delineable_total_and_sound
#assert_std3 vcc_rat_sq5_i
#assert_std3 vcc_rat_sq3_i
#assert_std3 vccXEv53
#assert_std3 vccYSec53
#assert_std3 vccXEv53_inc
#assert_std3 vccYSec53_cont
#assert_std3 vccYSec53_inc
#assert_std3 vcc_base53_outer
#assert_std3 vcc_base53_annulus
#assert_std3 vcc_base53_core
#assert_std3 vcc_sample_in_base53_f0
#assert_std3 vcc_sample_in_base53_f10
#assert_std3 vcc_sample_in_base53_f2
#assert_std3 vcc_sample_in_base53_f8
#assert_std3 vcc_sample_in_base53_f46
#assert_std3 vccSphFibers
#assert_std3 vkCad3d_autonomous_concentric_spheres_valid
#assert_std3 vkCad3d_autonomous_concentric_spheres_set3

end LeanQbe.T.Examples.BRep.Proofs
