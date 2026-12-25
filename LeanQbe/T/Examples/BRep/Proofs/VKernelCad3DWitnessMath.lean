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
public import LeanQbe.T.Examples.BRep.Proofs.VKernelCad3DCoreMath
public import LeanQbe.T.Examples.BRep.Proofs.VKernelCad3DMath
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
# Concrete Non-Vacuous Curved-Surface Witness for `vkCad3d_constructive_cad3d_totality_set3`
  (`BRep/Proofs/VKernelCad3DWitnessMath.lean`)

Zero-Mathlib (`<= std3`, `0 sorry`, `0 admit`, `0 maxHeartbeats`, `0` ISA imports,
`0` `Flint.Proofs.RealGrind`, `0` `BRep.Proofs.CRealBridge`, `100%` `#assert_std3`, strict
`vkCad3d*` / `VkCad3d*` public prefix):

Proves non-vacuity of the open-region `VkCad3dFiberGeomWitness` and of ALL hypotheses of
`vkCad3d_constructive_cad3d_totality_set3` by instantiating it on two genuinely curved 3D spheres:
* `solA := Sphere(0, 0, 0, R = 5)` (`x² + y² + z² ≤ 25`),
* `solB := Sphere(0, 0, 0, R = 3)` (`x² + y² + z² ≤ 9`),

using exact Pythagorean `3-4-5` rational fiber/z-stack tables (`xEv = [-5, -3, 3, 5]`) and open-
region radical section functions `± cSqrt (25 - x²)`, `± cSqrt (9 - x²)`, `± cSqrt (25 - x² - y²)`,
`± cSqrt (9 - x² - y²)` across ALL three regularized Boolean operations (`op ∈ {0, 1, 2}`:
`UNION`, `INTER`, and `DIFF` — a hollow curved spherical shell with 12 surviving boundary sheets).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.BRep.Proofs

open LeanQbe.T.Examples.Flint.Ref
open LeanQbe.T.Examples.Flint.Proofs
open LeanQbe.T.Examples.BRep.Ref
open LeanQbe.T.Examples.BRep.Spec

/-! ## 0. Local Private `CReal` Field, Order, & Square-Root Continuity Helpers -/

private noncomputable def vkCad3dWitPowNC (x : CReal) : Nat → CReal
  | 0 => (1 : CReal)
  | n + 1 => x * vkCad3dWitPowNC x n

private noncomputable def vkCad3dWitZPowNC (x : CReal) : Int → CReal
  | .ofNat n => vkCad3dWitPowNC x n
  | .negSucc n => (vkCad3dWitPowNC x (n + 1))⁻¹

private theorem vcw_ofRat_lt_iff (p q : Rat) : CReal.ofRat p < CReal.ofRat q ↔ p < q := by
  constructor
  · rintro ⟨hle, hne⟩
    have hpq : p ≤ q := (CReal.ofRat_le_iff p q).mp hle
    exact Rat.not_le.mp fun hqp => hne (congrArg CReal.ofRat (Rat.le_antisymm hpq hqp))
  · intro hlt
    exact ⟨(CReal.ofRat_le_iff p q).mpr (Rat.le_of_lt hlt),
      fun heq => Rat.ne_of_lt hlt (CReal.ofRat_inj.mp heq)⟩

private theorem vcw_lt_iff {a b : CReal} : a < b ↔ a ≤ b ∧ ¬ b ≤ a :=
  ⟨fun ⟨h1, h2⟩ => ⟨h1, fun hba => h2 (CReal.le_antisymm h1 hba)⟩,
   fun ⟨h1, h2⟩ => ⟨h1, fun heq => h2 (heq ▸ CReal.le_refl _)⟩⟩

private theorem vcw_zero_lt_one : (0 : CReal) < (1 : CReal) :=
  (vcw_ofRat_lt_iff 0 1).mpr (by decide)

private theorem vcw_inv_one : (1 : CReal)⁻¹ = (1 : CReal) := by
  have h := CReal.mul_inv_cancel (x := (1 : CReal)) CReal.one_ne_zero
  rwa [CReal.one_mul] at h

private theorem vcw_inv_inv (a : CReal) : (a⁻¹)⁻¹ = a := by
  by_cases ha : a = 0
  · subst ha; rw [CReal.inv_zero, CReal.inv_zero]
  · have hne : a⁻¹ ≠ 0 := fun h0 => by
      have h1 := CReal.mul_inv_cancel ha; rw [h0, CReal.mul_zero] at h1
      exact CReal.one_ne_zero h1.symm
    have h2 := congrArg (a * ·) (CReal.mul_inv_cancel hne)
    rw [← CReal.mul_assoc, CReal.mul_inv_cancel ha, CReal.one_mul, CReal.mul_one] at h2
    exact h2

private theorem vcw_zpow_neg (a : CReal) (n : Int) :
    vkCad3dWitZPowNC a (-n) = (vkCad3dWitZPowNC a n)⁻¹ := by
  cases n with
  | ofNat k => cases k with | zero => exact vcw_inv_one.symm | succ _ => rfl
  | negSucc j => exact (vcw_inv_inv (vkCad3dWitPowNC a (j + 1))).symm

private theorem vcw_mul_lt_left {a b c : CReal} (h : a < b) (hc : (0 : CReal) < c) :
    c * a < c * b := by
  refine ⟨CReal.mul_le_mul_of_nonneg_left h.1 hc.1, fun heq => ?_⟩
  have h0 : c * (b - a) = 0 := by rw [CReal.mul_sub, heq, CReal.sub_self]
  rcases CReal.mul_eq_zero_iff.mp h0 with hc0 | hba0
  · exact hc.2 hc0.symm
  · exact h.2 (CReal.sub_eq_zero_iff.mp hba0).symm

private theorem vcw_mul_lt_right {a b c : CReal} (h : a < b) (hc : (0 : CReal) < c) :
    a * c < b * c := by
  rw [CReal.mul_comm a c, CReal.mul_comm b c]; exact vcw_mul_lt_left h hc

private noncomputable local instance : Pow CReal Nat := ⟨vkCad3dWitPowNC⟩
private noncomputable local instance : Pow CReal Int := ⟨vkCad3dWitZPowNC⟩

private noncomputable local instance : Lean.Grind.Field CReal where
  nsmul := ⟨fun (n : Nat) (a : CReal) => (n : CReal) * a⟩
  zsmul := ⟨fun (i : Int) (a : CReal) => (i : CReal) * a⟩
  add_assoc := CReal.add_assoc; add_comm := CReal.add_comm; add_zero := CReal.add_zero
  neg_add_cancel := CReal.neg_add_cancel; sub_eq_add_neg := CReal.sub_eq_add_neg
  mul_assoc := CReal.mul_assoc; mul_comm := CReal.mul_comm; mul_one := CReal.mul_one
  one_mul := CReal.one_mul; left_distrib := CReal.mul_add; right_distrib := CReal.add_mul
  zero_mul := CReal.zero_mul; mul_zero := CReal.mul_zero; pow_zero _ := rfl
  pow_succ a n := CReal.mul_comm a (vkCad3dWitPowNC a n)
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
  zpow_succ a n := by rw [← Int.natCast_add_one]; exact CReal.mul_comm a (vkCad3dWitPowNC a n)
  zpow_neg := vcw_zpow_neg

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

private local instance : Std.LawfulOrderLT CReal where lt_iff _ _ := vcw_lt_iff

private local instance : Lean.Grind.OrderedAdd CReal where
  add_le_left_iff {a b} c := ⟨CReal.add_le_add_right c, fun h => by
    have h' := CReal.add_le_add_right (-c) h
    rwa [CReal.add_assoc, CReal.add_neg_cancel, CReal.add_zero,
      CReal.add_assoc, CReal.add_neg_cancel, CReal.add_zero] at h'⟩

private local instance : Lean.Grind.OrderedRing CReal where
  zero_lt_one := vcw_zero_lt_one
  mul_lt_mul_of_pos_left := vcw_mul_lt_left
  mul_lt_mul_of_pos_right := vcw_mul_lt_right

private theorem vcw_mul_pos {a b : CReal} (ha : (0 : CReal) < a) (hb : (0 : CReal) < b) :
    (0 : CReal) < a * b := by
  have := vcw_mul_lt_left hb ha; rwa [CReal.mul_zero] at this

private theorem vcw_inv_pos {a : CReal} (ha : (0 : CReal) < a) : (0 : CReal) < a⁻¹ := by
  rcases CReal.le_total a⁻¹ (0 : CReal) with h | h
  · exfalso
    have h1 := CReal.mul_le_mul_of_nonneg_left h ha.1
    rw [CReal.mul_inv_cancel ha.2.symm, CReal.mul_zero] at h1
    exact (vcw_lt_iff.mp vcw_zero_lt_one).2 h1
  · refine ⟨h, fun h0 => ?_⟩
    have h1 := CReal.mul_inv_cancel ha.2.symm
    rw [← h0, CReal.mul_zero] at h1; exact CReal.one_ne_zero h1.symm

private theorem vcw_div_pos {a b : CReal} (ha : (0 : CReal) < a) (hb : (0 : CReal) < b) :
    (0 : CReal) < a / b := by
  rw [CReal.div_eq_mul_inv]; exact vcw_mul_pos ha (vcw_inv_pos hb)

private theorem vcw_min_pos {a b : CReal} (ha : (0 : CReal) < a) (hb : (0 : CReal) < b) :
    ∃ r : CReal, (0 : CReal) < r ∧ r ≤ a ∧ r ≤ b := by
  rcases CReal.le_total a b with h | h
  · exact ⟨a, ha, CReal.le_refl _, h⟩
  · exact ⟨b, hb, h, CReal.le_refl _⟩

private theorem vcw_abs_of_sq_lt {a b : CReal} (hb : (0 : CReal) < b) (hsq : a * a < b * b) :
    -b < a ∧ a < b := by
  constructor
  · apply Classical.byContradiction; intro hle
    have h1 : b ≤ -a := by grind
    have h2 := CReal.le_trans (CReal.mul_le_mul_of_nonneg_left h1 hb.1)
      (CReal.mul_le_mul_of_nonneg_right h1 (CReal.le_trans hb.1 h1))
    have h3 : (-a) * (-a) = a * a := by grind
    rw [h3] at h2; exact (vcw_lt_iff.mp hsq).2 h2
  · apply Classical.byContradiction; intro hle
    have h1 : b ≤ a := by grind
    have h2 := CReal.le_trans (CReal.mul_le_mul_of_nonneg_left h1 hb.1)
      (CReal.mul_le_mul_of_nonneg_right h1 (CReal.le_trans hb.1 h1))
    exact (vcw_lt_iff.mp hsq).2 h2

private theorem vcw_sq_lt_of_abs {a b : CReal} (h1 : -b < a) (h2 : a < b) : a * a < b * b := by
  have hb : (0 : CReal) < b := by grind
  rcases CReal.le_total (0 : CReal) a with ha | ha
  · have hlt := vcw_mul_lt_left h2 hb
    have hle := CReal.mul_le_mul_of_nonneg_right h2.1 ha
    exact ⟨CReal.le_trans hle hlt.1, fun heq => hlt.2 (CReal.le_antisymm hlt.1 (heq ▸ hle))⟩
  · have hlt := vcw_mul_lt_left (by grind : -a < b) hb
    have hle := CReal.mul_le_mul_of_nonneg_right (by grind : -a ≤ b) (by grind : (0 : CReal) ≤ -a)
    have hsq : (-a) * (-a) = a * a := by grind
    rw [hsq] at hle
    exact ⟨CReal.le_trans hle hlt.1, fun heq => hlt.2 (CReal.le_antisymm hlt.1 (heq ▸ hle))⟩

private theorem vcw_sq_gt_of_gt {a b : CReal} (hb : (0 : CReal) ≤ b) (h : b < a) :
    b * b < a * a := by
  have ha : (0 : CReal) < a := by grind
  have hlt := vcw_mul_lt_left h ha
  have hle := CReal.mul_le_mul_of_nonneg_right h.1 hb
  exact ⟨CReal.le_trans hle hlt.1, fun heq => hlt.2 (CReal.le_antisymm hlt.1 (heq ▸ hle))⟩

private theorem vcw_sq_gt_of_lt_neg {a b : CReal} (hb : (0 : CReal) ≤ b) (h : a < -b) :
    b * b < a * a := by
  have h1 := vcw_sq_gt_of_gt hb (by grind : b < -a)
  have hsq : (-a) * (-a) = a * a := by grind
  rwa [hsq] at h1

private theorem vcw_cSqrt_pos {a : CReal} (ha : (0 : CReal) < a) : (0 : CReal) < cSqrt a :=
  ⟨cSqrt_nonneg a, fun h0 => ha.2 (by
    have h := cSqrt_mul_self ha.1; rw [← h0, CReal.mul_zero] at h; exact h)⟩

private theorem vcw_cSqrt_lt_cSqrt {a b : CReal} (ha : (0 : CReal) ≤ a) (hab : a < b) :
    cSqrt a < cSqrt b := by
  apply Classical.byContradiction; intro hge
  have hle : cSqrt b ≤ cSqrt a := by grind
  have hsq := CReal.le_trans (CReal.mul_le_mul_of_nonneg_left hle (cSqrt_nonneg b))
    (CReal.mul_le_mul_of_nonneg_right hle (cSqrt_nonneg a))
  rw [cSqrt_mul_self (CReal.le_trans ha hab.1), cSqrt_mul_self ha] at hsq
  exact (vcw_lt_iff.mp hab).2 hsq

private theorem vcw_cSqrt_diff_sq_le {a b : CReal} (ha : (0 : CReal) < a) (hb : (0 : CReal) ≤ b) :
    (cSqrt b - cSqrt a) * (cSqrt b - cSqrt a) * a ≤ (b - a) * (b - a) := by
  have hDiff : (cSqrt b - cSqrt a) * (cSqrt b + cSqrt a) = b - a := by
    have h1 := cSqrt_mul_self hb; have h2 := cSqrt_mul_self ha.1; grind
  have hSumSq : a ≤ (cSqrt b + cSqrt a) * (cSqrt b + cSqrt a) := by
    have h1 := cSqrt_nonneg b; have h2 := cSqrt_nonneg a
    have h3 := cSqrt_mul_self ha.1
    have h4 := CReal.mul_nonneg h1 h1; have h5 := CReal.mul_nonneg h1 h2; grind
  have hMul := CReal.mul_le_mul_of_nonneg_left hSumSq (CReal.sq_nonneg (cSqrt b - cSqrt a))
  have hEq : (cSqrt b - cSqrt a) * (cSqrt b - cSqrt a) *
      ((cSqrt b + cSqrt a) * (cSqrt b + cSqrt a)) = (b - a) * (b - a) := by
    rw [← hDiff]; grind
  rwa [hEq] at hMul

private theorem vcw_sqrt_1d_cont (C : CReal) (negSign : Bool) (x : CReal)
    (hx : (0 : CReal) < C - x * x) :
    ∀ ε : CReal, (0 : CReal) < ε → ∃ δ : CReal, (0 : CReal) < δ ∧
      ∀ x' : CReal, (0 : CReal) < C - x' * x' → (x' - x) * (x' - x) < δ * δ →
        let f (u : CReal) : CReal := if negSign then -cSqrt (C - u * u) else cSqrt (C - u * u)
        (f x' - f x) * (f x' - f x) < ε * ε := by
  intro ε hε
  let a := C - x * x
  have haPos : (0 : CReal) < a := hx
  have hRa : (0 : CReal) < cSqrt a := vcw_cSqrt_pos haPos
  let M := (2 : CReal) + x * x
  have hMPos : (0 : CReal) < M := by have := CReal.sq_nonneg x; grind
  obtain ⟨δ, hδ, hδ1, hδ2⟩ := vcw_min_pos vcw_zero_lt_one (vcw_div_pos (vcw_mul_pos hε hRa) hMPos)
  refine ⟨δ, hδ, fun x' hx' hdx => ?_⟩
  let b := C - x' * x'
  have hdx1 : (x' - x) * (x' - x) < (1 : CReal) * (1 : CReal) := by
    have hle := CReal.le_trans (CReal.mul_le_mul_of_nonneg_left hδ1 hδ.1)
      (CReal.mul_le_mul_of_nonneg_right hδ1 vcw_zero_lt_one.1)
    exact ⟨CReal.le_trans hdx.1 hle, fun heq => hdx.2 (CReal.le_antisymm hdx.1 (heq ▸ hle))⟩
  have hAbsDx := vcw_abs_of_sq_lt vcw_zero_lt_one hdx1
  have hXBound : -M < x' + x ∧ x' + x < M := by
    have := CReal.sq_nonneg (x - (1 : CReal)); have := CReal.sq_nonneg (x + (1 : CReal)); grind
  have hSqSum : (x' + x) * (x' + x) < M * M := vcw_sq_lt_of_abs hXBound.1 hXBound.2
  have hDM : δ * M ≤ ε * cSqrt a := by
    have h := CReal.mul_le_mul_of_nonneg_right hδ2 hMPos.1
    rwa [CReal.div_eq_mul_inv, CReal.mul_assoc, CReal.inv_mul_cancel hMPos.2.symm,
      CReal.mul_one] at h
  have hSqDM : (δ * M) * (δ * M) ≤ (ε * cSqrt a) * (ε * cSqrt a) :=
    CReal.le_trans (CReal.mul_le_mul_of_nonneg_left hDM (vcw_mul_pos hδ hMPos).1)
      (CReal.mul_le_mul_of_nonneg_right hDM (vcw_mul_pos hε hRa).1)
  have hBaSq : (b - a) * (b - a) = ((x' - x) * (x' - x)) * ((x' + x) * (x' + x)) := by
    dsimp only [a, b]; grind
  have hBaLt : (b - a) * (b - a) < (ε * ε) * a := by
    rw [hBaSq]
    have h1 := CReal.mul_le_mul_of_nonneg_left hSqSum.1 (CReal.sq_nonneg (x' - x))
    have h2 := vcw_mul_lt_right hdx (vcw_mul_pos hMPos hMPos)
    have h3 : (δ * δ) * (M * M) = (δ * M) * (δ * M) := by grind
    have h4 : (ε * cSqrt a) * (ε * cSqrt a) = (ε * ε) * a := by
      have hs := cSqrt_mul_self haPos.1; grind
    rw [h3] at h2; rw [h4] at hSqDM
    exact ⟨CReal.le_trans h1 (CReal.le_trans h2.1 hSqDM), fun heq =>
      (vcw_lt_iff.mp h2).2 (CReal.le_trans hSqDM (heq ▸ h1))⟩
  have hCs : (cSqrt b - cSqrt a) * (cSqrt b - cSqrt a) * a < (ε * ε) * a :=
    ⟨CReal.le_trans (vcw_cSqrt_diff_sq_le haPos hx'.1) hBaLt.1, fun heq =>
      (vcw_lt_iff.mp hBaLt).2 (heq ▸ vcw_cSqrt_diff_sq_le haPos hx'.1)⟩
  have hFinal : (cSqrt b - cSqrt a) * (cSqrt b - cSqrt a) < ε * ε := by
    apply Classical.byContradiction; intro hge
    exact (vcw_lt_iff.mp hCs).2 (CReal.mul_le_mul_of_nonneg_right (by grind) haPos.1)
  cases negSign
  · simp only [Bool.false_eq_true, ↓reduceIte]; exact hFinal
  · simp only [↓reduceIte]
    dsimp only [a, b] at hFinal
    have hNeg : (-cSqrt (C - x' * x') - -cSqrt (C - x * x)) *
        (-cSqrt (C - x' * x') - -cSqrt (C - x * x)) =
        (cSqrt (C - x' * x') - cSqrt (C - x * x)) *
        (cSqrt (C - x' * x') - cSqrt (C - x * x)) := by grind
    rwa [hNeg]

private theorem vcw_sqrt_2d_cont (C : CReal) (negSign : Bool) (x y : CReal)
    (hxy : (0 : CReal) < C - x * x - y * y) :
    ∀ ε : CReal, (0 : CReal) < ε → ∃ δ : CReal, (0 : CReal) < δ ∧
      ∀ x' y' : CReal, (0 : CReal) < C - x' * x' - y' * y' →
        (x' - x) * (x' - x) + (y' - y) * (y' - y) < δ * δ →
        let f (p : CReal × CReal) : CReal :=
          if negSign then -cSqrt (C - p.1 * p.1 - p.2 * p.2)
          else cSqrt (C - p.1 * p.1 - p.2 * p.2)
        (f (x', y') - f (x, y)) * (f (x', y') - f (x, y)) < ε * ε := by
  intro ε hε
  let a := C - x * x - y * y
  have haPos : (0 : CReal) < a := hxy
  have hRa : (0 : CReal) < cSqrt a := vcw_cSqrt_pos haPos
  let M := (2 : CReal) + x * x + y * y
  have hMPos : (0 : CReal) < M := by
    have := CReal.sq_nonneg x; have := CReal.sq_nonneg y; grind
  have h2Pos : (0 : CReal) < (2 : CReal) := (vcw_ofRat_lt_iff 0 2).mpr (by decide)
  let D := (2 : CReal) * M
  have hDPos : (0 : CReal) < D := vcw_mul_pos h2Pos hMPos
  obtain ⟨δ, hδ, hδ1, hδ2⟩ := vcw_min_pos vcw_zero_lt_one (vcw_div_pos (vcw_mul_pos hε hRa) hDPos)
  refine ⟨δ, hδ, fun x' y' hxy' hdxy => ?_⟩
  let b := C - x' * x' - y' * y'
  have hδSq1 : δ * δ ≤ (1 : CReal) * (1 : CReal) :=
    CReal.le_trans (CReal.mul_le_mul_of_nonneg_left hδ1 hδ.1)
      (CReal.mul_le_mul_of_nonneg_right hδ1 vcw_zero_lt_one.1)
  have hdx1 : (x' - x) * (x' - x) < (1 : CReal) * (1 : CReal) := by
    have := CReal.sq_nonneg (y' - y); grind
  have hdy1 : (y' - y) * (y' - y) < (1 : CReal) * (1 : CReal) := by
    have := CReal.sq_nonneg (x' - x); grind
  have hAbsDx := vcw_abs_of_sq_lt vcw_zero_lt_one hdx1
  have hAbsDy := vcw_abs_of_sq_lt vcw_zero_lt_one hdy1
  have hXBound : -M < x' + x ∧ x' + x < M := by
    have := CReal.sq_nonneg (x - (1 : CReal)); have := CReal.sq_nonneg (x + (1 : CReal))
    have := CReal.sq_nonneg y; grind
  have hYBound : -M < y' + y ∧ y' + y < M := by
    have := CReal.sq_nonneg (y - (1 : CReal)); have := CReal.sq_nonneg (y + (1 : CReal))
    have := CReal.sq_nonneg x; grind
  have hSqX := (vcw_sq_lt_of_abs hXBound.1 hXBound.2).1
  have hSqY := (vcw_sq_lt_of_abs hYBound.1 hYBound.2).1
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
    CReal.le_trans (CReal.mul_le_mul_of_nonneg_left hDD (vcw_mul_pos hδ hDPos).1)
      (CReal.mul_le_mul_of_nonneg_right hDD (vcw_mul_pos hε hRa).1)
  have h2MLt : ((2 : CReal) * (M * M)) * ((x' - x) * (x' - x) + (y' - y) * (y' - y)) <
      (ε * ε) * a := by
    have hP2M : (0 : CReal) < (2 : CReal) * (M * M) := vcw_mul_pos h2Pos (vcw_mul_pos hMPos hMPos)
    have h1 := vcw_mul_lt_left hdxy hP2M
    have h2 : ((2 : CReal) * (M * M)) * (δ * δ) ≤ (δ * D) * (δ * D) := by
      have hnn := CReal.mul_nonneg (CReal.sq_nonneg M) (CReal.sq_nonneg δ)
      dsimp only [D]; grind
    have h4 : (ε * cSqrt a) * (ε * cSqrt a) = (ε * ε) * a := by
      have hs := cSqrt_mul_self haPos.1; grind
    rw [h4] at hSqDD
    exact ⟨CReal.le_trans h1.1 (CReal.le_trans h2 hSqDD), fun heq =>
      (vcw_lt_iff.mp h1).2 (CReal.le_trans h2 (CReal.le_trans hSqDD (heq ▸ CReal.le_refl _)))⟩
  have hCs : (cSqrt b - cSqrt a) * (cSqrt b - cSqrt a) * a < (ε * ε) * a :=
    ⟨CReal.le_trans (vcw_cSqrt_diff_sq_le haPos hxy'.1) (CReal.le_trans hBaLe h2MLt.1), fun heq =>
      (vcw_lt_iff.mp h2MLt).2 (CReal.le_trans (heq ▸ vcw_cSqrt_diff_sq_le haPos hxy'.1) hBaLe)⟩
  have hFinal : (cSqrt b - cSqrt a) * (cSqrt b - cSqrt a) < ε * ε := by
    apply Classical.byContradiction; intro hge
    exact (vcw_lt_iff.mp hCs).2 (CReal.mul_le_mul_of_nonneg_right (by grind) haPos.1)
  cases negSign
  · simp only [Bool.false_eq_true, ↓reduceIte]; exact hFinal
  · simp only [↓reduceIte]
    dsimp only [a, b] at hFinal
    have hNeg : (-cSqrt (C - x' * x' - y' * y') - -cSqrt (C - x * x - y * y)) *
        (-cSqrt (C - x' * x' - y' * y') - -cSqrt (C - x * x - y * y)) =
        (cSqrt (C - x' * x' - y' * y') - cSqrt (C - x * x - y * y)) *
        (cSqrt (C - x' * x' - y' * y') - cSqrt (C - x * x - y * y)) := by grind
    rwa [hNeg]

private theorem vcw_rat_sq5 : (CReal.ofRat 5 : CReal) * CReal.ofRat 5 = (25 : CReal) := by
  rw [← CReal.ofRat_mul]; change CReal.ofRat (5 * 5) = CReal.ofRat 25; congr 1; grind

private theorem vcw_rat_sq3 : (CReal.ofRat 3 : CReal) * CReal.ofRat 3 = (9 : CReal) := by
  rw [← CReal.ofRat_mul]; change CReal.ofRat (3 * 3) = CReal.ofRat 9; congr 1; grind

private theorem vcw_rat_sq5_i :
    CReal.ofRat ((5 : Int) : Rat) * CReal.ofRat ((5 : Int) : Rat) = (25 : CReal) := by
  rw [← CReal.ofRat_mul]; change CReal.ofRat _ = CReal.ofRat 25; congr 1; grind

private theorem vcw_rat_sq3_i :
    CReal.ofRat ((3 : Int) : Rat) * CReal.ofRat ((3 : Int) : Rat) = (9 : CReal) := by
  rw [← CReal.ofRat_mul]; change CReal.ofRat _ = CReal.ofRat 9; congr 1; grind

private theorem vcw_rat_neg5 : CReal.ofRat (-5) = -(CReal.ofRat 5) := by
  rw [← CReal.ofRat_neg]

private theorem vcw_rat_neg3 : CReal.ofRat (-3) = -(CReal.ofRat 3) := by
  rw [← CReal.ofRat_neg]

/-! ## 1. Concrete Curved 3D Concentric Spheres (`R = 5` and `R = 3`) & Pythagorean CAD Tables -/

/-- Origin-centered sphere surface `x² + y² + z² = r²`. -/
@[expose] public def vkCad3dWitSphereSurf (r : Int) : VkabSurfModel :=
  { surfId := 0, kind := vkabSurfSphere, frameScale := 1
    cx := 0, cy := 0, cz := 0
    ux := 1, uy := 0, uz := 0, vx := 0, vy := 1, vz := 0, wx := 0, wy := 0, wz := 1
    r1 := r, r2 := 0 }

/-- Single-leaf CSG solid for the closed ball `x² + y² + z² ≤ r²`. -/
@[expose] public def vkCad3dWitSphereSolid (r : Int) : VkabSolidDescModel :=
  { surfs := [vkCad3dWitSphereSurf r]
    nodes := [{ op := vkabCsgLeaf, leftIdx := 0, rightIdx := 0,
                hasSlab := 0, zLo := 0, zHi := 0 }] }

/-- Exact 9-fiber Pythagorean `3-4-5` 2D decomposition for `Sphere(5)` vs `Sphere(3)`. -/
@[expose] public def vkCad3dWitSph53Fibers : List VkCad3dFiber2DInModel :=
  [ { sxQ := -12, dimX := 1, yVals := [] }
  , { sxQ := -10, dimX := 0, yVals := [] }
  , { sxQ :=  -8, dimX := 1, yVals := [-3, 3] }
  , { sxQ :=  -6, dimX := 0, yVals := [] }
  , { sxQ :=   0, dimX := 1, yVals := [-5, -3, 3, 5] }
  , { sxQ :=   6, dimX := 0, yVals := [] }
  , { sxQ :=   8, dimX := 1, yVals := [-3, 3] }
  , { sxQ :=  10, dimX := 0, yVals := [] }
  , { sxQ :=  12, dimX := 1, yVals := [] } ]

/-- Exact 25-base-cell Pythagorean `3-4-5` z-root table for `Sphere(5)` vs `Sphere(3)`. -/
@[expose] public def vkCad3dWitSph53ZStacks : List VkCad3dZStackInModel :=
  let z0 : VkCad3dZStackInModel := { roots := [] }
  let z3 : VkCad3dZStackInModel :=
    { roots := [{ zVal := -3, surfId := 0 }, { zVal := 3, surfId := 0 }] }
  let z53 : VkCad3dZStackInModel :=
    { roots := [{ zVal := -5, surfId := 0 }, { zVal := -3, surfId := 0 },
                { zVal := 3, surfId := 0 }, { zVal := 5, surfId := 0 }] }
  [ z0, z0, z0, z0, z3, z0, z0, z0
  , z0, z0, z3, z0, z53, z0, z3, z0, z0
  , z0, z0, z0, z3, z0, z0, z0, z0 ]

/-- Constructive 3D Collins CAD cell complex built by `vkCad3dBuildComplex` on
`Sphere(5)` vs `Sphere(3)` (`25` base cells, `49` 3D cells, `24` adjacencies, `12` sheets). -/
@[expose] public def vkCad3dWitSph53Complex : VkCad3dComplexModel :=
  (vkCad3dBuildComplex (vkCad3dWitSphereSolid 5) (vkCad3dWitSphereSolid 3)
    vkCad3dWitSph53Fibers vkCad3dWitSph53ZStacks [] []).getD
    { base := [], samples := [], cells3 := [], adjs := [], sheets := [] }

/-! ## 2. Sphere `Set3` Characterization & Concrete Open-Region Fiber Witness -/

private theorem vcw_sphere_eval (r : Int) (p : Pt3) :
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

private theorem vcw_sphere_in (r : Int) (p : Pt3)
    (h : p.1 * p.1 + p.2.1 * p.2.1 + p.2.2 * p.2.2 <
      CReal.ofRat (r : Rat) * CReal.ofRat (r : Rat)) :
    vkabSolidSet3 (vkCad3dWitSphereSolid r) p := by
  change Regularize (vkabSurfHalfSet3 (vkCad3dWitSphereSurf r) 0) p
  have hNeg : vkabSurfEvalReal (vkCad3dWitSphereSurf r) p < (0 : CReal) := by
    rw [vcw_sphere_eval]; grind
  obtain ⟨ρ, hρ, hBall⟩ := vkCad3d_contAt_neg_ball (vkCad3d_surf_cont_at _ p) hNeg
  intro eps heps
  refine ⟨p, ?_, ρ, hρ, fun q hq => ?_⟩
  · unfold Ball distSq; have := vcw_mul_pos heps heps; grind
  · unfold vkabSurfHalfSet3; simp only [↓reduceIte]; exact (hBall q hq).1

private theorem vcw_sphere_out (r : Int) (p : Pt3)
    (h : CReal.ofRat (r : Rat) * CReal.ofRat (r : Rat) <
      p.1 * p.1 + p.2.1 * p.2.1 + p.2.2 * p.2.2) :
    ¬ vkabSolidSet3 (vkCad3dWitSphereSolid r) p := by
  change ¬ Regularize (vkabSurfHalfSet3 (vkCad3dWitSphereSurf r) 0) p
  have hPos : (0 : CReal) < vkabSurfEvalReal (vkCad3dWitSphereSurf r) p := by
    rw [vcw_sphere_eval]; grind
  obtain ⟨ρ, hρ, hBall⟩ := vkCad3d_contAt_pos_ball (vkCad3d_surf_cont_at _ p) hPos
  intro hMem
  obtain ⟨q, hq, ρ', hρ', hSub⟩ := hMem ρ hρ
  have hqHalf := hSub q (by unfold Ball distSq; have := vcw_mul_pos hρ' hρ'; grind)
  unfold vkabSurfHalfSet3 at hqHalf; simp only [↓reduceIte] at hqHalf
  exact (vcw_lt_iff.mp (hBall q hq)).2 hqHalf

private noncomputable def vcwXEv : List CReal :=
  [CReal.ofRat (-5), CReal.ofRat (-3), CReal.ofRat 3, CReal.ofRat 5]

private noncomputable def vcwYSec : Nat → List (CReal → CReal)
  | 2 => [fun x => -cSqrt ((25 : CReal) - x * x), fun x => cSqrt ((25 : CReal) - x * x)]
  | 4 => [fun x => -cSqrt ((25 : CReal) - x * x), fun x => -cSqrt ((9 : CReal) - x * x),
          fun x => cSqrt ((9 : CReal) - x * x), fun x => cSqrt ((25 : CReal) - x * x)]
  | 6 => [fun x => -cSqrt ((25 : CReal) - x * x), fun x => cSqrt ((25 : CReal) - x * x)]
  | _ => []

private noncomputable def vcwZSec : Nat → List (CReal × CReal → CReal)
  | 4 | 10 | 14 | 20 =>
      [fun xy => -cSqrt ((25 : CReal) - xy.1 * xy.1 - xy.2 * xy.2),
       fun xy => cSqrt ((25 : CReal) - xy.1 * xy.1 - xy.2 * xy.2)]
  | 12 =>
      [fun xy => -cSqrt ((25 : CReal) - xy.1 * xy.1 - xy.2 * xy.2),
       fun xy => -cSqrt ((9 : CReal) - xy.1 * xy.1 - xy.2 * xy.2),
       fun xy => cSqrt ((9 : CReal) - xy.1 * xy.1 - xy.2 * xy.2),
       fun xy => cSqrt ((25 : CReal) - xy.1 * xy.1 - xy.2 * xy.2)]
  | _ => []

private theorem vcwYSec_2 : vcwYSec 2 =
    [fun x => -cSqrt ((25 : CReal) - x * x), fun x => cSqrt ((25 : CReal) - x * x)] := rfl

private theorem vcwYSec_4 : vcwYSec 4 =
    [fun x => -cSqrt ((25 : CReal) - x * x), fun x => -cSqrt ((9 : CReal) - x * x),
     fun x => cSqrt ((9 : CReal) - x * x), fun x => cSqrt ((25 : CReal) - x * x)] := rfl

private theorem vcwYSec_6 : vcwYSec 6 =
    [fun x => -cSqrt ((25 : CReal) - x * x), fun x => cSqrt ((25 : CReal) - x * x)] := rfl

private theorem vcwZSec_4 : vcwZSec 4 =
    [fun xy => -cSqrt ((25 : CReal) - xy.1 * xy.1 - xy.2 * xy.2),
     fun xy => cSqrt ((25 : CReal) - xy.1 * xy.1 - xy.2 * xy.2)] := rfl

private theorem vcwZSec_10 : vcwZSec 10 = vcwZSec 4 := rfl
private theorem vcwZSec_14 : vcwZSec 14 = vcwZSec 4 := rfl
private theorem vcwZSec_20 : vcwZSec 20 = vcwZSec 4 := rfl

private theorem vcwZSec_12 : vcwZSec 12 =
    [fun xy => -cSqrt ((25 : CReal) - xy.1 * xy.1 - xy.2 * xy.2),
     fun xy => -cSqrt ((9 : CReal) - xy.1 * xy.1 - xy.2 * xy.2),
     fun xy => cSqrt ((9 : CReal) - xy.1 * xy.1 - xy.2 * xy.2),
     fun xy => cSqrt ((25 : CReal) - xy.1 * xy.1 - xy.2 * xy.2)] := rfl

private theorem vcw_xint_sq25 {f : Nat} {x : CReal} (hf : f = 2 ∨ f = 4 ∨ f = 6)
    (hx : vkCad3dOpenXInterval vcwXEv f x) : (0 : CReal) < (25 : CReal) - x * x := by
  have hL53 : CReal.ofRat (-5) < CReal.ofRat (-3) := (vcw_ofRat_lt_iff (-5) (-3)).mpr (by decide)
  have hL35 : CReal.ofRat 3 < CReal.ofRat 5 := (vcw_ofRat_lt_iff 3 5).mpr (by decide)
  have hM33 : CReal.ofRat (-3) < CReal.ofRat 3 := (vcw_ofRat_lt_iff (-3) 3).mpr (by decide)
  rcases hf with rfl | rfl | rfl
  · have hL := hx.1 (by decide) (by decide); have hH := hx.2 (by decide)
    change CReal.ofRat (-5) < x at hL; change x < CReal.ofRat (-3) at hH
    have hHi : x < CReal.ofRat 5 := by grind
    have hSq := vcw_sq_lt_of_abs (by rw [← vcw_rat_neg5]; exact hL) hHi
    rw [vcw_rat_sq5] at hSq; grind
  · have hL := hx.1 (by decide) (by decide); have hH := hx.2 (by decide)
    change CReal.ofRat (-3) < x at hL; change x < CReal.ofRat 3 at hH
    have hLo : -(CReal.ofRat 5) < x := by rw [← vcw_rat_neg5]; grind
    have hHi : x < CReal.ofRat 5 := by grind
    have hSq := vcw_sq_lt_of_abs hLo hHi
    rw [vcw_rat_sq5] at hSq; grind
  · have hL := hx.1 (by decide) (by decide); have hH := hx.2 (by decide)
    change CReal.ofRat 3 < x at hL; change x < CReal.ofRat 5 at hH
    have hLo : -(CReal.ofRat 5) < x := by rw [← vcw_rat_neg5]; grind
    have hSq := vcw_sq_lt_of_abs hLo hH
    rw [vcw_rat_sq5] at hSq; grind

private theorem vcw_xint4_sq9 {x : CReal} (hx : vkCad3dOpenXInterval vcwXEv 4 x) :
    (0 : CReal) < (9 : CReal) - x * x := by
  have hL := hx.1 (by decide) (by decide); have hH := hx.2 (by decide)
  change CReal.ofRat (-3) < x at hL; change x < CReal.ofRat 3 at hH
  have hSq := vcw_sq_lt_of_abs (by rw [← vcw_rat_neg3]; exact hL) hH
  rw [vcw_rat_sq3] at hSq; grind

private theorem vcw_base_disk25_fj {f j : Nat} {x y : CReal}
    (hfj : (f = 2 ∧ j = 2) ∨ (f = 4 ∧ j = 2) ∨ (f = 4 ∧ j = 4) ∨
           (f = 4 ∧ j = 6) ∨ (f = 6 ∧ j = 2))
    (hReg : vkCad3dOpenBaseRegion vcwXEv vcwYSec f j x y) :
    (0 : CReal) < (25 : CReal) - x * x - y * y := by
  rcases hfj with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rcases hReg with ⟨_, _, hx, hyL, hyH⟩
    have h25 := vcw_xint_sq25 (Or.inl rfl) hx
    have hL := hyL (by decide) (by decide); have hH := hyH (by decide)
    change -cSqrt ((25 : CReal) - x * x) < y at hL
    change y < cSqrt ((25 : CReal) - x * x) at hH
    have hSq := vcw_sq_lt_of_abs hL hH; rw [cSqrt_mul_self h25.1] at hSq; grind
  · rcases hReg with ⟨_, _, hx, hyL, hyH⟩
    have h25 := vcw_xint_sq25 (Or.inr (Or.inl rfl)) hx
    have h9 := vcw_xint4_sq9 hx
    have hL := hyL (by decide) (by decide); have hH := hyH (by decide)
    change -cSqrt ((25 : CReal) - x * x) < y at hL
    change y < -cSqrt ((9 : CReal) - x * x) at hH
    have hR9 := vcw_cSqrt_pos h9; have hR25 := vcw_cSqrt_pos h25
    have hSq := vcw_sq_lt_of_abs hL (by grind : y < cSqrt ((25 : CReal) - x * x))
    rw [cSqrt_mul_self h25.1] at hSq; grind
  · rcases hReg with ⟨_, _, hx, hyL, hyH⟩
    have h9 := vcw_xint4_sq9 hx
    have hL := hyL (by decide) (by decide); have hH := hyH (by decide)
    change -cSqrt ((9 : CReal) - x * x) < y at hL
    change y < cSqrt ((9 : CReal) - x * x) at hH
    have hSq := vcw_sq_lt_of_abs hL hH; rw [cSqrt_mul_self h9.1] at hSq; grind
  · rcases hReg with ⟨_, _, hx, hyL, hyH⟩
    have h25 := vcw_xint_sq25 (Or.inr (Or.inl rfl)) hx
    have h9 := vcw_xint4_sq9 hx
    have hL := hyL (by decide) (by decide); have hH := hyH (by decide)
    change cSqrt ((9 : CReal) - x * x) < y at hL
    change y < cSqrt ((25 : CReal) - x * x) at hH
    have hR9 := vcw_cSqrt_pos h9; have hR25 := vcw_cSqrt_pos h25
    have hSq := vcw_sq_lt_of_abs (by grind : -cSqrt ((25 : CReal) - x * x) < y) hH
    rw [cSqrt_mul_self h25.1] at hSq; grind
  · rcases hReg with ⟨_, _, hx, hyL, hyH⟩
    have h25 := vcw_xint_sq25 (Or.inr (Or.inr rfl)) hx
    have hL := hyL (by decide) (by decide); have hH := hyH (by decide)
    change -cSqrt ((25 : CReal) - x * x) < y at hL
    change y < cSqrt ((25 : CReal) - x * x) at hH
    have hSq := vcw_sq_lt_of_abs hL hH; rw [cSqrt_mul_self h25.1] at hSq; grind

private theorem vcw_base44_disk9 {x y : CReal}
    (hReg : vkCad3dOpenBaseRegion vcwXEv vcwYSec 4 4 x y) :
    (0 : CReal) < (9 : CReal) - x * x - y * y := by
  rcases hReg with ⟨_, _, hx, hyL, hyH⟩
  have h9 := vcw_xint4_sq9 hx
  have hL := hyL (by decide) (by decide); have hH := hyH (by decide)
  change -cSqrt ((9 : CReal) - x * x) < y at hL
  change y < cSqrt ((9 : CReal) - x * x) at hH
  have hSq := vcw_sq_lt_of_abs hL hH; rw [cSqrt_mul_self h9.1] at hSq; grind

private theorem vcw_zsec2_cont {f j k : Nat} {x y ε : CReal}
    (hfj : (f = 2 ∧ j = 2) ∨ (f = 4 ∧ j = 2) ∨ (f = 4 ∧ j = 4) ∨
           (f = 4 ∧ j = 6) ∨ (f = 6 ∧ j = 2))
    (hk : k < ([fun xy : CReal × CReal => -cSqrt ((25 : CReal) - xy.1 * xy.1 - xy.2 * xy.2),
                fun xy : CReal × CReal => cSqrt ((25 : CReal) - xy.1 * xy.1 - xy.2 * xy.2)]).length)
    (hReg : vkCad3dOpenBaseRegion vcwXEv vcwYSec f j x y) (hε : (0 : CReal) < ε) :
    ∃ δ : CReal, (0 : CReal) < δ ∧
      ∀ x' y' : CReal, vkCad3dOpenBaseRegion vcwXEv vcwYSec f j x' y' →
        (x' - x) * (x' - x) + (y' - y) * (y' - y) < δ * δ →
        let zs : List (CReal × CReal → CReal) :=
          [fun xy => -cSqrt ((25 : CReal) - xy.1 * xy.1 - xy.2 * xy.2),
           fun xy => cSqrt ((25 : CReal) - xy.1 * xy.1 - xy.2 * xy.2)]
        ((zs[k]'hk) (x', y') - (zs[k]'hk) (x, y)) *
        ((zs[k]'hk) (x', y') - (zs[k]'hk) (x, y)) < ε * ε := by
  have h25 := vcw_base_disk25_fj hfj hReg
  match k with
  | 0 =>
    obtain ⟨δ, hδ, hC⟩ := vcw_sqrt_2d_cont (25 : CReal) true x y h25 ε hε
    exact ⟨δ, hδ, fun x' y' hR' hd => hC x' y' (vcw_base_disk25_fj hfj hR') hd⟩
  | 1 =>
    obtain ⟨δ, hδ, hC⟩ := vcw_sqrt_2d_cont (25 : CReal) false x y h25 ε hε
    exact ⟨δ, hδ, fun x' y' hR' hd => hC x' y' (vcw_base_disk25_fj hfj hR') hd⟩
  | _ + 2 => simp only [List.length_cons, List.length_nil] at hk; omega

private theorem vcw_zsec2_inc {f j i1 i2 : Nat} {x y : CReal}
    (hfj : (f = 2 ∧ j = 2) ∨ (f = 4 ∧ j = 2) ∨ (f = 4 ∧ j = 4) ∨
           (f = 4 ∧ j = 6) ∨ (f = 6 ∧ j = 2))
    (h1 : i1 < 2) (h2 : i2 < 2) (hij : i1 < i2)
    (hReg : vkCad3dOpenBaseRegion vcwXEv vcwYSec f j x y) :
    let zs : List (CReal × CReal → CReal) :=
      [fun xy => -cSqrt ((25 : CReal) - xy.1 * xy.1 - xy.2 * xy.2),
       fun xy => cSqrt ((25 : CReal) - xy.1 * xy.1 - xy.2 * xy.2)]
    (zs[i1]'h1) (x, y) < (zs[i2]'h2) (x, y) := by
  have hR := vcw_cSqrt_pos (vcw_base_disk25_fj hfj hReg)
  rcases i1 with _ | _ <;> rcases i2 with _ | _ | _ <;> try omega
  change -cSqrt ((25 : CReal) - x * x - y * y) < cSqrt ((25 : CReal) - x * x - y * y); grind

/-- Concrete open-region `VkCad3dFiberGeomWitness` for `Sphere(5)` vs `Sphere(3)` using
exact radical sections `±√(25 - x²)`, `±√(9 - x²)`, `±√(25 - x² - y²)`, `±√(9 - x² - y²)`. -/
public noncomputable def vkCad3dWitSph53Geom :
    VkCad3dFiberGeomWitness (vkCad3dWitSphereSolid 5) (vkCad3dWitSphereSolid 3)
      vkCad3dWitSph53Fibers vkCad3dWitSph53ZStacks where
  xEv := vcwXEv
  ySec := vcwYSec
  zSec := vcwZSec
  hxLen := rfl
  hxInc := fun i j hi hj hij => by
    dsimp only [vcwXEv] at hi hj ⊢
    rcases i with _ | _ | _ | _ <;> rcases j with _ | _ | _ | _ | _ <;>
      try (simp only [List.length_cons, List.length_nil] at hi hj; omega)
    · exact (vcw_ofRat_lt_iff (-5) (-3)).mpr (by decide)
    · exact (vcw_ofRat_lt_iff (-5) 3).mpr (by decide)
    · exact (vcw_ofRat_lt_iff (-5) 5).mpr (by decide)
    · exact (vcw_ofRat_lt_iff (-3) 3).mpr (by decide)
    · exact (vcw_ofRat_lt_iff (-3) 5).mpr (by decide)
    · exact (vcw_ofRat_lt_iff 3 5).mpr (by decide)
  hyLen := fun f hf => by
    match f with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 => rfl
    | _ + 9 => simp only [vkCad3dWitSph53Fibers, List.length_cons, List.length_nil] at hf; omega
  hyCont := fun f j hf _ hj x hx ε hε => by
    match f with
    | 2 =>
      have h25 := vcw_xint_sq25 (Or.inl rfl) hx
      match j with
      | 0 =>
        obtain ⟨δ, hδ, hC⟩ := vcw_sqrt_1d_cont (25 : CReal) true x h25 ε hε
        exact ⟨δ, hδ, fun x' hx' hdx => hC x' (vcw_xint_sq25 (Or.inl rfl) hx') hdx⟩
      | 1 =>
        obtain ⟨δ, hδ, hC⟩ := vcw_sqrt_1d_cont (25 : CReal) false x h25 ε hε
        exact ⟨δ, hδ, fun x' hx' hdx => hC x' (vcw_xint_sq25 (Or.inl rfl) hx') hdx⟩
      | _ + 2 => rw [vcwYSec_2] at hj; simp only [List.length_cons, List.length_nil] at hj; omega
    | 4 =>
      have h25 := vcw_xint_sq25 (Or.inr (Or.inl rfl)) hx
      have h9 := vcw_xint4_sq9 hx
      match j with
      | 0 =>
        obtain ⟨δ, hδ, hC⟩ := vcw_sqrt_1d_cont (25 : CReal) true x h25 ε hε
        exact ⟨δ, hδ, fun x' hx' hdx => hC x' (vcw_xint_sq25 (Or.inr (Or.inl rfl)) hx') hdx⟩
      | 1 =>
        obtain ⟨δ, hδ, hC⟩ := vcw_sqrt_1d_cont (9 : CReal) true x h9 ε hε
        exact ⟨δ, hδ, fun x' hx' hdx => hC x' (vcw_xint4_sq9 hx') hdx⟩
      | 2 =>
        obtain ⟨δ, hδ, hC⟩ := vcw_sqrt_1d_cont (9 : CReal) false x h9 ε hε
        exact ⟨δ, hδ, fun x' hx' hdx => hC x' (vcw_xint4_sq9 hx') hdx⟩
      | 3 =>
        obtain ⟨δ, hδ, hC⟩ := vcw_sqrt_1d_cont (25 : CReal) false x h25 ε hε
        exact ⟨δ, hδ, fun x' hx' hdx => hC x' (vcw_xint_sq25 (Or.inr (Or.inl rfl)) hx') hdx⟩
      | _ + 4 => rw [vcwYSec_4] at hj; simp only [List.length_cons, List.length_nil] at hj; omega
    | 6 =>
      have h25 := vcw_xint_sq25 (Or.inr (Or.inr rfl)) hx
      match j with
      | 0 =>
        obtain ⟨δ, hδ, hC⟩ := vcw_sqrt_1d_cont (25 : CReal) true x h25 ε hε
        exact ⟨δ, hδ, fun x' hx' hdx => hC x' (vcw_xint_sq25 (Or.inr (Or.inr rfl)) hx') hdx⟩
      | 1 =>
        obtain ⟨δ, hδ, hC⟩ := vcw_sqrt_1d_cont (25 : CReal) false x h25 ε hε
        exact ⟨δ, hδ, fun x' hx' hdx => hC x' (vcw_xint_sq25 (Or.inr (Or.inr rfl)) hx') hdx⟩
      | _ + 2 => rw [vcwYSec_6] at hj; simp only [List.length_cons, List.length_nil] at hj; omega
    | 0 | 1 | 3 | 5 | 7 | 8 => simp [vcwYSec] at hj
    | _ + 9 => simp only [vkCad3dWitSph53Fibers, List.length_cons, List.length_nil] at hf; omega
  hyInc := fun f i j hf _ hi hj x hx hij => by
    match f with
    | 2 =>
      have hR := vcw_cSqrt_pos (vcw_xint_sq25 (Or.inl rfl) hx)
      rw [vcwYSec_2] at hi hj
      rcases i with _ | _ <;> rcases j with _ | _ | _ <;>
        try (simp only [List.length_cons, List.length_nil] at hi hj; omega)
      change -cSqrt ((25 : CReal) - x * x) < cSqrt ((25 : CReal) - x * x); grind
    | 6 =>
      have hR := vcw_cSqrt_pos (vcw_xint_sq25 (Or.inr (Or.inr rfl)) hx)
      rw [vcwYSec_6] at hi hj
      rcases i with _ | _ <;> rcases j with _ | _ | _ <;>
        try (simp only [List.length_cons, List.length_nil] at hi hj; omega)
      change -cSqrt ((25 : CReal) - x * x) < cSqrt ((25 : CReal) - x * x); grind
    | 4 =>
      have h9 := vcw_xint4_sq9 hx
      have hR9 := vcw_cSqrt_pos h9
      have hLt := vcw_cSqrt_lt_cSqrt h9.1 (by grind : (9 : CReal) - x * x < (25 : CReal) - x * x)
      rw [vcwYSec_4] at hi hj
      rcases i with _ | _ | _ | _ <;> rcases j with _ | _ | _ | _ | _ <;>
        try (simp only [List.length_cons, List.length_nil] at hi hj; omega)
      · change -cSqrt ((25 : CReal) - x * x) < -cSqrt ((9 : CReal) - x * x); grind
      · change -cSqrt ((25 : CReal) - x * x) < cSqrt ((9 : CReal) - x * x); grind
      · change -cSqrt ((25 : CReal) - x * x) < cSqrt ((25 : CReal) - x * x); grind
      · change -cSqrt ((9 : CReal) - x * x) < cSqrt ((9 : CReal) - x * x); grind
      · change -cSqrt ((9 : CReal) - x * x) < cSqrt ((25 : CReal) - x * x); grind
      · change cSqrt ((9 : CReal) - x * x) < cSqrt ((25 : CReal) - x * x); grind
    | 0 | 1 | 3 | 5 | 7 | 8 => simp [vcwYSec] at hj
    | _ + 9 => simp only [vkCad3dWitSph53Fibers, List.length_cons, List.length_nil] at hf; omega
  hzLen := fun b hb => by
    match b with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 | 15
    | 16 | 17 | 18 | 19 | 20 | 21 | 22 | 23 | 24 => rfl
    | _ + 25 => simp only [vkCad3dWitSph53ZStacks, List.length_cons, List.length_nil] at hb; omega
  hzCont := fun b k hb hk x y _ hReg ε hε => by
    match b with
    | 4 => exact vcw_zsec2_cont (Or.inl ⟨rfl, rfl⟩) hk hReg hε
    | 10 => exact vcw_zsec2_cont (Or.inr (Or.inl ⟨rfl, rfl⟩)) hk hReg hε
    | 14 => exact vcw_zsec2_cont (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))) hk hReg hε
    | 20 => exact vcw_zsec2_cont (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩)))) hk hReg hε
    | 12 =>
      have h25 := vcw_base_disk25_fj (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))) hReg
      have h9 := vcw_base44_disk9 hReg
      match k with
      | 0 =>
        obtain ⟨δ, hδ, hC⟩ := vcw_sqrt_2d_cont (25 : CReal) true x y h25 ε hε
        exact ⟨δ, hδ, fun x' y' hR' hd =>
          hC x' y' (vcw_base_disk25_fj (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))) hR') hd⟩
      | 1 =>
        obtain ⟨δ, hδ, hC⟩ := vcw_sqrt_2d_cont (9 : CReal) true x y h9 ε hε
        exact ⟨δ, hδ, fun x' y' hR' hd => hC x' y' (vcw_base44_disk9 hR') hd⟩
      | 2 =>
        obtain ⟨δ, hδ, hC⟩ := vcw_sqrt_2d_cont (9 : CReal) false x y h9 ε hε
        exact ⟨δ, hδ, fun x' y' hR' hd => hC x' y' (vcw_base44_disk9 hR') hd⟩
      | 3 =>
        obtain ⟨δ, hδ, hC⟩ := vcw_sqrt_2d_cont (25 : CReal) false x y h25 ε hε
        exact ⟨δ, hδ, fun x' y' hR' hd =>
          hC x' y' (vcw_base_disk25_fj (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))) hR') hd⟩
      | _ + 4 => rw [vcwZSec_12] at hk; simp only [List.length_cons, List.length_nil] at hk; omega
    | 0 | 1 | 2 | 3 | 5 | 6 | 7 | 8 | 9 | 11 | 13 | 15 | 16 | 17 | 18 | 19
    | 21 | 22 | 23 | 24 => simp [vcwZSec] at hk
    | _ + 25 => simp only [vkCad3dWitSph53ZStacks, List.length_cons, List.length_nil] at hb; omega
  hzInc := fun b i j hb hi hj x y _ hReg hij => by
    match b with
    | 4 => exact vcw_zsec2_inc (Or.inl ⟨rfl, rfl⟩) hi hj hij hReg
    | 10 => exact vcw_zsec2_inc (Or.inr (Or.inl ⟨rfl, rfl⟩)) hi hj hij hReg
    | 14 => exact vcw_zsec2_inc (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))) hi hj hij hReg
    | 20 => exact vcw_zsec2_inc (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩)))) hi hj hij hReg
    | 12 =>
      have h9 := vcw_base44_disk9 hReg
      have hR9 := vcw_cSqrt_pos h9
      have hLt := vcw_cSqrt_lt_cSqrt h9.1
        (by grind : (9 : CReal) - x * x - y * y < (25 : CReal) - x * x - y * y)
      rw [vcwZSec_12] at hi hj
      rcases i with _ | _ | _ | _ <;> rcases j with _ | _ | _ | _ | _ <;>
        try (simp only [List.length_cons, List.length_nil] at hi hj; omega)
      · change -cSqrt ((25 : CReal) - x * x - y * y) <
          -cSqrt ((9 : CReal) - x * x - y * y); grind
      · change -cSqrt ((25 : CReal) - x * x - y * y) <
          cSqrt ((9 : CReal) - x * x - y * y); grind
      · change -cSqrt ((25 : CReal) - x * x - y * y) <
          cSqrt ((25 : CReal) - x * x - y * y); grind
      · change -cSqrt ((9 : CReal) - x * x - y * y) <
          cSqrt ((9 : CReal) - x * x - y * y); grind
      · change -cSqrt ((9 : CReal) - x * x - y * y) <
          cSqrt ((25 : CReal) - x * x - y * y); grind
      · change cSqrt ((9 : CReal) - x * x - y * y) <
          cSqrt ((25 : CReal) - x * x - y * y); grind
    | 0 | 1 | 2 | 3 | 5 | 6 | 7 | 8 | 9 | 11 | 13 | 15 | 16 | 17 | 18 | 19
    | 21 | 22 | 23 | 24 => simp [vcwZSec] at hj
    | _ + 25 => simp only [vkCad3dWitSph53ZStacks, List.length_cons, List.length_nil] at hb; omega

/-! ## 3. Delineability Proof Across All 49 Cells of `vkCad3dWitSph53Complex` -/

private theorem vcw_out_both {p : Pt3}
    (h : (25 : CReal) < p.1 * p.1 + p.2.1 * p.2.1 + p.2.2 * p.2.2) :
    ¬ vkabSolidSet3 (vkCad3dWitSphereSolid 5) p ∧ ¬ vkabSolidSet3 (vkCad3dWitSphereSolid 3) p :=
  ⟨vcw_sphere_out 5 p (by rw [vcw_rat_sq5_i]; exact h),
   vcw_sphere_out 3 p (by rw [vcw_rat_sq3_i]; grind)⟩

private theorem vcw_interior_shell_ok {c : Nat} (p0 : Pt3)
    (hIn0 : vkCad3dCellRegion vcwXEv vcwYSec vcwZSec vkCad3dWitSph53Complex c p0)
    (hAll : ∀ p : Pt3, vkCad3dCellRegion vcwXEv vcwYSec vcwZSec vkCad3dWitSph53Complex c p →
      (9 : CReal) < p.1 * p.1 + p.2.1 * p.2.1 + p.2.2 * p.2.2 ∧
      p.1 * p.1 + p.2.1 * p.2.1 + p.2.2 * p.2.2 < (25 : CReal)) :
    vkCad3dCellRegion vcwXEv vcwYSec vcwZSec vkCad3dWitSph53Complex c p0 ∧
    (∀ p : Pt3, vkCad3dCellRegion vcwXEv vcwYSec vcwZSec vkCad3dWitSph53Complex c p →
      (vkabSolidSet3 (vkCad3dWitSphereSolid 5) p ↔ vkabSolidSet3 (vkCad3dWitSphereSolid 5) p0) ∧
      (vkabSolidSet3 (vkCad3dWitSphereSolid 3) p ↔ vkabSolidSet3 (vkCad3dWitSphereSolid 3) p0)) ∧
    (∀ s ∈ (vkCad3dWitSphereSolid 5).surfs,
      ∀ p : Pt3, vkCad3dCellRegion vcwXEv vcwYSec vcwZSec vkCad3dWitSph53Complex c p →
        vkabSurfEvalReal s p ≠ (0 : CReal)) ∧
    (∀ s ∈ (vkCad3dWitSphereSolid 3).surfs,
      ∀ p : Pt3, vkCad3dCellRegion vcwXEv vcwYSec vcwZSec vkCad3dWitSph53Complex c p →
        vkabSurfEvalReal s p ≠ (0 : CReal)) := by
  have h0 := hAll p0 hIn0
  have hA0 := vcw_sphere_in 5 p0 (by rw [vcw_rat_sq5_i]; exact h0.2)
  have hB0 := vcw_sphere_out 3 p0 (by rw [vcw_rat_sq3_i]; exact h0.1)
  refine ⟨hIn0, fun p hp => ?_, fun s hs p hp => ?_, fun s hs p hp => ?_⟩
  · have hP := hAll p hp
    exact ⟨⟨fun _ => hA0, fun _ => vcw_sphere_in 5 p (by rw [vcw_rat_sq5_i]; exact hP.2)⟩,
           ⟨fun h => absurd h (vcw_sphere_out 3 p (by rw [vcw_rat_sq3_i]; exact hP.1)),
            fun h => absurd h hB0⟩⟩
  · simp only [vkCad3dWitSphereSolid, List.mem_singleton] at hs; subst hs
    rw [vcw_sphere_eval, vcw_rat_sq5_i]; have := (hAll p hp).2; grind
  · simp only [vkCad3dWitSphereSolid, List.mem_singleton] at hs; subst hs
    rw [vcw_sphere_eval, vcw_rat_sq3_i]; have := (hAll p hp).1; grind

private theorem vcw_interior_core_ok {c : Nat} (p0 : Pt3)
    (hIn0 : vkCad3dCellRegion vcwXEv vcwYSec vcwZSec vkCad3dWitSph53Complex c p0)
    (hAll : ∀ p : Pt3, vkCad3dCellRegion vcwXEv vcwYSec vcwZSec vkCad3dWitSph53Complex c p →
      p.1 * p.1 + p.2.1 * p.2.1 + p.2.2 * p.2.2 < (9 : CReal)) :
    vkCad3dCellRegion vcwXEv vcwYSec vcwZSec vkCad3dWitSph53Complex c p0 ∧
    (∀ p : Pt3, vkCad3dCellRegion vcwXEv vcwYSec vcwZSec vkCad3dWitSph53Complex c p →
      (vkabSolidSet3 (vkCad3dWitSphereSolid 5) p ↔ vkabSolidSet3 (vkCad3dWitSphereSolid 5) p0) ∧
      (vkabSolidSet3 (vkCad3dWitSphereSolid 3) p ↔ vkabSolidSet3 (vkCad3dWitSphereSolid 3) p0)) ∧
    (∀ s ∈ (vkCad3dWitSphereSolid 5).surfs,
      ∀ p : Pt3, vkCad3dCellRegion vcwXEv vcwYSec vcwZSec vkCad3dWitSph53Complex c p →
        vkabSurfEvalReal s p ≠ (0 : CReal)) ∧
    (∀ s ∈ (vkCad3dWitSphereSolid 3).surfs,
      ∀ p : Pt3, vkCad3dCellRegion vcwXEv vcwYSec vcwZSec vkCad3dWitSph53Complex c p →
        vkabSurfEvalReal s p ≠ (0 : CReal)) := by
  have h0 := hAll p0 hIn0
  have hA0 := vcw_sphere_in 5 p0 (by rw [vcw_rat_sq5_i]; grind)
  have hB0 := vcw_sphere_in 3 p0 (by rw [vcw_rat_sq3_i]; exact h0)
  refine ⟨hIn0, fun p hp => ?_, fun s hs p hp => ?_, fun s hs p hp => ?_⟩
  · have hP := hAll p hp
    exact ⟨⟨fun _ => hA0, fun _ => vcw_sphere_in 5 p (by rw [vcw_rat_sq5_i]; grind)⟩,
           ⟨fun _ => hB0, fun _ => vcw_sphere_in 3 p (by rw [vcw_rat_sq3_i]; exact hP)⟩⟩
  · simp only [vkCad3dWitSphereSolid, List.mem_singleton] at hs; subst hs
    rw [vcw_sphere_eval, vcw_rat_sq5_i]; have := hAll p hp; grind
  · simp only [vkCad3dWitSphereSolid, List.mem_singleton] at hs; subst hs
    rw [vcw_sphere_eval, vcw_rat_sq3_i]; have := hAll p hp; grind

private theorem vcw_cSqrt_rat_eq {a r : Rat} (hr : 0 ≤ r) (hsq : r * r = a) :
    cSqrt (CReal.ofRat a) = CReal.ofRat r := by
  apply CReal.eq_of_sq_eq (cSqrt_nonneg _) ((CReal.ofRat_le_iff 0 r).mpr hr)
  rw [cSqrt_mul_self ((CReal.ofRat_le_iff 0 a).mpr (by rw [← hsq]; exact Rat.mul_nonneg hr hr)),
    ← CReal.ofRat_mul, hsq]

private theorem vcw_cell_region_elim {c b f j m : Nat} {p : Pt3}
    (hc : c < vkCad3dWitSph53Complex.cells3.length)
    (hb : b < vkCad3dWitSph53Complex.samples.length)
    (hB : (vkCad3dWitSph53Complex.cells3[c]'hc).baseId = b)
    (hF : (vkCad3dWitSph53Complex.samples[b]'hb).fiberIdx = f)
    (hY : (vkCad3dWitSph53Complex.samples[b]'hb).yPos = j)
    (hM : (vkCad3dWitSph53Complex.cells3[c]'hc).stackPos / 2 = m)
    (hIn : vkCad3dCellRegion vcwXEv vcwYSec vcwZSec vkCad3dWitSph53Complex c p) :
    vkCad3dOpenBaseRegion vcwXEv vcwYSec f j p.1 p.2.1 ∧
    (∀ (_ : 0 < m) (hlt : m - 1 < (vcwZSec b).length),
      ((vcwZSec b)[m - 1]'hlt) (p.1, p.2.1) < p.2.2) ∧
    (∀ (hhi : m < (vcwZSec b).length), p.2.2 < ((vcwZSec b)[m]'hhi) (p.1, p.2.1)) := by
  rcases hIn with ⟨hc', hb', _, _, hReg, hzL, hzH⟩
  have hB' : (vkCad3dWitSph53Complex.cells3[c]'hc').baseId = b := hB
  have hF' :
      (vkCad3dWitSph53Complex.samples[(vkCad3dWitSph53Complex.cells3[c]'hc').baseId]'hb').fiberIdx
        = f := by
    have : vkCad3dWitSph53Complex.samples[(vkCad3dWitSph53Complex.cells3[c]'hc').baseId]'hb' =
        vkCad3dWitSph53Complex.samples[b]'hb := by congr 1
    rw [this]; exact hF
  have hY' :
      (vkCad3dWitSph53Complex.samples[(vkCad3dWitSph53Complex.cells3[c]'hc').baseId]'hb').yPos
        = j := by
    have : vkCad3dWitSph53Complex.samples[(vkCad3dWitSph53Complex.cells3[c]'hc').baseId]'hb' =
        vkCad3dWitSph53Complex.samples[b]'hb := by congr 1
    rw [this]; exact hY
  have hM' : (vkCad3dWitSph53Complex.cells3[c]'hc').stackPos / 2 = m := hM
  rw [hF', hY'] at hReg
  refine ⟨hReg, fun hm hlt => ?_, fun hhi => ?_⟩
  · have h1 := hzL (by rw [hM']; exact hm) (by rw [hB', hM']; exact hlt)
    have hEq : ∀ (b1 b2 : Nat) (_ : b1 = b2) (k1 k2 : Nat) (_ : k1 = k2)
        (hl1 : k1 < (vcwZSec b1).length) (hl2 : k2 < (vcwZSec b2).length),
        ((vcwZSec b1)[k1]'hl1) (p.1, p.2.1) = ((vcwZSec b2)[k2]'hl2) (p.1, p.2.1) := by
      intro _ _ e1 _ _ e2 _ _; subst e1; subst e2; rfl
    rwa [hEq _ _ hB' _ _ (by omega : _ = m - 1) _ hlt] at h1
  · have h1 := hzH (by rw [hB', hM']; exact hhi)
    have hEq : ∀ (b1 b2 : Nat) (_ : b1 = b2) (k1 k2 : Nat) (_ : k1 = k2)
        (hl1 : k1 < (vcwZSec b1).length) (hl2 : k2 < (vcwZSec b2).length),
        ((vcwZSec b1)[k1]'hl1) (p.1, p.2.1) = ((vcwZSec b2)[k2]'hl2) (p.1, p.2.1) := by
      intro _ _ e1 _ _ e2 _ _; subst e1; subst e2; rfl
    rwa [hEq _ _ hB' _ _ hM' _ hhi] at h1

private theorem vcw_cell_region_intro {c b f j m : Nat} {p : Pt3}
    (hc : c < vkCad3dWitSph53Complex.cells3.length)
    (hb : b < vkCad3dWitSph53Complex.samples.length)
    (hB : (vkCad3dWitSph53Complex.cells3[c]'hc).baseId = b)
    (hSec : (vkCad3dWitSph53Complex.cells3[c]'hc).isSection = 0)
    (hDim : (vkCad3dWitSph53Complex.samples[b]'hb).dim2 = 2)
    (hF : (vkCad3dWitSph53Complex.samples[b]'hb).fiberIdx = f)
    (hY : (vkCad3dWitSph53Complex.samples[b]'hb).yPos = j)
    (hM : (vkCad3dWitSph53Complex.cells3[c]'hc).stackPos / 2 = m)
    (hReg : vkCad3dOpenBaseRegion vcwXEv vcwYSec f j p.1 p.2.1)
    (hzL : ∀ (_ : 0 < m) (hlt : m - 1 < (vcwZSec b).length),
      ((vcwZSec b)[m - 1]'hlt) (p.1, p.2.1) < p.2.2)
    (hzH : ∀ (hhi : m < (vcwZSec b).length), p.2.2 < ((vcwZSec b)[m]'hhi) (p.1, p.2.1)) :
    vkCad3dCellRegion vcwXEv vcwYSec vcwZSec vkCad3dWitSph53Complex c p := by
  have hb' : (vkCad3dWitSph53Complex.cells3[c]'hc).baseId <
      vkCad3dWitSph53Complex.samples.length := by rw [hB]; exact hb
  have hSmEq : vkCad3dWitSph53Complex.samples[(vkCad3dWitSph53Complex.cells3[c]'hc).baseId]'hb' =
      vkCad3dWitSph53Complex.samples[b]'hb := by congr 1
  refine ⟨hc, hb', hSec, by rw [hSmEq]; exact hDim, by rw [hSmEq, hF, hY]; exact hReg,
    fun h1 h2 => ?_, fun h2 => ?_⟩
  · have hEq : ∀ (b1 b2 : Nat) (_ : b1 = b2) (k1 k2 : Nat) (_ : k1 = k2)
        (hl1 : k1 < (vcwZSec b1).length) (hl2 : k2 < (vcwZSec b2).length),
        ((vcwZSec b1)[k1]'hl1) (p.1, p.2.1) = ((vcwZSec b2)[k2]'hl2) (p.1, p.2.1) := by
      intro _ _ e1 _ _ e2 _ _; subst e1; subst e2; rfl
    rw [hEq _ _ hB _ _ (by rw [hM]) h2 (by rw [← hB, ← hM]; exact h2)]
    exact hzL (by rw [← hM]; exact h1) (by rw [← hB, ← hM]; exact h2)
  · have hEq : ∀ (b1 b2 : Nat) (_ : b1 = b2) (k1 k2 : Nat) (_ : k1 = k2)
        (hl1 : k1 < (vcwZSec b1).length) (hl2 : k2 < (vcwZSec b2).length),
        ((vcwZSec b1)[k1]'hl1) (p.1, p.2.1) = ((vcwZSec b2)[k2]'hl2) (p.1, p.2.1) := by
      intro _ _ e1 _ _ e2 _ _; subst e1; subst e2; rfl
    rw [hEq _ _ hB _ _ hM h2 (by rw [← hB, ← hM]; exact h2)]
    exact hzH (by rw [← hB, ← hM]; exact h2)

private theorem vcw_unb_z_out {c b f j m : Nat} {p : Pt3}
    (hc : c < vkCad3dWitSph53Complex.cells3.length)
    (hb : b < vkCad3dWitSph53Complex.samples.length)
    (hB : (vkCad3dWitSph53Complex.cells3[c]'hc).baseId = b)
    (hF : (vkCad3dWitSph53Complex.samples[b]'hb).fiberIdx = f)
    (hY : (vkCad3dWitSph53Complex.samples[b]'hb).yPos = j)
    (hM : (vkCad3dWitSph53Complex.cells3[c]'hc).stackPos / 2 = m)
    (hfj : (f = 2 ∧ j = 2) ∨ (f = 4 ∧ j = 2) ∨ (f = 4 ∧ j = 4) ∨
           (f = 4 ∧ j = 6) ∨ (f = 6 ∧ j = 2))
    (hLoHi : (m = 0 ∧ (b = 4 ∨ b = 10 ∨ b = 12 ∨ b = 14 ∨ b = 20)) ∨
             (m = 2 ∧ (b = 4 ∨ b = 10 ∨ b = 14 ∨ b = 20)) ∨ (m = 4 ∧ b = 12))
    (hIn : vkCad3dCellRegion vcwXEv vcwYSec vcwZSec vkCad3dWitSph53Complex c p) :
    ¬ vkabSolidSet3 (vkCad3dWitSphereSolid 5) p ∧ ¬ vkabSolidSet3 (vkCad3dWitSphereSolid 3) p := by
  obtain ⟨hReg, hzL, hzH⟩ := vcw_cell_region_elim hc hb hB hF hY hM hIn
  have h25 := vcw_base_disk25_fj hfj hReg
  apply vcw_out_both
  rcases hLoHi with ⟨rfl, hbC⟩ | ⟨rfl, hbC⟩ | ⟨rfl, rfl⟩
  · rcases hbC with rfl | rfl | rfl | rfl | rfl <;>
    · have hH := hzH (by decide)
      change p.2.2 < -cSqrt ((25 : CReal) - p.1 * p.1 - p.2.1 * p.2.1) at hH
      have hSq := vcw_sq_gt_of_lt_neg (cSqrt_nonneg _) hH
      rw [cSqrt_mul_self h25.1] at hSq; grind
  · rcases hbC with rfl | rfl | rfl | rfl <;>
    · have hL := hzL (by decide) (by decide)
      change cSqrt ((25 : CReal) - p.1 * p.1 - p.2.1 * p.2.1) < p.2.2 at hL
      have hSq := vcw_sq_gt_of_gt (cSqrt_nonneg _) hL
      rw [cSqrt_mul_self h25.1] at hSq; grind
  · have hL := hzL (by decide) (by decide)
    change cSqrt ((25 : CReal) - p.1 * p.1 - p.2.1 * p.2.1) < p.2.2 at hL
    have hSq := vcw_sq_gt_of_gt (cSqrt_nonneg _) hL
    rw [cSqrt_mul_self h25.1] at hSq; grind

private theorem vcw_unb_y_out {c b f j m : Nat} {p : Pt3}
    (hc : c < vkCad3dWitSph53Complex.cells3.length)
    (hb : b < vkCad3dWitSph53Complex.samples.length)
    (hB : (vkCad3dWitSph53Complex.cells3[c]'hc).baseId = b)
    (hF : (vkCad3dWitSph53Complex.samples[b]'hb).fiberIdx = f)
    (hY : (vkCad3dWitSph53Complex.samples[b]'hb).yPos = j)
    (hM : (vkCad3dWitSph53Complex.cells3[c]'hc).stackPos / 2 = m)
    (hfj : (f = 2 ∧ j = 0) ∨ (f = 2 ∧ j = 4) ∨ (f = 4 ∧ j = 0) ∨
           (f = 4 ∧ j = 8) ∨ (f = 6 ∧ j = 0) ∨ (f = 6 ∧ j = 4))
    (hIn : vkCad3dCellRegion vcwXEv vcwYSec vcwZSec vkCad3dWitSph53Complex c p) :
    ¬ vkabSolidSet3 (vkCad3dWitSphereSolid 5) p ∧ ¬ vkabSolidSet3 (vkCad3dWitSphereSolid 3) p := by
  obtain ⟨⟨_, _, hx, hyL, hyH⟩, _, _⟩ := vcw_cell_region_elim hc hb hB hF hY hM hIn
  have hz2 := CReal.sq_nonneg p.2.2
  apply vcw_out_both
  rcases hfj with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · have h25 := vcw_xint_sq25 (Or.inl rfl) hx
    have hH := hyH (by decide); change p.2.1 < -cSqrt ((25 : CReal) - p.1 * p.1) at hH
    have hSq := vcw_sq_gt_of_lt_neg (cSqrt_nonneg _) hH; rw [cSqrt_mul_self h25.1] at hSq; grind
  · have h25 := vcw_xint_sq25 (Or.inl rfl) hx
    have hL := hyL (by decide) (by decide)
    change cSqrt ((25 : CReal) - p.1 * p.1) < p.2.1 at hL
    have hSq := vcw_sq_gt_of_gt (cSqrt_nonneg _) hL; rw [cSqrt_mul_self h25.1] at hSq; grind
  · have h25 := vcw_xint_sq25 (Or.inr (Or.inl rfl)) hx
    have hH := hyH (by decide); change p.2.1 < -cSqrt ((25 : CReal) - p.1 * p.1) at hH
    have hSq := vcw_sq_gt_of_lt_neg (cSqrt_nonneg _) hH; rw [cSqrt_mul_self h25.1] at hSq; grind
  · have h25 := vcw_xint_sq25 (Or.inr (Or.inl rfl)) hx
    have hL := hyL (by decide) (by decide)
    change cSqrt ((25 : CReal) - p.1 * p.1) < p.2.1 at hL
    have hSq := vcw_sq_gt_of_gt (cSqrt_nonneg _) hL; rw [cSqrt_mul_self h25.1] at hSq; grind
  · have h25 := vcw_xint_sq25 (Or.inr (Or.inr rfl)) hx
    have hH := hyH (by decide); change p.2.1 < -cSqrt ((25 : CReal) - p.1 * p.1) at hH
    have hSq := vcw_sq_gt_of_lt_neg (cSqrt_nonneg _) hH; rw [cSqrt_mul_self h25.1] at hSq; grind
  · have h25 := vcw_xint_sq25 (Or.inr (Or.inr rfl)) hx
    have hL := hyL (by decide) (by decide)
    change cSqrt ((25 : CReal) - p.1 * p.1) < p.2.1 at hL
    have hSq := vcw_sq_gt_of_gt (cSqrt_nonneg _) hL; rw [cSqrt_mul_self h25.1] at hSq; grind

private theorem vcw_ratPt_eq (x y z : Int) :
    vkCad3dRatPt3ToPt3 { xQ := 2 * x, yQ := 2 * y, zQ := 2 * z, q := 2 } =
      (CReal.ofRat (x : Rat), CReal.ofRat (y : Rat), CReal.ofRat (z : Rat)) := by
  unfold vkCad3dRatPt3ToPt3
  have h2ne : (CReal.ofRat 2 : CReal) ≠ 0 := ((vcw_ofRat_lt_iff 0 2).mpr (by decide)).2.symm
  have h1 : ∀ a : Int, CReal.ofRat ((2 * a : Int) : Rat) / CReal.ofRat 2 =
      CReal.ofRat (a : Rat) := fun a => by
    rw [Rat.intCast_mul, CReal.ofRat_mul, CReal.div_eq_mul_inv]
    change CReal.ofRat 2 * CReal.ofRat (a : Rat) * (CReal.ofRat 2)⁻¹ = _
    grind
  dsimp only
  change (CReal.ofRat ((2 * x : Int) : Rat) / CReal.ofRat 2,
          CReal.ofRat ((2 * y : Int) : Rat) / CReal.ofRat 2,
          CReal.ofRat ((2 * z : Int) : Rat) / CReal.ofRat 2) = _
  rw [h1 x, h1 y, h1 z]

private theorem vcw_sph53_delin_interior_x :
    ∀ c ∈ ([6, 42] : List Nat),
      let cl := vkCad3dWitSph53Complex.cells3.getD c default
      let sm := vkCad3dWitSph53Complex.samples.getD cl.baseId default
      let p0 := vkCad3dRatPt3ToPt3 { xQ := sm.sxQ, yQ := sm.syQ, zQ := cl.zLo + cl.zHi, q := 2 }
      vkCad3dCellRegion vcwXEv vcwYSec vcwZSec vkCad3dWitSph53Complex c p0 ∧
      (∀ p : Pt3, vkCad3dCellRegion vcwXEv vcwYSec vcwZSec vkCad3dWitSph53Complex c p →
        (vkabSolidSet3 (vkCad3dWitSphereSolid 5) p ↔
          vkabSolidSet3 (vkCad3dWitSphereSolid 5) p0) ∧
        (vkabSolidSet3 (vkCad3dWitSphereSolid 3) p ↔
          vkabSolidSet3 (vkCad3dWitSphereSolid 3) p0)) ∧
      (∀ s ∈ (vkCad3dWitSphereSolid 5).surfs,
        ∀ p : Pt3, vkCad3dCellRegion vcwXEv vcwYSec vcwZSec vkCad3dWitSph53Complex c p →
          vkabSurfEvalReal s p ≠ (0 : CReal)) ∧
      (∀ s ∈ (vkCad3dWitSphereSolid 3).surfs,
        ∀ p : Pt3, vkCad3dCellRegion vcwXEv vcwYSec vcwZSec vkCad3dWitSph53Complex c p →
          vkabSurfEvalReal s p ≠ (0 : CReal)) := by
  have h3nn : (0 : CReal) ≤ CReal.ofRat 3 := (CReal.ofRat_le_iff 0 3).mpr (by decide)
  have hSq3 : cSqrt (CReal.ofRat 9) = CReal.ofRat 3 :=
    vcw_cSqrt_rat_eq (a := 9) (r := 3) (by decide) (by grind)
  have hSq9 : ∀ x : CReal, x = CReal.ofRat (-4) ∨ x = CReal.ofRat 4 →
      cSqrt ((25 : CReal) - x * x) = CReal.ofRat 3 := fun x hx => by
    have hEq : (25 : CReal) - x * x = CReal.ofRat 9 := by
      rcases hx with rfl | rfl <;>
        (rw [← CReal.ofRat_mul]; change CReal.ofRat 25 - _ = CReal.ofRat 9
         rw [← CReal.ofRat_sub]; congr 1; grind)
    rw [hEq]; exact hSq3
  have hZ0 : (CReal.ofRat ((0 : Int) : Rat)) = (0 : CReal) := rfl
  have hN4 : CReal.ofRat ((-4 : Int) : Rat) = CReal.ofRat (-4) := by congr 1
  have hP4 : CReal.ofRat ((4 : Int) : Rat) = CReal.ofRat 4 := by congr 1
  intro c hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl
  · refine vcw_interior_shell_ok _ ?_ ?_
    · change vkCad3dCellRegion vcwXEv vcwYSec vcwZSec vkCad3dWitSph53Complex 6
        (vkCad3dRatPt3ToPt3 { xQ := 2 * (-4), yQ := 2 * 0, zQ := 2 * 0, q := 2 })
      rw [vcw_ratPt_eq, hN4, hZ0]
      refine vcw_cell_region_intro (b := 4) (f := 2) (j := 2) (m := 1)
        (by decide) (by decide) rfl rfl rfl rfl rfl rfl
        ⟨rfl, rfl,
         ⟨fun _ _ => (vcw_ofRat_lt_iff (-5) (-4)).mpr (by decide),
          fun _ => (vcw_ofRat_lt_iff (-4) (-3)).mpr (by decide)⟩,
         fun _ _ => by
          change -cSqrt ((25 : CReal) - CReal.ofRat (-4) * CReal.ofRat (-4)) < CReal.ofRat 0
          rw [hSq9 _ (Or.inl rfl), ← vcw_rat_neg3]
          exact (vcw_ofRat_lt_iff (-3) 0).mpr (by decide),
         fun _ => by
          change CReal.ofRat 0 < cSqrt ((25 : CReal) - CReal.ofRat (-4) * CReal.ofRat (-4))
          rw [hSq9 _ (Or.inl rfl)]; exact (vcw_ofRat_lt_iff 0 3).mpr (by decide)⟩
        (fun _ _ => by
          change -cSqrt ((25 : CReal) - CReal.ofRat (-4) * CReal.ofRat (-4) -
            (0 : CReal) * (0 : CReal)) < CReal.ofRat 0
          rw [CReal.mul_zero, CReal.sub_zero, hSq9 _ (Or.inl rfl), ← vcw_rat_neg3]
          exact (vcw_ofRat_lt_iff (-3) 0).mpr (by decide))
        (fun _ => by
          change CReal.ofRat 0 < cSqrt ((25 : CReal) - CReal.ofRat (-4) * CReal.ofRat (-4) -
            (0 : CReal) * (0 : CReal))
          rw [CReal.mul_zero, CReal.sub_zero, hSq9 _ (Or.inl rfl)]
          exact (vcw_ofRat_lt_iff 0 3).mpr (by decide))
    · intro p hIn
      obtain ⟨hReg, hzL, hzH⟩ := vcw_cell_region_elim (b := 4) (f := 2) (j := 2) (m := 1)
        (by decide) (by decide) rfl rfl rfl rfl hIn
      have h25 := vcw_base_disk25_fj (Or.inl ⟨rfl, rfl⟩) hReg
      have hxH := hReg.2.2.1.2 (by decide); change p.1 < CReal.ofRat (-3) at hxH
      have hxSq := vcw_sq_gt_of_lt_neg h3nn (by rw [← vcw_rat_neg3]; exact hxH)
      rw [vcw_rat_sq3] at hxSq
      have hL := hzL (by decide) (by decide); have hH := hzH (by decide)
      change -cSqrt ((25 : CReal) - p.1 * p.1 - p.2.1 * p.2.1) < p.2.2 at hL
      change p.2.2 < cSqrt ((25 : CReal) - p.1 * p.1 - p.2.1 * p.2.1) at hH
      have hzSq := vcw_sq_lt_of_abs hL hH; rw [cSqrt_mul_self h25.1] at hzSq
      have := CReal.sq_nonneg p.2.1; have := CReal.sq_nonneg p.2.2; grind
  · refine vcw_interior_shell_ok _ ?_ ?_
    · change vkCad3dCellRegion vcwXEv vcwYSec vcwZSec vkCad3dWitSph53Complex 42
        (vkCad3dRatPt3ToPt3 { xQ := 2 * 4, yQ := 2 * 0, zQ := 2 * 0, q := 2 })
      rw [vcw_ratPt_eq, hP4, hZ0]
      refine vcw_cell_region_intro (b := 20) (f := 6) (j := 2) (m := 1)
        (by decide) (by decide) rfl rfl rfl rfl rfl rfl
        ⟨rfl, rfl,
         ⟨fun _ _ => (vcw_ofRat_lt_iff 3 4).mpr (by decide),
          fun _ => (vcw_ofRat_lt_iff 4 5).mpr (by decide)⟩,
         fun _ _ => by
          change -cSqrt ((25 : CReal) - CReal.ofRat 4 * CReal.ofRat 4) < CReal.ofRat 0
          rw [hSq9 _ (Or.inr rfl), ← vcw_rat_neg3]
          exact (vcw_ofRat_lt_iff (-3) 0).mpr (by decide),
         fun _ => by
          change CReal.ofRat 0 < cSqrt ((25 : CReal) - CReal.ofRat 4 * CReal.ofRat 4)
          rw [hSq9 _ (Or.inr rfl)]; exact (vcw_ofRat_lt_iff 0 3).mpr (by decide)⟩
        (fun _ _ => by
          change -cSqrt ((25 : CReal) - CReal.ofRat 4 * CReal.ofRat 4 -
            (0 : CReal) * (0 : CReal)) < CReal.ofRat 0
          rw [CReal.mul_zero, CReal.sub_zero, hSq9 _ (Or.inr rfl), ← vcw_rat_neg3]
          exact (vcw_ofRat_lt_iff (-3) 0).mpr (by decide))
        (fun _ => by
          change CReal.ofRat 0 < cSqrt ((25 : CReal) - CReal.ofRat 4 * CReal.ofRat 4 -
            (0 : CReal) * (0 : CReal))
          rw [CReal.mul_zero, CReal.sub_zero, hSq9 _ (Or.inr rfl)]
          exact (vcw_ofRat_lt_iff 0 3).mpr (by decide))
    · intro p hIn
      obtain ⟨hReg, hzL, hzH⟩ := vcw_cell_region_elim (b := 20) (f := 6) (j := 2) (m := 1)
        (by decide) (by decide) rfl rfl rfl rfl hIn
      have h25 := vcw_base_disk25_fj (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩)))) hReg
      have hxL := hReg.2.2.1.1 (by decide) (by decide); change CReal.ofRat 3 < p.1 at hxL
      have hxSq := vcw_sq_gt_of_gt h3nn hxL; rw [vcw_rat_sq3] at hxSq
      have hL := hzL (by decide) (by decide); have hH := hzH (by decide)
      change -cSqrt ((25 : CReal) - p.1 * p.1 - p.2.1 * p.2.1) < p.2.2 at hL
      change p.2.2 < cSqrt ((25 : CReal) - p.1 * p.1 - p.2.1 * p.2.1) at hH
      have hzSq := vcw_sq_lt_of_abs hL hH; rw [cSqrt_mul_self h25.1] at hzSq
      have := CReal.sq_nonneg p.2.1; have := CReal.sq_nonneg p.2.2; grind

private theorem vcw_sph53_delin_interior_yz :
    ∀ c ∈ ([16, 22, 24, 26, 32] : List Nat),
      let cl := vkCad3dWitSph53Complex.cells3.getD c default
      let sm := vkCad3dWitSph53Complex.samples.getD cl.baseId default
      let p0 := vkCad3dRatPt3ToPt3 { xQ := sm.sxQ, yQ := sm.syQ, zQ := cl.zLo + cl.zHi, q := 2 }
      vkCad3dCellRegion vcwXEv vcwYSec vcwZSec vkCad3dWitSph53Complex c p0 ∧
      (∀ p : Pt3, vkCad3dCellRegion vcwXEv vcwYSec vcwZSec vkCad3dWitSph53Complex c p →
        (vkabSolidSet3 (vkCad3dWitSphereSolid 5) p ↔
          vkabSolidSet3 (vkCad3dWitSphereSolid 5) p0) ∧
        (vkabSolidSet3 (vkCad3dWitSphereSolid 3) p ↔
          vkabSolidSet3 (vkCad3dWitSphereSolid 3) p0)) ∧
      (∀ s ∈ (vkCad3dWitSphereSolid 5).surfs,
        ∀ p : Pt3, vkCad3dCellRegion vcwXEv vcwYSec vcwZSec vkCad3dWitSph53Complex c p →
          vkabSurfEvalReal s p ≠ (0 : CReal)) ∧
      (∀ s ∈ (vkCad3dWitSphereSolid 3).surfs,
        ∀ p : Pt3, vkCad3dCellRegion vcwXEv vcwYSec vcwZSec vkCad3dWitSph53Complex c p →
          vkabSurfEvalReal s p ≠ (0 : CReal)) := by
  have hSq3 : cSqrt ((9 : CReal)) = CReal.ofRat 3 :=
    vcw_cSqrt_rat_eq (a := 9) (r := 3) (by decide) (by grind)
  have hSq5 : cSqrt ((25 : CReal)) = CReal.ofRat 5 :=
    vcw_cSqrt_rat_eq (a := 25) (r := 5) (by decide) (by grind)
  have hSq9 : ∀ x : CReal, x = CReal.ofRat (-4) ∨ x = CReal.ofRat 4 →
      cSqrt ((25 : CReal) - x * x) = CReal.ofRat 3 := fun x hx => by
    have hEq : (25 : CReal) - x * x = (9 : CReal) := by
      rcases hx with rfl | rfl <;>
        (rw [← CReal.ofRat_mul]; change CReal.ofRat 25 - _ = CReal.ofRat 9
         rw [← CReal.ofRat_sub]; congr 1; grind)
    rw [hEq]; exact hSq3
  have hZ0 : (CReal.ofRat ((0 : Int) : Rat)) = (0 : CReal) := rfl
  have hN4 : CReal.ofRat ((-4 : Int) : Rat) = CReal.ofRat (-4) := by congr 1
  have hP4 : CReal.ofRat ((4 : Int) : Rat) = CReal.ofRat 4 := by congr 1
  have hBase44_0 : vkCad3dOpenBaseRegion vcwXEv vcwYSec 4 4 (0 : CReal) (0 : CReal) :=
    ⟨rfl, rfl,
     ⟨fun _ _ => (vcw_ofRat_lt_iff (-3) 0).mpr (by decide),
      fun _ => (vcw_ofRat_lt_iff 0 3).mpr (by decide)⟩,
     fun _ _ => by
      change -cSqrt ((9 : CReal) - (0 : CReal) * (0 : CReal)) < CReal.ofRat 0
      rw [CReal.mul_zero, CReal.sub_zero, hSq3, ← vcw_rat_neg3]
      exact (vcw_ofRat_lt_iff (-3) 0).mpr (by decide),
     fun _ => by
      change CReal.ofRat 0 < cSqrt ((9 : CReal) - (0 : CReal) * (0 : CReal))
      rw [CReal.mul_zero, CReal.sub_zero, hSq3]; exact (vcw_ofRat_lt_iff 0 3).mpr (by decide)⟩
  intro c hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl
  · refine vcw_interior_shell_ok _ ?_ ?_
    · change vkCad3dCellRegion vcwXEv vcwYSec vcwZSec vkCad3dWitSph53Complex 16
        (vkCad3dRatPt3ToPt3 { xQ := 2 * 0, yQ := 2 * (-4), zQ := 2 * 0, q := 2 })
      rw [vcw_ratPt_eq, hN4, hZ0]
      refine vcw_cell_region_intro (b := 10) (f := 4) (j := 2) (m := 1)
        (by decide) (by decide) rfl rfl rfl rfl rfl rfl
        ⟨rfl, rfl,
         ⟨fun _ _ => (vcw_ofRat_lt_iff (-3) 0).mpr (by decide),
          fun _ => (vcw_ofRat_lt_iff 0 3).mpr (by decide)⟩,
         fun _ _ => by
          change -cSqrt ((25 : CReal) - (0 : CReal) * (0 : CReal)) < CReal.ofRat (-4)
          rw [CReal.mul_zero, CReal.sub_zero, hSq5, ← vcw_rat_neg5]
          exact (vcw_ofRat_lt_iff (-5) (-4)).mpr (by decide),
         fun _ => by
          change CReal.ofRat (-4) < -cSqrt ((9 : CReal) - (0 : CReal) * (0 : CReal))
          rw [CReal.mul_zero, CReal.sub_zero, hSq3, ← vcw_rat_neg3]
          exact (vcw_ofRat_lt_iff (-4) (-3)).mpr (by decide)⟩
        (fun _ _ => by
          change -cSqrt ((25 : CReal) - (0 : CReal) * (0 : CReal) -
            CReal.ofRat (-4) * CReal.ofRat (-4)) < CReal.ofRat 0
          rw [CReal.mul_zero, CReal.sub_zero, hSq9 _ (Or.inl rfl), ← vcw_rat_neg3]
          exact (vcw_ofRat_lt_iff (-3) 0).mpr (by decide))
        (fun _ => by
          change CReal.ofRat 0 < cSqrt ((25 : CReal) - (0 : CReal) * (0 : CReal) -
            CReal.ofRat (-4) * CReal.ofRat (-4))
          rw [CReal.mul_zero, CReal.sub_zero, hSq9 _ (Or.inl rfl)]
          exact (vcw_ofRat_lt_iff 0 3).mpr (by decide))
    · intro p hIn
      obtain ⟨hReg, hzL, hzH⟩ := vcw_cell_region_elim (b := 10) (f := 4) (j := 2) (m := 1)
        (by decide) (by decide) rfl rfl rfl rfl hIn
      have h25 := vcw_base_disk25_fj (Or.inr (Or.inl ⟨rfl, rfl⟩)) hReg
      have h9 := vcw_xint4_sq9 hReg.2.2.1
      have hyH := hReg.2.2.2.2 (by decide)
      change p.2.1 < -cSqrt ((9 : CReal) - p.1 * p.1) at hyH
      have hySq := vcw_sq_gt_of_lt_neg (cSqrt_nonneg _) hyH; rw [cSqrt_mul_self h9.1] at hySq
      have hL := hzL (by decide) (by decide); have hH := hzH (by decide)
      change -cSqrt ((25 : CReal) - p.1 * p.1 - p.2.1 * p.2.1) < p.2.2 at hL
      change p.2.2 < cSqrt ((25 : CReal) - p.1 * p.1 - p.2.1 * p.2.1) at hH
      have hzSq := vcw_sq_lt_of_abs hL hH; rw [cSqrt_mul_self h25.1] at hzSq
      have := CReal.sq_nonneg p.2.2; grind
  · refine vcw_interior_shell_ok _ ?_ ?_
    · change vkCad3dCellRegion vcwXEv vcwYSec vcwZSec vkCad3dWitSph53Complex 22
        (vkCad3dRatPt3ToPt3 { xQ := 2 * 0, yQ := 2 * 0, zQ := 2 * (-4), q := 2 })
      rw [vcw_ratPt_eq, hN4, hZ0]
      refine vcw_cell_region_intro (b := 12) (f := 4) (j := 4) (m := 1)
        (by decide) (by decide) rfl rfl rfl rfl rfl rfl hBase44_0
        (fun _ _ => by
          change -cSqrt ((25 : CReal) - (0 : CReal) * (0 : CReal) -
            (0 : CReal) * (0 : CReal)) < CReal.ofRat (-4)
          rw [CReal.mul_zero, CReal.sub_zero, CReal.sub_zero, hSq5, ← vcw_rat_neg5]
          exact (vcw_ofRat_lt_iff (-5) (-4)).mpr (by decide))
        (fun _ => by
          change CReal.ofRat (-4) < -cSqrt ((9 : CReal) - (0 : CReal) * (0 : CReal) -
            (0 : CReal) * (0 : CReal))
          rw [CReal.mul_zero, CReal.sub_zero, CReal.sub_zero, hSq3, ← vcw_rat_neg3]
          exact (vcw_ofRat_lt_iff (-4) (-3)).mpr (by decide))
    · intro p hIn
      obtain ⟨hReg, hzL, hzH⟩ := vcw_cell_region_elim (b := 12) (f := 4) (j := 4) (m := 1)
        (by decide) (by decide) rfl rfl rfl rfl hIn
      have h25 := vcw_base_disk25_fj (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))) hReg
      have h9 := vcw_base44_disk9 hReg
      have hL := hzL (by decide) (by decide); have hH := hzH (by decide)
      change -cSqrt ((25 : CReal) - p.1 * p.1 - p.2.1 * p.2.1) < p.2.2 at hL
      change p.2.2 < -cSqrt ((9 : CReal) - p.1 * p.1 - p.2.1 * p.2.1) at hH
      have hzLo := vcw_sq_gt_of_lt_neg (cSqrt_nonneg _) hH; rw [cSqrt_mul_self h9.1] at hzLo
      have hR25 := vcw_cSqrt_pos h25; have hR9 := vcw_cSqrt_pos h9
      have hzHi := vcw_sq_lt_of_abs hL
        (by grind : p.2.2 < cSqrt ((25 : CReal) - p.1 * p.1 - p.2.1 * p.2.1))
      rw [cSqrt_mul_self h25.1] at hzHi; grind
  · refine vcw_interior_core_ok _ ?_ ?_
    · change vkCad3dCellRegion vcwXEv vcwYSec vcwZSec vkCad3dWitSph53Complex 24
        (vkCad3dRatPt3ToPt3 { xQ := 2 * 0, yQ := 2 * 0, zQ := 2 * 0, q := 2 })
      rw [vcw_ratPt_eq, hZ0]
      refine vcw_cell_region_intro (b := 12) (f := 4) (j := 4) (m := 2)
        (by decide) (by decide) rfl rfl rfl rfl rfl rfl hBase44_0
        (fun _ _ => by
          change -cSqrt ((9 : CReal) - (0 : CReal) * (0 : CReal) -
            (0 : CReal) * (0 : CReal)) < CReal.ofRat 0
          rw [CReal.mul_zero, CReal.sub_zero, CReal.sub_zero, hSq3, ← vcw_rat_neg3]
          exact (vcw_ofRat_lt_iff (-3) 0).mpr (by decide))
        (fun _ => by
          change CReal.ofRat 0 < cSqrt ((9 : CReal) - (0 : CReal) * (0 : CReal) -
            (0 : CReal) * (0 : CReal))
          rw [CReal.mul_zero, CReal.sub_zero, CReal.sub_zero, hSq3]
          exact (vcw_ofRat_lt_iff 0 3).mpr (by decide))
    · intro p hIn
      obtain ⟨hReg, hzL, hzH⟩ := vcw_cell_region_elim (b := 12) (f := 4) (j := 4) (m := 2)
        (by decide) (by decide) rfl rfl rfl rfl hIn
      have h9 := vcw_base44_disk9 hReg
      have hL := hzL (by decide) (by decide); have hH := hzH (by decide)
      change -cSqrt ((9 : CReal) - p.1 * p.1 - p.2.1 * p.2.1) < p.2.2 at hL
      change p.2.2 < cSqrt ((9 : CReal) - p.1 * p.1 - p.2.1 * p.2.1) at hH
      have hzSq := vcw_sq_lt_of_abs hL hH; rw [cSqrt_mul_self h9.1] at hzSq; grind
  · refine vcw_interior_shell_ok _ ?_ ?_
    · change vkCad3dCellRegion vcwXEv vcwYSec vcwZSec vkCad3dWitSph53Complex 26
        (vkCad3dRatPt3ToPt3 { xQ := 2 * 0, yQ := 2 * 0, zQ := 2 * 4, q := 2 })
      rw [vcw_ratPt_eq, hP4, hZ0]
      refine vcw_cell_region_intro (b := 12) (f := 4) (j := 4) (m := 3)
        (by decide) (by decide) rfl rfl rfl rfl rfl rfl hBase44_0
        (fun _ _ => by
          change cSqrt ((9 : CReal) - (0 : CReal) * (0 : CReal) -
            (0 : CReal) * (0 : CReal)) < CReal.ofRat 4
          rw [CReal.mul_zero, CReal.sub_zero, CReal.sub_zero, hSq3]
          exact (vcw_ofRat_lt_iff 3 4).mpr (by decide))
        (fun _ => by
          change CReal.ofRat 4 < cSqrt ((25 : CReal) - (0 : CReal) * (0 : CReal) -
            (0 : CReal) * (0 : CReal))
          rw [CReal.mul_zero, CReal.sub_zero, CReal.sub_zero, hSq5]
          exact (vcw_ofRat_lt_iff 4 5).mpr (by decide))
    · intro p hIn
      obtain ⟨hReg, hzL, hzH⟩ := vcw_cell_region_elim (b := 12) (f := 4) (j := 4) (m := 3)
        (by decide) (by decide) rfl rfl rfl rfl hIn
      have h25 := vcw_base_disk25_fj (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))) hReg
      have h9 := vcw_base44_disk9 hReg
      have hL := hzL (by decide) (by decide); have hH := hzH (by decide)
      change cSqrt ((9 : CReal) - p.1 * p.1 - p.2.1 * p.2.1) < p.2.2 at hL
      change p.2.2 < cSqrt ((25 : CReal) - p.1 * p.1 - p.2.1 * p.2.1) at hH
      have hzLo := vcw_sq_gt_of_gt (cSqrt_nonneg _) hL; rw [cSqrt_mul_self h9.1] at hzLo
      have hR25 := vcw_cSqrt_pos h25; have hR9 := vcw_cSqrt_pos h9
      have hzHi := vcw_sq_lt_of_abs
        (by grind : -cSqrt ((25 : CReal) - p.1 * p.1 - p.2.1 * p.2.1) < p.2.2) hH
      rw [cSqrt_mul_self h25.1] at hzHi; grind
  · refine vcw_interior_shell_ok _ ?_ ?_
    · change vkCad3dCellRegion vcwXEv vcwYSec vcwZSec vkCad3dWitSph53Complex 32
        (vkCad3dRatPt3ToPt3 { xQ := 2 * 0, yQ := 2 * 4, zQ := 2 * 0, q := 2 })
      rw [vcw_ratPt_eq, hP4, hZ0]
      refine vcw_cell_region_intro (b := 14) (f := 4) (j := 6) (m := 1)
        (by decide) (by decide) rfl rfl rfl rfl rfl rfl
        ⟨rfl, rfl,
         ⟨fun _ _ => (vcw_ofRat_lt_iff (-3) 0).mpr (by decide),
          fun _ => (vcw_ofRat_lt_iff 0 3).mpr (by decide)⟩,
         fun _ _ => by
          change cSqrt ((9 : CReal) - (0 : CReal) * (0 : CReal)) < CReal.ofRat 4
          rw [CReal.mul_zero, CReal.sub_zero, hSq3]; exact (vcw_ofRat_lt_iff 3 4).mpr (by decide),
         fun _ => by
          change CReal.ofRat 4 < cSqrt ((25 : CReal) - (0 : CReal) * (0 : CReal))
          rw [CReal.mul_zero, CReal.sub_zero, hSq5]; exact (vcw_ofRat_lt_iff 4 5).mpr (by decide)⟩
        (fun _ _ => by
          change -cSqrt ((25 : CReal) - (0 : CReal) * (0 : CReal) -
            CReal.ofRat 4 * CReal.ofRat 4) < CReal.ofRat 0
          rw [CReal.mul_zero, CReal.sub_zero, hSq9 _ (Or.inr rfl), ← vcw_rat_neg3]
          exact (vcw_ofRat_lt_iff (-3) 0).mpr (by decide))
        (fun _ => by
          change CReal.ofRat 0 < cSqrt ((25 : CReal) - (0 : CReal) * (0 : CReal) -
            CReal.ofRat 4 * CReal.ofRat 4)
          rw [CReal.mul_zero, CReal.sub_zero, hSq9 _ (Or.inr rfl)]
          exact (vcw_ofRat_lt_iff 0 3).mpr (by decide))
    · intro p hIn
      obtain ⟨hReg, hzL, hzH⟩ := vcw_cell_region_elim (b := 14) (f := 4) (j := 6) (m := 1)
        (by decide) (by decide) rfl rfl rfl rfl hIn
      have h25 := vcw_base_disk25_fj (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))) hReg
      have h9 := vcw_xint4_sq9 hReg.2.2.1
      have hyL := hReg.2.2.2.1 (by decide) (by decide)
      change cSqrt ((9 : CReal) - p.1 * p.1) < p.2.1 at hyL
      have hySq := vcw_sq_gt_of_gt (cSqrt_nonneg _) hyL; rw [cSqrt_mul_self h9.1] at hySq
      have hL := hzL (by decide) (by decide); have hH := hzH (by decide)
      change -cSqrt ((25 : CReal) - p.1 * p.1 - p.2.1 * p.2.1) < p.2.2 at hL
      change p.2.2 < cSqrt ((25 : CReal) - p.1 * p.1 - p.2.1 * p.2.1) at hH
      have hzSq := vcw_sq_lt_of_abs hL hH; rw [cSqrt_mul_self h25.1] at hzSq
      have := CReal.sq_nonneg p.2.2; grind

private def vcwIsOpenBool (c : Nat) : Bool :=
  match vkCad3dWitSph53Complex.cells3[c]? with
  | some cl =>
      (vkCad3dWitSph53Complex.base.getD cl.baseId default).dim2 == 2 && cl.isSection == 0
  | none => false

private theorem vcw_not_open_of_false {c : Nat} (hf : vcwIsOpenBool c = false) :
    ¬ atotalIsOpen3DCell vkCad3dWitSph53Complex.base vkCad3dWitSph53Complex.cells3 c := by
  rintro ⟨hc, hb, hDim, hSec⟩
  unfold vcwIsOpenBool at hf
  rw [List.getElem?_eq_getElem hc] at hf
  dsimp only at hf
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hb] at hf
  simp only [Option.getD_some, hDim, hSec, beq_self_eq_true, Bool.and_self] at hf
  cases hf

private theorem vcw_not_mid {c : Nat} (hc : c < vkCad3dWitSph53Complex.cells3.length)
    (h : ¬ (0 < (vkCad3dWitSph53Complex.cells3.getD c default).stackPos ∧
      (vkCad3dWitSph53Complex.cells3.getD c default).stackPos + 1 <
        (vkCad3dWitSph53Complex.base.getD
          (vkCad3dWitSph53Complex.cells3.getD c default).baseId default).stackLen)) :
    ¬ (0 < (vkCad3dWitSph53Complex.cells3[c]'hc).stackPos ∧
      (vkCad3dWitSph53Complex.cells3[c]'hc).stackPos + 1 <
        (vkCad3dWitSph53Complex.base.getD
          (vkCad3dWitSph53Complex.cells3[c]'hc).baseId default).stackLen) := by
  have hEq : vkCad3dWitSph53Complex.cells3.getD c default =
      vkCad3dWitSph53Complex.cells3[c]'hc := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hc]; rfl
  rwa [hEq] at h

private theorem vcw_not_unb {c : Nat} (hc : c < vkCad3dWitSph53Complex.cells3.length)
    (h : ¬ ((vkCad3dWitSph53Complex.cells3.getD c default).stackPos = 0 ∨
      (vkCad3dWitSph53Complex.cells3.getD c default).stackPos + 1 =
        (vkCad3dWitSph53Complex.base.getD
          (vkCad3dWitSph53Complex.cells3.getD c default).baseId default).stackLen)) :
    ¬ ((vkCad3dWitSph53Complex.cells3[c]'hc).stackPos = 0 ∨
      (vkCad3dWitSph53Complex.cells3[c]'hc).stackPos + 1 =
        (vkCad3dWitSph53Complex.base.getD
          (vkCad3dWitSph53Complex.cells3[c]'hc).baseId default).stackLen) := by
  have hEq : vkCad3dWitSph53Complex.cells3.getD c default =
      vkCad3dWitSph53Complex.cells3[c]'hc := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hc]; rfl
  rwa [hEq] at h

private theorem vcw_sph53_delineable :
    VkCad3dDelineable (vkCad3dWitSphereSolid 5) (vkCad3dWitSphereSolid 3)
      vkCad3dWitSph53Complex
      (vkCad3dCellRegion vcwXEv vcwYSec vcwZSec vkCad3dWitSph53Complex) := by
  have h5nn : (0 : CReal) ≤ CReal.ofRat 5 := (CReal.ofRat_le_iff 0 5).mpr (by decide)
  intro c hc hOp
  match c with
  | 1 | 3 | 5 | 7 | 9 | 11 | 13 | 15 | 17 | 19 | 21 | 23 | 25 | 27 | 29
  | 31 | 33 | 35 | 37 | 39 | 41 | 43 | 45 | 47 =>
    exact absurd hOp (vcw_not_open_of_false (by decide))
  | 0 =>
    refine ⟨fun _ p hIn => vcw_out_both ?_, fun h => absurd h (vcw_not_mid hc (by decide))⟩
    obtain ⟨⟨_, _, hx, _, _⟩, _, _⟩ := vcw_cell_region_elim (b := 0) (f := 0) (j := 0) (m := 0)
      (by decide) (by decide) rfl rfl rfl rfl hIn
    have hH := hx.2 (by decide); change p.1 < CReal.ofRat (-5) at hH
    have hSq := vcw_sq_gt_of_lt_neg h5nn (by rw [← vcw_rat_neg5]; exact hH)
    have := CReal.sq_nonneg p.2.1; have := CReal.sq_nonneg p.2.2; rw [vcw_rat_sq5] at hSq; grind
  | 48 =>
    refine ⟨fun _ p hIn => vcw_out_both ?_, fun h => absurd h (vcw_not_mid hc (by decide))⟩
    obtain ⟨⟨_, _, hx, _, _⟩, _, _⟩ := vcw_cell_region_elim (b := 24) (f := 8) (j := 0) (m := 0)
      (by decide) (by decide) rfl rfl rfl rfl hIn
    have hL := hx.1 (by decide) (by decide); change CReal.ofRat 5 < p.1 at hL
    have hSq := vcw_sq_gt_of_gt h5nn hL
    have := CReal.sq_nonneg p.2.1; have := CReal.sq_nonneg p.2.2; rw [vcw_rat_sq5] at hSq; grind
  | 2 => exact ⟨fun _ _ h => vcw_unb_y_out (b := 2) (f := 2) (j := 0) (m := 0)
    (by decide) (by decide) rfl rfl rfl rfl (Or.inl ⟨rfl, rfl⟩) h,
    fun h => absurd h (vcw_not_mid hc (by decide))⟩
  | 10 => exact ⟨fun _ _ h => vcw_unb_y_out (b := 6) (f := 2) (j := 4) (m := 0)
    (by decide) (by decide) rfl rfl rfl rfl (Or.inr (Or.inl ⟨rfl, rfl⟩)) h,
    fun h => absurd h (vcw_not_mid hc (by decide))⟩
  | 12 => exact ⟨fun _ _ h => vcw_unb_y_out (b := 8) (f := 4) (j := 0) (m := 0)
    (by decide) (by decide) rfl rfl rfl rfl (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))) h,
    fun h => absurd h (vcw_not_mid hc (by decide))⟩
  | 36 => exact ⟨fun _ _ h => vcw_unb_y_out (b := 16) (f := 4) (j := 8) (m := 0)
    (by decide) (by decide) rfl rfl rfl rfl (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))) h,
    fun h => absurd h (vcw_not_mid hc (by decide))⟩
  | 38 => exact ⟨fun _ _ h => vcw_unb_y_out (b := 18) (f := 6) (j := 0) (m := 0)
    (by decide) (by decide) rfl rfl rfl rfl
    (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))))) h,
    fun h => absurd h (vcw_not_mid hc (by decide))⟩
  | 46 => exact ⟨fun _ _ h => vcw_unb_y_out (b := 22) (f := 6) (j := 4) (m := 0)
    (by decide) (by decide) rfl rfl rfl rfl
    (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))))) h,
    fun h => absurd h (vcw_not_mid hc (by decide))⟩
  | 4 => exact ⟨fun _ _ h => vcw_unb_z_out (b := 4) (f := 2) (j := 2) (m := 0)
    (by decide) (by decide) rfl rfl rfl rfl (Or.inl ⟨rfl, rfl⟩) (Or.inl ⟨rfl, Or.inl rfl⟩) h,
    fun h => absurd h (vcw_not_mid hc (by decide))⟩
  | 8 => exact ⟨fun _ _ h => vcw_unb_z_out (b := 4) (f := 2) (j := 2) (m := 2)
    (by decide) (by decide) rfl rfl rfl rfl
    (Or.inl ⟨rfl, rfl⟩) (Or.inr (Or.inl ⟨rfl, Or.inl rfl⟩)) h,
    fun h => absurd h (vcw_not_mid hc (by decide))⟩
  | 14 => exact ⟨fun _ _ h => vcw_unb_z_out (b := 10) (f := 4) (j := 2) (m := 0)
    (by decide) (by decide) rfl rfl rfl rfl (Or.inr (Or.inl ⟨rfl, rfl⟩))
    (Or.inl ⟨rfl, Or.inr (Or.inl rfl)⟩) h,
    fun h => absurd h (vcw_not_mid hc (by decide))⟩
  | 18 => exact ⟨fun _ _ h => vcw_unb_z_out (b := 10) (f := 4) (j := 2) (m := 2)
    (by decide) (by decide) rfl rfl rfl rfl (Or.inr (Or.inl ⟨rfl, rfl⟩))
    (Or.inr (Or.inl ⟨rfl, Or.inr (Or.inl rfl)⟩)) h,
    fun h => absurd h (vcw_not_mid hc (by decide))⟩
  | 20 => exact ⟨fun _ _ h => vcw_unb_z_out (b := 12) (f := 4) (j := 4) (m := 0)
    (by decide) (by decide) rfl rfl rfl rfl (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))
    (Or.inl ⟨rfl, Or.inr (Or.inr (Or.inl rfl))⟩) h,
    fun h => absurd h (vcw_not_mid hc (by decide))⟩
  | 28 => exact ⟨fun _ _ h => vcw_unb_z_out (b := 12) (f := 4) (j := 4) (m := 4)
    (by decide) (by decide) rfl rfl rfl rfl (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))
    (Or.inr (Or.inr ⟨rfl, rfl⟩)) h,
    fun h => absurd h (vcw_not_mid hc (by decide))⟩
  | 30 => exact ⟨fun _ _ h => vcw_unb_z_out (b := 14) (f := 4) (j := 6) (m := 0)
    (by decide) (by decide) rfl rfl rfl rfl (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))))
    (Or.inl ⟨rfl, Or.inr (Or.inr (Or.inr (Or.inl rfl)))⟩) h,
    fun h => absurd h (vcw_not_mid hc (by decide))⟩
  | 34 => exact ⟨fun _ _ h => vcw_unb_z_out (b := 14) (f := 4) (j := 6) (m := 2)
    (by decide) (by decide) rfl rfl rfl rfl (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))))
    (Or.inr (Or.inl ⟨rfl, Or.inr (Or.inr (Or.inl rfl))⟩)) h,
    fun h => absurd h (vcw_not_mid hc (by decide))⟩
  | 40 => exact ⟨fun _ _ h => vcw_unb_z_out (b := 20) (f := 6) (j := 2) (m := 0)
    (by decide) (by decide) rfl rfl rfl rfl (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))))
    (Or.inl ⟨rfl, Or.inr (Or.inr (Or.inr (Or.inr rfl)))⟩) h,
    fun h => absurd h (vcw_not_mid hc (by decide))⟩
  | 44 => exact ⟨fun _ _ h => vcw_unb_z_out (b := 20) (f := 6) (j := 2) (m := 2)
    (by decide) (by decide) rfl rfl rfl rfl (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))))
    (Or.inr (Or.inl ⟨rfl, Or.inr (Or.inr (Or.inr rfl))⟩)) h,
    fun h => absurd h (vcw_not_mid hc (by decide))⟩
  | 6 => exact ⟨fun h => absurd h (vcw_not_unb hc (by decide)),
    fun _ => vcw_sph53_delin_interior_x 6 (by decide)⟩
  | 42 => exact ⟨fun h => absurd h (vcw_not_unb hc (by decide)),
    fun _ => vcw_sph53_delin_interior_x 42 (by decide)⟩
  | 16 => exact ⟨fun h => absurd h (vcw_not_unb hc (by decide)),
    fun _ => vcw_sph53_delin_interior_yz 16 (by decide)⟩
  | 22 => exact ⟨fun h => absurd h (vcw_not_unb hc (by decide)),
    fun _ => vcw_sph53_delin_interior_yz 22 (by decide)⟩
  | 24 => exact ⟨fun h => absurd h (vcw_not_unb hc (by decide)),
    fun _ => vcw_sph53_delin_interior_yz 24 (by decide)⟩
  | 26 => exact ⟨fun h => absurd h (vcw_not_unb hc (by decide)),
    fun _ => vcw_sph53_delin_interior_yz 26 (by decide)⟩
  | 32 => exact ⟨fun h => absurd h (vcw_not_unb hc (by decide)),
    fun _ => vcw_sph53_delin_interior_yz 32 (by decide)⟩
  | _ + 49 =>
    exfalso; have hLen : vkCad3dWitSph53Complex.cells3.length = 49 := rfl; omega

/-! ## 4. Concrete Curved-Surface Non-Vacuous Totality Witness Theorems (`#assert_std3`) -/

private theorem vcw_sph53_fibers_valid : VkCad3dFibersValid vkCad3dWitSph53Fibers := by
  refine ⟨by decide, by decide, by decide, by decide, fun f hf => ?_⟩
  have hLen : vkCad3dWitSph53Fibers.length = 9 := rfl
  rcases f with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ <;> try omega
  · refine ⟨by decide +revert, by decide +revert, rfl, fun hp => by omega, by decide +revert,
      fun k hk => ?_⟩
    simp only [vkCad3dWitSph53Fibers, List.getElem_cons_zero, List.length_nil] at hk; omega
  · refine ⟨by decide +revert, by decide +revert, rfl, fun _ => by decide +revert,
      by decide +revert, fun k hk => ?_⟩
    simp only [vkCad3dWitSph53Fibers, List.getElem_cons_succ, List.getElem_cons_zero,
      List.length_nil] at hk; omega
  · refine ⟨by decide +revert, by decide +revert, rfl, fun _ => by decide +revert,
      by decide +revert, fun k hk => ?_⟩
    rcases k with _ | _ | _
    · exact ⟨⟨by decide +revert, by decide +revert⟩, fun hp => by omega⟩
    · exact ⟨⟨by decide +revert, by decide +revert⟩, fun _ => by decide +revert⟩
    · simp only [vkCad3dWitSph53Fibers, List.getElem_cons_succ, List.getElem_cons_zero,
        List.length_cons, List.length_nil] at hk; omega
  · refine ⟨by decide +revert, by decide +revert, rfl, fun _ => by decide +revert,
      by decide +revert, fun k hk => ?_⟩
    simp only [vkCad3dWitSph53Fibers, List.getElem_cons_succ, List.getElem_cons_zero,
      List.length_nil] at hk; omega
  · refine ⟨by decide +revert, by decide +revert, rfl, fun _ => by decide +revert,
      by decide +revert, fun k hk => ?_⟩
    rcases k with _ | _ | _ | _ | _
    · exact ⟨⟨by decide +revert, by decide +revert⟩, fun hp => by omega⟩
    · exact ⟨⟨by decide +revert, by decide +revert⟩, fun _ => by decide +revert⟩
    · exact ⟨⟨by decide +revert, by decide +revert⟩, fun _ => by decide +revert⟩
    · exact ⟨⟨by decide +revert, by decide +revert⟩, fun _ => by decide +revert⟩
    · simp only [vkCad3dWitSph53Fibers, List.getElem_cons_succ, List.getElem_cons_zero,
        List.length_cons, List.length_nil] at hk; omega
  · refine ⟨by decide +revert, by decide +revert, rfl, fun _ => by decide +revert,
      by decide +revert, fun k hk => ?_⟩
    simp only [vkCad3dWitSph53Fibers, List.getElem_cons_succ, List.getElem_cons_zero,
      List.length_nil] at hk; omega
  · refine ⟨by decide +revert, by decide +revert, rfl, fun _ => by decide +revert,
      by decide +revert, fun k hk => ?_⟩
    rcases k with _ | _ | _
    · exact ⟨⟨by decide +revert, by decide +revert⟩, fun hp => by omega⟩
    · exact ⟨⟨by decide +revert, by decide +revert⟩, fun _ => by decide +revert⟩
    · simp only [vkCad3dWitSph53Fibers, List.getElem_cons_succ, List.getElem_cons_zero,
        List.length_cons, List.length_nil] at hk; omega
  · refine ⟨by decide +revert, by decide +revert, rfl, fun _ => by decide +revert,
      by decide +revert, fun k hk => ?_⟩
    simp only [vkCad3dWitSph53Fibers, List.getElem_cons_succ, List.getElem_cons_zero,
      List.length_nil] at hk; omega
  · refine ⟨by decide +revert, by decide +revert, rfl, fun _ => by decide +revert,
      by decide +revert, fun k hk => ?_⟩
    simp only [vkCad3dWitSph53Fibers, List.getElem_cons_succ, List.getElem_cons_zero,
      List.length_nil] at hk; omega

private theorem vcw_zstack_valid_of_getD {zs : VkCad3dZStackInModel}
    (h : zs.roots = [] ∨
      zs.roots = [{ zVal := -3, surfId := 0 }, { zVal := 3, surfId := 0 }] ∨
      zs.roots = [{ zVal := -5, surfId := 0 }, { zVal := -3, surfId := 0 },
                  { zVal := 3, surfId := 0 }, { zVal := 5, surfId := 0 }]) :
    VkCad3dZStackValid zs := by
  rcases zs with ⟨rs⟩; dsimp only at h
  unfold VkCad3dZStackValid
  rcases h with rfl | rfl | rfl
  · exact ⟨by decide, fun i hi => by simp only [List.length_nil] at hi; omega⟩
  · refine ⟨by decide +revert, fun i hi => ?_⟩
    rcases i with _ | _ | _
    · exact ⟨⟨by decide +revert, by decide +revert⟩, by decide +revert, fun hp => by omega⟩
    · exact ⟨⟨by decide +revert, by decide +revert⟩, by decide +revert, fun _ => by decide +revert⟩
    · simp only [List.length_cons, List.length_nil] at hi; omega
  · refine ⟨by decide +revert, fun i hi => ?_⟩
    rcases i with _ | _ | _ | _ | _
    · exact ⟨⟨by decide +revert, by decide +revert⟩, by decide +revert, fun hp => by omega⟩
    · exact ⟨⟨by decide +revert, by decide +revert⟩, by decide +revert, fun _ => by decide +revert⟩
    · exact ⟨⟨by decide +revert, by decide +revert⟩, by decide +revert, fun _ => by decide +revert⟩
    · exact ⟨⟨by decide +revert, by decide +revert⟩, by decide +revert, fun _ => by decide +revert⟩
    · simp only [List.length_cons, List.length_nil] at hi; omega

private theorem vcw_sph53_zstacks_valid :
    ∀ (b : Nat) (hb : b < vkCad3dWitSph53ZStacks.length),
      VkCad3dZStackValid (vkCad3dWitSph53ZStacks[b]'hb) := by
  intro b hb
  have hMem : vkCad3dWitSph53ZStacks[b]'hb ∈ vkCad3dWitSph53ZStacks := List.getElem_mem hb
  have hAll : ∀ zs ∈ vkCad3dWitSph53ZStacks,
      zs.roots = [] ∨
      zs.roots = [{ zVal := -3, surfId := 0 }, { zVal := 3, surfId := 0 }] ∨
      zs.roots = [{ zVal := -5, surfId := 0 }, { zVal := -3, surfId := 0 },
                  { zVal := 3, surfId := 0 }, { zVal := 5, surfId := 0 }] := by decide
  exact vcw_zstack_valid_of_getD (hAll _ hMem)

private theorem vcw_sphere_solid_valid (r : Int) (hr1 : 0 < r) (hr2 : r ≤ 16384) :
    VkCad3dSolidDescValid (vkCad3dWitSphereSolid r) := by
  refine ⟨by simp [vkCad3dWitSphereSolid], by simp [vkCad3dWitSphereSolid, vkabMaxCount],
    by simp [vkCad3dWitSphereSolid], by simp [vkCad3dWitSphereSolid, vkabMaxNodes], fun i hi => ?_⟩
  rcases i with _ | _
  · refine ⟨?_, ?_⟩
    · simp only [VkCad3dCsgNodeValid, vkCad3dWitSphereSolid, vkabCsgLeaf,
        List.getElem_cons_zero, List.length_cons, List.length_nil, ↓reduceIte]
      exact ⟨by omega, by omega, by omega, fun h => by cases h⟩
    · intro _
      change VkabSurfValid (vkCad3dWitSphereSurf r)
      unfold VkabSurfValid vkCad3dWitSphereSurf vkabSurfSphere vkabSurfCylinder vkabSurfCone
        vkabSurfTorus vkabInCoord vkabInFrame vkabCoordBound vkabFrameScaleMax vkabFrameScaleMaxI
      dsimp only
      refine ⟨by omega, by omega, by omega, by omega, ⟨by omega, by omega⟩,
        ⟨by omega, by omega⟩, ⟨by omega, by omega⟩, ⟨by omega, by omega⟩,
        ⟨by omega, by omega⟩, ⟨by omega, by omega⟩, ⟨by omega, by omega⟩,
        ⟨by omega, by omega⟩, ⟨by omega, by omega⟩, ⟨by omega, by omega⟩,
        ⟨by omega, by omega⟩, ⟨by omega, by omega⟩, ⟨by omega, by omega⟩,
        ⟨by omega, by omega⟩, by omega, by omega, by omega, by omega, by omega,
        by omega, by omega, fun _ => hr1, fun h => by omega, fun h => by omega⟩
  · simp only [vkCad3dWitSphereSolid, List.length_cons, List.length_nil] at hi; omega

/-- **Concrete Non-Vacuous Curved-Surface Witness Theorem**:
Directly instantiates `vkCad3d_constructive_cad3d_totality_set3` on two genuinely curved 3D
spheres (`Sphere(0,0,0, R=5)` and `Sphere(0,0,0, R=3)`) for EVERY Boolean operation `op ≤ 2`
(`UNION`, `INTER`, and `DIFF`), kernel-proving that ALL hypotheses of the conditional totality
refinement are jointly satisfiable on curved 3D geometry (`<= std3`, `0 sorry`)! -/
public theorem vkCad3d_concentric_spheres_totality_set3 {op : Nat} (hop : op ≤ 2) :
    AtotalCadWf vkCad3dWitSph53Complex.base vkCad3dWitSph53Complex.cells3
      vkCad3dWitSph53Complex.adjs ∧
    AtotalCad3DSemantic vkCad3dWitSph53Complex.base vkCad3dWitSph53Complex.cells3
      (vkabSolidSet3 (vkCad3dWitSphereSolid 5)) (vkabSolidSet3 (vkCad3dWitSphereSolid 3))
      (vkCad3dSkeletonK vkCad3dWitSph53Geom.xEv vkCad3dWitSph53Geom.ySec
        vkCad3dWitSph53Geom.zSec vkCad3dWitSph53Complex)
      (vkCad3dCellRegion vkCad3dWitSph53Geom.xEv vkCad3dWitSph53Geom.ySec
        vkCad3dWitSph53Geom.zSec vkCad3dWitSph53Complex) ∧
    ∃ res : AtotalPipelineResult,
      vkCad3dRunBoolean (vkCad3dWitSphereSolid 5) (vkCad3dWitSphereSolid 3)
        vkCad3dWitSph53Fibers vkCad3dWitSph53ZStacks [] [] [] [] op = some res ∧
      SetEq3
        (atotalKeptSolidSet3 vkCad3dWitSph53Complex.base res.cells3
          (vkCad3dCellRegion vkCad3dWitSph53Geom.xEv vkCad3dWitSph53Geom.ySec
            vkCad3dWitSph53Geom.zSec vkCad3dWitSph53Complex))
        (RegOp (atotalOpOfNat op)
          (vkabSolidSet3 (vkCad3dWitSphereSolid 5))
          (vkabSolidSet3 (vkCad3dWitSphereSolid 3))) ∧
      (∀ fluxFn : Nat → CReal,
        atotalTotalCellsFlux res.cells3 fluxFn vkCad3dWitSph53Complex.sheets =
          atotalTotalBoundaryFlux fluxFn res.bndFaces) := by
  have hBuild : vkCad3dBuildComplex (vkCad3dWitSphereSolid 5) (vkCad3dWitSphereSolid 3)
      vkCad3dWitSph53Fibers vkCad3dWitSph53ZStacks [] [] = some vkCad3dWitSph53Complex := by
    decide
  have hRegLen : (atotalRegularizeBool3D vkCad3dWitSph53Complex.base
      vkCad3dWitSph53Complex.cells3 vkCad3dWitSph53Complex.adjs op).length =
      vkCad3dWitSph53Complex.cells3.length := by
    have h1 : ∀ (cs : List AtotalCadCell3Model) (adjs : List AtotalCadAdjModel),
        (atotalPropagateClosure cs adjs).length = cs.length := by
      intro cs adjs; induction adjs generalizing cs with
      | nil => rfl
      | cons ad rest ih =>
        unfold atotalPropagateClosure at ih ⊢
        simp only [List.foldl_cons]; rw [ih]; unfold atotalPropAdjStep; split <;> simp
    unfold atotalRegularizeBool3D atotalClassifyOpenCells
    rw [h1, List.length_map]
  have hMain := vkCad3d_constructive_cad3d_totality_set3
    (solA := vkCad3dWitSphereSolid 5) (solB := vkCad3dWitSphereSolid 3)
    (fibers := vkCad3dWitSph53Fibers) (zStacks := vkCad3dWitSph53ZStacks)
    (exAdjs := []) (exSheets := []) (branches := []) (sectors := [])
    (verts := []) (incids := []) (cx := vkCad3dWitSph53Complex)
    (op := op) (capFaces := 12) (capTwins := 0)
    hop vcw_sph53_fibers_valid (by decide) vcw_sph53_zstacks_valid
    (vcw_sphere_solid_valid 5 (by decide) (by decide))
    (vcw_sphere_solid_valid 3 (by decide) (by decide))
    hBuild (by decide) (by decide) (by decide)
    ⟨by decide, fun a ha => by simp at ha⟩
    ⟨by decide, fun s hs => by simp at hs⟩
    vkCad3dWitSph53Geom vcw_sph53_delineable
    ⟨by decide, by decide, by decide, fun b hb => by simp at hb, rfl⟩
    (fun i hi => by simp at hi)
    (fun b hb => by simp at hb)
    (fun s' hs' => by
      simp only [atotalSortAllBranchesAux, Option.some.injEq] at hs'; subst hs'
      refine ⟨?_, ?_, by decide, by decide, fun b hb => by simp at hb, rfl⟩
      · rw [hRegLen]; decide
      · rw [hRegLen]; decide)
    ⟨by rw [hRegLen]; decide, by rw [hRegLen]; decide, by decide, by decide,
     by decide, by decide, fun v hv => by simp at hv, rfl⟩
    ⟨by decide, by decide⟩ ⟨by decide, by decide⟩
  obtain ⟨hWf, hSem, _, res, hRun, hSetEq, hFlux, _, _⟩ := hMain
  exact ⟨hWf, hSem, res, hRun, hSetEq, hFlux⟩

private theorem vcw_prop_keep3d (cs : List AtotalCadCell3Model) (adjs : List AtotalCadAdjModel) :
    ∀ k, ((atotalPropagateClosure cs adjs).getD k default).keep3d = (cs.getD k default).keep3d := by
  induction adjs generalizing cs with
  | nil => intro k; rfl
  | cons ad rest ih =>
    intro k; unfold atotalPropagateClosure at ih ⊢; simp only [List.foldl_cons]; rw [ih]
    unfold atotalPropAdjStep; split
    · by_cases hEq : k = ad.lowCell
      · subst hEq
        by_cases hLt : ad.lowCell < cs.length
        · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp; exact hLt),
            Option.getD_some, List.getElem_set_self, List.getD_eq_getElem?_getD,
            List.getElem?_eq_getElem hLt, Option.getD_some]
        · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by simp; omega),
            List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]
      · rw [List.getD_eq_getElem?_getD, List.getElem?_set_ne (Ne.symm hEq),
          ← List.getD_eq_getElem?_getD]
    · rfl

private theorem vcw_classify_keep3d (base : List AtotalBaseCell2DModel)
    (cells : List AtotalCadCell3Model) (op k : Nat) (hk : k < cells.length) :
    ((atotalClassifyOpenCells base cells op).getD k default).keep3d =
      (atotalClassifyCell base op (cells.getD k default)).keep3d := by
  unfold atotalClassifyOpenCells
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp; exact hk),
    Option.getD_some, List.getElem_map, List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem hk]; rfl

private theorem vcw_extract_len_all {cells : List AtotalCadCell3Model}
    {shs : List AtotalSheetModel} (idx : Nat)
    (hAll : ∀ sh ∈ shs, (cells.getD sh.cellBelow default).keep3d ≠
      (cells.getD sh.cellAbove default).keep3d) :
    (atotalExtractRegBoundaryAux cells shs idx).length = shs.length := by
  induction shs generalizing idx with
  | nil => rfl
  | cons sh rest ih =>
    unfold atotalExtractRegBoundaryAux
    have hNe := hAll sh (List.mem_cons_self ..)
    simp only [bne_iff_ne.mpr hNe, ↓reduceIte, List.length_cons]
    exact congrArg Nat.succ (ih _ fun s hs => hAll s (List.mem_cons_of_mem sh hs))

/-- Corollary for `DIFF` (`op = 2`): the hollow curved spherical shell `Sphere(5) \ Sphere(3)`
matches exact Requicha `RegOp .diff` AND emits all `12` separating curved boundary sheets! -/
public theorem vkCad3d_concentric_spheres_diff_shell_set3 :
    ∃ res : AtotalPipelineResult,
      vkCad3dRunBoolean (vkCad3dWitSphereSolid 5) (vkCad3dWitSphereSolid 3)
        vkCad3dWitSph53Fibers vkCad3dWitSph53ZStacks [] [] [] [] 2 = some res ∧
      res.bndFaces.length = 12 ∧
      SetEq3
        (atotalKeptSolidSet3 vkCad3dWitSph53Complex.base res.cells3
          (vkCad3dCellRegion vkCad3dWitSph53Geom.xEv vkCad3dWitSph53Geom.ySec
            vkCad3dWitSph53Geom.zSec vkCad3dWitSph53Complex))
        (RegOp .diff
          (vkabSolidSet3 (vkCad3dWitSphereSolid 5))
          (vkabSolidSet3 (vkCad3dWitSphereSolid 3))) := by
  obtain ⟨_, _, res, hRun, hSetEq, _⟩ :=
    vkCad3d_concentric_spheres_totality_set3 (op := 2) (by decide)
  have hBuild : vkCad3dBuildComplex (vkCad3dWitSphereSolid 5) (vkCad3dWitSphereSolid 3)
      vkCad3dWitSph53Fibers vkCad3dWitSph53ZStacks [] [] = some vkCad3dWitSph53Complex := by
    decide
  have hRunEq := hRun
  unfold vkCad3dRunBoolean at hRunEq; rw [hBuild] at hRunEq
  unfold atotalRunPipeline at hRunEq
  simp only [atotalSortAllBranchesAux, Option.some.injEq] at hRunEq
  have hShLen : vkCad3dWitSph53Complex.sheets.length = 12 := by decide
  have hShAll : ∀ sh ∈ vkCad3dWitSph53Complex.sheets,
      sh.cellBelow < vkCad3dWitSph53Complex.cells3.length ∧
      sh.cellAbove < vkCad3dWitSph53Complex.cells3.length ∧
      (atotalClassifyCell vkCad3dWitSph53Complex.base 2
        (vkCad3dWitSph53Complex.cells3.getD sh.cellBelow default)).keep3d ≠
      (atotalClassifyCell vkCad3dWitSph53Complex.base 2
        (vkCad3dWitSph53Complex.cells3.getD sh.cellAbove default)).keep3d := by decide
  have hBndEq : res.bndFaces.length = 12 := by
    rw [← hRunEq]; unfold atotalExtractRegBoundary atotalRegularizeBool3D
    rw [vcw_extract_len_all 0 fun sh hsh => by
      obtain ⟨hB, hA, hNe⟩ := hShAll sh hsh
      rw [vcw_prop_keep3d, vcw_prop_keep3d,
        vcw_classify_keep3d _ _ _ _ hB, vcw_classify_keep3d _ _ _ _ hA]
      exact hNe]
    exact hShLen
  exact ⟨res, hRun, hBndEq, hSetEq⟩

#assert_std3 vkCad3d_concentric_spheres_totality_set3
#assert_std3 vkCad3d_concentric_spheres_diff_shell_set3

end LeanQbe.T.Examples.BRep.Proofs
