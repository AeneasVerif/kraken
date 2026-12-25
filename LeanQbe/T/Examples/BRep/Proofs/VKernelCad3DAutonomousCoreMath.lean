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
# Core Autonomous 3D Collins CAD Arithmetic, Sorting, Quadric Roots, & Fiber Completeness
  (`BRep/Proofs/VKernelCad3DAutonomousCoreMath.lean`)

Zero-Mathlib (`<= std3`, `0 sorry`, `0 admit`, `0 maxHeartbeats`, `0` ISA imports,
`0` `Flint.Proofs.RealGrind`, `0` `BRep.Proofs.CRealBridge`, `100%` `#assert_std3`):
1. `vkCad3d_isqrt64_exact`, `vkCad3d_floor_div_exact`, `vkCad3d_quad_ceil_half_bounds`.
2. `vkCad3d_sort_dedup_i64_strict`, `vkCad3d_sort_dedup_zroots_strict`.
3. `vkCad3d_quad_z_roots_sound_and_complete` (Planes, Spheres, Cylinders via Lagrange identity).
4. `vkCad3d_autonomous_fibers_valid_and_complete` (autonomous Stage-1 + Stage-2 completeness).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.BRep.Proofs

open LeanQbe.T.Examples.Flint.Ref
open LeanQbe.T.Examples.Flint.Proofs
open LeanQbe.T.Examples.BRep.Ref

/-! ## 0. Local Private `CReal` Field & Order Instances -/

private noncomputable def vkAutoCorePowNC (x : CReal) : Nat → CReal
  | 0 => (1 : CReal)
  | n + 1 => x * vkAutoCorePowNC x n

private noncomputable def vkAutoCoreZPowNC (x : CReal) : Int → CReal
  | .ofNat n => vkAutoCorePowNC x n
  | .negSucc n => (vkAutoCorePowNC x (n + 1))⁻¹

private theorem vcac_ofRat_lt_iff (p q : Rat) : CReal.ofRat p < CReal.ofRat q ↔ p < q := by
  constructor
  · rintro ⟨hle, hne⟩
    have hpq : p ≤ q := (CReal.ofRat_le_iff p q).mp hle
    exact Rat.not_le.mp fun hqp => hne (congrArg CReal.ofRat (Rat.le_antisymm hpq hqp))
  · intro hlt
    exact ⟨(CReal.ofRat_le_iff p q).mpr (Rat.le_of_lt hlt),
      fun heq => Rat.ne_of_lt hlt (CReal.ofRat_inj.mp heq)⟩

private theorem vcac_lt_iff {a b : CReal} : a < b ↔ a ≤ b ∧ ¬ b ≤ a :=
  ⟨fun ⟨h1, h2⟩ => ⟨h1, fun hba => h2 (CReal.le_antisymm h1 hba)⟩,
   fun ⟨h1, h2⟩ => ⟨h1, fun heq => h2 (heq ▸ CReal.le_refl _)⟩⟩

private theorem vcac_zero_lt_one : (0 : CReal) < (1 : CReal) :=
  (vcac_ofRat_lt_iff 0 1).mpr (by decide)

private theorem vcac_inv_one : (1 : CReal)⁻¹ = (1 : CReal) := by
  have h := CReal.mul_inv_cancel (x := (1 : CReal)) CReal.one_ne_zero
  rwa [CReal.one_mul] at h

private theorem vcac_inv_inv (a : CReal) : (a⁻¹)⁻¹ = a := by
  by_cases ha : a = 0
  · subst ha; rw [CReal.inv_zero, CReal.inv_zero]
  · have hne : a⁻¹ ≠ 0 := fun h0 => by
      have h1 := CReal.mul_inv_cancel ha; rw [h0, CReal.mul_zero] at h1
      exact CReal.one_ne_zero h1.symm
    have h2 := congrArg (a * ·) (CReal.mul_inv_cancel hne)
    rw [← CReal.mul_assoc, CReal.mul_inv_cancel ha, CReal.one_mul, CReal.mul_one] at h2
    exact h2

private theorem vcac_zpow_neg (a : CReal) (n : Int) :
    vkAutoCoreZPowNC a (-n) = (vkAutoCoreZPowNC a n)⁻¹ := by
  cases n with
  | ofNat k => cases k with | zero => exact vcac_inv_one.symm | succ _ => rfl
  | negSucc j => exact (vcac_inv_inv (vkAutoCorePowNC a (j + 1))).symm

private theorem vcac_mul_lt_left {a b c : CReal} (h : a < b) (hc : (0 : CReal) < c) :
    c * a < c * b := by
  refine ⟨CReal.mul_le_mul_of_nonneg_left h.1 hc.1, fun heq => ?_⟩
  have h0 : c * (b - a) = 0 := by rw [CReal.mul_sub, heq, CReal.sub_self]
  rcases CReal.mul_eq_zero_iff.mp h0 with hc0 | hba0
  · exact hc.2 hc0.symm
  · exact h.2 (CReal.sub_eq_zero_iff.mp hba0).symm

private theorem vcac_mul_lt_right {a b c : CReal} (h : a < b) (hc : (0 : CReal) < c) :
    a * c < b * c := by
  rw [CReal.mul_comm a c, CReal.mul_comm b c]; exact vcac_mul_lt_left h hc

private noncomputable local instance : Pow CReal Nat := ⟨vkAutoCorePowNC⟩
private noncomputable local instance : Pow CReal Int := ⟨vkAutoCoreZPowNC⟩

private noncomputable local instance : Lean.Grind.Field CReal where
  nsmul := ⟨fun (n : Nat) (a : CReal) => (n : CReal) * a⟩
  zsmul := ⟨fun (i : Int) (a : CReal) => (i : CReal) * a⟩
  add_assoc := CReal.add_assoc; add_comm := CReal.add_comm; add_zero := CReal.add_zero
  neg_add_cancel := CReal.neg_add_cancel; sub_eq_add_neg := CReal.sub_eq_add_neg
  mul_assoc := CReal.mul_assoc; mul_comm := CReal.mul_comm; mul_one := CReal.mul_one
  one_mul := CReal.one_mul; left_distrib := CReal.mul_add; right_distrib := CReal.add_mul
  zero_mul := CReal.zero_mul; mul_zero := CReal.mul_zero; pow_zero _ := rfl
  pow_succ a n := CReal.mul_comm a (vkAutoCorePowNC a n)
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
  zpow_succ a n := by rw [← Int.natCast_add_one]; exact CReal.mul_comm a (vkAutoCorePowNC a n)
  zpow_neg := vcac_zpow_neg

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

private local instance : Std.LawfulOrderLT CReal where lt_iff _ _ := vcac_lt_iff

private local instance : Lean.Grind.OrderedAdd CReal where
  add_le_left_iff {a b} c := ⟨CReal.add_le_add_right c, fun h => by
    have h' := CReal.add_le_add_right (-c) h
    rwa [CReal.add_assoc, CReal.add_neg_cancel, CReal.add_zero,
      CReal.add_assoc, CReal.add_neg_cancel, CReal.add_zero] at h'⟩

private local instance : Lean.Grind.OrderedRing CReal where
  zero_lt_one := vcac_zero_lt_one
  mul_lt_mul_of_pos_left := vcac_mul_lt_left
  mul_lt_mul_of_pos_right := vcac_mul_lt_right

/-! ## 1. Exact `isqrt64`, `floorDiv`, & `quadCeilHalf` Theorems -/

public section

private theorem vcac_isqrt64Aux_inv : ∀ (k : Nat) (n r res rem : Nat),
    res = r * 4 ^ k →
    rem + r * r * 4 ^ k = n →
    rem < (2 * r + 1) * 4 ^ k →
    let s := vkCad3dIsqrt64Aux k res rem (if k = 0 then 0 else 4 ^ (k - 1))
    s * s ≤ n ∧ n < (s + 1) * (s + 1)
  | 0, n, r, res, rem, hRes, hEq, hLt => by
    simp only [vkCad3dIsqrt64Aux, Nat.pow_zero, Nat.mul_one] at hRes hEq hLt ⊢
    rw [hRes]
    have h1 : r * r ≤ n := by omega
    have h2 : n < (r + 1) * (r + 1) := by
      have : (r + 1) * (r + 1) = r * r + (2 * r + 1) := by grind
      omega
    exact ⟨h1, h2⟩
  | k + 1, n, r, res, rem, hRes, hEq, hLt => by
    have h4pow : 4 ^ (k + 1) = 4 * 4 ^ k := by rw [Nat.pow_succ, Nat.mul_comm]
    have hDiv4 : 4 ^ k / 4 = if k = 0 then 0 else 4 ^ (k - 1) := by
      cases k with
      | zero => rfl
      | succ j =>
        simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
        rw [Nat.pow_succ, Nat.mul_div_cancel _ (by decide)]
    have hHalf : (r * 4 ^ (k + 1)) / 2 = 2 * r * 4 ^ k := by
      rw [h4pow, show r * (4 * 4 ^ k) = 2 * (2 * r * 4 ^ k) by grind,
        Nat.mul_div_cancel_left _ (by decide)]
    simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel, vkCad3dIsqrt64Aux,
      vkCad3dIsqrt64Step]
    rw [hDiv4]
    by_cases hge : res + 4 ^ k ≤ rem
    · simp only [hge, ↓reduceIte]
      have hRes' : res / 2 + 4 ^ k = (2 * r + 1) * 4 ^ k := by rw [hRes, hHalf]; grind
      have hEq' : (rem - (res + 4 ^ k)) + (2 * r + 1) * (2 * r + 1) * 4 ^ k = n := by
        have h1 : res + 4 ^ k = (4 * r + 1) * 4 ^ k := by rw [hRes, h4pow]; grind
        have h2 : (2 * r + 1) * (2 * r + 1) * 4 ^ k = r * r * 4 ^ (k + 1) + (4 * r + 1) * 4 ^ k :=
          by
          rw [h4pow]; grind
        omega
      have hLt' : rem - (res + 4 ^ k) < (2 * (2 * r + 1) + 1) * 4 ^ k := by
        have h1 : res + 4 ^ k = (4 * r + 1) * 4 ^ k := by rw [hRes, h4pow]; grind
        have h2 : (2 * r + 1) * 4 ^ (k + 1) = (4 * r + 1) * 4 ^ k + (2 * (2 * r + 1) + 1) * 4 ^ k :=
          by
          rw [h4pow]; grind
        omega
      exact vcac_isqrt64Aux_inv k n (2 * r + 1) (res / 2 + 4 ^ k) (rem - (res + 4 ^ k))
        hRes' hEq' hLt'
    · simp only [hge, ↓reduceIte]
      have hRes' : res / 2 = (2 * r) * 4 ^ k := by rw [hRes, hHalf]
      have hEq' : rem + (2 * r) * (2 * r) * 4 ^ k = n := by
        have h2 : (2 * r) * (2 * r) * 4 ^ k = r * r * 4 ^ (k + 1) := by rw [h4pow]; grind
        omega
      have hLt' : rem < (2 * (2 * r) + 1) * 4 ^ k := by
        have h1 : res + 4 ^ k = (2 * (2 * r) + 1) * 4 ^ k := by rw [hRes, h4pow]; grind
        omega
      exact vcac_isqrt64Aux_inv k n (2 * r) (res / 2) rem hRes' hEq' hLt'

/-- **Exactness of `vkCad3dIsqrt64`**: for every 64-bit unsigned integer `n < 2^64`,
`s = vkCad3dIsqrt64 n` satisfies `s^2 ≤ n < (s + 1)^2` and `s < 2^32`. -/
theorem vkCad3d_isqrt64_exact {n : Nat} (hn : n < 2 ^ 64) :
    let s := vkCad3dIsqrt64 n
    s * s ≤ n ∧ n < (s + 1) * (s + 1) ∧ s < 2 ^ 32 := by
  have h := vcac_isqrt64Aux_inv 32 n 0 0 n (by simp) (by simp) (by
    change n < 1 * 4 ^ 32; rw [Nat.one_mul]; exact hn)
  have hlt32 : vkCad3dIsqrt64 n < 2 ^ 32 := by
    apply Classical.byContradiction; intro hge
    have hge' : 2 ^ 32 ≤ vkCad3dIsqrt64 n := Nat.le_of_not_lt hge
    have hsq : 2 ^ 64 ≤ vkCad3dIsqrt64 n * vkCad3dIsqrt64 n := by
      have := Nat.mul_le_mul hge' hge'; simpa using this
    exact absurd (Nat.le_trans hsq h.1) (Nat.not_le.mpr hn)
  exact ⟨h.1, h.2, hlt32⟩

private theorem vcac_int_sq_nonneg (a : Int) : 0 ≤ a * a := by
  by_cases h : 0 ≤ a
  · exact Int.mul_nonneg h h
  · have h1 : 0 ≤ -a := by omega
    have h2 := Int.mul_nonneg h1 h1
    rwa [Int.neg_mul, Int.mul_neg, Int.neg_neg] at h2

private theorem vcac_flatMap_congr {α β : Type} (l : List α) {f g : α → List β}
    (h : ∀ x ∈ l, f x = g x) : l.flatMap f = l.flatMap g := by
  induction l with
  | nil => rfl
  | cons a r ih =>
    simp only [List.flatMap_cons, h a (List.mem_cons_self ..),
      ih (fun x hx => h x (List.mem_cons_of_mem a hx))]

private theorem vcac_ediv_unique {num q : Int} {den : Nat} (hden : 0 < den)
    (h1 : q * (den : Int) ≤ num) (h2 : num < (q + 1) * (den : Int)) :
    q = Int.ediv num (den : Int) := by
  have hne : (den : Int) ≠ 0 := Int.ofNat_ne_zero.mpr (Nat.ne_of_gt hden)
  have hed : num % (den : Int) + (den : Int) * Int.ediv num (den : Int) = num :=
    Int.emod_add_mul_ediv num (den : Int)
  have hnn := Int.emod_nonneg num hne
  have hlt := Int.emod_lt_of_pos num (Int.ofNat_lt.mpr hden)
  have hmul : Int.ediv num (den : Int) * (den : Int) = (den : Int) * Int.ediv num (den : Int) :=
    Int.mul_comm _ _
  have hq1 : (q + 1) * (den : Int) = q * (den : Int) + (den : Int) := by
    rw [Int.add_mul, Int.one_mul]
  have hd1 : (Int.ediv num (den : Int) + 1) * (den : Int) =
      Int.ediv num (den : Int) * (den : Int) + (den : Int) := by
    rw [Int.add_mul, Int.one_mul]
  apply Classical.byContradiction; intro hneq
  rcases Int.lt_or_gt_of_ne hneq with hlt0 | hgt0
  · have hle := Int.mul_le_mul_of_nonneg_right (by omega : q + 1 ≤ Int.ediv num (den : Int))
      (Int.natCast_nonneg den)
    rw [hq1, hmul] at hle
    omega
  · have hle := Int.mul_le_mul_of_nonneg_right (by omega : Int.ediv num (den : Int) + 1 ≤ q)
      (Int.natCast_nonneg den)
    rw [hd1, hmul] at hle
    omega

/-- **Exactness of `vkCad3dFloorDiv`**: for all `num : Int` and `den > 0`,
`q = vkCad3dFloorDiv num den` equals `Int.ediv num den` and satisfies `q * den ≤ num < (q +
  1) * den`. -/
theorem vkCad3d_floor_div_exact (num : Int) {den : Nat} (hden : 0 < den) :
    let q := vkCad3dFloorDiv num den
    q = Int.ediv num (den : Int) ∧
    q * (den : Int) ≤ num ∧ num < (q + 1) * (den : Int) := by
  have hne : den ≠ 0 := Nat.ne_of_gt hden
  unfold vkCad3dFloorDiv; simp only [hne, ↓reduceIte]
  by_cases hnn : 0 ≤ num
  · simp only [hnn, ↓reduceIte]
    have hnum : num = (num.natAbs : Int) := (Int.natAbs_of_nonneg hnn).symm
    have hdiv := Nat.div_add_mod num.natAbs den
    have hmod := Nat.mod_lt num.natAbs hden
    have hmul1 : ((num.natAbs / den : Nat) : Int) * (den : Int) =
        ((den * (num.natAbs / den) : Nat) : Int) := by
      rw [← Int.natCast_mul, Nat.mul_comm]
    have hmul2 : (((num.natAbs / den : Nat) : Int) + 1) * (den : Int) =
        ((den * (num.natAbs / den) + den : Nat) : Int) := by
      rw [Int.add_mul, Int.one_mul, hmul1, Int.natCast_add]
    have h1n : den * (num.natAbs / den) ≤ num.natAbs := by omega
    have h2n : num.natAbs < den * (num.natAbs / den) + den := by omega
    have hq1 : ((num.natAbs / den : Nat) : Int) * (den : Int) ≤ num := by
      rw [hmul1, hnum]; exact Int.ofNat_le.mpr h1n
    have hq2 : num < (((num.natAbs / den : Nat) : Int) + 1) * (den : Int) := by
      rw [hmul2, hnum]; exact Int.ofNat_lt.mpr h2n
    exact ⟨vcac_ediv_unique hden hq1 hq2, hq1, hq2⟩
  · simp only [hnn, ↓reduceIte]
    have hnum : num = -(num.natAbs : Int) := by omega
    have hdiv := Nat.div_add_mod num.natAbs den
    have hmod := Nat.mod_lt num.natAbs hden
    have hrem : num.natAbs - num.natAbs / den * den = num.natAbs % den := by
      rw [Nat.mul_comm]; omega
    have hbounds :
        Int.neg ((if num.natAbs - num.natAbs / den * den ≠ 0 then num.natAbs / den + 1
          else num.natAbs / den : Nat) : Int) * (den : Int) ≤ num ∧
        num < (Int.neg ((if num.natAbs - num.natAbs / den * den ≠ 0 then num.natAbs / den + 1
          else num.natAbs / den : Nat) : Int) + 1) * (den : Int) := by
      rw [hrem]
      by_cases hr : num.natAbs % den = 0
      · simp only [hr, ne_eq, not_true_eq_false, ↓reduceIte]
        have hEq : num = -((num.natAbs / den : Nat) : Int) * (den : Int) := by
          have : num.natAbs = den * (num.natAbs / den) := by omega
          rw [hnum, this, Int.natCast_mul]; grind
        change -((num.natAbs / den : Nat) : Int) * (den : Int) ≤ num ∧
          num < (-((num.natAbs / den : Nat) : Int) + 1) * (den : Int)
        rw [hEq]; grind
      · simp only [hr, ne_eq, not_false_eq_true, ↓reduceIte]
        change -((num.natAbs / den + 1 : Nat) : Int) * (den : Int) ≤ num ∧
          num < (-((num.natAbs / den + 1 : Nat) : Int) + 1) * (den : Int)
        have h1 : num =
          -((num.natAbs / den : Nat) : Int) * (den : Int) - (num.natAbs % den : Int) := by
          rw [hnum, ← hdiv, Int.natCast_add, Int.natCast_mul]; grind
        rw [h1, Int.natCast_add]; grind
    exact ⟨vcac_ediv_unique hden hbounds.1 hbounds.2, hbounds.1, hbounds.2⟩

private theorem vcac_floorDiv_exact_mul (k c : Int) (hc : c ≠ 0) :
    vkCad3dFloorDiv (if 2 * c < 0 then -(2 * c * k) else 2 * c * k)
      (if 2 * c < 0 then (-(2 * c)).natAbs else (2 * c).natAbs) = k := by
  by_cases hneg : 2 * c < 0
  · simp only [hneg, ↓reduceIte]
    have hdPos : 0 < (-(2 * c)).natAbs := by omega
    have hden : ((-(2 * c)).natAbs : Int) = -(2 * c) := Int.natAbs_of_nonneg (by omega)
    have h1 : k * (-(2 * c)) ≤ -(2 * c * k) := by
      have : k * (-(2 * c)) = -(2 * c * k) := by grind
      omega
    have h2 : -(2 * c * k) < (k + 1) * (-(2 * c)) := by
      have : (k + 1) * (-(2 * c)) = -(2 * c * k) + (-(2 * c)) := by grind
      omega
    have he := vcac_ediv_unique hdPos (by rwa [hden]) (by rwa [hden])
    exact (vkCad3d_floor_div_exact _ hdPos).1.trans he.symm
  · simp only [hneg, ↓reduceIte]
    have hdPos : 0 < (2 * c).natAbs := by omega
    have hden : ((2 * c).natAbs : Int) = 2 * c := Int.natAbs_of_nonneg (by omega)
    have h1 : k * (2 * c) ≤ 2 * c * k := by
      have : k * (2 * c) = 2 * c * k := by grind
      omega
    have h2 : 2 * c * k < (k + 1) * (2 * c) := by
      have : (k + 1) * (2 * c) = 2 * c * k + 2 * c := by grind
      omega
    have he := vcac_ediv_unique hdPos (by rwa [hden]) (by rwa [hden])
    exact (vkCad3d_floor_div_exact _ hdPos).1.trans he.symm

/-- **Exactness of `vkCad3dQuadCeilHalf`**: for `0 < d < 2^64`, `h = vkCad3dQuadCeilHalf d`
satisfies `d ≤ 4 * h^2` and equals `k` exactly whenever `d = 4 * k^2`. -/
theorem vkCad3d_quad_ceil_half_bounds {d : Nat} (_hd0 : 0 < d) (hd : d < 2 ^ 64) :
    let h := vkCad3dQuadCeilHalf d
    d ≤ 4 * h * h ∧ (∀ k : Nat, d = 4 * k * k → h = k) := by
  have hsq := vkCad3d_isqrt64_exact hd
  let rt := vkCad3dIsqrt64 d
  have hrt1 : rt * rt ≤ d := hsq.1
  have hrt2 : d < (rt + 1) * (rt + 1) := hsq.2.1
  constructor
  · unfold vkCad3dQuadCeilHalf; dsimp only; split
    · rename_i hEq
      have h2 : 2 * (vkCad3dIsqrt64 d / 2) = vkCad3dIsqrt64 d := by omega
      have h4 : 4 * (vkCad3dIsqrt64 d / 2) * (vkCad3dIsqrt64 d / 2) =
          vkCad3dIsqrt64 d * vkCad3dIsqrt64 d := by grind
      omega
    · have hge : vkCad3dIsqrt64 d + 1 ≤ 2 * ((vkCad3dIsqrt64 d + 2) / 2) := by omega
      have hmul := Nat.mul_le_mul hge hge
      have h4 : (2 * ((vkCad3dIsqrt64 d + 2) / 2)) * (2 * ((vkCad3dIsqrt64 d + 2) / 2)) =
          4 * ((vkCad3dIsqrt64 d + 2) / 2) * ((vkCad3dIsqrt64 d + 2) / 2) := by grind
      dsimp only [rt] at hrt2; omega
  · intro k hk
    have hrt : rt = 2 * k := by
      have h4k : (2 * k) * (2 * k) = 4 * k * k := by grind
      have hle : rt ≤ 2 * k := by
        apply Classical.byContradiction; intro hgt
        have h1 : 2 * k + 1 ≤ rt := by omega
        have h2 := Nat.mul_le_mul h1 h1
        have h3 : (2 * k + 1) * (2 * k + 1) = (2 * k) * (2 * k) + (4 * k + 1) := by grind
        rw [h3, h4k, ← hk] at h2; omega
      have hge : 2 * k ≤ rt := by
        apply Classical.byContradiction; intro hlt
        have h1 : rt + 1 ≤ 2 * k := by omega
        have h2 := Nat.mul_le_mul h1 h1
        rw [h4k, ← hk] at h2; omega
      omega
    unfold vkCad3dQuadCeilHalf; dsimp only
    have hcond : rt * rt = d ∧ rt % 2 = 0 := by rw [hrt, hk]; constructor <;> grind
    change (if rt * rt = d ∧ rt % 2 = 0 then rt / 2 else (rt + 2) / 2) = k
    split
    · rw [hrt]; omega
    · exact absurd hcond ‹_›

/-! ## 2. Exact Strict Ordering & Membership for `sort_dedup_i64` & `sort_dedup_zroots` -/

private theorem vcac_swap_mem {α : Type} [Inhabited α] (l : List α) (a b : Nat)
    (ha : a < l.length) (hb : b < l.length) (v : α) :
    v ∈ (l.set a (l.getD b default)).set b (l.getD a default) ↔ v ∈ l := by
  rw [List.mem_iff_getElem, List.mem_iff_getElem]
  constructor
  · rintro ⟨idx, hi, rfl⟩
    simp only [List.length_set] at hi
    by_cases h1 : idx = b
    · subst h1
      rw [List.getElem_set_self (by simp; omega), List.getD_eq_getElem?_getD,
        List.getElem?_eq_getElem ha]; exact ⟨a, ha, rfl⟩
    · rw [List.getElem_set_ne (Ne.symm h1)]
      by_cases h2 : idx = a
      · subst h2
        rw [List.getElem_set_self (by simp; omega), List.getD_eq_getElem?_getD,
          List.getElem?_eq_getElem hb]
        exact ⟨b, hb, rfl⟩
      · rw [List.getElem_set_ne (Ne.symm h2)]; exact ⟨idx, hi, rfl⟩
  · rintro ⟨idx, hi, rfl⟩
    by_cases h1 : idx = a
    · subst h1; refine ⟨b, by simp; omega, ?_⟩
      rw [List.getElem_set_self (by simp; omega), List.getD_eq_getElem?_getD,
        List.getElem?_eq_getElem ha]; rfl
    · by_cases h2 : idx = b
      · subst h2; refine ⟨a, by simp; omega, ?_⟩
        rw [List.getElem_set_ne h1, List.getElem_set_self (by simp; omega),
          List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hb]; rfl
      · refine ⟨idx, by simp; omega, ?_⟩
        rw [List.getElem_set_ne (Ne.symm h2), List.getElem_set_ne (Ne.symm h1)]

private theorem vcac_insertDownI64_len (xs : List Int) (j : Nat) :
    (vkCad3dInsertDownI64 xs j).length = xs.length := by
  induction j generalizing xs with
  | zero => rfl
  | succ k ih => unfold vkCad3dInsertDownI64; dsimp only; split; rw [ih]; simp; rfl

private theorem vcac_insertDownI64_mem (xs : List Int) (j : Nat) (hj : j < xs.length) :
    ∀ v : Int, v ∈ vkCad3dInsertDownI64 xs j ↔ v ∈ xs := by
  induction j generalizing xs with
  | zero => intro _; rfl
  | succ k ih =>
    intro v; unfold vkCad3dInsertDownI64; dsimp only; split
    · rw [ih _ (by simp; omega)]
      exact vcac_swap_mem xs k (k + 1) (by omega) hj v
    · rfl

private theorem vcac_insertDownI64_tail (l : List Int) (m : Nat) :
    ∀ (idx : Nat) (h1 : idx < (vkCad3dInsertDownI64 l m).length) (h2 : idx < l.length),
      m < idx → (vkCad3dInsertDownI64 l m)[idx]'h1 = l[idx]'h2 := by
  induction m generalizing l with
  | zero => intro _ _ _ _; rfl
  | succ p ihp =>
    intro idx h1 h2 hgt
    unfold vkCad3dInsertDownI64; dsimp only
    by_cases hlt : l.getD (p + 1) 0 < l.getD p 0
    · simp only [hlt, ↓reduceIte]
      have h1' : idx < (vkCad3dInsertDownI64 ((l.set p (l.getD (p + 1) 0)).set (p +
        1) (l.getD p 0)) p).length := by
        rw [vcac_insertDownI64_len]; simp; omega
      rw [ihp _ idx h1' (by simp; omega) (by omega)]
      rw [List.getElem_set_ne (by omega), List.getElem_set_ne (by omega)]
    · simp only [hlt, ↓reduceIte]

private theorem vcac_insertDownI64_le_max (l : List Int) (m : Nat) (M : Int) (hm : m < l.length)
    (h : ∀ i (hi : i < l.length), i ≤ m → l[i]'hi ≤ M) :
    ∀ i (hi : i < (vkCad3dInsertDownI64 l m).length), i ≤ m →
      (vkCad3dInsertDownI64 l m)[i]'hi ≤ M := by
  induction m generalizing l with
  | zero => intro i hi hi0; exact h i hi hi0
  | succ p ihp =>
    intro i hi hip
    unfold vkCad3dInsertDownI64; dsimp only
    by_cases hlt : l.getD (p + 1) 0 < l.getD p 0
    · simp only [hlt, ↓reduceIte]
      let l' := (l.set p (l.getD (p + 1) 0)).set (p + 1) (l.getD p 0)
      have hlen' : l'.length = l.length := by simp [l']
      have hi' : i < (vkCad3dInsertDownI64 l' p).length := by
        rw [vcac_insertDownI64_len, hlen']; rw [vcac_insertDownI64_len] at hi; exact hi
      by_cases hit : i ≤ p
      · refine ihp l' (by omega) (fun j hj hjp => ?_) i hi' hit
        dsimp only [l']; rw [List.getElem_set_ne (by omega)]
        by_cases hjp' : j = p
        · subst hjp'; rw [List.getElem_set_self (by simp; omega), List.getD_eq_getElem?_getD,
            List.getElem?_eq_getElem hm]
          exact h (j + 1) hm (Nat.le_refl _)
        · rw [List.getElem_set_ne (Ne.symm hjp')]
          exact h j (by rw [hlen'] at hj; exact hj) (by omega)
      · have hie : i = p + 1 := by omega
        subst hie
        rw [vcac_insertDownI64_tail l' p (p + 1) hi' (by omega) (by omega)]
        dsimp only [l']
        rw [List.getElem_set_self (by simp; omega), List.getD_eq_getElem?_getD,
          List.getElem?_eq_getElem (by omega)]
        exact h p (by omega) (by omega)
    · simp only [hlt, ↓reduceIte]
      exact h i (by rw [vcac_insertDownI64_len] at hi; exact hi) hip

private theorem vcac_insertDownI64_sorted (xs : List Int) (j : Nat) (hj : j < xs.length)
    (hpre : ∀ a b (ha : a < xs.length) (hb : b < xs.length), a < b → b < j → xs[a]'ha ≤ xs[b]'hb) :
    ∀ a b (ha : a < (vkCad3dInsertDownI64 xs j).length)
      (hb : b < (vkCad3dInsertDownI64 xs j).length),
      a < b → b ≤ j → (vkCad3dInsertDownI64 xs j)[a]'ha ≤ (vkCad3dInsertDownI64 xs j)[b]'hb := by
  induction j generalizing xs with
  | zero => intro a b _ _ hab hb0; omega
  | succ k ih =>
    unfold vkCad3dInsertDownI64; dsimp only
    have hk : k < xs.length := by omega
    have hgetK : xs.getD k 0 = xs[k]'hk := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk]; rfl
    have hgetS : xs.getD (k + 1) 0 = xs[k + 1]'hj := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj]; rfl
    by_cases hlt : xs.getD (k + 1) 0 < xs.getD k 0
    · simp only [hlt, ↓reduceIte]
      let xs' := (xs.set k (xs.getD (k + 1) 0)).set (k + 1) (xs.getD k 0)
      have hlen' : xs'.length = xs.length := by simp [xs']
      have hpre' : ∀ a b (ha : a < xs'.length) (hb : b < xs'.length), a < b → b < k →
          xs'[a]'ha ≤ xs'[b]'hb := by
        intro a b ha hb hab hbk; dsimp only [xs']
        rw [List.getElem_set_ne (by omega), List.getElem_set_ne (by omega),
          List.getElem_set_ne (by omega), List.getElem_set_ne (by omega)]
        exact hpre a b (by rw [hlen'] at ha; exact ha) (by rw [hlen'] at hb; exact hb) hab (by
          omega)
      have hRec := ih xs' (by omega) hpre'
      intro a b ha hb hab hbj
      by_cases hbk : b ≤ k
      · exact hRec a b ha hb hab hbk
      · have hbe : b = k + 1 := by omega
        subst hbe
        rw [vcac_insertDownI64_tail xs' k (k + 1) hb (by omega) (by omega)]
        have hAtK1 : xs'[k + 1]'(by omega) = xs[k]'hk := by
          dsimp only [xs']; rw [List.getElem_set_self (by simp; omega), hgetK]
        rw [hAtK1]
        refine vcac_insertDownI64_le_max xs' k (xs[k]'hk) (by omega) (fun i hi hik => ?_) a ha (by
          omega)
        dsimp only [xs']; rw [List.getElem_set_ne (by omega)]
        by_cases hik' : i = k
        · subst hik'; rw [List.getElem_set_self (by simp; omega), hgetS]; rw [hgetK, hgetS] at hlt
          omega
        · rw [List.getElem_set_ne (Ne.symm hik')]
          exact hpre i k (by rw [hlen'] at hi; exact hi) hk (by omega) (by omega)
    · simp only [hlt, ↓reduceIte]
      intro a b ha hb hab hbj
      by_cases hbk : b < k + 1
      · exact hpre a b ha hb hab hbk
      · have hbe : b = k + 1 := by omega
        subst hbe
        by_cases hak : a = k
        · subst hak; rw [hgetK, hgetS] at hlt; omega
        · have h1 := hpre a k ha hk (by omega) (by omega)
          rw [hgetK, hgetS] at hlt; omega

/-- **Exactness of `vkCad3dSortDedupI64`**:
output is strictly increasing, preserves exact element membership, and has length `≤ xs.length`. -/
theorem vkCad3d_sort_dedup_i64_strict (xs : List Int) :
    let res := vkCad3dSortDedupI64 xs
    res.length ≤ xs.length ∧
    (xs ≠ [] → 0 < res.length) ∧
    (∀ v : Int, v ∈ res ↔ v ∈ xs) ∧
    (∀ i j (hi : i < res.length) (hj : j < res.length), i < j → res[i]'hi < res[j]'hj) := by
  have hS : (vkCad3dSortI64 xs).length = xs.length ∧
      (∀ v : Int, v ∈ vkCad3dSortI64 xs ↔ v ∈ xs) ∧
      (∀ i j (hi : i < (vkCad3dSortI64 xs).length) (hj : j < (vkCad3dSortI64 xs).length),
        i < j → (vkCad3dSortI64 xs)[i]'hi ≤ (vkCad3dSortI64 xs)[j]'hj) := by
    unfold vkCad3dSortI64; split
    · rename_i hle; exact ⟨rfl, fun _ => Iff.rfl, fun i j hi hj hij => by omega⟩
    · have hAux : ∀ (rem i : Nat) (l : List Int), i + rem = l.length → 1 ≤ i →
          (∀ a b (ha : a < l.length) (hb : b < l.length), a < b → b < i → l[a]'ha ≤ l[b]'hb) →
          (vkCad3dSortI64Aux l i rem).length = l.length ∧
          (∀ v : Int, v ∈ vkCad3dSortI64Aux l i rem ↔ v ∈ l) ∧
          (∀ a b (ha : a < (vkCad3dSortI64Aux l i rem).length)
            (hb : b < (vkCad3dSortI64Aux l i rem).length),
            a < b → (vkCad3dSortI64Aux l i rem)[a]'ha ≤ (vkCad3dSortI64Aux l i rem)[b]'hb) := by
        intro rem; induction rem with
        | zero =>
          intro i l hlen _ hpre
          exact ⟨rfl, fun _ => Iff.rfl, fun a b ha hb hab =>
            hpre a b ha hb hab (by change b < l.length at hb; omega)⟩
        | succ r ih =>
          intro i l hlen hi1 hpre; unfold vkCad3dSortI64Aux
          have hInsLen := vcac_insertDownI64_len l i
          have hInsMem := vcac_insertDownI64_mem l i (by omega)
          have hInsSort := vcac_insertDownI64_sorted l i (by omega) hpre
          have hRec := ih (i + 1) (vkCad3dInsertDownI64 l i) (by rw [hInsLen]; omega) (by omega)
            (fun a b ha hb hab hbi => hInsSort a b ha hb hab (by omega))
          exact ⟨hRec.1.trans hInsLen, fun v => (hRec.2.1 v).trans (hInsMem v), hRec.2.2⟩
      exact hAux (xs.length - 1) 1 xs (by omega) (Nat.le_refl _) (fun a b _ _ hab hb1 => by omega)
  have hDedup : ∀ (rest acc : List Int),
      (∀ i j (hi : i < acc.length) (hj : j < acc.length), i < j → acc[i]'hi < acc[j]'hj) →
      (∀ i j (hi : i < rest.length) (hj : j < rest.length), i < j → rest[i]'hi ≤ rest[j]'hj) →
      (∀ a ∈ acc, ∀ b ∈ rest, a ≤ b) →
      (vkCad3dDedupI64Aux acc rest).length ≤ acc.length + rest.length ∧
      ((acc ≠ [] ∨ rest ≠ []) → 0 < (vkCad3dDedupI64Aux acc rest).length) ∧
      (∀ v : Int, v ∈ vkCad3dDedupI64Aux acc rest ↔ v ∈ acc ∨ v ∈ rest) ∧
      (∀ i j (hi : i < (vkCad3dDedupI64Aux acc rest).length)
        (hj : j < (vkCad3dDedupI64Aux acc rest).length),
        i < j → (vkCad3dDedupI64Aux acc rest)[i]'hi < (vkCad3dDedupI64Aux acc rest)[j]'hj) := by
    intro rest; induction rest with
    | nil =>
      intro acc hAcc _ _
      exact ⟨by simp [vkCad3dDedupI64Aux],
        fun h => List.length_pos_iff.mpr (h.resolve_right (fun h0 => h0 rfl)),
        fun v => by simp [vkCad3dDedupI64Aux], hAcc⟩
    | cons x r ih =>
      intro acc hAcc hRest hLe
      have hR' : ∀ i j (hi : i < r.length) (hj : j < r.length), i < j → r[i]'hi ≤ r[j]'hj :=
        fun i j hi hj hij => hRest (i + 1) (j + 1) (Nat.succ_lt_succ hi) (Nat.succ_lt_succ hj)
          (Nat.succ_lt_succ hij)
      have hxLeR : ∀ b ∈ r, x ≤ b := fun b hb => by
        obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hb
        exact hRest 0 (j + 1) (Nat.zero_lt_succ _) (Nat.succ_lt_succ hj) (Nat.zero_lt_succ _)
      by_cases hAccNil : acc = []
      · subst hAccNil
        have hRec := ih [x] (fun i j hi hj hij => by simp at hi hj; omega) hR'
          (fun a ha b hb => by simp at ha; subst ha; exact hxLeR b hb)
        unfold vkCad3dDedupI64Aux; simp only [List.getLast?_nil]
        refine ⟨by have := hRec.1; simp at this ⊢; omega,
          fun _ => hRec.2.1 (Or.inl (by simp)),
          fun v => by rw [hRec.2.2.1]; simp, hRec.2.2.2⟩
      · have hPos : 0 < acc.length := List.length_pos_iff.mpr hAccNil
        let last := acc[acc.length - 1]'(Nat.sub_lt hPos Nat.zero_lt_one)
        have hL : acc.getLast? = some last := by
          rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem (Nat.sub_lt hPos Nat.zero_lt_one)]
        have hLastMem : last ∈ acc := List.getElem_mem _
        have hLastLeX : last ≤ x := hLe last hLastMem x (List.mem_cons_self ..)
        by_cases heq : last = x
        · have hStep : vkCad3dDedupI64Aux acc (x :: r) = vkCad3dDedupI64Aux acc r := by
            change (match acc.getLast? with
              | none => vkCad3dDedupI64Aux [x] r
              | some l => if l = x then vkCad3dDedupI64Aux acc r
                else vkCad3dDedupI64Aux (acc ++ [x]) r) = _
            rw [hL]; dsimp only; simp only [heq, ↓reduceIte]
          have hRec := ih acc hAcc hR' (fun a ha b hb => hLe a ha b (List.mem_cons_of_mem x hb))
          rw [hStep]
          refine ⟨by have := hRec.1; simp; omega,
            fun _ => hRec.2.1 (Or.inl hAccNil),
            fun v => by
              rw [hRec.2.2.1]
              exact ⟨fun h => h.elim Or.inl (fun hr => Or.inr (List.mem_cons_of_mem x hr)),
                fun h => h.elim Or.inl (fun h2 => (List.mem_cons.mp h2).elim
                  (fun hvx => Or.inl (hvx ▸ heq ▸ hLastMem)) Or.inr)⟩,
            hRec.2.2.2⟩
        · have hStep : vkCad3dDedupI64Aux acc (x :: r) = vkCad3dDedupI64Aux (acc ++ [x]) r := by
            change (match acc.getLast? with
              | none => vkCad3dDedupI64Aux [x] r
              | some l => if l = x then vkCad3dDedupI64Aux acc r
                else vkCad3dDedupI64Aux (acc ++ [x]) r) = _
            rw [hL]; dsimp only; simp only [heq, ↓reduceIte]
          have hAcc' : ∀ i j (hi : i < (acc ++ [x]).length) (hj : j < (acc ++ [x]).length),
              i < j → (acc ++ [x])[i]'hi < (acc ++ [x])[j]'hj := by
            intro i j hi hj hij
            by_cases hjA : j < acc.length
            · rw [List.getElem_append_left (by omega), List.getElem_append_left hjA]
              exact hAcc i j (by omega) hjA hij
            · have hje : j = acc.length := by simp at hj; omega
              subst hje
              rw [List.getElem_append_left (by omega), List.getElem_append_right (Nat.le_refl _)]
              simp only [Nat.sub_self, List.getElem_cons_zero]
              by_cases hil : i = acc.length - 1
              · subst hil; change last < x; omega
              · have h1 :=
                hAcc i (acc.length - 1) (by omega) (Nat.sub_lt hPos Nat.zero_lt_one) (by omega)
                change acc[i]'(by omega) < last at h1; omega
          have hLe' : ∀ a ∈ acc ++ [x], ∀ b ∈ r, a ≤ b := fun a ha b hb => by
            rcases List.mem_append.mp ha with ha1 | ha2
            · exact hLe a ha1 b (List.mem_cons_of_mem x hb)
            · simp at ha2; subst ha2; exact hxLeR b hb
          have hRec := ih (acc ++ [x]) hAcc' hR' hLe'
          rw [hStep]
          refine ⟨by have := hRec.1; simp at this ⊢; omega,
            fun _ => hRec.2.1 (Or.inl (by simp)),
            fun v => by
              rw [hRec.2.2.1]
              simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false]
              exact ⟨fun h => h.elim (fun h1 => h1.elim Or.inl (fun h2 => Or.inr (Or.inl h2)))
                (fun h3 => Or.inr (Or.inr h3)),
                fun h => h.elim (fun h1 => Or.inl (Or.inl h1))
                  (fun h2 => h2.elim (fun h3 => Or.inl (Or.inr h3)) Or.inr)⟩,
            hRec.2.2.2⟩
  have hD := hDedup (vkCad3dSortI64 xs) [] (fun _ _ hi => by simp at hi) hS.2.2
    (fun _ h => absurd h List.not_mem_nil)
  refine ⟨by have := hD.1; simp [hS.1] at this; exact this,
    fun hne => hD.2.1 (Or.inr fun h0 =>
      hne (List.eq_nil_of_length_eq_zero (by rw [← hS.1, h0]; rfl))),
    fun v => by unfold vkCad3dSortDedupI64; rw [hD.2.2.1]; simp [hS.2.1],
    hD.2.2.2⟩

private theorem vcac_insertDownZ_len (xs : List VkCad3dZRootModel) (j : Nat) :
    (vkCad3dInsertDownZRoot xs j).length = xs.length := by
  induction j generalizing xs with
  | zero => rfl
  | succ k ih => unfold vkCad3dInsertDownZRoot; dsimp only; split; rw [ih]; simp; rfl

private theorem vcac_insertDownZ_mem (xs : List VkCad3dZRootModel) (j : Nat) (hj : j < xs.length) :
    ∀ r : VkCad3dZRootModel, r ∈ vkCad3dInsertDownZRoot xs j ↔ r ∈ xs := by
  induction j generalizing xs with
  | zero => intro _; rfl
  | succ k ih =>
    intro r; unfold vkCad3dInsertDownZRoot; dsimp only; split
    · rw [ih _ (by simp; omega)]
      exact vcac_swap_mem xs k (k + 1) (by omega) hj r
    · rfl

private theorem vcac_insertDownZ_tail (l : List VkCad3dZRootModel) (m : Nat) :
    ∀ (idx : Nat) (h1 : idx < (vkCad3dInsertDownZRoot l m).length) (h2 : idx < l.length),
      m < idx → (vkCad3dInsertDownZRoot l m)[idx]'h1 = l[idx]'h2 := by
  induction m generalizing l with
  | zero => intro _ _ _ _; rfl
  | succ p ihp =>
    intro idx h1 h2 hgt
    unfold vkCad3dInsertDownZRoot; dsimp only
    by_cases hlt : (l.getD (p + 1) default).zVal < (l.getD p default).zVal
    · simp only [hlt, ↓reduceIte]
      have h1' : idx < (vkCad3dInsertDownZRoot ((l.set p (l.getD (p + 1) default)).set (p +
        1) (l.getD p default)) p).length := by
        rw [vcac_insertDownZ_len]; simp; omega
      rw [ihp _ idx h1' (by simp; omega) (by omega)]
      rw [List.getElem_set_ne (by omega), List.getElem_set_ne (by omega)]
    · simp only [hlt, ↓reduceIte]

private theorem vcac_insertDownZ_le_max (l : List VkCad3dZRootModel) (m : Nat) (M : Int)
    (hm : m < l.length) (h : ∀ i (hi : i < l.length), i ≤ m → (l[i]'hi).zVal ≤ M) :
    ∀ i (hi : i < (vkCad3dInsertDownZRoot l m).length), i ≤ m →
      ((vkCad3dInsertDownZRoot l m)[i]'hi).zVal ≤ M := by
  induction m generalizing l with
  | zero => intro i hi hi0; exact h i hi hi0
  | succ p ihp =>
    intro i hi hip
    unfold vkCad3dInsertDownZRoot; dsimp only
    by_cases hlt : (l.getD (p + 1) default).zVal < (l.getD p default).zVal
    · simp only [hlt, ↓reduceIte]
      let l' := (l.set p (l.getD (p + 1) default)).set (p + 1) (l.getD p default)
      have hlen' : l'.length = l.length := by simp [l']
      have hi' : i < (vkCad3dInsertDownZRoot l' p).length := by
        rw [vcac_insertDownZ_len, hlen']; rw [vcac_insertDownZ_len] at hi; exact hi
      by_cases hit : i ≤ p
      · refine ihp l' (by omega) (fun j hj hjp => ?_) i hi' hit
        dsimp only [l']; rw [List.getElem_set_ne (by omega)]
        by_cases hjp' : j = p
        · subst hjp'; rw [List.getElem_set_self (by simp; omega), List.getD_eq_getElem?_getD,
            List.getElem?_eq_getElem hm]
          exact h (j + 1) hm (Nat.le_refl _)
        · rw [List.getElem_set_ne (Ne.symm hjp')]
          exact h j (by rw [hlen'] at hj; exact hj) (by omega)
      · have hie : i = p + 1 := by omega
        subst hie
        rw [vcac_insertDownZ_tail l' p (p + 1) hi' (by omega) (by omega)]
        dsimp only [l']
        rw [List.getElem_set_self (by simp; omega), List.getD_eq_getElem?_getD,
          List.getElem?_eq_getElem (by omega)]
        exact h p (by omega) (by omega)
    · simp only [hlt, ↓reduceIte]
      exact h i (by rw [vcac_insertDownZ_len] at hi; exact hi) hip

private theorem vcac_insertDownZ_sorted (xs : List VkCad3dZRootModel) (j : Nat) (hj : j < xs.length)
    (hpre : ∀ a b (ha : a < xs.length) (hb : b < xs.length), a < b → b < j →
      (xs[a]'ha).zVal ≤ (xs[b]'hb).zVal) :
    ∀ a b (ha : a < (vkCad3dInsertDownZRoot xs j).length)
      (hb : b < (vkCad3dInsertDownZRoot xs j).length),
      a < b → b ≤ j →
      ((vkCad3dInsertDownZRoot xs j)[a]'ha).zVal ≤ ((vkCad3dInsertDownZRoot xs j)[b]'hb).zVal := by
  induction j generalizing xs with
  | zero => intro a b _ _ hab hb0; omega
  | succ k ih =>
    unfold vkCad3dInsertDownZRoot; dsimp only
    have hk : k < xs.length := by omega
    have hgetK : xs.getD k default = xs[k]'hk := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk]; rfl
    have hgetS : xs.getD (k + 1) default = xs[k + 1]'hj := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj]; rfl
    by_cases hlt : (xs.getD (k + 1) default).zVal < (xs.getD k default).zVal
    · simp only [hlt, ↓reduceIte]
      let xs' := (xs.set k (xs.getD (k + 1) default)).set (k + 1) (xs.getD k default)
      have hlen' : xs'.length = xs.length := by simp [xs']
      have hpre' : ∀ a b (ha : a < xs'.length) (hb : b < xs'.length), a < b → b < k →
          (xs'[a]'ha).zVal ≤ (xs'[b]'hb).zVal := by
        intro a b ha hb hab hbk; dsimp only [xs']
        rw [List.getElem_set_ne (by omega), List.getElem_set_ne (by omega),
          List.getElem_set_ne (by omega), List.getElem_set_ne (by omega)]
        exact hpre a b (by rw [hlen'] at ha; exact ha) (by rw [hlen'] at hb; exact hb) hab (by
          omega)
      have hRec := ih xs' (by omega) hpre'
      intro a b ha hb hab hbj
      by_cases hbk : b ≤ k
      · exact hRec a b ha hb hab hbk
      · have hbe : b = k + 1 := by omega
        subst hbe
        rw [vcac_insertDownZ_tail xs' k (k + 1) hb (by omega) (by omega)]
        have hAtK1 : xs'[k + 1]'(by omega) = xs[k]'hk := by
          dsimp only [xs']; rw [List.getElem_set_self (by simp; omega), hgetK]
        rw [hAtK1]
        refine vcac_insertDownZ_le_max xs' k (xs[k]'hk).zVal (by omega) (fun i hi hik => ?_) a ha
          (by omega)
        dsimp only [xs']; rw [List.getElem_set_ne (by omega)]
        by_cases hik' : i = k
        · subst hik'; rw [List.getElem_set_self (by simp; omega), hgetS]; rw [hgetK, hgetS] at hlt
          omega
        · rw [List.getElem_set_ne (Ne.symm hik')]
          exact hpre i k (by rw [hlen'] at hi; exact hi) hk (by omega) (by omega)
    · simp only [hlt, ↓reduceIte]
      intro a b ha hb hab hbj
      by_cases hbk : b < k + 1
      · exact hpre a b ha hb hab hbk
      · have hbe : b = k + 1 := by omega
        subst hbe
        by_cases hak : a = k
        · subst hak; rw [hgetK, hgetS] at hlt; omega
        · have h1 := hpre a k ha hk (by omega) (by omega)
          rw [hgetK, hgetS] at hlt; omega

/-- **Exactness of `vkCad3dSortDedupZRoots`**:
strictly increasing `zVal`, preserves exact `zVal` set and element predicate,
  length `≤ xs.length`. -/
theorem vkCad3d_sort_dedup_zroots_strict (xs : List VkCad3dZRootModel) :
    let res := vkCad3dSortDedupZRoots xs
    res.length ≤ xs.length ∧
    (∀ r ∈ res, r ∈ xs) ∧
    (∀ z : Int, (∃ r ∈ res, r.zVal = z) ↔ (∃ r ∈ xs, r.zVal = z)) ∧
    (∀ i j (hi : i < res.length) (hj : j < res.length), i < j →
      (res[i]'hi).zVal < (res[j]'hj).zVal) := by
  have hSort : (vkCad3dSortZRoots xs).length = xs.length ∧
      (∀ r, r ∈ vkCad3dSortZRoots xs ↔ r ∈ xs) ∧
      (∀ i j (hi : i < (vkCad3dSortZRoots xs).length) (hj : j < (vkCad3dSortZRoots xs).length),
        i < j → ((vkCad3dSortZRoots xs)[i]'hi).zVal ≤ ((vkCad3dSortZRoots xs)[j]'hj).zVal) := by
    unfold vkCad3dSortZRoots; split
    · rename_i hle; exact ⟨rfl, fun _ => Iff.rfl, fun i j hi hj hij => by omega⟩
    · have hAux : ∀ (rem i : Nat) (l : List VkCad3dZRootModel), i + rem = l.length → 1 ≤ i →
          (∀ a b (ha : a < l.length) (hb : b < l.length), a < b → b < i →
            (l[a]'ha).zVal ≤ (l[b]'hb).zVal) →
          (vkCad3dSortZRootsAux l i rem).length = l.length ∧
          (∀ r, r ∈ vkCad3dSortZRootsAux l i rem ↔ r ∈ l) ∧
          (∀ a b (ha : a < (vkCad3dSortZRootsAux l i rem).length)
            (hb : b < (vkCad3dSortZRootsAux l i rem).length),
            a < b → ((vkCad3dSortZRootsAux l i rem)[a]'ha).zVal ≤
              ((vkCad3dSortZRootsAux l i rem)[b]'hb).zVal) := by
        intro rem; induction rem with
        | zero =>
          intro i l hlen _ hpre
          exact ⟨rfl, fun _ => Iff.rfl, fun a b ha hb hab =>
            hpre a b ha hb hab (by change b < l.length at hb; omega)⟩
        | succ r ih =>
          intro i l hlen hi1 hpre; unfold vkCad3dSortZRootsAux
          have hInsLen := vcac_insertDownZ_len l i
          have hInsMem := vcac_insertDownZ_mem l i (by omega)
          have hInsSort := vcac_insertDownZ_sorted l i (by omega) hpre
          have hRec := ih (i + 1) (vkCad3dInsertDownZRoot l i) (by rw [hInsLen]; omega) (by omega)
            (fun a b ha hb hab hbi => hInsSort a b ha hb hab (by omega))
          exact ⟨hRec.1.trans hInsLen, fun v => (hRec.2.1 v).trans (hInsMem v), hRec.2.2⟩
      exact hAux (xs.length - 1) 1 xs (by omega) (Nat.le_refl _) (fun a b _ _ hab hb1 => by omega)
  have hDedup : ∀ (rest acc : List VkCad3dZRootModel),
      (∀ i j (hi : i < acc.length) (hj : j < acc.length), i < j →
        (acc[i]'hi).zVal < (acc[j]'hj).zVal) →
      (∀ i j (hi : i < rest.length) (hj : j < rest.length), i < j →
        (rest[i]'hi).zVal ≤ (rest[j]'hj).zVal) →
      (∀ a ∈ acc, ∀ b ∈ rest, a.zVal ≤ b.zVal) →
      (vkCad3dDedupZRootsAux acc rest).length ≤ acc.length + rest.length ∧
      (∀ r ∈ vkCad3dDedupZRootsAux acc rest, r ∈ acc ∨ r ∈ rest) ∧
      (∀ z : Int, (∃ r ∈ vkCad3dDedupZRootsAux acc rest, r.zVal = z) ↔
        (∃ r ∈ acc, r.zVal = z) ∨ (∃ r ∈ rest, r.zVal = z)) ∧
      (∀ i j (hi : i < (vkCad3dDedupZRootsAux acc rest).length)
        (hj : j < (vkCad3dDedupZRootsAux acc rest).length),
        i < j → ((vkCad3dDedupZRootsAux acc rest)[i]'hi).zVal <
          ((vkCad3dDedupZRootsAux acc rest)[j]'hj).zVal) := by
    intro rest; induction rest with
    | nil =>
      intro acc hAcc _ _
      exact ⟨by simp [vkCad3dDedupZRootsAux], fun r hr => Or.inl hr,
        fun z => by simp [vkCad3dDedupZRootsAux], hAcc⟩
    | cons x r ih =>
      intro acc hAcc hRest hLe
      have hR' : ∀ i j (hi : i < r.length) (hj : j < r.length), i < j →
          (r[i]'hi).zVal ≤ (r[j]'hj).zVal :=
        fun i j hi hj hij => hRest (i + 1) (j + 1) (Nat.succ_lt_succ hi) (Nat.succ_lt_succ hj)
          (Nat.succ_lt_succ hij)
      have hxLeR : ∀ b ∈ r, x.zVal ≤ b.zVal := fun b hb => by
        obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hb
        exact hRest 0 (j + 1) (Nat.zero_lt_succ _) (Nat.succ_lt_succ hj) (Nat.zero_lt_succ _)
      by_cases hAccNil : acc = []
      · subst hAccNil
        have hStep : vkCad3dDedupZRootsAux [] (x :: r) = vkCad3dDedupZRootsAux [x] r := rfl
        have hRec := ih [x] (fun i j hi hj hij => by simp at hi hj; omega) hR'
          (fun a ha b hb => by simp at ha; subst ha; exact hxLeR b hb)
        rw [hStep]
        refine ⟨by have := hRec.1; simp at this ⊢; omega,
          fun v hv => (hRec.2.1 v hv).elim
            (fun h => by simp at h; subst h; exact Or.inr (List.mem_cons_self ..))
            (fun h => Or.inr (List.mem_cons_of_mem x h)),
          fun z => by
            rw [hRec.2.2.1]; simp only [List.not_mem_nil, false_and, exists_false, false_or,
              List.mem_cons, or_false]
            exact ⟨fun h => h.elim (fun ⟨w, hw, hz⟩ => ⟨w, Or.inl hw, hz⟩)
              (fun ⟨w, hw, hz⟩ => ⟨w, Or.inr hw, hz⟩),
              fun ⟨w, hw, hz⟩ => hw.elim (fun h => Or.inl ⟨w, h, hz⟩) (fun h => Or.inr ⟨w, h, hz⟩)⟩,
          hRec.2.2.2⟩
      · have hPos : 0 < acc.length := List.length_pos_iff.mpr hAccNil
        let last := acc[acc.length - 1]'(Nat.sub_lt hPos Nat.zero_lt_one)
        have hL : acc.getLast? = some last := by
          rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem (Nat.sub_lt hPos Nat.zero_lt_one)]
        have hLastMem : last ∈ acc := List.getElem_mem _
        have hLastLeX : last.zVal ≤ x.zVal := hLe last hLastMem x (List.mem_cons_self ..)
        by_cases heq : last.zVal = x.zVal
        · have hStep : vkCad3dDedupZRootsAux acc (x :: r) = vkCad3dDedupZRootsAux acc r := by
            change (match acc.getLast? with
              | none => vkCad3dDedupZRootsAux [x] r
              | some l => if l.zVal = x.zVal then vkCad3dDedupZRootsAux acc r
                else vkCad3dDedupZRootsAux (acc ++ [x]) r) = _
            rw [hL]; dsimp only; simp only [heq, ↓reduceIte]
          have hRec := ih acc hAcc hR' (fun a ha b hb => hLe a ha b (List.mem_cons_of_mem x hb))
          rw [hStep]
          refine ⟨by have := hRec.1; simp; omega,
            fun v hv => (hRec.2.1 v hv).elim Or.inl (fun h => Or.inr (List.mem_cons_of_mem x h)),
            fun z => by
              rw [hRec.2.2.1]
              exact ⟨fun h => h.elim Or.inl (fun ⟨w, hw, hz⟩ => Or.inr ⟨w,
                List.mem_cons_of_mem x hw, hz⟩),
                fun h => h.elim Or.inl (fun ⟨w, hw, hz⟩ => (List.mem_cons.mp hw).elim
                  (fun hwx => Or.inl ⟨last, hLastMem, by rw [heq, ← hwx, hz]⟩)
                  (fun hwr => Or.inr ⟨w, hwr, hz⟩))⟩,
            hRec.2.2.2⟩
        · have hStep : vkCad3dDedupZRootsAux acc (x :: r) = vkCad3dDedupZRootsAux (acc ++ [x]) r :=
          by
            change (match acc.getLast? with
              | none => vkCad3dDedupZRootsAux [x] r
              | some l => if l.zVal = x.zVal then vkCad3dDedupZRootsAux acc r
                else vkCad3dDedupZRootsAux (acc ++ [x]) r) = _
            rw [hL]; dsimp only; simp only [heq, ↓reduceIte]
          have hAcc' : ∀ i j (hi : i < (acc ++ [x]).length) (hj : j < (acc ++ [x]).length),
              i < j → ((acc ++ [x])[i]'hi).zVal < ((acc ++ [x])[j]'hj).zVal := by
            intro i j hi hj hij
            by_cases hjA : j < acc.length
            · rw [List.getElem_append_left (by omega), List.getElem_append_left hjA]
              exact hAcc i j (by omega) hjA hij
            · have hje : j = acc.length := by simp at hj; omega
              subst hje
              rw [List.getElem_append_left (by omega), List.getElem_append_right (Nat.le_refl _)]
              simp only [Nat.sub_self, List.getElem_cons_zero]
              by_cases hil : i = acc.length - 1
              · subst hil; change last.zVal < x.zVal; omega
              · have h1 :=
                hAcc i (acc.length - 1) (by omega) (Nat.sub_lt hPos Nat.zero_lt_one) (by omega)
                change (acc[i]'(by omega)).zVal < last.zVal at h1; omega
          have hLe' : ∀ a ∈ acc ++ [x], ∀ b ∈ r, a.zVal ≤ b.zVal := fun a ha b hb => by
            rcases List.mem_append.mp ha with ha1 | ha2
            · exact hLe a ha1 b (List.mem_cons_of_mem x hb)
            · simp at ha2; subst ha2; exact hxLeR b hb
          have hRec := ih (acc ++ [x]) hAcc' hR' hLe'
          rw [hStep]
          refine ⟨by have := hRec.1; simp at this ⊢; omega,
            fun v hv => (hRec.2.1 v hv).elim
              (fun h => (List.mem_append.mp h).elim Or.inl
                (fun h2 => by simp at h2; subst h2; exact Or.inr (List.mem_cons_self ..)))
              (fun h => Or.inr (List.mem_cons_of_mem x h)),
            fun z => by
              rw [hRec.2.2.1]
              constructor
              · rintro (⟨w, hw, hz⟩ | ⟨w, hw, hz⟩)
                · rcases List.mem_append.mp hw with h1 | h2
                  · exact Or.inl ⟨w, h1, hz⟩
                  · simp at h2; subst h2; exact Or.inr ⟨w, List.mem_cons_self .., hz⟩
                · exact Or.inr ⟨w, List.mem_cons_of_mem x hw, hz⟩
              · rintro (⟨w, hw, hz⟩ | ⟨w, hw, hz⟩)
                · exact Or.inl ⟨w, List.mem_append_left _ hw, hz⟩
                · rcases List.mem_cons.mp hw with rfl | hwr
                  · exact Or.inl ⟨w, List.mem_append_right _ (List.mem_cons_self ..), hz⟩
                  · exact Or.inr ⟨w, hwr, hz⟩,
            hRec.2.2.2⟩
  have hD := hDedup (vkCad3dSortZRoots xs) [] (fun _ _ hi => by simp at hi) hSort.2.2
    (fun _ h => absurd h List.not_mem_nil)
  refine ⟨by have := hD.1; simp [hSort.1] at this; exact this,
    fun r hr => (hSort.2.1 r).mp ((hD.2.1 r hr).resolve_left (fun h => absurd h List.not_mem_nil)),
    fun z => by
      unfold vkCad3dSortDedupZRoots
      rw [hD.2.2.1]; simp only [List.not_mem_nil, false_and, exists_false, false_or]
      exact ⟨fun ⟨r, hr, hz⟩ => ⟨r, (hSort.2.1 r).mp hr, hz⟩,
        fun ⟨r, hr, hz⟩ => ⟨r, (hSort.2.1 r).mpr hr, hz⟩⟩,
    hD.2.2.2⟩

/-! ## 3. Linear & Quadratic `z`-Root Soundness & Completeness Across Planes, Spheres, & Cylinders
-/

private theorem vcac_cross_eq_of_valid {s : VkabSurfModel} (hVal : VkabSurfValid s) :
    let sc : Int := (s.frameScale : Int)
    (s.uy * s.vz - s.uz * s.vy = sc * s.wx ∧
     s.uz * s.vx - s.ux * s.vz = sc * s.wy ∧
     s.ux * s.vy - s.uy * s.vx = sc * s.wz) ∧
    (s.vy * s.wz - s.vz * s.wy = sc * s.ux ∧
     s.vz * s.wx - s.vx * s.wz = sc * s.uy ∧
     s.vx * s.wy - s.vy * s.wx = sc * s.uz) ∧
    (s.wy * s.uz - s.wz * s.uy = sc * s.vx ∧
     s.wz * s.ux - s.wx * s.uz = sc * s.vy ∧
     s.wx * s.uy - s.wy * s.ux = sc * s.vz) := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    hUU, hVV, hWW, hUV0, hVW0, hWU0, hDet, _⟩ := hVal
  let sc : Int := (s.frameScale : Int)
  have hZero3 : ∀ a b c : Int, a * a + b * b + c * c = 0 → a = 0 ∧ b = 0 ∧ c = 0 := by
    intro a b c h
    have ha := vcac_int_sq_nonneg a; have hb := vcac_int_sq_nonneg b
    have hc := vcac_int_sq_nonneg c
    exact ⟨(Int.mul_eq_zero.mp (by omega : a * a = 0)).elim id id,
      (Int.mul_eq_zero.mp (by omega : b * b = 0)).elim id id,
      (Int.mul_eq_zero.mp (by omega : c * c = 0)).elim id id⟩
  have hLag3 : ∀ a1 a2 a3 b1 b2 b3 c1 c2 c3 sc : Int,
      a1 * a1 + a2 * a2 + a3 * a3 = sc * sc →
      b1 * b1 + b2 * b2 + b3 * b3 = sc * sc →
      c1 * c1 + c2 * c2 + c3 * c3 = sc * sc →
      a1 * b1 + a2 * b2 + a3 * b3 = 0 →
      (a2 * b3 - a3 * b2) * c1 + (a3 * b1 - a1 * b3) * c2 + (a1 * b2 - a2 * b1) * c3 =
        sc * sc * sc →
      a2 * b3 - a3 * b2 = sc * c1 ∧ a3 * b1 - a1 * b3 = sc * c2 ∧ a1 * b2 - a2 * b1 = sc * c3 := by
    intro a1 a2 a3 b1 b2 b3 c1 c2 c3 sc ha hb hc hab hdet
    have hL : (a2 * b3 - a3 * b2) * (a2 * b3 - a3 * b2) +
        (a3 * b1 - a1 * b3) * (a3 * b1 - a1 * b3) +
        (a1 * b2 - a2 * b1) * (a1 * b2 - a2 * b1) =
        (a1 * a1 + a2 * a2 + a3 * a3) * (b1 * b1 + b2 * b2 + b3 * b3) -
        (a1 * b1 + a2 * b2 + a3 * b3) * (a1 * b1 + a2 * b2 + a3 * b3) := by grind
    have hSum : ((a2 * b3 - a3 * b2) - sc * c1) * ((a2 * b3 - a3 * b2) - sc * c1) +
        ((a3 * b1 - a1 * b3) - sc * c2) * ((a3 * b1 - a1 * b3) - sc * c2) +
        ((a1 * b2 - a2 * b1) - sc * c3) * ((a1 * b2 - a2 * b1) - sc * c3) = 0 := by
      have hExp : ((a2 * b3 - a3 * b2) - sc * c1) * ((a2 * b3 - a3 * b2) - sc * c1) +
          ((a3 * b1 - a1 * b3) - sc * c2) * ((a3 * b1 - a1 * b3) - sc * c2) +
          ((a1 * b2 - a2 * b1) - sc * c3) * ((a1 * b2 - a2 * b1) - sc * c3) =
          ((a2 * b3 - a3 * b2) * (a2 * b3 - a3 * b2) +
           (a3 * b1 - a1 * b3) * (a3 * b1 - a1 * b3) +
           (a1 * b2 - a2 * b1) * (a1 * b2 - a2 * b1)) -
          2 * sc * ((a2 * b3 - a3 * b2) * c1 + (a3 * b1 - a1 * b3) * c2 +
            (a1 * b2 - a2 * b1) * c3) +
          sc * sc * (c1 * c1 + c2 * c2 + c3 * c3) := by grind
      rw [hExp, hL, ha, hb, hc, hab, hdet]; grind
    have h0 := hZero3 _ _ _ hSum
    exact ⟨by omega, by omega, by omega⟩
  have hDet2 : (s.vy * s.wz - s.vz * s.wy) * s.ux + (s.vz * s.wx - s.vx * s.wz) * s.uy +
      (s.vx * s.wy - s.vy * s.wx) * s.uz = sc * sc * sc := by rw [← hDet]; grind
  have hDet3 : (s.wy * s.uz - s.wz * s.uy) * s.vx + (s.wz * s.ux - s.wx * s.uz) * s.vy +
      (s.wx * s.uy - s.wy * s.ux) * s.vz = sc * sc * sc := by rw [← hDet]; grind
  exact ⟨hLag3 _ _ _ _ _ _ _ _ _ sc hUU hVV hWW hUV0 hDet,
    hLag3 _ _ _ _ _ _ _ _ _ sc hVV hWW hUU hVW0 hDet2,
    hLag3 _ _ _ _ _ _ _ _ _ sc hWW hUU hVV hWU0 hDet3⟩

/-- **Linear & Quadratic `z`-Root Soundness & Completeness
(`vkCad3d_quad_z_roots_sound_and_complete`)**:
At any `q = 2` sample `(sxQ/2, syQ/2)`:
1. Axis-aligned z-planes: exact root `z = s.cz` emitted verbatim by `vkCad3dSurfCellZ`.
2. Spheres: exact negative-discriminant root exclusion (`> 0` for all `z`) + `quadCeilHalf`
   completeness (`|z - cz| ≤ h` for every real root).
3. Cylinders: exact Lagrange cross-product discriminant root exclusion (`dCyl < 0 →
  > 0` for all `z`). -/
theorem vkCad3d_quad_z_roots_sound_and_complete
    {s : VkabSurfModel} (hVal : VkabSurfValid s)
    {sxQ syQ : Int} (_hx : -(32768 : Int) ≤ sxQ ∧ sxQ ≤ 32768)
    (_hy : -(32768 : Int) ≤ syQ ∧ syQ ≤ 32768) :
    let xR : CReal := CReal.ofRat (sxQ : Rat) / (2 : CReal)
    let yR : CReal := CReal.ofRat (syQ : Rat) / (2 : CReal)
    let dx := sxQ - 2 * s.cx
    let dy := syQ - 2 * s.cy
    (VkCad3dAxisPlane s → s.wz ≠ 0 →
      (∀ z : CReal, vkabSurfEvalReal s (xR, yR, z) = (0 : CReal) ↔ z = CReal.ofRat (s.cz : Rat)) ∧
      { zVal := s.cz, surfId := s.surfId } ∈ vkCad3dSurfCellZ s sxQ syQ) ∧
    (s.kind = vkabSurfSphere →
      let d := 4 * s.r1 * s.r1 - dx * dx - dy * dy
      (d < 0 → ∀ z : CReal, (0 : CReal) < vkabSurfEvalReal s (xR, yR, z)) ∧
      (0 < d → ∀ z : CReal, vkabSurfEvalReal s (xR, yR, z) = (0 : CReal) →
        let h : Int := (vkCad3dQuadCeilHalf d.natAbs : Int)
        CReal.ofRat ((s.cz - h : Int) : Rat) ≤ z ∧ z ≤ CReal.ofRat ((s.cz + h : Int) : Rat))) ∧
    (s.kind = vkabSurfCylinder →
      let a := s.uz * s.uz + s.vz * s.vz
      let dCyl := 4 * a * s.r1 * s.r1 - (s.wx * dy - s.wy * dx) * (s.wx * dy - s.wy * dx)
      0 < a → dCyl < 0 → ∀ z : CReal, (0 : CReal) < vkabSurfEvalReal s (xR, yR, z)) := by
  have hCross := vcac_cross_eq_of_valid hVal
  obtain ⟨_, _, hSc1, _, _, _, _, _, _, _, _, _, _, _, _, _, hR1, _,
    hUU, hVV, hWW, hUV0, hVW0, hWU0, hDet, _⟩ := hVal
  have h2ne : (2 : CReal) ≠ 0 := ((vcac_ofRat_lt_iff 0 2).mpr (by decide)).2.symm
  have hScPos : (0 : CReal) < CReal.ofRat ((s.frameScale : Int) : Rat) :=
    (vcac_ofRat_lt_iff 0 _).mpr (Rat.intCast_pos.mpr (Int.ofNat_lt.mpr hSc1))
  refine ⟨?_, ?_, ?_⟩
  · intro hAx hwz
    have hxy0 : s.wx = 0 ∧ s.wy = 0 := by
      rcases hAx.2.2.2.2.2.2.2.2.2 with ⟨_, h0, _⟩ | ⟨_, h0, _⟩ | ⟨h1, h2, _⟩
      · exact absurd h0 hwz
      · exact absurd h0 hwz
      · exact ⟨h1, h2⟩
    constructor
    · intro z; unfold vkabSurfEvalReal; simp only [hAx.2.1, ↓reduceIte, hxy0.1, hxy0.2]
      have h0R : CReal.ofRat ((0 : Int) : Rat) = (0 : CReal) := rfl
      have hwzR : CReal.ofRat (s.wz : Rat) ≠ (0 : CReal) := fun h =>
        hwz (Rat.intCast_inj.mp (CReal.ofRat_inj.mp h))
      rw [h0R, CReal.mul_zero, CReal.mul_zero, CReal.add_zero, CReal.zero_add]
      exact ⟨fun h => CReal.sub_eq_zero_iff.mp ((CReal.mul_eq_zero_iff.mp h).resolve_right hwzR),
        fun h => by rw [h, CReal.sub_self, CReal.zero_mul]⟩
    · unfold vkCad3dSurfCellZ
      simp only [hAx.2.1, ↓reduceIte, ne_eq, hwz, not_false_eq_true, hxy0.1, hxy0.2,
        Int.mul_zero, Int.add_zero, Int.sub_zero]
      have hDiv : vkCad3dFloorDiv
          (if 2 * s.wz < 0 then -(2 * s.cz * s.wz) else 2 * s.cz * s.wz)
          (if 2 * s.wz < 0 then (-(2 * s.wz)).natAbs else (2 * s.wz).natAbs) = s.cz := by
        have hcomm : 2 * s.cz * s.wz = 2 * s.wz * s.cz := by grind
        rw [hcomm]; exact vcac_floorDiv_exact_mul s.cz s.wz hwz
      rw [hDiv]; unfold vkCad3dPushZRootIfIn
      have hczB : -vkCad3dZRootBound ≤ s.cz ∧ s.cz ≤ vkCad3dZRootBound := by
        have := hAx.2.2.2.2.2.2.2.1; have := hAx.2.2.2.2.2.2.2.2.1; omega
      simp [hczB]
  · intro hSph
    let sc : Int := (s.frameScale : Int)
    have hscNe : sc ≠ 0 := by omega
    have hCancel : ∀ v : Int, sc * v = 0 → v = 0 := fun v hv =>
      (Int.mul_eq_zero.mp hv).resolve_left hscNe
    have hCol :
        s.ux * s.ux + s.vx * s.vx + s.wx * s.wx = sc * sc ∧
        s.uy * s.uy + s.vy * s.vy + s.wy * s.wy = sc * sc ∧
        s.uz * s.uz + s.vz * s.vz + s.wz * s.wz = sc * sc ∧
        s.ux * s.uy + s.vx * s.vy + s.wx * s.wy = 0 ∧
        s.uy * s.uz + s.vy * s.vz + s.wy * s.wz = 0 ∧
        s.uz * s.ux + s.vz * s.vx + s.wz * s.wx = 0 := by
      rcases hCross with ⟨hUV, hVW, hWU⟩
      refine ⟨Int.sub_eq_zero.mp (hCancel _ (by
          have : sc * (s.ux * s.ux + s.vx * s.vx + s.wx * s.wx - sc * sc) =
              s.ux * (sc * s.ux) + s.vx * (sc * s.vx) + s.wx * (sc * s.wx) - sc * sc * sc := by
                grind
          rw [this, ← hVW.1, ← hWU.1, ← hUV.1, ← hDet]; grind)),
        Int.sub_eq_zero.mp (hCancel _ (by
          have : sc * (s.uy * s.uy + s.vy * s.vy + s.wy * s.wy - sc * sc) =
              s.uy * (sc * s.uy) + s.vy * (sc * s.vy) + s.wy * (sc * s.wy) - sc * sc * sc := by
                grind
          rw [this, ← hVW.2.1, ← hWU.2.1, ← hUV.2.1, ← hDet]; grind)),
        Int.sub_eq_zero.mp (hCancel _ (by
          have : sc * (s.uz * s.uz + s.vz * s.vz + s.wz * s.wz - sc * sc) =
              s.uz * (sc * s.uz) + s.vz * (sc * s.vz) + s.wz * (sc * s.wz) - sc * sc * sc := by
                grind
          rw [this, ← hVW.2.2, ← hWU.2.2, ← hUV.2.2, ← hDet]; grind)),
        hCancel _ (by
          have : sc * (s.ux * s.uy + s.vx * s.vy + s.wx * s.wy) =
              s.ux * (sc * s.uy) + s.vx * (sc * s.vy) + s.wx * (sc * s.wy) := by grind
          rw [this, ← hVW.2.1, ← hWU.2.1, ← hUV.2.1]; grind),
        hCancel _ (by
          have : sc * (s.uy * s.uz + s.vy * s.vz + s.wy * s.wz) =
              s.uy * (sc * s.uz) + s.vy * (sc * s.vz) + s.wy * (sc * s.wz) := by grind
          rw [this, ← hVW.2.2, ← hWU.2.2, ← hUV.2.2]; grind),
        hCancel _ (by
          have : sc * (s.uz * s.ux + s.vz * s.vx + s.wz * s.wx) =
              s.uz * (sc * s.ux) + s.vz * (sc * s.vx) + s.wz * (sc * s.wx) := by grind
          rw [this, ← hVW.1, ← hWU.1, ← hUV.1]; grind)⟩
    have hLift : ∀ a b : Int, a = b → CReal.ofRat (a : Rat) = CReal.ofRat (b : Rat) :=
      fun _ _ h => congrArg (fun v : Int => CReal.ofRat (v : Rat)) h
    have hC1 := hLift _ _ hCol.1; have hC2 := hLift _ _ hCol.2.1; have hC3 := hLift _ _ hCol.2.2.1
    have hC12 := hLift _ _ hCol.2.2.2.1; have hC23 := hLift _ _ hCol.2.2.2.2.1
    have hC31 := hLift _ _ hCol.2.2.2.2.2
    simp only [Rat.intCast_add, Rat.intCast_mul, CReal.ofRat_add,
      CReal.ofRat_mul] at hC1 hC2 hC3 hC12 hC23 hC31
    have hSphEval : ∀ z : CReal,
        vkabSurfEvalReal s (CReal.ofRat (sxQ : Rat) / (2 : CReal),
          CReal.ofRat (syQ : Rat) / (2 : CReal), z) =
        CReal.ofRat (sc : Rat) * CReal.ofRat (sc : Rat) *
          (((CReal.ofRat (sxQ : Rat) / (2 : CReal) - CReal.ofRat (s.cx : Rat)) *
            (CReal.ofRat (sxQ : Rat) / (2 : CReal) - CReal.ofRat (s.cx : Rat)) +
            (CReal.ofRat (syQ : Rat) / (2 : CReal) - CReal.ofRat (s.cy : Rat)) *
            (CReal.ofRat (syQ : Rat) / (2 : CReal) - CReal.ofRat (s.cy : Rat)) +
            (z - CReal.ofRat (s.cz : Rat)) * (z - CReal.ofRat (s.cz : Rat))) -
            CReal.ofRat (s.r1 : Rat) * CReal.ofRat (s.r1 : Rat)) := by
      intro z; unfold vkabSurfEvalReal
      simp only [hSph, show vkabSurfSphere ≠ vkabSurfPlane by decide,
        show vkabSurfSphere ≠ vkabSurfCylinder by decide,
        show vkabSurfSphere ≠ vkabSurfCone by decide, ↓reduceIte]
      have h0R : CReal.ofRat ((0 : Int) : Rat) = (0 : CReal) := rfl
      rw [h0R] at hC12 hC23 hC31; grind
    have hSc2Pos : (0 : CReal) < CReal.ofRat (sc : Rat) * CReal.ofRat (sc : Rat) := by
      have := vcac_mul_lt_left hScPos hScPos; rwa [CReal.mul_zero] at this
    have h4Eq : ∀ z : CReal,
        (4 : CReal) *
          (((CReal.ofRat (sxQ : Rat) / (2 : CReal) - CReal.ofRat (s.cx : Rat)) *
            (CReal.ofRat (sxQ : Rat) / (2 : CReal) - CReal.ofRat (s.cx : Rat)) +
            (CReal.ofRat (syQ : Rat) / (2 : CReal) - CReal.ofRat (s.cy : Rat)) *
            (CReal.ofRat (syQ : Rat) / (2 : CReal) - CReal.ofRat (s.cy : Rat)) +
            (z - CReal.ofRat (s.cz : Rat)) * (z - CReal.ofRat (s.cz : Rat))) -
            CReal.ofRat (s.r1 : Rat) * CReal.ofRat (s.r1 : Rat)) =
        (4 : CReal) * ((z - CReal.ofRat (s.cz : Rat)) * (z - CReal.ofRat (s.cz : Rat))) -
          CReal.ofRat ((4 * s.r1 * s.r1 - (sxQ - 2 * s.cx) * (sxQ - 2 * s.cx) -
            (syQ - 2 * s.cy) * (syQ - 2 * s.cy) : Int) : Rat) := by
      intro z; have h2i : (2 : CReal) * (2 : CReal)⁻¹ = 1 := CReal.mul_inv_cancel h2ne
      rw [CReal.div_eq_mul_inv, CReal.div_eq_mul_inv]
      simp only [Rat.intCast_sub, Rat.intCast_mul, CReal.ofRat_sub, CReal.ofRat_mul]
      have h2c : CReal.ofRat ((2 : Int) : Rat) = (2 : CReal) := rfl
      have h4c : CReal.ofRat ((4 : Int) : Rat) = (4 : CReal) := rfl
      rw [h2c, h4c]; grind
    constructor
    · intro hdNeg z; rw [hSphEval z]
      have hSq := CReal.sq_nonneg (z - CReal.ofRat (s.cz : Rat))
      have hdR : CReal.ofRat ((4 * s.r1 * s.r1 - (sxQ - 2 * s.cx) * (sxQ - 2 * s.cx) -
          (syQ - 2 * s.cy) * (syQ - 2 * s.cy) : Int) : Rat) < (0 : CReal) :=
        (vcac_ofRat_lt_iff _ 0).mpr (Rat.intCast_lt_intCast.mpr hdNeg)
      have h4 := h4Eq z
      have hInnerPos : (0 : CReal) <
          ((CReal.ofRat (sxQ : Rat) / (2 : CReal) - CReal.ofRat (s.cx : Rat)) *
           (CReal.ofRat (sxQ : Rat) / (2 : CReal) - CReal.ofRat (s.cx : Rat)) +
           (CReal.ofRat (syQ : Rat) / (2 : CReal) - CReal.ofRat (s.cy : Rat)) *
           (CReal.ofRat (syQ : Rat) / (2 : CReal) - CReal.ofRat (s.cy : Rat)) +
           (z - CReal.ofRat (s.cz : Rat)) * (z - CReal.ofRat (s.cz : Rat))) -
           CReal.ofRat (s.r1 : Rat) * CReal.ofRat (s.r1 : Rat) := by grind
      have := vcac_mul_lt_left hInnerPos hSc2Pos; rwa [CReal.mul_zero] at this
    · intro hdPos z hz0
      rw [hSphEval z] at hz0
      have hInner0 := (CReal.mul_eq_zero_iff.mp hz0).resolve_left hSc2Pos.2.symm
      have h4 := h4Eq z; rw [hInner0, CReal.mul_zero] at h4
      have hdLt64 : (4 * s.r1 * s.r1 - (sxQ - 2 * s.cx) * (sxQ - 2 * s.cx) -
          (syQ - 2 * s.cy) * (syQ - 2 * s.cy)).natAbs < 2 ^ 64 := by
        unfold vkabInCoord vkabCoordBound at hR1
        have h1 : s.r1 * s.r1 ≤ 16384 * 16384 := by
          have hle : s.r1.natAbs ≤ 16384 := by omega
          have hsq := Nat.mul_le_mul hle hle
          have hEq : s.r1 * s.r1 = ((s.r1.natAbs * s.r1.natAbs : Nat) : Int) := by
            have := Int.natAbs_mul_self (a := s.r1); omega
          rw [hEq]; exact Int.ofNat_le.mpr hsq
        have h4 : 4 * s.r1 * s.r1 ≤ 4 * (16384 * 16384) := by
          have : 4 * s.r1 * s.r1 = 4 * (s.r1 * s.r1) := Int.mul_assoc ..
          omega
        have h2 := vcac_int_sq_nonneg (sxQ - 2 * s.cx)
        have h3 := vcac_int_sq_nonneg (syQ - 2 * s.cy)
        omega
      have hCeil := (vkCad3d_quad_ceil_half_bounds (by omega) hdLt64).1
      let h := vkCad3dQuadCeilHalf (4 * s.r1 * s.r1 - (sxQ - 2 * s.cx) * (sxQ - 2 * s.cx) -
        (syQ - 2 * s.cy) * (syQ - 2 * s.cy)).natAbs
      have hLeI : (4 * s.r1 * s.r1 - (sxQ - 2 * s.cx) * (sxQ - 2 * s.cx) -
          (syQ - 2 * s.cy) * (syQ - 2 * s.cy)) ≤ 4 * (h : Int) * (h : Int) := by
        have hnat : ((4 * h * h : Nat) : Int) = 4 * (h : Int) * (h : Int) := by
          rw [Int.natCast_mul, Int.natCast_mul]; rfl
        have hdn : (4 * s.r1 * s.r1 - (sxQ - 2 * s.cx) * (sxQ - 2 * s.cx) -
            (syQ - 2 * s.cy) * (syQ - 2 * s.cy)) =
            ((4 * s.r1 * s.r1 - (sxQ - 2 * s.cx) * (sxQ - 2 * s.cx) -
              (syQ - 2 * s.cy) * (syQ - 2 * s.cy)).natAbs : Int) :=
          (Int.natAbs_of_nonneg (by omega)).symm
        rw [hdn, ← hnat]; exact Int.ofNat_le.mpr hCeil
      have hLeR := (CReal.ofRat_le_iff _ _).mpr (Rat.intCast_le_intCast.mpr hLeI)
      simp only [Rat.intCast_mul, CReal.ofRat_mul] at hLeR
      have h4c : CReal.ofRat ((4 : Int) : Rat) = (4 : CReal) := rfl
      rw [h4c] at hLeR
      have hhNn : (0 : CReal) ≤ CReal.ofRat ((h : Int) : Rat) :=
        (CReal.ofRat_le_iff 0 _).mpr (Rat.intCast_nonneg.mpr (Int.natCast_nonneg h))
      have hBnd : -CReal.ofRat ((h : Int) : Rat) ≤ z - CReal.ofRat (s.cz : Rat) ∧
          z - CReal.ofRat (s.cz : Rat) ≤ CReal.ofRat ((h : Int) : Rat) := by
        constructor
        · apply Classical.byContradiction; intro hlt
          have h1 : CReal.ofRat ((h : Int) : Rat) < -(z - CReal.ofRat (s.cz : Rat)) := by grind
          have h2 := vcac_mul_lt_left h1 (by grind : (0 : CReal) < -(z - CReal.ofRat (s.cz : Rat)))
          have h3 := CReal.mul_le_mul_of_nonneg_right h1.1 hhNn; grind
        · apply Classical.byContradiction; intro hlt
          have h1 : CReal.ofRat ((h : Int) : Rat) < z - CReal.ofRat (s.cz : Rat) := by grind
          have h2 := vcac_mul_lt_left h1 (by grind : (0 : CReal) < z - CReal.ofRat (s.cz : Rat))
          have h3 := CReal.mul_le_mul_of_nonneg_right h1.1 hhNn; grind
      simp only [Rat.intCast_sub, Rat.intCast_add, CReal.ofRat_sub, CReal.ofRat_add]; grind
  · intro hCyl; dsimp only; intro haPos hdCylNeg z
    let sc : Int := (s.frameScale : Int)
    have hUV := hCross.1
    unfold vkabSurfEvalReal
    simp only [hCyl, show vkabSurfCylinder ≠ vkabSurfPlane by decide, ↓reduceIte]
    have h4aPos : (0 : CReal) < (4 : CReal) * CReal.ofRat ((s.uz * s.uz +
      s.vz * s.vz : Int) : Rat) := by
      have h1 : (0 : CReal) < CReal.ofRat ((s.uz * s.uz + s.vz * s.vz : Int) : Rat) :=
        (vcac_ofRat_lt_iff 0 _).mpr (Rat.intCast_pos.mpr haPos)
      have h4 : (0 : CReal) < (4 : CReal) := (vcac_ofRat_lt_iff 0 4).mpr (by decide)
      have := vcac_mul_lt_left h1 h4; rwa [CReal.mul_zero] at this
    have hCrossEq : (sxQ - 2 * s.cx) * (s.ux * s.vz - s.vx * s.uz) +
        (syQ - 2 * s.cy) * (s.uy * s.vz - s.vy * s.uz) =
        sc * (s.wx * (syQ - 2 * s.cy) - s.wy * (sxQ - 2 * s.cx)) := by grind
    have hSc2Pos : (0 : CReal) < CReal.ofRat (sc : Rat) * CReal.ofRat (sc : Rat) := by
      have := vcac_mul_lt_left hScPos hScPos; rwa [CReal.mul_zero] at this
    have hDnegR : CReal.ofRat ((4 * (s.uz * s.uz + s.vz * s.vz) * s.r1 * s.r1 -
        (s.wx * (syQ - 2 * s.cy) - s.wy * (sxQ - 2 * s.cx)) *
        (s.wx * (syQ - 2 * s.cy) - s.wy * (sxQ - 2 * s.cx)) : Int) : Rat) < (0 : CReal) :=
      (vcac_ofRat_lt_iff _ 0).mpr (Rat.intCast_lt_intCast.mpr hdCylNeg)
    let lx :=
      (CReal.ofRat (sxQ : Rat) / (2 : CReal) - CReal.ofRat (s.cx : Rat)) * CReal.ofRat (s.ux : Rat)
      +
      (CReal.ofRat (syQ : Rat) / (2 : CReal) - CReal.ofRat (s.cy : Rat)) * CReal.ofRat (s.uy : Rat)
        +
      (z - CReal.ofRat (s.cz : Rat)) * CReal.ofRat (s.uz : Rat)
    let ly :=
      (CReal.ofRat (sxQ : Rat) / (2 : CReal) - CReal.ofRat (s.cx : Rat)) * CReal.ofRat (s.vx : Rat)
      +
      (CReal.ofRat (syQ : Rat) / (2 : CReal) - CReal.ofRat (s.cy : Rat)) * CReal.ofRat (s.vy : Rat)
        +
      (z - CReal.ofRat (s.cz : Rat)) * CReal.ofRat (s.vz : Rat)
    have h2i : (2 : CReal) * (2 : CReal)⁻¹ = 1 := CReal.mul_inv_cancel h2ne
    have hCrossR : (2 : CReal) * (lx * CReal.ofRat (s.vz : Rat) - ly * CReal.ofRat (s.uz : Rat)) =
        CReal.ofRat (sc : Rat) * CReal.ofRat ((s.wx * (syQ - 2 * s.cy) - s.wy * (sxQ - 2 * s.cx) :
          Int) : Rat) := by
      have hLift := congrArg (fun v : Int => CReal.ofRat (v : Rat)) hCrossEq
      simp only [Rat.intCast_add, Rat.intCast_sub, Rat.intCast_mul, CReal.ofRat_add,
        CReal.ofRat_sub, CReal.ofRat_mul] at hLift ⊢
      have h2c : CReal.ofRat ((2 : Int) : Rat) = (2 : CReal) := rfl
      rw [h2c] at hLift ⊢; dsimp only [lx, ly]; rw [CReal.div_eq_mul_inv, CReal.div_eq_mul_inv]
      grind
    have hLagR : (4 : CReal) * CReal.ofRat ((s.uz * s.uz + s.vz * s.vz : Int) : Rat) *
        (lx * lx + ly * ly - (CReal.ofRat (sc : Rat) * CReal.ofRat (s.r1 : Rat)) *
          (CReal.ofRat (sc : Rat) * CReal.ofRat (s.r1 : Rat))) =
        ((2 : CReal) * (lx * CReal.ofRat (s.uz : Rat) + ly * CReal.ofRat (s.vz : Rat))) *
          ((2 : CReal) * (lx * CReal.ofRat (s.uz : Rat) + ly * CReal.ofRat (s.vz : Rat))) -
        (CReal.ofRat (sc : Rat) * CReal.ofRat (sc : Rat)) *
          CReal.ofRat ((4 * (s.uz * s.uz + s.vz * s.vz) * s.r1 * s.r1 -
            (s.wx * (syQ - 2 * s.cy) - s.wy * (sxQ - 2 * s.cx)) *
            (s.wx * (syQ - 2 * s.cy) - s.wy * (sxQ - 2 * s.cx)) : Int) : Rat) := by
      have hSqC : ((2 : CReal) * (lx * CReal.ofRat (s.vz : Rat) - ly * CReal.ofRat (s.uz : Rat))) *
          ((2 : CReal) * (lx * CReal.ofRat (s.vz : Rat) - ly * CReal.ofRat (s.uz : Rat))) =
          (CReal.ofRat (sc : Rat) * CReal.ofRat (sc : Rat)) *
          (CReal.ofRat ((s.wx * (syQ - 2 * s.cy) - s.wy * (sxQ - 2 * s.cx) : Int) : Rat) *
           CReal.ofRat ((s.wx * (syQ - 2 * s.cy) - s.wy * (sxQ - 2 * s.cx) : Int) : Rat)) := by
        rw [hCrossR]; grind
      have hA : CReal.ofRat ((s.uz * s.uz + s.vz * s.vz : Int) : Rat) =
          CReal.ofRat (s.uz : Rat) * CReal.ofRat (s.uz : Rat) +
          CReal.ofRat (s.vz : Rat) * CReal.ofRat (s.vz : Rat) := by
        simp only [Rat.intCast_add, Rat.intCast_mul, CReal.ofRat_add, CReal.ofRat_mul]
      have hD : CReal.ofRat ((4 * (s.uz * s.uz + s.vz * s.vz) * s.r1 * s.r1 -
            (s.wx * (syQ - 2 * s.cy) - s.wy * (sxQ - 2 * s.cx)) *
            (s.wx * (syQ - 2 * s.cy) - s.wy * (sxQ - 2 * s.cx)) : Int) : Rat) =
          (4 : CReal) * CReal.ofRat ((s.uz * s.uz + s.vz * s.vz : Int) : Rat) *
            CReal.ofRat (s.r1 : Rat) * CReal.ofRat (s.r1 : Rat) -
          CReal.ofRat ((s.wx * (syQ - 2 * s.cy) - s.wy * (sxQ - 2 * s.cx) : Int) : Rat) *
            CReal.ofRat ((s.wx * (syQ - 2 * s.cy) - s.wy * (sxQ - 2 * s.cx) : Int) : Rat) := by
        rw [Rat.intCast_sub, CReal.ofRat_sub, Rat.intCast_mul, Rat.intCast_mul, Rat.intCast_mul,
          Rat.intCast_mul, CReal.ofRat_mul, CReal.ofRat_mul, CReal.ofRat_mul, CReal.ofRat_mul]
        rfl
      have hId : (4 : CReal) * (CReal.ofRat (s.uz : Rat) * CReal.ofRat (s.uz : Rat) +
            CReal.ofRat (s.vz : Rat) * CReal.ofRat (s.vz : Rat)) * (lx * lx + ly * ly) =
          ((2 : CReal) * (lx * CReal.ofRat (s.uz : Rat) + ly * CReal.ofRat (s.vz : Rat))) *
            ((2 : CReal) * (lx * CReal.ofRat (s.uz : Rat) + ly * CReal.ofRat (s.vz : Rat))) +
          ((2 : CReal) * (lx * CReal.ofRat (s.vz : Rat) - ly * CReal.ofRat (s.uz : Rat))) *
            ((2 : CReal) * (lx * CReal.ofRat (s.vz : Rat) - ly * CReal.ofRat (s.uz : Rat))) := by
        grind
      rw [hD, CReal.mul_sub, hA, hId, hSqC]; grind
    have hSqNn :=
      CReal.sq_nonneg ((2 : CReal) * (lx * CReal.ofRat (s.uz : Rat) +
      ly * CReal.ofRat (s.vz : Rat)))
    have hProdPos : (0 : CReal) < (4 : CReal) * CReal.ofRat ((s.uz * s.uz +
      s.vz * s.vz : Int) : Rat) *
        (lx * lx + ly * ly - (CReal.ofRat (sc : Rat) * CReal.ofRat (s.r1 : Rat)) *
          (CReal.ofRat (sc : Rat) * CReal.ofRat (s.r1 : Rat))) := by
      rw [hLagR]
      have hNeg := vcac_mul_lt_left hDnegR hSc2Pos; rw [CReal.mul_zero] at hNeg
      let t := CReal.ofRat (sc : Rat) * CReal.ofRat (sc : Rat) *
        CReal.ofRat ((4 * (s.uz * s.uz + s.vz * s.vz) * s.r1 * s.r1 -
          (s.wx * (syQ - 2 * s.cy) - s.wy * (sxQ - 2 * s.cx)) *
          (s.wx * (syQ - 2 * s.cy) - s.wy * (sxQ - 2 * s.cx)) : Int) : Rat)
      let sq := ((2 : CReal) * (lx * CReal.ofRat (s.uz : Rat) + ly * CReal.ofRat (s.vz : Rat))) *
        ((2 : CReal) * (lx * CReal.ofRat (s.uz : Rat) + ly * CReal.ofRat (s.vz : Rat)))
      have hSubEq : sq - t = sq + -t := by grind
      change (0 : CReal) < sq - t; rw [hSubEq]
      have hSub : (0 : CReal) < -t := by
        refine ⟨by
          have h := CReal.add_le_add_right (-t) hNeg.1
          rwa [CReal.add_neg_cancel, CReal.zero_add] at h,
          fun heq => hNeg.2 (by
            change t = (0 : CReal)
            rw [← CReal.neg_neg t, ← heq, CReal.neg_zero])⟩
      have hAddLe : (0 : CReal) + -t ≤ sq + -t := CReal.add_le_add_right (-t) hSqNn
      rw [CReal.zero_add] at hAddLe
      exact ⟨CReal.le_trans hSub.1 hAddLe,
        fun heq => hSub.2 (CReal.le_antisymm hSub.1 (heq ▸ hAddLe))⟩
    change (0 : CReal) < lx * lx + ly * ly -
      (CReal.ofRat (sc : Rat) * CReal.ofRat (s.r1 : Rat)) *
      (CReal.ofRat (sc : Rat) * CReal.ofRat (s.r1 : Rat))
    apply Classical.byContradiction; intro hnot
    have hle0 : lx * lx + ly * ly -
        (CReal.ofRat (sc : Rat) * CReal.ofRat (s.r1 : Rat)) *
        (CReal.ofRat (sc : Rat) * CReal.ofRat (s.r1 : Rat)) ≤ (0 : CReal) := by
      rcases CReal.le_total (0 : CReal) (lx * lx + ly * ly -
        (CReal.ofRat (sc : Rat) * CReal.ofRat (s.r1 : Rat)) *
        (CReal.ofRat (sc : Rat) * CReal.ofRat (s.r1 : Rat))) with h | h
      · have hne : (0 : CReal) = lx * lx + ly * ly -
            (CReal.ofRat (sc : Rat) * CReal.ofRat (s.r1 : Rat)) *
            (CReal.ofRat (sc : Rat) * CReal.ofRat (s.r1 : Rat)) :=
          Classical.byContradiction fun hne' => hnot ⟨h, hne'⟩
        rw [← hne]; exact CReal.le_refl _
      · exact h
    have hmulLe := CReal.mul_le_mul_of_nonneg_left hle0 h4aPos.1
    rw [CReal.mul_zero] at hmulLe
    exact hProdPos.2 (CReal.le_antisymm hProdPos.1 hmulLe)

/-! ## 4. Autonomous Planar Fiber & Z-Root Completeness Helpers -/

theorem vkCad3d_collect_fiber_y_indep {sol : VkabSolidDescModel}
    (hPl : ∀ s ∈ sol.surfs, VkCad3dAxisPlane s)
    (hNoSl : ∀ nd ∈ sol.nodes, nd.op = vkabCsgLeaf → nd.hasSlab = 0)
    (sx1 sx2 : Int) : vkCad3dCollectFiberY sol sx1 = vkCad3dCollectFiberY sol sx2 := by
  unfold vkCad3dCollectFiberY; congr 1
  · apply vcac_flatMap_congr; intro s hs
    have hAx := hPl s hs; unfold vkCad3dSurfFiberY; simp only [hAx.2.1, ↓reduceIte]
    rcases hAx.2.2.2.2.2.2.2.2.2 with ⟨hwy, hwz, _⟩ | ⟨hwx, hwz, hwy⟩ | ⟨_, _, hwz⟩
    · simp [hwy, hwz]
    · simp only [hwx, hwz, Int.zero_mul, Int.sub_zero]
    · simp [hwz]
  · apply vcac_flatMap_congr; intro nd hnd; unfold vkCad3dNodeSlabFiberY
    by_cases hop : nd.op = vkabCsgLeaf <;> simp [hop, hNoSl nd hnd]

theorem vkCad3d_collect_cell_z_indep {sol : VkabSolidDescModel}
    (hPl : ∀ s ∈ sol.surfs, VkCad3dAxisPlane s)
    (hNoSl : ∀ nd ∈ sol.nodes, nd.op = vkabCsgLeaf → nd.hasSlab = 0)
    (sx1 sy1 sx2 sy2 : Int) :
    vkCad3dCollectCellZ sol sx1 sy1 = vkCad3dCollectCellZ sol sx2 sy2 := by
  unfold vkCad3dCollectCellZ; congr 1
  · apply vcac_flatMap_congr; intro s hs
    have hAx := hPl s hs; unfold vkCad3dSurfCellZ; simp only [hAx.2.1, ↓reduceIte]
    rcases hAx.2.2.2.2.2.2.2.2.2 with ⟨_, hwz, _⟩ | ⟨_, hwz, _⟩ | ⟨hwx, hwy, hwz⟩
    · simp [hwz]
    · simp [hwz]
    · simp only [hwx, hwy, Int.mul_zero, Int.add_zero, Int.sub_zero]
  · apply vcac_flatMap_congr; intro nd hnd; unfold vkCad3dNodeSlabCellZ
    by_cases hop : nd.op = vkabCsgLeaf <;> simp [hop, hNoSl nd hnd]

theorem vkCad3d_collect_cell_z_props {sol : VkabSolidDescModel}
    (hPl : ∀ s ∈ sol.surfs, VkCad3dAxisPlane s)
    (hNoSl : ∀ nd ∈ sol.nodes, nd.op = vkabCsgLeaf → nd.hasSlab = 0) (sx sy : Int) :
    ∀ r ∈ vkCad3dCollectCellZ sol sx sy, vkCad3dInZRoot r.zVal ∧ r.surfId < 2 ^ 32 := by
  intro r hr; unfold vkCad3dCollectCellZ at hr
  rcases List.mem_append.mp hr with h1 | h2
  · obtain ⟨s, hs, hrs⟩ := List.mem_flatMap.mp h1
    have hAx := hPl s hs; unfold vkCad3dSurfCellZ at hrs; simp only [hAx.2.1, ↓reduceIte] at hrs
    split at hrs
    · unfold vkCad3dPushZRootIfIn at hrs
      by_cases hB : -vkCad3dZRootBound ≤
          vkCad3dFloorDiv
            (if 2 * s.wz < 0 then -(2 * s.cz * s.wz - ((sx - 2 * s.cx) * s.wx +
              (sy - 2 * s.cy) * s.wy))
             else 2 * s.cz * s.wz - ((sx - 2 * s.cx) * s.wx + (sy - 2 * s.cy) * s.wy))
            (if 2 * s.wz < 0 then (-(2 * s.wz)).natAbs else (2 * s.wz).natAbs) ∧
          vkCad3dFloorDiv
            (if 2 * s.wz < 0 then -(2 * s.cz * s.wz - ((sx - 2 * s.cx) * s.wx +
              (sy - 2 * s.cy) * s.wy))
             else 2 * s.cz * s.wz - ((sx - 2 * s.cx) * s.wx + (sy - 2 * s.cy) * s.wy))
            (if 2 * s.wz < 0 then (-(2 * s.wz)).natAbs else (2 * s.wz).natAbs) ≤ vkCad3dZRootBound
      · simp only [hB, and_self, ↓reduceIte, List.mem_singleton] at hrs; rw [hrs]
        exact ⟨hB, hAx.2.2.1⟩
      · simp only [hB, ↓reduceIte, List.not_mem_nil] at hrs
    · simp at hrs
  · obtain ⟨nd, hnd, hrnd⟩ := List.mem_flatMap.mp h2
    unfold vkCad3dNodeSlabCellZ at hrnd
    by_cases hop : nd.op = vkabCsgLeaf
    · simp [hop, hNoSl nd hnd hop] at hrnd
    · simp [hop] at hrnd

private theorem vcac_push_if_in_zroot_mem {v x : Int} (h : x ∈ vkCad3dPushIfInZRoot v) :
    vkCad3dInZRoot x := by
  unfold vkCad3dPushIfInZRoot at h; split at h
  · rename_i hB; simp only [List.mem_singleton] at h; subst h; exact hB
  · simp at h

private theorem vcac_extract_x_in_zroot (evs : List VkCad3dRatEventModel) :
    ∀ x ∈ vkCad3dExtractXInts evs, vkCad3dInZRoot x := by
  intro x hx; obtain ⟨e, _, hxe⟩ := List.mem_flatMap.mp hx; dsimp only at hxe
  split at hxe
  · simp at hxe
  · split at hxe
    · exact vcac_push_if_in_zroot_mem hxe
    · rcases List.mem_append.mp hxe with h1 | h2
      · exact vcac_push_if_in_zroot_mem h1
      · split at h2
        · exact vcac_push_if_in_zroot_mem h2
        · simp at h2

private theorem vcac_dropLast_append_getLast {α : Type} : ∀ (l : List α) (x : α),
    l.getLast? = some x → l = l.dropLast ++ [x]
  | [], _, h => by simp at h
  | [a], x, h => by simp at h; subst h; rfl
  | a :: b :: r, x, h => by
    have h1 : (b :: r).getLast? = some x := h
    have ih := vcac_dropLast_append_getLast (b :: r) x h1
    change a :: b :: r = a :: (b :: r).dropLast ++ [x]
    rw [List.cons_append, ← ih]

private theorem vcac_sort_dedup_events_preserves_val (evs : List VkCad3dRatEventModel)
    (hVal : ∀ e ∈ evs, vkCad3dRatEventValid e) :
    ∀ e ∈ evs, ∃ e' ∈ vkCad3dSortDedupEvents evs,
      e'.num * (e.den : Int) = e.num * (e'.den : Int) ∧ vkCad3dRatEventValid e' := by
  intro e he
  have hIns : ∀ (l : List VkCad3dRatEventModel) (j : Nat), j < l.length →
      ∀ x, x ∈ vkCad3dInsertDownEv l j ↔ x ∈ l := by
    intro l j; induction j generalizing l with
    | zero => intro _ _; rfl
    | succ k ih =>
      intro hj x; unfold vkCad3dInsertDownEv; dsimp only; split
      · rw [ih _ (by unfold vkCad3dSwapEv; simp; omega)]
        exact vcac_swap_mem l k (k + 1) (by omega) hj x
      · rfl
  have hInsLen : ∀ (l : List VkCad3dRatEventModel) (j : Nat),
      (vkCad3dInsertDownEv l j).length = l.length := by
    intro l j; induction j generalizing l with
    | zero => rfl
    | succ k ih => unfold vkCad3dInsertDownEv; dsimp only; split; rw [ih]; simp [vkCad3dSwapEv]; rfl
  have hSortMem : ∀ x, x ∈ vkCad3dSortEvents evs ↔ x ∈ evs := by
    unfold vkCad3dSortEvents; split
    · intro _; rfl
    · have hAux : ∀ (rem i : Nat) (l : List VkCad3dRatEventModel), i + rem = l.length →
          ∀ x, x ∈ vkCad3dSortEventsAux l i rem ↔ x ∈ l := by
        intro rem; induction rem with
        | zero => intro _ _ _ _; rfl
        | succ r ih =>
          intro i l hlen x; unfold vkCad3dSortEventsAux
          rw [ih (i + 1) _ (by rw [hInsLen]; omega), hIns l i (by omega)]
      exact hAux (evs.length - 1) 1 evs (by omega)
  have hDedup : ∀ (rest acc : List VkCad3dRatEventModel),
      (∀ x ∈ acc, vkCad3dRatEventValid x) → (∀ x ∈ rest, vkCad3dRatEventValid x) →
      ∀ x, (x ∈ acc ∨ x ∈ rest) →
        ∃ y ∈ vkCad3dDedupEventsAux acc rest,
          y.num * (x.den : Int) = x.num * (y.den : Int) ∧ vkCad3dRatEventValid y := by
    intro rest; induction rest with
    | nil =>
      intro acc hVa _ x hx
      have hxa := hx.resolve_right (fun h => absurd h List.not_mem_nil)
      exact ⟨x, hxa, by grind, hVa x hxa⟩
    | cons a r ih =>
      intro acc hVa hVr x hx
      have hVa1 : vkCad3dRatEventValid a := hVr a (List.mem_cons_self ..)
      have hVr' : ∀ y ∈ r, vkCad3dRatEventValid y := fun y hy => hVr y (List.mem_cons_of_mem a hy)
      unfold vkCad3dDedupEventsAux
      cases hL : acc.getLast? with
      | none =>
        have hNil : acc = [] := List.getLast?_eq_none_iff.mp hL
        refine ih [a] (fun y hy => by simp at hy; subst hy; exact hVa1) hVr' x ?_
        rcases hx with h0 | h1
        · rw [hNil] at h0; exact absurd h0 List.not_mem_nil
        · rcases List.mem_cons.mp h1 with rfl | hr
          · exact Or.inl (List.mem_cons_self ..)
          · exact Or.inr hr
      | some last =>
        have hLastMem : last ∈ acc := List.mem_of_getLast? hL
        have hLastV : vkCad3dRatEventValid last := hVa last hLastMem
        have hAccEq : acc = acc.dropLast ++ [last] := vcac_dropLast_append_getLast acc last hL
        by_cases hcmp : vkCad3dRatEventCmp last a = 0
        · simp only [hcmp, ↓reduceIte]
          let merged := { last with srcMask := last.srcMask ||| a.srcMask }
          have hEqLA : last.num * (a.den : Int) = a.num * (last.den : Int) := by
            unfold vkCad3dRatEventCmp vkCad3dCmpMul128 vkCad3dIntSign at hcmp
            split at hcmp; omega; split at hcmp <;> omega
          have hAccM : ∀ y ∈ acc.dropLast ++ [merged], vkCad3dRatEventValid y := fun y hy => by
            rcases List.mem_append.mp hy with h1 | h2
            · exact hVa y (hAccEq ▸ List.mem_append_left _ h1)
            · simp at h2; subst h2; exact hLastV
          rcases hx with h1 | h2
          · rw [hAccEq] at h1
            rcases List.mem_append.mp h1 with hd | hl
            · exact ih (acc.dropLast ++ [merged]) hAccM hVr' x (Or.inl (List.mem_append_left _ hd))
            · simp at hl; subst hl
              exact ih (acc.dropLast ++ [merged]) hAccM hVr' merged
                (Or.inl (List.mem_append_right _ (List.mem_cons_self ..)))
          · rcases List.mem_cons.mp h2 with rfl | hr
            · obtain ⟨y, hy, hyeq, hyv⟩ := ih (acc.dropLast ++ [merged]) hAccM hVr' merged
                (Or.inl (List.mem_append_right _ (List.mem_cons_self ..)))
              refine ⟨y, hy, ?_, hyv⟩
              have hldPos : (0 : Int) < (last.den : Int) := Int.ofNat_lt.mpr hLastV.1
              have hyeq' : y.num * (last.den : Int) = last.num * (y.den : Int) := hyeq
              have hmul : (y.num * (x.den : Int) - x.num * (y.den : Int)) * (last.den : Int) = 0 :=
                by
                have h1 : y.num * (x.den : Int) * (last.den : Int) =
                    (y.num * (last.den : Int)) * (x.den : Int) := by grind
                have h2 : x.num * (y.den : Int) * (last.den : Int) =
                    (x.num * (last.den : Int)) * (y.den : Int) := by grind
                rw [Int.sub_mul, h1, h2, hyeq', ← hEqLA]; grind
              have h0 := (Int.mul_eq_zero.mp hmul).resolve_right (by omega)
              omega
            · exact ih (acc.dropLast ++ [merged]) hAccM hVr' x (Or.inr hr)
        · simp only [hcmp, ↓reduceIte]
          have hAccA : ∀ y ∈ acc ++ [a], vkCad3dRatEventValid y := fun y hy => by
            rcases List.mem_append.mp hy with h1 | h2
            · exact hVa y h1
            · simp at h2; subst h2; exact hVa1
          refine ih (acc ++ [a]) hAccA hVr' x ?_
          rcases hx with h1 | h2
          · exact Or.inl (List.mem_append_left _ h1)
          · rcases List.mem_cons.mp h2 with rfl | hr
            · exact Or.inl (List.mem_append_right _ (List.mem_cons_self ..))
            · exact Or.inr hr
  exact hDedup (vkCad3dSortEvents evs) [] (fun _ h => absurd h List.not_mem_nil)
    (fun x hx => hVal x ((hSortMem x).mp hx)) e (Or.inr ((hSortMem e).mpr he))

private theorem vcac_autoFiberSxQ_props (xs : List Int) (hne : 0 < xs.length)
    (hInZ : ∀ k (hk : k < xs.length), vkCad3dInZRoot (xs[k]'hk))
    (hInc : ∀ i j (hi : i < xs.length) (hj : j < xs.length), i < j → xs[i]'hi < xs[j]'hj) :
    ∀ f, f < 2 * xs.length + 1 →
      (-32768 : Int) ≤ vkCad3dAutoFiberSxQ xs f ∧ vkCad3dAutoFiberSxQ xs f ≤ 32768 ∧
      (0 < f → vkCad3dAutoFiberSxQ xs (f - 1) < vkCad3dAutoFiberSxQ xs f) := by
  have hAtX : ∀ idx (hi : idx < xs.length), xs.getD idx 0 = xs[idx]'hi := fun idx hi => by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]; rfl
  have hne0 : xs.length ≠ 0 := by omega
  intro f hf
  have hBnd : (-32768 : Int) ≤ vkCad3dAutoFiberSxQ xs f ∧ vkCad3dAutoFiberSxQ xs f ≤ 32768 := by
    unfold vkCad3dAutoFiberSxQ; dsimp only; simp only [hne0, ↓reduceIte]
    by_cases hf0 : f = 0
    · simp only [hf0, ↓reduceIte, hAtX 0 hne]; have h0 := hInZ 0 hne
      unfold vkCad3dInZRoot vkCad3dZRootBound at h0; omega
    · by_cases hfL : f + 1 = 2 * xs.length + 1
      · simp only [hf0, hfL, ↓reduceIte, hAtX (xs.length - 1) (by omega)]
        have hm := hInZ (xs.length - 1) (by omega)
        unfold vkCad3dInZRoot vkCad3dZRootBound at hm; omega
      · by_cases hodd : f % 2 = 1
        · simp only [hf0, hfL, hodd, ↓reduceIte, hAtX (f / 2) (by omega)]
          have hk := hInZ (f / 2) (by omega)
          unfold vkCad3dInZRoot vkCad3dZRootBound at hk; omega
        · simp only [hf0, hfL, hodd, ↓reduceIte, hAtX (f / 2 - 1) (by omega),
          hAtX (f / 2) (by omega)]
          have h1 := hInZ (f / 2 - 1) (by omega); have h2 := hInZ (f / 2) (by omega)
          unfold vkCad3dInZRoot vkCad3dZRootBound at h1 h2; omega
  refine ⟨hBnd.1, hBnd.2, fun hp => ?_⟩
  unfold vkCad3dAutoFiberSxQ; dsimp only; simp only [hne0, ↓reduceIte]
  by_cases hf1 : f = 1
  · subst hf1
    have h1ne : (1 : Nat) ≠ 0 := by decide
    have h1L : ¬ (1 + 1 = 2 * xs.length + 1) := by omega
    simp only [Nat.sub_self, h1ne, h1L, show (1 : Nat) % 2 = 1 by decide,
      show (1 : Nat) / 2 = 0 by decide, ↓reduceIte, hAtX 0 hne]
    omega
  · by_cases hfL : f = 2 * xs.length
    · subst hfL
      have h1 : 2 * xs.length - 1 ≠ 0 := by omega
      have h2 : ¬ (2 * xs.length - 1 + 1 = 2 * xs.length + 1) := by omega
      have h3 : (2 * xs.length - 1) % 2 = 1 := by omega
      have h4 : (2 * xs.length - 1) / 2 = xs.length - 1 := by omega
      simp only [h1, h2, h3, h4, show 2 * xs.length ≠ 0 by omega, ↓reduceIte,
        hAtX (xs.length - 1) (by omega)]; omega
    · by_cases hodd : f % 2 = 1
      · have h1 : f - 1 ≠ 0 := by omega
        have h2 : ¬ (f - 1 + 1 = 2 * xs.length + 1) := by omega
        have h3 : ¬ ((f - 1) % 2 = 1) := by omega
        have h4 : (f - 1) / 2 = f / 2 := by omega
        simp only [h1, h2, h3, h4, show f ≠ 0 by omega, show ¬ (f + 1 = 2 * xs.length + 1) by omega,
          hodd, ↓reduceIte, hAtX (f / 2 - 1) (by omega), hAtX (f / 2) (by omega)]
        have := hInc (f / 2 - 1) (f / 2) (by omega) (by omega) (by omega); omega
      · have h1 : f - 1 ≠ 0 := by omega
        have h2 : ¬ (f - 1 + 1 = 2 * xs.length + 1) := by omega
        have h3 : (f - 1) % 2 = 1 := by omega
        have h4 : (f - 1) / 2 = f / 2 - 1 := by omega
        simp only [h1, h2, h3, h4, show f ≠ 0 by omega, show ¬ (f + 1 = 2 * xs.length + 1) by omega,
          hodd, ↓reduceIte, hAtX (f / 2 - 1) (by omega), hAtX (f / 2) (by omega)]
        have := hInc (f / 2 - 1) (f / 2) (by omega) (by omega) (by omega); omega

/-- **Autonomous Fiber Completeness & Validity (`vkCad3d_autonomous_fibers_valid_and_complete`)**:
For any valid planar CSG pair `(solA, solB)` (`VkCad3dAutoPlanarPairValid`), the autonomous
Stage-1 + Stage-2 pipeline produces `fibers` satisfying `VkCad3dFibersValid fibers`, capturing
every `x`-plane and `y`-plane of both `solA` and `solB`. -/
theorem vkCad3d_autonomous_fibers_valid_and_complete {solA solB : VkabSolidDescModel}
    (hPair : VkCad3dAutoPlanarPairValid solA solB) :
    let evs := vkCad3dSortDedupEvents (vkCad3dCollectXEvents solA solB [])
    let xInts := vkCad3dSortDedupI64 (vkCad3dExtractXInts evs)
    let yInts := vkCad3dSortDedupI64 (vkCad3dCollectFiberY solA 0 ++ vkCad3dCollectFiberY solB 0)
    let fibers := vkCad3dBuildAutonomousFibers solA solB evs
    VkCad3dFibersValid fibers ∧
    fibers.length = 2 * xInts.length + 1 ∧
    (∀ s ∈ solA.surfs ++ solB.surfs, s.cx ∈ xInts) ∧
    (∀ f (hf : f < fibers.length),
      (fibers[f]'hf).yVals = if f % 2 = 1 then [] else yInts) ∧
    (∀ s ∈ solA.surfs ++ solB.surfs, s.wy ≠ 0 → s.cy ∈ yInts) := by
  obtain ⟨hSolA, hSolB, _, _, hPlA, hPlB, hNoSlA, hNoSlB, hxPos, hyPos, _, hMaxF, hMaxY, _,
    hMaxB, _, _, _, _, _⟩ := hPair
  let rawEvs := vkCad3dCollectXEvents solA solB []
  let evs := vkCad3dSortDedupEvents rawEvs
  let xInts := vkCad3dSortDedupI64 (vkCad3dExtractXInts evs)
  let yInts := vkCad3dSortDedupI64 (vkCad3dCollectFiberY solA 0 ++ vkCad3dCollectFiberY solB 0)
  let fibers := vkCad3dBuildAutonomousFibers solA solB evs
  have hRawEvVal : ∀ e ∈ rawEvs, vkCad3dRatEventValid e ∧ e.den = 1 := by
    intro e he; unfold rawEvs vkCad3dCollectXEvents at he; rw [List.append_nil] at he
    obtain ⟨sa, hsa, h1⟩ := List.mem_flatMap.mp he
    obtain ⟨sb, hsb, h2⟩ := List.mem_flatMap.mp h1
    have hAxA := hPlA sa hsa; have hAxB := hPlB sb hsb
    unfold vkCad3dProjectZPairEvents vkCad3dPairRadPlane vkCad3dProjectSurfEvents at h2
    simp only [hAxA.2.1, hAxB.2.1, show vkabSurfPlane ≠ vkabSurfSphere by decide,
      show vkabSurfPlane ≠ vkabSurfCylinder by decide,
      show vkabSurfPlane ≠ vkabSurfTorus by decide, false_or, false_and, ↓reduceIte] at h2
    simp only [List.mem_append, List.mem_singleton] at h2
    rcases h2 with rfl | rfl
    · have h1 := hAxA.2.2.2.1; have h2 := hAxA.2.2.2.2.1
      unfold vkCad3dZRootBound at h1 h2
      exact ⟨⟨Nat.le_refl _, by dsimp only; unfold vkCad3dMaxDen; omega,
        by dsimp only; unfold vkCad3dMaxNum; omega,
        by dsimp only; unfold vkCad3dMaxNum; omega⟩, rfl⟩
    · have h1 := hAxB.2.2.2.1; have h2 := hAxB.2.2.2.2.1
      unfold vkCad3dZRootBound at h1 h2
      exact ⟨⟨Nat.le_refl _, by dsimp only; unfold vkCad3dMaxDen; omega,
        by dsimp only; unfold vkCad3dMaxNum; omega,
        by dsimp only; unfold vkCad3dMaxNum; omega⟩, rfl⟩
  have hXMem : ∀ s ∈ solA.surfs ++ solB.surfs, s.cx ∈ xInts := by
    intro s hs
    have hRawHas : ∃ e ∈ rawEvs, e.num = s.cx ∧ e.den = 1 := by
      rcases List.mem_append.mp hs with hsA | hsB
      · obtain ⟨sb, hsb⟩ := List.exists_mem_of_length_pos hSolB.1
        have hAxA := hPlA s hsA; have hAxB := hPlB sb hsb
        refine ⟨{ num := s.cx, den := 1, srcMask := 1, kind := 0 }, ?_, rfl, rfl⟩
        unfold rawEvs vkCad3dCollectXEvents; rw [List.append_nil]
        refine List.mem_flatMap.mpr ⟨s, hsA, List.mem_flatMap.mpr ⟨sb, hsb, ?_⟩⟩
        unfold vkCad3dProjectZPairEvents vkCad3dPairRadPlane vkCad3dProjectSurfEvents
        simp [hAxA.2.1, hAxB.2.1, show vkabSurfPlane ≠ vkabSurfSphere by decide,
          show vkabSurfPlane ≠ vkabSurfCylinder by decide,
          show vkabSurfPlane ≠ vkabSurfTorus by decide]
      · obtain ⟨sa, hsa⟩ := List.exists_mem_of_length_pos hSolA.1
        have hAxA := hPlA sa hsa; have hAxB := hPlB s hsB
        refine ⟨{ num := s.cx, den := 1, srcMask := 2, kind := 0 }, ?_, rfl, rfl⟩
        unfold rawEvs vkCad3dCollectXEvents; rw [List.append_nil]
        refine List.mem_flatMap.mpr ⟨sa, hsa, List.mem_flatMap.mpr ⟨s, hsB, ?_⟩⟩
        unfold vkCad3dProjectZPairEvents vkCad3dPairRadPlane vkCad3dProjectSurfEvents
        simp [hAxA.2.1, hAxB.2.1, show vkabSurfPlane ≠ vkabSurfSphere by decide,
          show vkabSurfPlane ≠ vkabSurfCylinder by decide,
          show vkabSurfPlane ≠ vkabSurfTorus by decide]
    obtain ⟨e, he, heNum, heDen⟩ := hRawHas
    obtain ⟨e', he', heEq, heV'⟩ := vcac_sort_dedup_events_preserves_val rawEvs
      (fun x hx => (hRawEvVal x hx).1) e he
    rw [heNum, heDen] at heEq
    have hAx : VkCad3dAxisPlane s := (List.mem_append.mp hs).elim (hPlA s) (hPlB s)
    have hcxB : -vkCad3dZRootBound ≤ s.cx ∧ s.cx ≤ vkCad3dZRootBound := by
      have := hAx.2.2.2.1; have := hAx.2.2.2.2.1; omega
    have hInExt : s.cx ∈ vkCad3dExtractXInts evs := by
      refine List.mem_flatMap.mpr ⟨e', he', ?_⟩
      have hne0 : e'.den ≠ 0 := by have := heV'.1; omega
      simp only [hne0, ↓reduceIte]
      by_cases h1 : e'.den = 1
      · simp only [h1, ↓reduceIte]
        have hnumEq : e'.num = s.cx := by rw [h1] at heEq; omega
        rw [hnumEq]; unfold vkCad3dPushIfInZRoot; simp [hcxB]
      · simp only [h1, ↓reduceIte]
        have hqEq : vkCad3dFloorDiv e'.num e'.den = s.cx := by
          have hnum : e'.num = s.cx * (e'.den : Int) := by omega
          have hlo : s.cx * (e'.den : Int) ≤ e'.num := by omega
          have hhi : e'.num < (s.cx + 1) * (e'.den : Int) := by
            rw [Int.add_mul, Int.one_mul]
            have : (0 : Int) < (e'.den : Int) := Int.ofNat_lt.mpr heV'.1; omega
          exact (vkCad3d_floor_div_exact e'.num heV'.1).1.trans (vcac_ediv_unique heV'.1 hlo
            hhi).symm
        rw [hqEq]; refine List.mem_append_left _ ?_; unfold vkCad3dPushIfInZRoot; simp [hcxB]
    exact ((vkCad3d_sort_dedup_i64_strict _).2.2.1 s.cx).mpr hInExt
  have hXStrict := vkCad3d_sort_dedup_i64_strict (vkCad3dExtractXInts evs)
  have hYStrict := vkCad3d_sort_dedup_i64_strict
    (vkCad3dCollectFiberY solA 0 ++ vkCad3dCollectFiberY solB 0)
  have hxPos' : 0 < xInts.length := hxPos
  have hXne : xInts.isEmpty = false := by
    cases hx : xInts with | nil => rw [hx] at hxPos'; simp at hxPos' | cons _ _ => rfl
  have hFibDef : fibers = (List.range (2 * xInts.length + 1)).map fun f =>
      ({ sxQ := vkCad3dAutoFiberSxQ xInts f, dimX := 1 - f % 2,
         yVals := if f % 2 = 1 then []
           else vkCad3dSortDedupI64 (vkCad3dCollectFiberY solA (vkCad3dAutoFiberSxQ xInts f) ++
             vkCad3dCollectFiberY solB (vkCad3dAutoFiberSxQ xInts f)) } : VkCad3dFiber2DInModel) :=
               by
    unfold fibers vkCad3dBuildAutonomousFibers; dsimp only; rw [hXne]; rfl
  have hFLen : fibers.length = 2 * xInts.length + 1 := by rw [hFibDef]; simp
  have hYEq : ∀ f (hf : f < fibers.length),
      (fibers[f]'hf).yVals = if f % 2 = 1 then [] else yInts := by
    intro f hf
    have hAt : fibers[f]'hf =
        ({ sxQ := vkCad3dAutoFiberSxQ xInts f, dimX := 1 - f % 2,
           yVals := if f % 2 = 1 then []
             else vkCad3dSortDedupI64 (vkCad3dCollectFiberY solA (vkCad3dAutoFiberSxQ xInts f) ++
               vkCad3dCollectFiberY solB (vkCad3dAutoFiberSxQ xInts f)) } : VkCad3dFiber2DInModel)
                 := by
      simp only [hFibDef, List.getElem_map, List.getElem_range]
    rw [hAt]; dsimp only; split
    · rfl
    · rw [vkCad3d_collect_fiber_y_indep hPlA hNoSlA _ 0,
        vkCad3d_collect_fiber_y_indep hPlB hNoSlB _ 0]
  have hYMem : ∀ s ∈ solA.surfs ++ solB.surfs, s.wy ≠ 0 → s.cy ∈ yInts := by
    intro s hs hwy
    have hAx : VkCad3dAxisPlane s := (List.mem_append.mp hs).elim (hPlA s) (hPlB s)
    have hInS : s.cy ∈ vkCad3dSurfFiberY s 0 := by
      have hxz0 : s.wx = 0 ∧ s.wz = 0 := by
        rcases hAx.2.2.2.2.2.2.2.2.2 with ⟨h0, _, _⟩ | ⟨h1, h2, _⟩ | ⟨_, h0, _⟩
        · exact absurd h0 hwy
        · exact ⟨h1, h2⟩
        · exact absurd h0 hwy
      unfold vkCad3dSurfFiberY
      simp only [hAx.2.1, ↓reduceIte, hxz0.1, hxz0.2, Int.zero_mul, Int.sub_zero]
      split
      · rw [vcac_floorDiv_exact_mul s.cy s.wy hwy]; unfold vkCad3dPushIfInZRoot
        have hB : -vkCad3dZRootBound ≤ s.cy ∧ s.cy ≤ vkCad3dZRootBound := by
          have := hAx.2.2.2.2.2.1; have := hAx.2.2.2.2.2.2.1; omega
        split
        · exact List.mem_cons_self ..
        · exact absurd hB ‹_›
      · exact absurd (And.intro trivial hwy) ‹_›
    refine (hYStrict.2.2.1 s.cy).mpr ?_
    rcases List.mem_append.mp hs with hsA | hsB
    · exact List.mem_append_left _ (List.mem_append_left _ (List.mem_flatMap.mpr ⟨s, hsA, hInS⟩))
    · exact List.mem_append_right _ (List.mem_append_left _ (List.mem_flatMap.mpr ⟨s, hsB, hInS⟩))
  have hXInZ : ∀ k (hk : k < xInts.length), vkCad3dInZRoot (xInts[k]'hk) := fun k hk =>
    vcac_extract_x_in_zroot evs _ ((hXStrict.2.2.1 _).mp (List.getElem_mem hk))
  have hYInZ : ∀ k (hk : k < yInts.length), vkCad3dInZRoot (yInts[k]'hk) := fun k hk => by
    have hIn : ∀ (sol : VkabSolidDescModel),
        (∀ s ∈ sol.surfs, VkCad3dAxisPlane s) →
        (∀ nd ∈ sol.nodes, nd.op = vkabCsgLeaf → nd.hasSlab = 0) →
        ∀ y ∈ vkCad3dCollectFiberY sol 0, vkCad3dInZRoot y := by
      intro sol hPl hNoSl y hy; unfold vkCad3dCollectFiberY at hy
      rcases List.mem_append.mp hy with h1 | h2
      · obtain ⟨s, hs, hys⟩ := List.mem_flatMap.mp h1
        have hAx := hPl s hs; unfold vkCad3dSurfFiberY at hys
        simp only [hAx.2.1, ↓reduceIte] at hys
        split at hys
        · exact vcac_push_if_in_zroot_mem hys
        · simp at hys
      · obtain ⟨nd, hnd, hynd⟩ := List.mem_flatMap.mp h2
        unfold vkCad3dNodeSlabFiberY at hynd
        by_cases hop : nd.op = vkabCsgLeaf <;> simp [hop, hNoSl nd hnd] at hynd
    exact (List.mem_append.mp ((hYStrict.2.2.1 _).mp (List.getElem_mem hk))).elim
      (hIn solA hPlA hNoSlA _) (hIn solB hPlB hNoSlB _)
  have hFoldBase : fibers.foldl (fun acc fi => acc + (2 * fi.yVals.length + 1)) 0 ≤
      fibers.length * (2 * yInts.length + 1) := by
    have hG : ∀ (l : List VkCad3dFiber2DInModel) (init : Nat),
        (∀ fi ∈ l, fi.yVals.length ≤ yInts.length) →
        l.foldl (fun acc fi => acc + (2 * fi.yVals.length + 1)) init ≤
          init + l.length * (2 * yInts.length + 1) := by
      intro l; induction l with
      | nil => intro init _; simp
      | cons a r ih =>
        intro init hAll; simp only [List.foldl_cons, List.length_cons]
        have h1 :=
          ih (init + (2 * a.yVals.length + 1)) (fun fi hfi => hAll fi (List.mem_cons_of_mem a hfi))
        have h2 := hAll a (List.mem_cons_self ..)
        have h3 : (r.length + 1) * (2 * yInts.length + 1) =
            (2 * yInts.length + 1) + r.length * (2 * yInts.length + 1) := by grind
        omega
    have := hG fibers 0 (fun fi hfi => by
      obtain ⟨f, hf, rfl⟩ := List.mem_iff_getElem.mp hfi; rw [hYEq f hf]; split <;> simp)
    simpa using this
  have hSxAll := vcac_autoFiberSxQ_props xInts hxPos' hXInZ hXStrict.2.2.2
  have hMaxF' : 2 * xInts.length + 1 ≤ vkCad3dMaxFibers := hMaxF
  have hMaxY' : yInts.length ≤ vkCad3dMaxYPerFiber := hMaxY
  have hFibValid : VkCad3dFibersValid fibers := by
    refine ⟨by omega, by omega, by omega, Nat.le_trans hFoldBase (by rw [hFLen]; exact hMaxB),
      fun f hf => ?_⟩
    have hfLt : f < 2 * xInts.length + 1 := by omega
    have hAtSx : (fibers[f]'hf).sxQ = vkCad3dAutoFiberSxQ xInts f := by
      simp only [hFibDef, List.getElem_map, List.getElem_range]
    have hAtDx : (fibers[f]'hf).dimX = 1 - f % 2 := by
      simp only [hFibDef, List.getElem_map, List.getElem_range]
    have hSxF := hSxAll f hfLt
    refine ⟨hAtSx ▸ hSxF.1, hAtSx ▸ hSxF.2.1, hAtDx, fun hp => ?_,
      by rw [hYEq f hf]; split; simp; exact hMaxY', fun k hk => ?_⟩
    · have hPrevSx : (fibers[f - 1]'(by omega)).sxQ = vkCad3dAutoFiberSxQ xInts (f - 1) := by
        simp only [hFibDef, List.getElem_map, List.getElem_range]
      rw [hPrevSx, hAtSx]; exact hSxF.2.2 hp
    · have hye := hYEq f hf
      by_cases hodd : f % 2 = 1
      · simp only [hodd, ↓reduceIte] at hye; rw [hye] at hk; simp at hk
      · have hye' : (fibers[f]'hf).yVals = yInts := by simpa [hodd] using hye
        have hGetEq : ∀ {l1 l2 : List Int} (h : l1 = l2) (i : Nat)
            (h1 : i < l1.length) (h2 : i < l2.length), l1[i]'h1 = l2[i]'h2 :=
          fun h _ _ _ => by subst h; rfl
        have hk' : k < yInts.length := by rw [← hye']; exact hk
        rw [hGetEq hye' k hk hk']
        refine ⟨hYInZ k hk', fun hkp => ?_⟩
        have hkPrev : k - 1 < (fibers[f]'hf).yVals.length := by omega
        have hkPrev' : k - 1 < yInts.length := by rw [← hye']; exact hkPrev
        rw [hGetEq hye' (k - 1) hkPrev hkPrev']
        exact hYStrict.2.2.2 (k - 1) k hkPrev' hk' (by omega)
  exact ⟨hFibValid, hFLen, hXMem, hYEq, hYMem⟩

/-! ## 5. 100% `#assert_std3` Guard on Every Public Declaration -/

#assert_std3 vkCad3d_isqrt64_exact
#assert_std3 vkCad3d_floor_div_exact
#assert_std3 vkCad3d_quad_ceil_half_bounds
#assert_std3 vkCad3d_sort_dedup_i64_strict
#assert_std3 vkCad3d_sort_dedup_zroots_strict
#assert_std3 vkCad3d_quad_z_roots_sound_and_complete
#assert_std3 vkCad3d_collect_fiber_y_indep
#assert_std3 vkCad3d_collect_cell_z_indep
#assert_std3 vkCad3d_collect_cell_z_props
#assert_std3 vkCad3d_autonomous_fibers_valid_and_complete

end

end LeanQbe.T.Examples.BRep.Proofs
