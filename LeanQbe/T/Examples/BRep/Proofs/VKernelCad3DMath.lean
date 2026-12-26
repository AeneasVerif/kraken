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
public import LeanQbe.T.Examples.BRep.Spec.AnalyticTotal
public import LeanQbe.T.Examples.BRep.Proofs.VKernelCad3DCoreMath
import LeanQbe.T.Examples.Flint.Proofs.RealAlgebra
import LeanQbe.T.Examples.BRep.Proofs.AnalyticTotalMath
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
# Conditional Fiber-Witness 3D Collins CAD Refinement & Requicha `Set3` Totality
  (`BRep/Proofs/VKernelCad3DMath.lean`)

Zero-Mathlib (`<= std3`, `0 sorry`, `0 admit`, `0 maxHeartbeats`, `0` ISA imports,
`0` `Flint.Proofs.RealGrind`, `0` `BRep.Proofs.CRealBridge`, local private `vkCad3dMathPowNC`,
`100%` `#assert_std3`, strict `vkCad3d*` / `VkCad3d*` public prefix for `[M7]`):
1. `vkCad3d_build_complex_wf`: proves the 3D Collins CAD builder (`vkCad3dBuildComplex`)
   produces a cell complex satisfying `AtotalCadWf ∧ AtotalSheetsWf` from valid caller-supplied
   2D fibers, 3D z-stacks, and extra adjacencies/sheets within capacity bounds.
2. `vkCad3d_cell_region_semantic`: proves that given a locally-delineable open-region fiber
   geometry witness (`VkCad3dFiberGeomWitness`, requiring continuity and strict ordering only on
   open 1D/2D cells, never at silhouettes) plus `VkCad3dDelineable`, the constructed cell complex
   and cylindrical regions `vkCad3dCellRegion` / skeleton `vkCad3dSkeletonK` satisfy ALL 9 fields
   of `AtotalCad3DSemantic` (`IsRegularClosed`, `IsClosed3 K`, `EmptyInterior3 K`, `cellOpen`,
   `disjK`, `pairwise`, `coverOffK`, and exact `signInv` over `vkabSolidSet3 A`, `vkabSolidSet3 B`).
3. `vkCad3d_constructive_cad3d_totality_set3`: a **conditional fiber-witness CAD totality
   refinement** discharging `AtotalCadWf`, `AtotalCad3DSemantic`, and `AtotalSheetsWf` into
   `AnalyticTotalMath.analyticTotal_conditional_totality_set3` given valid isolated fiber/z-stack
   tables, an open-region `VkCad3dFiberGeomWitness`, `VkCad3dDelineable`, and valid branch/star
   certificates (not an unconditional existence theorem `∀ solA solB, ∃ ...`). See
   `VKernelCad3DWitnessMath.lean` for a concrete curved-surface instantiation proving joint
   satisfiability of all hypotheses on two curved 3D spheres (`R = 5` and `R = 3`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.BRep.Proofs

open LeanQbe.T.Examples.Flint.Ref
open LeanQbe.T.Examples.Flint.Proofs
open LeanQbe.T.Examples.BRep.Ref
open LeanQbe.T.Examples.BRep.Spec

/-! ## 0. Local Private `noncomputable` `Lean.Grind.Field CReal` (`0` `RealGrind`/`CRealBridge`) -/

private noncomputable def vkCad3dMathPowNC (x : CReal) : Nat → CReal
  | 0 => (1 : CReal)
  | n + 1 => x * vkCad3dMathPowNC x n

private noncomputable def vkCad3dMathZPowNC (x : CReal) : Int → CReal
  | .ofNat n => vkCad3dMathPowNC x n
  | .negSucc n => (vkCad3dMathPowNC x (n + 1))⁻¹

private theorem vcm_ofRat_lt_iff (p q : Rat) : CReal.ofRat p < CReal.ofRat q ↔ p < q := by
  constructor
  · rintro ⟨hle, hne⟩
    have hpq : p ≤ q := (CReal.ofRat_le_iff p q).mp hle
    exact Rat.not_le.mp fun hqp => hne (congrArg CReal.ofRat (Rat.le_antisymm hpq hqp))
  · intro hlt
    exact ⟨(CReal.ofRat_le_iff p q).mpr (Rat.le_of_lt hlt),
      fun heq => Rat.ne_of_lt hlt (CReal.ofRat_inj.mp heq)⟩

private theorem vcm_lt_iff {a b : CReal} : a < b ↔ a ≤ b ∧ ¬ b ≤ a :=
  ⟨fun ⟨h1, h2⟩ => ⟨h1, fun hba => h2 (CReal.le_antisymm h1 hba)⟩,
   fun ⟨h1, h2⟩ => ⟨h1, fun heq => h2 (heq ▸ CReal.le_refl _)⟩⟩

private theorem vcm_zero_lt_one : (0 : CReal) < (1 : CReal) :=
  (vcm_ofRat_lt_iff 0 1).mpr (by decide)

private theorem vcm_inv_one : (1 : CReal)⁻¹ = (1 : CReal) := by
  have h := CReal.mul_inv_cancel (x := (1 : CReal)) CReal.one_ne_zero
  rwa [CReal.one_mul] at h

private theorem vcm_inv_inv (a : CReal) : (a⁻¹)⁻¹ = a := by
  by_cases ha : a = 0
  · subst ha; rw [CReal.inv_zero, CReal.inv_zero]
  · have hne : a⁻¹ ≠ 0 := fun h0 => by
      have h1 := CReal.mul_inv_cancel ha; rw [h0, CReal.mul_zero] at h1
      exact CReal.one_ne_zero h1.symm
    have h2 := congrArg (a * ·) (CReal.mul_inv_cancel hne)
    rw [← CReal.mul_assoc, CReal.mul_inv_cancel ha, CReal.one_mul, CReal.mul_one] at h2
    exact h2

private theorem vcm_zpow_neg (a : CReal) (n : Int) :
    vkCad3dMathZPowNC a (-n) = (vkCad3dMathZPowNC a n)⁻¹ := by
  cases n with
  | ofNat k => cases k with | zero => exact vcm_inv_one.symm | succ _ => rfl
  | negSucc j => exact (vcm_inv_inv (vkCad3dMathPowNC a (j + 1))).symm

private theorem vcm_mul_lt_left {a b c : CReal} (h : a < b) (hc : (0 : CReal) < c) :
    c * a < c * b := by
  refine ⟨CReal.mul_le_mul_of_nonneg_left h.1 hc.1, fun heq => ?_⟩
  have h0 : c * (b - a) = 0 := by rw [CReal.mul_sub, heq, CReal.sub_self]
  rcases CReal.mul_eq_zero_iff.mp h0 with hc0 | hba0
  · exact hc.2 hc0.symm
  · exact h.2 (CReal.sub_eq_zero_iff.mp hba0).symm

private theorem vcm_mul_lt_right {a b c : CReal} (h : a < b) (hc : (0 : CReal) < c) :
    a * c < b * c := by
  rw [CReal.mul_comm a c, CReal.mul_comm b c]; exact vcm_mul_lt_left h hc

private noncomputable local instance : Pow CReal Nat := ⟨vkCad3dMathPowNC⟩
private noncomputable local instance : Pow CReal Int := ⟨vkCad3dMathZPowNC⟩

private noncomputable local instance : Lean.Grind.Field CReal where
  nsmul := ⟨fun (n : Nat) (a : CReal) => (n : CReal) * a⟩
  zsmul := ⟨fun (i : Int) (a : CReal) => (i : CReal) * a⟩
  add_assoc := CReal.add_assoc; add_comm := CReal.add_comm; add_zero := CReal.add_zero
  neg_add_cancel := CReal.neg_add_cancel; sub_eq_add_neg := CReal.sub_eq_add_neg
  mul_assoc := CReal.mul_assoc; mul_comm := CReal.mul_comm; mul_one := CReal.mul_one
  one_mul := CReal.one_mul; left_distrib := CReal.mul_add; right_distrib := CReal.add_mul
  zero_mul := CReal.zero_mul; mul_zero := CReal.mul_zero; pow_zero _ := rfl
  pow_succ a n := CReal.mul_comm a (vkCad3dMathPowNC a n)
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
  zpow_succ a n := by rw [← Int.natCast_add_one]; exact CReal.mul_comm a (vkCad3dMathPowNC a n)
  zpow_neg := vcm_zpow_neg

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

private local instance : Std.LawfulOrderLT CReal where lt_iff _ _ := vcm_lt_iff

private local instance : Lean.Grind.OrderedAdd CReal where
  add_le_left_iff {a b} c := ⟨CReal.add_le_add_right c, fun h => by
    have h' := CReal.add_le_add_right (-c) h
    rwa [CReal.add_assoc, CReal.add_neg_cancel, CReal.add_zero,
      CReal.add_assoc, CReal.add_neg_cancel, CReal.add_zero] at h'⟩

private local instance : Lean.Grind.OrderedRing CReal where
  zero_lt_one := vcm_zero_lt_one
  mul_lt_mul_of_pos_left := vcm_mul_lt_left
  mul_lt_mul_of_pos_right := vcm_mul_lt_right

private theorem vcm_sq_nonneg (x : CReal) : (0 : CReal) ≤ x * x := by
  rcases CReal.le_total (0 : CReal) x with h | h
  · have := CReal.mul_le_mul_of_nonneg_left h h; simpa [CReal.mul_zero] using this
  · have hneg : (0 : CReal) ≤ -x := by grind
    have := CReal.mul_le_mul_of_nonneg_left hneg hneg
    have hsq : (-x) * (-x) = x * x := by grind
    rw [CReal.mul_zero, hsq] at this; exact this

private theorem vcm_mul_pos {a b : CReal} (ha : (0 : CReal) < a) (hb : (0 : CReal) < b) :
    (0 : CReal) < a * b := by
  have := vcm_mul_lt_left hb ha; rwa [CReal.mul_zero] at this

private theorem vcm_inv_pos {a : CReal} (ha : (0 : CReal) < a) : (0 : CReal) < a⁻¹ := by
  rcases CReal.le_total a⁻¹ (0 : CReal) with h | h
  · exfalso
    have h1 := CReal.mul_le_mul_of_nonneg_left h ha.1
    rw [CReal.mul_inv_cancel ha.2.symm, CReal.mul_zero] at h1
    exact (vcm_lt_iff.mp vcm_zero_lt_one).2 h1
  · refine ⟨h, fun h0 => ?_⟩
    have h1 := CReal.mul_inv_cancel ha.2.symm
    rw [← h0, CReal.mul_zero] at h1; exact CReal.one_ne_zero h1.symm

private theorem vcm_div_pos {a b : CReal} (ha : (0 : CReal) < a) (hb : (0 : CReal) < b) :
    (0 : CReal) < a / b := by
  rw [CReal.div_eq_mul_inv]; exact vcm_mul_pos ha (vcm_inv_pos hb)

private theorem vcm_half_pos {r : CReal} (hr : (0 : CReal) < r) : (0 : CReal) < r / (2 : CReal) :=
  vcm_div_pos hr ((vcm_ofRat_lt_iff 0 2).mpr (by decide))

private theorem vcm_min_pos {a b : CReal} (ha : (0 : CReal) < a) (hb : (0 : CReal) < b) :
    ∃ r : CReal, (0 : CReal) < r ∧ r ≤ a ∧ r ≤ b := by
  rcases CReal.le_total a b with h | h
  · exact ⟨a, ha, CReal.le_refl _, h⟩
  · exact ⟨b, hb, h, CReal.le_refl _⟩

private theorem vcm_ball_self (p : Pt3) {r : CReal} (hr : (0 : CReal) < r) : Ball p r p := by
  unfold Ball distSq; have h0 := vcm_mul_pos hr hr; grind

private theorem vcm_ball_mono {p q : Pt3} {r1 r2 : CReal} (hr : (0 : CReal) < r1)
    (hle : r1 ≤ r2) (hb : Ball p r1 q) : Ball p r2 q := by
  have hrr := CReal.le_trans (CReal.mul_le_mul_of_nonneg_left hle hr.1)
    (CReal.mul_le_mul_of_nonneg_right hle (CReal.le_trans hr.1 hle))
  exact ⟨CReal.le_trans hb.1 hrr, fun heq => hb.2 (CReal.le_antisymm hb.1 (heq ▸ hrr))⟩

private theorem vcm_ball_triangle_half {p q x : Pt3} {r : CReal}
    (hpq : Ball p (r / (2 : CReal)) q) (hqx : Ball q (r / (2 : CReal)) x) : Ball p r x := by
  unfold Ball distSq at hpq hqx ⊢
  have h2 : (2 : CReal) ≠ 0 := ((vcm_ofRat_lt_iff 0 2).mpr (by decide)).2.symm
  have hsq : ∀ a b : CReal, (a + b) * (a + b) ≤ (2 : CReal) * (a * a + b * b) := fun a b => by
    have := vcm_sq_nonneg (a - b); grind
  have hx := hsq (p.1 - q.1) (q.1 - x.1)
  have hy := hsq (p.2.1 - q.2.1) (q.2.1 - x.2.1)
  have hz := hsq (p.2.2 - q.2.2) (q.2.2 - x.2.2)
  clear hsq
  have hrh : (r / (2 : CReal)) * (r / (2 : CReal)) * (4 : CReal) = r * r := by
    rw [CReal.div_eq_mul_inv]; grind
  have h2pos : (0 : CReal) < (2 : CReal) := (vcm_ofRat_lt_iff 0 2).mpr (by decide)
  grind

private theorem vcm_isRegularClosed_regularize (S : Set3) : IsRegularClosed (Regularize S) := by
  intro p; constructor
  · intro hp r hr
    obtain ⟨q, hq, r', hr', hsub⟩ := hp (r / (2 : CReal)) (vcm_half_pos hr)
    obtain ⟨ρ, hρ, _, hρ2⟩ := vcm_min_pos (vcm_half_pos hr) (vcm_half_pos hr')
    refine ⟨q, vcm_ball_mono (vcm_half_pos hr) (by
        have h2 : (2 : CReal) ≠ 0 := ((vcm_ofRat_lt_iff 0 2).mpr (by decide)).2.symm
        have hsum : r / (2 : CReal) + r / (2 : CReal) = r := by rw [CReal.div_eq_mul_inv]; grind
        have := vcm_half_pos hr; grind) hq,
      ρ, hρ, fun x hx ε hε => ⟨x, vcm_ball_self x hε, r' / (2 : CReal), vcm_half_pos hr',
        fun y hy => hsub y (vcm_ball_triangle_half (vcm_ball_mono hρ hρ2 hx) hy)⟩⟩
  · intro hp r hr
    obtain ⟨q, hq, r', hr', hsub⟩ := hp (r / (2 : CReal)) (vcm_half_pos hr)
    obtain ⟨ρ, hρ, hρ1, _⟩ := vcm_min_pos (vcm_half_pos hr) hr'
    obtain ⟨x, hx, hxi⟩ := hsub q (vcm_ball_self q hr') ρ hρ
    exact ⟨x, vcm_ball_triangle_half hq (vcm_ball_mono hρ hρ1 hx), hxi⟩

private theorem vcm_abs_of_sq_lt {a b : CReal} (hb : (0 : CReal) < b) (hsq : a * a < b * b) :
    -b < a ∧ a < b := by
  constructor
  · apply Classical.byContradiction; intro hle
    have h1 : b ≤ -a := by grind
    have h2 := CReal.le_trans (CReal.mul_le_mul_of_nonneg_left h1 hb.1)
      (CReal.mul_le_mul_of_nonneg_right h1 (CReal.le_trans hb.1 h1))
    have h3 : (-a) * (-a) = a * a := by grind
    rw [h3] at h2; exact (vcm_lt_iff.mp hsq).2 h2
  · apply Classical.byContradiction; intro hle
    have h1 : b ≤ a := by grind
    have h2 := CReal.le_trans (CReal.mul_le_mul_of_nonneg_left h1 hb.1)
      (CReal.mul_le_mul_of_nonneg_right h1 (CReal.le_trans hb.1 h1))
    exact (vcm_lt_iff.mp hsq).2 h2

private theorem vcm_sq_lt_of_abs {a b : CReal} (h1 : -b < a) (h2 : a < b) : a * a < b * b := by
  have hb : (0 : CReal) < b := by grind
  rcases CReal.le_total (0 : CReal) a with ha | ha
  · have hlt := vcm_mul_lt_left h2 hb
    have hle := CReal.mul_le_mul_of_nonneg_right h2.1 ha
    exact ⟨CReal.le_trans hle hlt.1, fun heq => hlt.2 (CReal.le_antisymm hlt.1 (heq ▸ hle))⟩
  · have hlt := vcm_mul_lt_left (by grind : -a < b) hb
    have hle := CReal.mul_le_mul_of_nonneg_right (by grind : -a ≤ b) (by grind : (0 : CReal) ≤ -a)
    have hsq : (-a) * (-a) = a * a := by grind
    rw [hsq] at hle
    exact ⟨CReal.le_trans hle hlt.1, fun heq => hlt.2 (CReal.le_antisymm hlt.1 (heq ▸ hle))⟩

/-! ## 1. Constructive Stage-2 + Stage-3 Complex Well-Formedness (`vkCad3d_build_complex_wf`) -/

private theorem vcm_prefix_sum_cons (x : AtotalBaseCell2DModel) (xs : List AtotalBaseCell2DModel) :
    ∀ n, atotalStackPrefixSum (x :: xs) (n + 1) = x.stackLen + atotalStackPrefixSum xs n := by
  intro n; induction n with
  | zero => simp [atotalStackPrefixSum]
  | succ n ih =>
    rw [atotalStackPrefixSum, ih, atotalStackPrefixSum]
    simp only [List.getElem?_cons_succ]; omega

private theorem vcm_foldl_base_add (ls : List VkCad3dFiber2DInModel) (init : Nat) :
    ls.foldl (fun acc x => acc + (2 * x.yVals.length + 1)) init =
      init + ls.foldl (fun acc x => acc + (2 * x.yVals.length + 1)) 0 := by
  induction ls generalizing init with
  | nil => simp
  | cons x xs ih =>
    simp only [List.foldl_cons, Nat.zero_add]
    rw [ih (init + (2 * x.yVals.length + 1)), ih (2 * x.yVals.length + 1), Nat.add_assoc]

private theorem vcm_base2d_aux_props (fs : List VkCad3dFiber2DInModel) (fIdx bStart : Nat)
    (hDx : ∀ f (hf : f < fs.length), (fs[f]'hf).dimX ≤ 1) :
    let r := vkCad3dBuildBase2DAux fs fIdx bStart
    r.1.length = fs.foldl (fun acc fi => acc + (2 * fi.yVals.length + 1)) 0 ∧
    r.2.length = r.1.length ∧
    ∀ (i : Nat) (hi : i < r.1.length) (hi2 : i < r.2.length),
      (r.1[i]'hi).baseId = bStart + i ∧ (r.1[i]'hi).dim2 ≤ 2 ∧
      (r.1[i]'hi).flags = atotalFlagActive ∧
      (r.1[i]'hi).dim2 = (r.2[i]'hi2).dim2 ∧ (r.2[i]'hi2).q = 2 := by
  induction fs generalizing fIdx bStart with
  | nil => exact ⟨rfl, rfl, fun _ hi => by simp [vkCad3dBuildBase2DAux] at hi⟩
  | cons fi rest ih =>
    have hRec := ih (fIdx + 1) (bStart + (2 * fi.yVals.length + 1))
      (fun f hf => hDx (f + 1) (Nat.succ_lt_succ hf))
    have hDx0 : fi.dimX ≤ 1 := hDx 0 (Nat.zero_lt_succ _)
    have hLen1 : (vkCad3dBuildBase2DAux (fi :: rest) fIdx bStart).1.length =
        (fi :: rest).foldl (fun acc x => acc + (2 * x.yVals.length + 1)) 0 := by
      dsimp only [vkCad3dBuildBase2DAux]
      rw [List.length_append, List.length_map, List.length_range, hRec.1,
        List.foldl_cons, Nat.zero_add, vcm_foldl_base_add rest (2 * fi.yVals.length + 1)]
    have hLen2 : (vkCad3dBuildBase2DAux (fi :: rest) fIdx bStart).2.length =
        (vkCad3dBuildBase2DAux (fi :: rest) fIdx bStart).1.length := by
      dsimp only [vkCad3dBuildBase2DAux]
      rw [List.length_append, List.length_append, List.length_map, List.length_map, hRec.2.1]
    refine ⟨hLen1, hLen2, fun i hi hi2 => ?_⟩
    dsimp only [vkCad3dBuildBase2DAux] at hi hi2 ⊢
    by_cases hlt : i < 2 * fi.yVals.length + 1
    · rw [List.getElem_append_left (by simp; omega), List.getElem_append_left (by simp; omega),
        List.getElem_map, List.getElem_map, List.getElem_range]
      exact ⟨rfl, by dsimp only; omega, rfl, rfl, rfl⟩
    · let mkB (j : Nat) : AtotalBaseCell2DModel :=
        { baseId := bStart + j, dim2 := fi.dimX + (1 - j % 2), stackFirst := 0, stackLen := 1
          cad2dCell := bStart + j, flags := atotalFlagActive, pad := 0 }
      let mkS (j : Nat) : VkCad3dBaseSample2DModel :=
        { sxQ := fi.sxQ, syQ := vkCad3dFiberSampleY fi.yVals j, q := 2
          fiberIdx := fIdx, yPos := j, dim2 := fi.dimX + (1 - j % 2) }
      have hGe : ((List.range (2 * fi.yVals.length + 1)).map mkB).length ≤ i := by simp; omega
      have hGe2 : ((List.range (2 * fi.yVals.length + 1)).map mkS).length ≤ i := by simp; omega
      have hBAt : ((List.range (2 * fi.yVals.length + 1)).map mkB ++
          (vkCad3dBuildBase2DAux rest (fIdx + 1) (bStart + (2 * fi.yVals.length + 1))).1)[i]'hi =
          (vkCad3dBuildBase2DAux rest (fIdx + 1)
            (bStart + (2 * fi.yVals.length + 1))).1[i - (2 * fi.yVals.length + 1)]'(by
            simp at hi; omega) := by
        rw [List.getElem_append_right hGe]; simp
      have hSAt : ((List.range (2 * fi.yVals.length + 1)).map mkS ++
          (vkCad3dBuildBase2DAux rest (fIdx + 1) (bStart + (2 * fi.yVals.length + 1))).2)[i]'hi2 =
          (vkCad3dBuildBase2DAux rest (fIdx + 1)
            (bStart + (2 * fi.yVals.length + 1))).2[i - (2 * fi.yVals.length + 1)]'(by
            simp at hi2; omega) := by
        rw [List.getElem_append_right hGe2]; simp
      have h2 := hRec.2.2 (i - (2 * fi.yVals.length + 1)) (by simp at hi; omega)
        (by simp at hi2; omega)
      change (((List.range (2 * fi.yVals.length + 1)).map mkB ++ _)[i]'hi).baseId = _ ∧
        (((List.range (2 * fi.yVals.length + 1)).map mkB ++ _)[i]'hi).dim2 ≤ 2 ∧
        (((List.range (2 * fi.yVals.length + 1)).map mkB ++ _)[i]'hi).flags = atotalFlagActive ∧
        (((List.range (2 * fi.yVals.length + 1)).map mkB ++ _)[i]'hi).dim2 =
          (((List.range (2 * fi.yVals.length + 1)).map mkS ++ _)[i]'hi2).dim2 ∧
        (((List.range (2 * fi.yVals.length + 1)).map mkS ++ _)[i]'hi2).q = 2
      rw [hBAt, hSAt]
      exact ⟨by omega, h2.2.1, h2.2.2.1, h2.2.2.2.1, h2.2.2.2.2⟩

private theorem vcm_lift_one_wf {solA solB : VkabSolidDescModel}
    (hSolA : VkCad3dSolidDescValid solA) (hSolB : VkCad3dSolidDescValid solB)
    {sm : VkCad3dBaseSample2DModel} {zs : VkCad3dZStackInModel}
    {bIdx sf : Nat} {cs : List AtotalCadCell3Model}
    (hsx1 : (-32768 : Int) ≤ sm.sxQ) (hsx2 : sm.sxQ ≤ 32768)
    (hsy1 : (-32768 : Int) ≤ sm.syQ) (hsy2 : sm.syQ ≤ 32768)
    (hZV : VkCad3dZStackValid zs)
    (hEq : vkCad3dLiftOneStack solA solB sm zs bIdx sf = some cs) :
    cs.length = 2 * zs.roots.length + 1 ∧
    ∀ (k : Nat) (hk : k < cs.length),
      let cl := cs[k]'hk
      cl.cellId = sf + k ∧ cl.baseId = bIdx ∧ cl.stackPos = k ∧ cl.isSection = k % 2 ∧
      atotalCoordBounded cl.zLo ∧ atotalCoordBounded cl.zHi ∧
      (cl.isSection = 0 → cl.zLo < cl.zHi) ∧ (cl.isSection = 1 → cl.zLo = cl.zHi) ∧
      (∀ (_ : 0 < k), (cs[k - 1]'(by omega)).zHi = cl.zLo) ∧
      ((k = 0 ∨ k + 1 = cs.length) →
        cl.flags = atotalFlagUnbounded ∧ cl.sigmaA = 1 ∧ cl.sigmaB = 1 ∧
        cl.inA = 0 ∧ cl.inB = 0) ∧
      ((0 < k ∧ k + 1 < cs.length ∧ cl.isSection = 0) →
        cl.flags = atotalFlagActive ∧ (cl.sigmaA = -1 ∨ cl.sigmaA = 1) ∧
        (cl.sigmaB = -1 ∨ cl.sigmaB = 1) ∧
        cl.inA = (if cl.sigmaA = -1 then 1 else 0) ∧
        cl.inB = (if cl.sigmaB = -1 then 1 else 0) ∧
        (-16383 : Int) ≤ cl.zLo ∧ cl.zLo ≤ 16383 ∧
        (-16383 : Int) ≤ cl.zHi ∧ cl.zHi ≤ 16383 ∧
        cl.sigmaA = vkCad3dClassifyCsgQ solA
          { xQ := sm.sxQ, yQ := sm.syQ, zQ := cl.zLo + cl.zHi, q := 2 } ∧
        cl.sigmaB = vkCad3dClassifyCsgQ solB
          { xQ := sm.sxQ, yQ := sm.syQ, zQ := cl.zLo + cl.zHi, q := 2 }) ∧
      (cl.isSection = 1 →
        cl.flags = atotalFlagActive ∧
        (cl.sigmaA = -1 ∨ cl.sigmaA = 0 ∨ cl.sigmaA = 1) ∧
        (cl.sigmaB = -1 ∨ cl.sigmaB = 0 ∨ cl.sigmaB = 1) ∧
        cl.inA ≤ 1 ∧ cl.inB ≤ 1) := by
  have hAux : ∀ (rem k0 : Nat) (out : List AtotalCadCell3Model),
      vkCad3dLiftOneStackAux solA solB sm zs.roots bIdx sf k0 rem = some out →
      out.length = rem ∧ ∀ (j : Nat) (hj : j < out.length),
        vkCad3dLiftOneCell solA solB sm zs.roots bIdx sf (k0 + j) = some (out[j]'hj) := by
    intro rem; induction rem with
    | zero =>
      intro _ out h; simp [vkCad3dLiftOneStackAux] at h; subst h
      exact ⟨rfl, fun _ hj => by simp at hj⟩
    | succ r ihr =>
      intro k0 out h; unfold vkCad3dLiftOneStackAux at h
      cases hc : vkCad3dLiftOneCell solA solB sm zs.roots bIdx sf k0 with
      | none => rw [hc] at h; cases h
      | some c =>
        rw [hc] at h
        cases hr : vkCad3dLiftOneStackAux solA solB sm zs.roots bIdx sf (k0 + 1) r with
        | none => rw [hr] at h; cases h
        | some tl =>
          rw [hr] at h; simp only [Option.some.injEq] at h; subst h
          have hRec := ihr (k0 + 1) tl hr
          refine ⟨by simp [hRec.1], fun j hj => ?_⟩
          cases j with
          | zero => simpa using hc
          | succ j' =>
            have := hRec.2 j' (by simp at hj; omega)
            simpa [Nat.add_assoc, Nat.add_comm 1] using this
  have hA := hAux (2 * zs.roots.length + 1) 0 cs hEq
  have hCsLen : cs.length = 2 * zs.roots.length + 1 := hA.1
  have hZLoHi : ∀ (j : Nat) (_ : j < 2 * zs.roots.length + 1) (c : AtotalCadCell3Model),
      vkCad3dLiftOneCell solA solB sm zs.roots bIdx sf j = some c →
      c.zLo = (if j = 0 then -vkCad3dZInf
               else if j + 1 = 2 * zs.roots.length + 1 then
                 (zs.roots.getD (zs.roots.length - 1) default).zVal
               else if j % 2 = 1 then (zs.roots.getD (j / 2) default).zVal
               else (zs.roots.getD (j / 2 - 1) default).zVal) ∧
      c.zHi = (if j = 0 then
                 if zs.roots.length > 0 then (zs.roots.getD 0 default).zVal else vkCad3dZInf
               else if j + 1 = 2 * zs.roots.length + 1 then vkCad3dZInf
               else (zs.roots.getD (j / 2) default).zVal) := by
    intro j _ c hcell; unfold vkCad3dLiftOneCell at hcell; dsimp only at hcell
    by_cases hj0 : j = 0
    · simp only [hj0, ↓reduceIte, Option.some.injEq] at hcell ⊢; subst hcell; exact ⟨rfl, rfl⟩
    · by_cases hjl : j + 1 = 2 * zs.roots.length + 1
      · simp only [hj0, hjl, ↓reduceIte, Option.some.injEq] at hcell ⊢; subst hcell
        exact ⟨rfl, rfl⟩
      · by_cases hjs : j % 2 = 1
        · simp only [hj0, hjl, hjs, ↓reduceIte, Option.some.injEq] at hcell ⊢; subst hcell
          exact ⟨rfl, rfl⟩
        · simp only [hj0, hjl, hjs, ↓reduceIte] at hcell ⊢
          split at hcell
          · cases hcell
          · simp only [Option.some.injEq] at hcell; subst hcell; exact ⟨rfl, rfl⟩
  have hGetD : ∀ i (hi : i < zs.roots.length),
      (zs.roots.getD i default).zVal = (zs.roots[i]'hi).zVal := fun i hi => by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]; rfl
  refine ⟨hA.1, fun k hk => ?_⟩
  have hCk := hA.2 k hk; rw [Nat.zero_add] at hCk
  have hPrevEq : ∀ (_ : 0 < k), (cs[k - 1]'(by omega)).zHi = (cs[k]'hk).zLo := by
    intro hk0
    have h1 := (hZLoHi (k - 1) (by omega) _ (by simpa using hA.2 (k - 1) (by omega))).2
    have h2 := (hZLoHi k (by omega) _ hCk).1
    rw [h1, h2]
    by_cases hk1 : k = 1
    · subst hk1
      have hNrPos : 0 < zs.roots.length := by omega
      have hNotL : ¬ (1 + 1 = 2 * zs.roots.length + 1) := by omega
      simp [hNrPos, hNotL]
    · have hkm0 : ¬ (k - 1 = 0) := by omega
      have hkmL : ¬ (k - 1 + 1 = 2 * zs.roots.length + 1) := by omega
      have hk0n : ¬ (k = 0) := by omega
      simp only [hkm0, hkmL, hk0n, ↓reduceIte]
      by_cases hkL : k + 1 = 2 * zs.roots.length + 1
      · simp only [hkL, ↓reduceIte]; congr 2; omega
      · simp only [hkL, ↓reduceIte]
        by_cases hks : k % 2 = 1
        · simp only [hks, ↓reduceIte]; congr 2; omega
        · simp only [hks, ↓reduceIte]; congr 2; omega
  unfold vkCad3dLiftOneCell at hCk; dsimp only at hCk
  by_cases hk0 : k = 0
  · simp only [hk0, ↓reduceIte, Option.some.injEq] at hCk
    have hCeq : cs[k]'hk =
        { cellId := sf + k, baseId := bIdx, stackPos := k, isSection := k % 2
          sigmaA := 1, sigmaB := 1, inA := 0, inB := 0, zLo := -vkCad3dZInf
          zHi := if zs.roots.length > 0 then (zs.roots.getD 0 default).zVal else vkCad3dZInf
          surfId := 0, keep3d := 0, inClosure := 0
          flags := atotalFlagUnbounded : AtotalCadCell3Model } := by subst hk0; exact hCk.symm
    have hZHi : atotalCoordBounded
        (if zs.roots.length > 0 then (zs.roots.getD 0 default).zVal else vkCad3dZInf) ∧
        -vkCad3dZInf <
        (if zs.roots.length > 0 then (zs.roots.getD 0 default).zVal else vkCad3dZInf) := by
      split
      · rename_i hpos; rw [hGetD 0 hpos]
        have h0 := (hZV.2 0 hpos).1; unfold vkCad3dInZRoot vkCad3dZRootBound at h0
        unfold atotalCoordBounded atotalMaxCoord vkCad3dZInf; omega
      · unfold atotalCoordBounded atotalMaxCoord vkCad3dZInf; omega
    rw [hCeq]; dsimp only
    exact ⟨rfl, rfl, rfl, rfl, by unfold atotalCoordBounded atotalMaxCoord vkCad3dZInf; omega,
      hZHi.1, fun _ => hZHi.2, fun h => by omega, fun h0 => by omega,
      fun _ => ⟨rfl, rfl, rfl, rfl, rfl⟩, fun ⟨h0, _⟩ => by omega, fun h1 => by omega⟩
  · by_cases hkL : k + 1 = 2 * zs.roots.length + 1
    · simp only [hk0, hkL, ↓reduceIte, Option.some.injEq] at hCk
      have hCeq := hCk.symm
      have hZLo : atotalCoordBounded (zs.roots.getD (zs.roots.length - 1) default).zVal ∧
          (zs.roots.getD (zs.roots.length - 1) default).zVal < vkCad3dZInf := by
        rw [hGetD (zs.roots.length - 1) (by omega)]
        have h0 := (hZV.2 (zs.roots.length - 1) (by omega)).1
        unfold vkCad3dInZRoot vkCad3dZRootBound at h0
        unfold atotalCoordBounded atotalMaxCoord vkCad3dZInf; omega
      refine ⟨by rw [hCeq], by rw [hCeq], by rw [hCeq], by rw [hCeq],
        by rw [hCeq]; exact hZLo.1,
        by rw [hCeq]; unfold atotalCoordBounded atotalMaxCoord vkCad3dZInf; dsimp; omega,
        fun _ => by rw [hCeq]; exact hZLo.2, fun h => by rw [hCeq] at h; dsimp at h; omega,
        hPrevEq, fun _ => by rw [hCeq]; exact ⟨rfl, rfl, rfl, rfl, rfl⟩,
        fun ⟨_, hlt, _⟩ => by omega, fun h1 => by rw [hCeq] at h1; dsimp at h1; omega⟩
    · by_cases hks : k % 2 = 1
      · simp only [hk0, hkL, hks, ↓reduceIte, Option.some.injEq] at hCk
        have hri : k / 2 < zs.roots.length := by omega
        have hZ := (hZV.2 (k / 2) hri).1; unfold vkCad3dInZRoot vkCad3dZRootBound at hZ
        let pt : VkCad3dRatPt3Model :=
          { xQ := sm.sxQ, yQ := sm.syQ, zQ := 2 * (zs.roots.getD (k / 2) default).zVal, q := 2 }
        have hPtV : vkCad3dRatPt3Valid pt := by
          unfold vkCad3dRatPt3Valid vkCad3dMaxQ vkCad3dInScaledQ vkCad3dCoordBound
          dsimp only [pt]; rw [hGetD (k / 2) hri]; omega
        have hSA := (vkCad3d_classify_csg_q_sound hSolA hPtV).1
        have hSB := (vkCad3d_classify_csg_q_sound hSolB hPtV).1
        have hZBd : atotalCoordBounded (zs.roots.getD (k / 2) default).zVal := by
          rw [hGetD (k / 2) hri]; unfold atotalCoordBounded atotalMaxCoord; omega
        have hCeq := hCk.symm
        have hInA : (if vkCad3dClassifyCsgQ solA pt ≤ 0 then 1 else 0) ≤ 1 := by
          split <;> omega
        have hInB : (if vkCad3dClassifyCsgQ solB pt ≤ 0 then 1 else 0) ≤ 1 := by
          split <;> omega
        exact ⟨by rw [hCeq], by rw [hCeq], by rw [hCeq], by rw [hCeq]; dsimp; exact hks.symm,
          by rw [hCeq]; exact hZBd, by rw [hCeq]; exact hZBd,
          fun h => by rw [hCeq] at h; dsimp at h; omega, fun _ => by rw [hCeq],
          hPrevEq, fun hor => by omega, fun ⟨_, _, h0⟩ => by rw [hCeq] at h0; dsimp at h0; omega,
          fun _ => by rw [hCeq]; dsimp only; exact ⟨rfl, hSA, hSB, hInA, hInB⟩⟩
      · simp only [hk0, hkL, hks, ↓reduceIte] at hCk
        split at hCk
        · cases hCk
        · rename_i hNe0; simp only [Option.some.injEq] at hCk
          have hri1 : k / 2 < zs.roots.length := by omega
          have hri0 : k / 2 - 1 < zs.roots.length := by omega
          have hZ0 := (hZV.2 (k / 2 - 1) hri0).1; have hZ1 := (hZV.2 (k / 2) hri1).1
          have hInc := (hZV.2 (k / 2) hri1).2.2 (by omega)
          unfold vkCad3dInZRoot vkCad3dZRootBound at hZ0 hZ1
          let pt : VkCad3dRatPt3Model :=
            { xQ := sm.sxQ, yQ := sm.syQ
              zQ := (zs.roots.getD (k / 2 - 1) default).zVal +
                    (zs.roots.getD (k / 2) default).zVal, q := 2 }
          have hPtV : vkCad3dRatPt3Valid pt := by
            unfold vkCad3dRatPt3Valid vkCad3dMaxQ vkCad3dInScaledQ vkCad3dCoordBound
            dsimp only [pt]; rw [hGetD (k / 2 - 1) hri0, hGetD (k / 2) hri1]; omega
          have hSA := (vkCad3d_classify_csg_q_sound hSolA hPtV).1
          have hSB := (vkCad3d_classify_csg_q_sound hSolB hPtV).1
          have hZ0G : (-16383 : Int) ≤ (zs.roots.getD (k / 2 - 1) default).zVal ∧
              (zs.roots.getD (k / 2 - 1) default).zVal ≤ 16383 := by
            rw [hGetD (k / 2 - 1) hri0]; exact hZ0
          have hZ1G : (-16383 : Int) ≤ (zs.roots.getD (k / 2) default).zVal ∧
              (zs.roots.getD (k / 2) default).zVal ≤ 16383 := by
            rw [hGetD (k / 2) hri1]; exact hZ1
          have hLtZ : (zs.roots.getD (k / 2 - 1) default).zVal <
              (zs.roots.getD (k / 2) default).zVal := by
            rw [hGetD (k / 2 - 1) hri0, hGetD (k / 2) hri1]; exact hInc
          have hCeq := hCk.symm
          refine ⟨by rw [hCeq], by rw [hCeq], by rw [hCeq], by rw [hCeq]; dsimp; omega,
            by rw [hCeq]; unfold atotalCoordBounded atotalMaxCoord; dsimp; omega,
            by rw [hCeq]; unfold atotalCoordBounded atotalMaxCoord; dsimp; omega,
            fun _ => by rw [hCeq]; exact hLtZ, fun h => by rw [hCeq] at h; dsimp at h; omega,
            hPrevEq, fun hor => by omega, fun _ => ?_,
            fun h1 => by rw [hCeq] at h1; dsimp at h1; omega⟩
          rw [hCeq]; dsimp only
          have hsaNe : vkCad3dClassifyCsgQ solA pt ≠ 0 := fun h => hNe0 (Or.inl h)
          have hsbNe : vkCad3dClassifyCsgQ solB pt ≠ 0 := fun h => hNe0 (Or.inr h)
          have hsa : vkCad3dClassifyCsgQ solA pt = -1 ∨ vkCad3dClassifyCsgQ solA pt = 1 := by
            rcases hSA with h | h | h
            · exact Or.inl h
            · exact absurd h hsaNe
            · exact Or.inr h
          have hsb : vkCad3dClassifyCsgQ solB pt = -1 ∨ vkCad3dClassifyCsgQ solB pt = 1 := by
            rcases hSB with h | h | h
            · exact Or.inl h
            · exact absurd h hsbNe
            · exact Or.inr h
          refine ⟨rfl, hsa, hsb, ?_, ?_, hZ0G.1, hZ0G.2, hZ1G.1, hZ1G.2, rfl, rfl⟩
          · rcases hsa with h | h <;> (rw [h]; rfl)
          · rcases hsb with h | h <;> (rw [h]; rfl)

private theorem vcm_samp_bounds (fs : List VkCad3dFiber2DInModel) (fIdx bStart : Nat)
    (hB : ∀ f (hf : f < fs.length), (-32768 : Int) ≤ (fs[f]'hf).sxQ ∧ (fs[f]'hf).sxQ ≤ 32768 ∧
      ∀ k (hk : k < (fs[f]'hf).yVals.length), vkCad3dInZRoot ((fs[f]'hf).yVals[k]'hk)) :
    ∀ s ∈ (vkCad3dBuildBase2DAux fs fIdx bStart).2,
      (-32768 : Int) ≤ s.sxQ ∧ s.sxQ ≤ 32768 ∧ (-32768 : Int) ≤ s.syQ ∧ s.syQ ≤ 32768 := by
  induction fs generalizing fIdx bStart with
  | nil => intro _ h; simp [vkCad3dBuildBase2DAux] at h
  | cons fi rest ih =>
    intro s hs; dsimp only [vkCad3dBuildBase2DAux] at hs
    rcases List.mem_append.mp hs with h1 | h2
    · rcases List.mem_map.mp h1 with ⟨j, hj, rfl⟩
      have hf0 := hB 0 (Nat.zero_lt_succ _)
      have hSy : (-32768 : Int) ≤ vkCad3dFiberSampleY fi.yVals j ∧
          vkCad3dFiberSampleY fi.yVals j ≤ 32768 := by
        unfold vkCad3dFiberSampleY; dsimp only
        by_cases hny : fi.yVals.length = 0
        · simp [hny]
        · have hnyP : 0 < fi.yVals.length := Nat.pos_of_ne_zero hny
          have hjLt : j < 2 * fi.yVals.length + 1 := List.mem_range.mp hj
          have hGet : ∀ t (ht : t < fi.yVals.length),
              -16383 ≤ fi.yVals.getD t 0 ∧ fi.yVals.getD t 0 ≤ 16383 := fun t ht => by
            rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem ht]; exact hf0.2.2 t ht
          simp only [hny, ↓reduceIte]
          split
          · have := hGet 0 hnyP; omega
          · split
            · have := hGet (fi.yVals.length - 1) (by omega); omega
            · split
              · have := hGet (j / 2) (by omega); omega
              · have := hGet (j / 2 - 1) (by omega); have := hGet (j / 2) (by omega); omega
      exact ⟨hf0.1, hf0.2.1, hSy.1, hSy.2⟩
    · exact ih (fIdx + 1) (bStart + (2 * fi.yVals.length + 1))
        (fun f hf => hB (f + 1) (Nat.succ_lt_succ hf)) s h2

private theorem vcm_lift_all_wf {solA solB : VkabSolidDescModel}
    (hSolA : VkCad3dSolidDescValid solA) (hSolB : VkCad3dSolidDescValid solB)
    {base0 : List AtotalBaseCell2DModel} {samps0 : List VkCad3dBaseSample2DModel}
    {zStacks : List VkCad3dZStackInModel}
    (hLenS : samps0.length = base0.length) (hLenZ : zStacks.length = base0.length)
    (hB0 : ∀ (i : Nat) (hi : i < base0.length),
      (base0[i]'hi).baseId = i ∧ (base0[i]'hi).dim2 ≤ 2 ∧
      (base0[i]'hi).flags = atotalFlagActive ∧
      (base0[i]'hi).dim2 = (samps0[i]'(by omega)).dim2)
    (hSB : ∀ s ∈ samps0, (-32768 : Int) ≤ s.sxQ ∧ s.sxQ ≤ 32768 ∧
      (-32768 : Int) ≤ s.syQ ∧ s.syQ ≤ 32768)
    (hZV : ∀ (b : Nat) (hb : b < zStacks.length), VkCad3dZStackValid (zStacks[b]'hb))
    (rem b cur : Nat) (bsOut : List AtotalBaseCell2DModel) (csOut : List AtotalCadCell3Model)
    (hb : b + rem = base0.length)
    (h : vkCad3dLiftAllStacksAux solA solB base0 samps0 zStacks b cur rem = some (bsOut, csOut)) :
    bsOut.length = rem ∧ atotalStackPrefixSum bsOut rem = csOut.length ∧
    ∀ (i : Nat) (hi : i < bsOut.length) (hbi : b + i < base0.length),
      let bc := bsOut[i]'hi
      let b0 := base0[b + i]'hbi
      let sm := samps0[b + i]'(by omega)
      bc.baseId = b + i ∧ bc.dim2 = b0.dim2 ∧ bc.dim2 ≤ 2 ∧ bc.flags = atotalFlagActive ∧
      bc.stackFirst = cur + atotalStackPrefixSum bsOut i ∧
      bc.stackLen = 2 * (zStacks[b + i]'(by omega)).roots.length + 1 ∧
      atotalStackPrefixSum bsOut i + bc.stackLen ≤ csOut.length ∧
      ∀ (k : Nat) (_ : k < bc.stackLen) (hck : atotalStackPrefixSum bsOut i + k < csOut.length),
        let cl := csOut[atotalStackPrefixSum bsOut i + k]'hck
        cl.cellId = bc.stackFirst + k ∧ cl.baseId = b + i ∧ cl.stackPos = k ∧
        cl.isSection = k % 2 ∧ atotalCoordBounded cl.zLo ∧ atotalCoordBounded cl.zHi ∧
        (cl.isSection = 0 → cl.zLo < cl.zHi) ∧ (cl.isSection = 1 → cl.zLo = cl.zHi) ∧
        (∀ (_ : 0 < k), (csOut[atotalStackPrefixSum bsOut i + k - 1]'(by omega)).zHi = cl.zLo) ∧
        ((k = 0 ∨ k + 1 = bc.stackLen) →
          cl.flags = atotalFlagUnbounded ∧ cl.sigmaA = 1 ∧ cl.sigmaB = 1 ∧
          cl.inA = 0 ∧ cl.inB = 0) ∧
        ((0 < k ∧ k + 1 < bc.stackLen ∧ cl.isSection = 0) →
          cl.flags = atotalFlagActive ∧ (cl.sigmaA = -1 ∨ cl.sigmaA = 1) ∧
          (cl.sigmaB = -1 ∨ cl.sigmaB = 1) ∧
          cl.inA = (if cl.sigmaA = -1 then 1 else 0) ∧
          cl.inB = (if cl.sigmaB = -1 then 1 else 0) ∧
          (-16383 : Int) ≤ cl.zLo ∧ cl.zLo ≤ 16383 ∧
          (-16383 : Int) ≤ cl.zHi ∧ cl.zHi ≤ 16383 ∧
          cl.sigmaA = vkCad3dClassifyCsgQ solA
            { xQ := sm.sxQ, yQ := sm.syQ, zQ := cl.zLo + cl.zHi, q := 2 } ∧
          cl.sigmaB = vkCad3dClassifyCsgQ solB
            { xQ := sm.sxQ, yQ := sm.syQ, zQ := cl.zLo + cl.zHi, q := 2 }) ∧
        (cl.isSection = 1 →
          cl.flags = atotalFlagActive ∧
          (cl.sigmaA = -1 ∨ cl.sigmaA = 0 ∨ cl.sigmaA = 1) ∧
          (cl.sigmaB = -1 ∨ cl.sigmaB = 0 ∨ cl.sigmaB = 1) ∧
          cl.inA ≤ 1 ∧ cl.inB ≤ 1) := by
  induction rem generalizing b cur bsOut csOut with
  | zero =>
    simp [vkCad3dLiftAllStacksAux] at h; rcases h with ⟨rfl, rfl⟩
    exact ⟨rfl, rfl, fun _ hi => by simp at hi⟩
  | succ r ihr =>
    simp only [vkCad3dLiftAllStacksAux] at h
    cases h1 : vkCad3dLiftOneStack solA solB (samps0.getD b default)
        (zStacks.getD b default) b cur with
    | none => rw [h1] at h; cases h
    | some cs =>
      rw [h1] at h; dsimp only at h
      cases h2 : vkCad3dLiftAllStacksAux solA solB base0 samps0 zStacks (b + 1)
          (cur + cs.length) r with
      | none => rw [h2] at h; cases h
      | some pr =>
        rcases pr with ⟨bsR, csR⟩
        rw [h2] at h; simp only [Option.some.injEq] at h; rcases h with ⟨rfl, rfl⟩
        have hbLt : b < base0.length := by omega
        have hsmEq : samps0.getD b default = samps0[b]'(by omega) := by
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]; rfl
        have hzsEq : zStacks.getD b default = zStacks[b]'(by omega) := by
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]; rfl
        have hbcEq : base0.getD b default = base0[b]'hbLt := by
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hbLt]; rfl
        have hSmB := hSB _ (List.getElem_mem (by omega : b < samps0.length))
        have hO := vcm_lift_one_wf hSolA hSolB (hsmEq ▸ hSmB.1) (hsmEq ▸ hSmB.2.1)
          (hsmEq ▸ hSmB.2.2.1) (hsmEq ▸ hSmB.2.2.2) (hzsEq ▸ hZV b (by omega)) h1
        have hRec := ihr (b + 1) (cur + cs.length) bsR csR (by omega) h2
        refine ⟨by simp [hRec.1], by rw [vcm_prefix_sum_cons, hRec.2.1, List.length_append],
          fun i hi hbi => ?_⟩
        cases i with
        | zero =>
          simp only [List.getElem_cons_zero, atotalStackPrefixSum, Nat.add_zero, Nat.zero_add,
            hbcEq]
          have hb0 := hB0 b hbLt
          refine ⟨hb0.1, trivial, hb0.2.1, hb0.2.2.1, trivial, by rw [hO.1, hzsEq],
            by rw [List.length_append]; omega, fun k hk hck => ?_⟩
          have hAppL : (cs ++ csR)[k]'hck = cs[k]'hk := List.getElem_append_left hk
          rw [hAppL]
          have hkP := hO.2 k hk
          refine ⟨hkP.1, hkP.2.1, hkP.2.2.1, hkP.2.2.2.1, hkP.2.2.2.2.1, hkP.2.2.2.2.2.1,
            hkP.2.2.2.2.2.2.1, hkP.2.2.2.2.2.2.2.1, fun hk0 => ?_,
            hkP.2.2.2.2.2.2.2.2.2.1, fun hMid => ?_, hkP.2.2.2.2.2.2.2.2.2.2.2⟩
          · rw [List.getElem_append_left (by omega)]
            exact hkP.2.2.2.2.2.2.2.2.1 hk0
          · have hm := hkP.2.2.2.2.2.2.2.2.2.2.1 hMid; rw [hsmEq] at hm; exact hm
        | succ i' =>
          simp only [List.getElem_cons_succ, vcm_prefix_sum_cons]
          have hR := hRec.2.2 i' (by simp at hi; omega) (by omega)
          have hEqIdx : b + (i' + 1) = b + 1 + i' := by omega
          refine ⟨by omega, by simpa [hEqIdx] using hR.2.1, hR.2.2.1, hR.2.2.2.1,
            by rw [hR.2.2.2.2.1, Nat.add_assoc], by simpa [hEqIdx] using hR.2.2.2.2.2.1,
            by rw [List.length_append]; omega, fun k hk hck => ?_⟩
          have hGe : cs.length ≤ cs.length + atotalStackPrefixSum bsR i' + k := by omega
          have hAt : (cs ++ csR)[cs.length + atotalStackPrefixSum bsR i' + k]'hck =
              csR[atotalStackPrefixSum bsR i' + k]'(by rw [List.length_append] at hck; omega) := by
            rw [List.getElem_append_right hGe]; congr 1; omega
          rw [hAt]
          have hkP := hR.2.2.2.2.2.2.2 k hk (by rw [List.length_append] at hck; omega)
          refine ⟨hkP.1, by omega, hkP.2.2.1, hkP.2.2.2.1, hkP.2.2.2.2.1, hkP.2.2.2.2.2.1,
            hkP.2.2.2.2.2.2.1, hkP.2.2.2.2.2.2.2.1, fun hk0 => ?_,
            hkP.2.2.2.2.2.2.2.2.2.1, fun hMid => ?_, hkP.2.2.2.2.2.2.2.2.2.2.2⟩
          · have hGe2 : cs.length ≤ cs.length + atotalStackPrefixSum bsR i' + k - 1 := by omega
            have hAt2 : (cs ++ csR)[cs.length + atotalStackPrefixSum bsR i' + k - 1]'(by omega) =
                csR[atotalStackPrefixSum bsR i' + k - 1]'(by
                  rw [List.length_append] at hck; omega) := by
              rw [List.getElem_append_right hGe2]; congr 1; omega
            rw [hAt2]; exact hkP.2.2.2.2.2.2.2.2.1 hk0
          · have hm := hkP.2.2.2.2.2.2.2.2.2.2.1 hMid; simpa [hEqIdx] using hm

private theorem vcm_reg_keep3d_le1 (base : List AtotalBaseCell2DModel)
    (cells : List AtotalCadCell3Model) (adjs : List AtotalCadAdjModel) (op c : Nat)
    (hc : c < (atotalRegularizeBool3D base cells adjs op).length) :
    ((atotalRegularizeBool3D base cells adjs op)[c]'hc).keep3d ≤ 1 := by
  have hProp : ∀ (ads : List AtotalCadAdjModel) (cs : List AtotalCadCell3Model),
      (∀ i (hi : i < cs.length), (cs[i]'hi).keep3d ≤ 1) →
      ∀ i (hi : i < (atotalPropagateClosure cs ads).length),
        ((atotalPropagateClosure cs ads)[i]'hi).keep3d ≤ 1 := by
    intro ads; induction ads with
    | nil => intro cs h; exact h
    | cons ad rest ih =>
      intro cs h; unfold atotalPropagateClosure at ih ⊢; simp only [List.foldl_cons]
      refine ih _ fun i hi => ?_
      have hStep : ∀ (k : Nat) (hk : k < (atotalPropAdjStep cs ad).length),
          ((atotalPropAdjStep cs ad)[k]'hk).keep3d ≤ 1 := by
        intro k hk; unfold atotalPropAdjStep at hk ⊢; dsimp only at hk ⊢
        by_cases hK : ((cs.getD ad.openCell default).keep3d != 0) = true
        · simp only [hK, ↓reduceIte] at hk ⊢
          by_cases hEq : k = ad.lowCell
          · subst hEq; rw [List.getElem_set_self]
            have hL : ad.lowCell < cs.length := by simp at hk; omega
            rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hL]; exact h _ hL
          · rw [List.getElem_set_ne (by omega)]; exact h k (by simp at hk; omega)
        · simp only [hK] at hk ⊢; exact h k hk
      exact hStep i hi
  exact hProp adjs (atotalClassifyOpenCells base cells op) (fun i hi => by
    simp only [atotalClassifyOpenCells, List.getElem_map]
    exact atotalClassifyCell_keep3d_le1 base op _) c hc

/-- Constructive Stage-2 + Stage-3 WF theorem: `vkCad3dBuildComplex` provably produces a cell
complex satisfying `AtotalCadWf ∧ AtotalSheetsWf`! -/
public theorem vkCad3d_build_complex_wf {solA solB : VkabSolidDescModel}
    {fibers : List VkCad3dFiber2DInModel} {zStacks : List VkCad3dZStackInModel}
    {exAdjs : List AtotalCadAdjModel} {exSheets : List AtotalSheetModel}
    {cx : VkCad3dComplexModel}
    (hFib : VkCad3dFibersValid fibers)
    (hZLen : zStacks.length = (vkCad3dBuildBase2D fibers).1.length)
    (hZVal : ∀ (b : Nat) (hb : b < zStacks.length), VkCad3dZStackValid (zStacks[b]'hb))
    (hSolA : VkCad3dSolidDescValid solA) (hSolB : VkCad3dSolidDescValid solB)
    (hBuild : vkCad3dBuildComplex solA solB fibers zStacks exAdjs exSheets = some cx)
    (hCellsBound : cx.cells3.length ≤ atotalMaxCells)
    (hAdjsBound : cx.adjs.length ≤ atotalMaxAdjs)
    (hSheetsBound : cx.sheets.length ≤ atotalMaxSheets)
    (hExA : VkCad3dExtraAdjsValid cx.base cx.cells3 exAdjs)
    (hExS : VkCad3dExtraSheetsValid cx.cells3.length exSheets) :
    AtotalCadWf cx.base cx.cells3 cx.adjs ∧
    (∀ op : Nat, AtotalSheetsWf (atotalRegularizeBool3D cx.base cx.cells3 cx.adjs op) cx.sheets) ∧
    cx.base.length = cx.samples.length ∧ cx.base.length = zStacks.length ∧
    (∀ (b : Nat) (hb : b < cx.base.length) (hbs : b < cx.samples.length) (hbz : b < zStacks.length),
      (cx.base[b]'hb).dim2 = (cx.samples[b]'hbs).dim2 ∧
      (cx.base[b]'hb).stackLen = 2 * (zStacks[b]'hbz).roots.length + 1) := by
  unfold vkCad3dBuildComplex at hBuild
  rcases hB2 : vkCad3dBuildBase2D fibers with ⟨base0, samps0⟩
  rw [hB2] at hBuild; dsimp only at hBuild
  cases hLift : vkCad3dLiftAllStacks solA solB base0 samps0 zStacks with
  | none => rw [hLift] at hBuild; cases hBuild
  | some pr =>
    rcases pr with ⟨base1, cells1⟩
    rw [hLift] at hBuild; simp only [Option.some.injEq] at hBuild; subst hBuild
    have hB0 := vcm_base2d_aux_props fibers 0 0 (fun f hf => by
      have := (hFib.2.2.2.2 f hf).2.2.1; omega)
    rw [← vkCad3dBuildBase2D, hB2] at hB0; dsimp only at hB0
    have hSB := vcm_samp_bounds fibers 0 0 (fun f hf =>
      let h := hFib.2.2.2.2 f hf; ⟨h.1, h.2.1, fun k hk => (h.2.2.2.2.2 k hk).1⟩)
    rw [← vkCad3dBuildBase2D, hB2] at hSB; dsimp only at hSB
    have hB0Pos : 1 ≤ base0.length := by
      rw [hB0.1]; cases fibers with
      | nil => have := hFib.1; simp at this
      | cons fi rest =>
        rw [List.foldl_cons, Nat.zero_add, vcm_foldl_base_add]; omega
    have hB0Max : base0.length ≤ atotalMaxBase := by rw [hB0.1]; exact hFib.2.2.2.1
    have hZLen' : zStacks.length = base0.length := by rw [hZLen, hB2]
    have hLA := vcm_lift_all_wf hSolA hSolB hB0.2.1 hZLen'
      (fun i hi => let h := hB0.2.2 i hi (by omega);
        ⟨by have := h.1; omega, h.2.1, h.2.2.1, h.2.2.2.1⟩)
      hSB hZVal base0.length 0 0 base1 cells1 (Nat.zero_add _) hLift
    have hB1Len : base1.length = base0.length := hLA.1
    have hSum1 : atotalStackPrefixSum base1 base0.length = cells1.length := hLA.2.1
    have hC1Pos : 1 ≤ cells1.length := by
      have h0 := hLA.2.2 0 (by omega) (by omega)
      dsimp only at h0
      have h0a := h0.2.2.2.2.2.1; have h0b := h0.2.2.2.2.2.2.1; omega
    have hAutoAdjs : ∀ a ∈ base1.flatMap vkCad3dSecAdjsForBase,
        a.lowCell < cells1.length ∧ a.openCell < cells1.length ∧
        a.adjKind ≤ 5 ∧ a.flags = atotalFlagActive ∧
        atotalIsOpen3DCell base1 cells1 a.openCell ∧
        ¬ atotalIsOpen3DCell base1 cells1 a.lowCell := by
      intro a ha
      rcases List.mem_flatMap.mp ha with ⟨bc, hbcM, haM⟩
      rcases List.mem_iff_getElem.mp hbcM with ⟨b, hb, rfl⟩
      unfold vkCad3dSecAdjsForBase at haM
      split at haM
      · rename_i hd2
        rcases List.mem_flatMap.mp haM with ⟨i, hiM, ha2⟩
        have hi : i < (base1[b]'hb).stackLen / 2 := List.mem_range.mp hiM
        have hLb := hLA.2.2 b hb (by omega)
        dsimp only at hLb
        have hSfEq : (base1[b]'hb).stackFirst = atotalStackPrefixSum base1 b := by
          have h0 := hLb.2.2.2.2.1; rw [Nat.zero_add] at h0; exact h0
        have hSL := hLb.2.2.2.2.2.1
        have hBd := hLb.2.2.2.2.2.2.1
        have hLow : (base1[b]'hb).stackFirst + 2 * i + 1 < cells1.length := by omega
        have hLowP := hLb.2.2.2.2.2.2.2 (2 * i + 1) (by omega) (by omega)
        have hBelP := hLb.2.2.2.2.2.2.2 (2 * i) (by omega) (by omega)
        have hAbvP := hLb.2.2.2.2.2.2.2 (2 * i + 2) (by omega) (by omega)
        have hCellEq : ∀ idx (h1 : idx < cells1.length) k
            (h2 : atotalStackPrefixSum base1 b + k < cells1.length),
            idx = atotalStackPrefixSum base1 b + k →
            cells1[idx]'h1 = cells1[atotalStackPrefixSum base1 b + k]'h2 := by
          intro _ _ _ _ heq; subst heq; rfl
        have hBelBid : (cells1[atotalStackPrefixSum base1 b + 2 * i]'(by omega)).baseId = b := by
          have h0 := hBelP.2.1; omega
        have hAbvBid :
            (cells1[atotalStackPrefixSum base1 b + (2 * i + 2)]'(by omega)).baseId = b := by
          have h0 := hAbvP.2.1; omega
        simp only [List.mem_cons, List.not_mem_nil, or_false] at ha2
        rcases ha2 with rfl | rfl
        · dsimp only
          refine ⟨hLow, by omega, by omega, rfl, ⟨by omega, ?_⟩, ?_⟩
          · have hEqC := hCellEq ((base1[b]'hb).stackFirst + 2 * i + 1 - 1) (by omega)
              (2 * i) (by omega) (by omega)
            have hBIdx :
                (cells1[(base1[b]'hb).stackFirst + 2 * i + 1 - 1]'(by omega)).baseId = b := by
              rw [hEqC]; exact hBelBid
            refine ⟨by rw [hBIdx]; exact hb, ?_, by rw [hEqC, hBelP.2.2.2.1]; omega⟩
            have hBaseEq :
                base1[(cells1[(base1[b]'hb).stackFirst + 2 * i + 1 - 1]'(by omega)).baseId]'(by
                rw [hBIdx]; exact hb) = base1[b]'hb := by congr 1
            rw [hBaseEq]; exact hd2
          · rintro ⟨hcL, _, _, hSec0⟩
            have hEqC := hCellEq ((base1[b]'hb).stackFirst + 2 * i + 1) hcL
              (2 * i + 1) (by omega) (by omega)
            rw [hEqC] at hSec0; have := hLowP.2.2.2.1; omega
        · dsimp only
          refine ⟨hLow, by omega, by omega, rfl, ⟨by omega, ?_⟩, ?_⟩
          · have hEqC := hCellEq ((base1[b]'hb).stackFirst + 2 * i + 1 + 1) (by omega)
              (2 * i + 2) (by omega) (by omega)
            have hBIdx :
                (cells1[(base1[b]'hb).stackFirst + 2 * i + 1 + 1]'(by omega)).baseId = b := by
              rw [hEqC]; exact hAbvBid
            refine ⟨by rw [hBIdx]; exact hb, ?_, by rw [hEqC, hAbvP.2.2.2.1]; omega⟩
            have hBaseEq :
                base1[(cells1[(base1[b]'hb).stackFirst + 2 * i + 1 + 1]'(by omega)).baseId]'(by
                rw [hBIdx]; exact hb) = base1[b]'hb := by congr 1
            rw [hBaseEq]; exact hd2
          · rintro ⟨hcL, _, _, hSec0⟩
            have hEqC := hCellEq ((base1[b]'hb).stackFirst + 2 * i + 1) hcL
              (2 * i + 1) (by omega) (by omega)
            rw [hEqC] at hSec0; have := hLowP.2.2.2.1; omega
      · cases haM
    have hAutoSheets : ∀ (bs : List AtotalBaseCell2DModel) (st : Nat),
        (∀ bc ∈ bs, 1 ≤ bc.stackLen ∧ bc.stackLen % 2 = 1 ∧
          bc.stackFirst + bc.stackLen ≤ cells1.length) →
        ∀ (s : Nat) (hs : s < (vkCad3dBuildSecSheetsAux cells1 bs st).length),
          AtotalSheetWf cells1.length (st + s) ((vkCad3dBuildSecSheetsAux cells1 bs st)[s]'hs) := by
      intro bs; induction bs with
      | nil => intro _ _ _ hs; simp [vkCad3dBuildSecSheetsAux] at hs
      | cons bc rest ih =>
        intro st hB s hs; dsimp only [vkCad3dBuildSecSheetsAux] at hs ⊢
        by_cases hlt : s < (vkCad3dSecSheetsForBase cells1 bc st).length
        · rw [List.getElem_append_left hlt]; unfold vkCad3dSecSheetsForBase at hlt ⊢
          split at hlt
          · rename_i hd2; simp only [hd2, ↓reduceIte, List.getElem_map, List.getElem_range]
            simp only [List.length_map, List.length_range] at hlt
            have hBc := hB bc (List.mem_cons_self ..)
            unfold AtotalSheetWf; dsimp only
            exact ⟨rfl, by omega, by omega, by omega, by omega, by omega,
              by show (atotalFlagActive &&& 1#32) = 1#32; rfl,
              by show atotalFlagActive.toNat ≤ 7; decide⟩
          · simp at hlt
        · rw [List.getElem_append_right (Nat.le_of_not_lt hlt)]
          have hRec := ih (st + (vkCad3dSecSheetsForBase cells1 bc st).length)
            (fun x hx => hB x (List.mem_cons_of_mem bc hx))
            (s - (vkCad3dSecSheetsForBase cells1 bc st).length)
            (by rw [List.length_append] at hs; omega)
          have hEq : st + (vkCad3dSecSheetsForBase cells1 bc st).length +
              (s - (vkCad3dSecSheetsForBase cells1 bc st).length) = st + s := by omega
          simpa [hEq] using hRec
    have hCadWf : AtotalCadWf base1 cells1
        (vkCad3dBuildAdjsAndSheets base1 cells1 exAdjs exSheets).1 := by
      refine ⟨by omega, by omega, hC1Pos, hCellsBound, hAdjsBound, fun b hb => ?_,
        by rw [hLA.1]; exact hLA.2.1, fun a ha => ?_⟩
      · have hLb := hLA.2.2 b hb (by omega)
        dsimp only at hLb
        have hBid : (base1[b]'hb).baseId = b := by have := hLb.1; omega
        have hSfEq : (base1[b]'hb).stackFirst = atotalStackPrefixSum base1 b := by
          have h0 := hLb.2.2.2.2.1; rw [Nat.zero_add] at h0; exact h0
        have hSL := hLb.2.2.2.2.2.1
        have hBd := hLb.2.2.2.2.2.2.1
        refine ⟨hBid, hLb.2.2.1, hLb.2.2.2.1, hSfEq, by omega, by omega, by omega,
          by omega, by omega, by omega, hCellsBound, fun k hk hidx => ?_⟩
        have hkP := hLb.2.2.2.2.2.2.2 k hk (by omega)
        have hCeq : cells1[(base1[b]'hb).stackFirst + k]'hidx =
            cells1[atotalStackPrefixSum base1 b + k]'(by omega) := by congr 1; omega
        rw [hCeq]
        refine ⟨by rw [hkP.1], by have := hkP.2.1; omega, hkP.2.2.1, hkP.2.2.2.1,
          hkP.2.2.2.2.1, hkP.2.2.2.2.2.1, hkP.2.2.2.2.2.2.1, hkP.2.2.2.2.2.2.2.1,
          fun hk0 hprv => ?_, hkP.2.2.2.2.2.2.2.2.2.1,
          fun hM => let hm := hkP.2.2.2.2.2.2.2.2.2.2.1 hM;
            ⟨hm.1, hm.2.1, hm.2.2.1, hm.2.2.2.1, hm.2.2.2.2.1⟩,
          hkP.2.2.2.2.2.2.2.2.2.2.2⟩
        have hPrvEq : cells1[(base1[b]'hb).stackFirst + k - 1]'hprv =
            cells1[atotalStackPrefixSum base1 b + k - 1]'(by omega) := by congr 1; omega
        rw [hPrvEq]; exact hkP.2.2.2.2.2.2.2.2.1 hk0
      · dsimp only [vkCad3dBuildAdjsAndSheets] at ha ⊢
        by_cases hlt : a < (base1.flatMap vkCad3dSecAdjsForBase).length
        · rw [List.getElem_append_left hlt]; exact hAutoAdjs _ (List.getElem_mem hlt)
        · rw [List.getElem_append_right (Nat.le_of_not_lt hlt), List.getElem_map]
          have hIdx : a - (base1.flatMap vkCad3dSecAdjsForBase).length < exAdjs.length := by
            rw [List.length_append, List.length_map] at ha; omega
          have hEa := hExA.2 _ hIdx
          exact ⟨hEa.1, hEa.2.1, hEa.2.2.1, rfl, hEa.2.2.2.2.1, hEa.2.2.2.2.2⟩
    dsimp only
    have hS0Len : samps0.length = base0.length := hB0.2.1
    refine ⟨hCadWf, fun op => ?_, by omega, by omega, fun b hb hbs hbz => ?_⟩
    · have hRegLen := atotalRegularizeBool3D_len base1 cells1
        (vkCad3dBuildAdjsAndSheets base1 cells1 exAdjs exSheets).1 op
      unfold AtotalSheetsWf
      refine ⟨by rw [hRegLen]; omega, by rw [hRegLen]; omega, hSheetsBound,
        fun c hc => vcm_reg_keep3d_le1 _ _ _ op c hc, fun s hs => ?_⟩
      rw [hRegLen]; dsimp only [vkCad3dBuildAdjsAndSheets] at hs ⊢
      by_cases hlt : s < (vkCad3dBuildSecSheetsAux cells1 base1 0).length
      · rw [List.getElem_append_left hlt]
        simpa using hAutoSheets base1 0 (fun bc hbc => by
          rcases List.mem_iff_getElem.mp hbc with ⟨b, hb, rfl⟩
          have hL := hLA.2.2 b hb (by omega); dsimp only at hL
          have hSf0 := hL.2.2.2.2.1; rw [Nat.zero_add] at hSf0
          have hSL0 := hL.2.2.2.2.2.1; have hBd0 := hL.2.2.2.2.2.2.1
          exact ⟨by omega, by omega, by omega⟩) s hlt
      · rw [List.getElem_append_right (Nat.le_of_not_lt hlt), List.getElem_map, List.getElem_range]
        have hIdx : s - (vkCad3dBuildSecSheetsAux cells1 base1 0).length < exSheets.length := by
          rw [List.length_append, List.length_map, List.length_range] at hs; omega
        have hEs := hExS.2 _ hIdx
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hIdx]
        unfold AtotalSheetWf; dsimp only
        exact ⟨by omega, hEs.1, hEs.2.1, hEs.2.2.1, hEs.2.2.2.1, hEs.2.2.2.2.1,
          hEs.2.2.2.2.2.1, hEs.2.2.2.2.2.2⟩
    · have hLb := hLA.2.2 b hb (by omega); dsimp only at hLb
      have hB0b := hB0.2.2 b (by omega) hbs
      exact ⟨by rw [hLb.2.1]; simpa using hB0b.2.2.2.1,
        by simpa [Nat.zero_add] using hLb.2.2.2.2.2.1⟩

/-! ## 2. Constructive `AtotalCad3DSemantic` Discharge (`vkCad3d_cell_region_semantic`) -/

private theorem vcm_exists_in_open_avoiding (xs : List CReal) :
    ∀ a b : CReal, a < b → ∃ t : CReal, a < t ∧ t < b ∧ ∀ v ∈ xs, t ≠ v := by
  induction xs with
  | nil =>
    intro a b hab
    refine ⟨(a + b) / (2 : CReal), ?_, ?_, fun _ h => by cases h⟩
    · have h2 : (0 : CReal) < (2 : CReal) := (vcm_ofRat_lt_iff 0 2).mpr (by decide)
      have h2ne : (2 : CReal) ≠ 0 := h2.2.symm
      have hlt : (2 : CReal) * a < (2 : CReal) * ((a + b) / (2 : CReal)) := by
        rw [CReal.div_eq_mul_inv]; grind
      apply Classical.byContradiction; intro hge
      exact (vcm_lt_iff.mp hlt).2 (CReal.mul_le_mul_of_nonneg_left (by grind) h2.1)
    · have h2 : (0 : CReal) < (2 : CReal) := (vcm_ofRat_lt_iff 0 2).mpr (by decide)
      have h2ne : (2 : CReal) ≠ 0 := h2.2.symm
      have hlt : (2 : CReal) * ((a + b) / (2 : CReal)) < (2 : CReal) * b := by
        rw [CReal.div_eq_mul_inv]; grind
      apply Classical.byContradiction; intro hge
      exact (vcm_lt_iff.mp hlt).2 (CReal.mul_le_mul_of_nonneg_left (by grind) h2.1)
  | cons v rest ih =>
    intro a b hab
    by_cases h1 : a < v
    · by_cases h2 : v < b
      · obtain ⟨t, ht1, ht2, hAv⟩ := ih a v h1
        refine ⟨t, ht1, by grind, fun u hu => ?_⟩
        rcases List.mem_cons.mp hu with rfl | htl
        · exact ht2.2
        · exact hAv u htl
      · obtain ⟨t, ht1, ht2, hAv⟩ := ih a b hab
        refine ⟨t, ht1, ht2, fun u hu => ?_⟩
        rcases List.mem_cons.mp hu with rfl | htl
        · intro heq; subst heq; exact h2 ht2
        · exact hAv u htl
    · obtain ⟨t, ht1, ht2, hAv⟩ := ih a b hab
      refine ⟨t, ht1, ht2, fun u hu => ?_⟩
      rcases List.mem_cons.mp hu with rfl | htl
      · intro heq; subst heq; exact h1 ht1
      · exact hAv u htl

private theorem vcm_find_open_gap (xs : List CReal) (t : CReal)
    (hInc : ∀ (i j : Nat) (hi : i < xs.length) (hj : j < xs.length), i < j →
      xs[i]'hi < xs[j]'hj)
    (hAv : ∀ v ∈ xs, t ≠ v) :
    ∃ r : Nat, r ≤ xs.length ∧
      (∀ (_ : 0 < r) (hlt : r - 1 < xs.length), xs[r - 1]'hlt < t) ∧
      (∀ (hhi : r < xs.length), t < xs[r]'hhi) := by
  induction xs with
  | nil => exact ⟨0, Nat.le_refl _, fun h => by omega, fun h => by simp at h⟩
  | cons x tl ih =>
    have hxNe : t ≠ x := hAv x (List.mem_cons_self ..)
    rcases CReal.le_total t x with hle | hge
    · exact ⟨0, Nat.zero_le _, fun h => by omega, fun _ => ⟨hle, hxNe⟩⟩
    · have hgt : x < t := ⟨hge, hxNe.symm⟩
      obtain ⟨r, hrLe, hLo, hHi⟩ := ih
        (fun i j hi hj hij => hInc (i + 1) (j + 1) (Nat.succ_lt_succ hi) (Nat.succ_lt_succ hj)
          (Nat.succ_lt_succ hij))
        (fun v hv => hAv v (List.mem_cons_of_mem x hv))
      refine ⟨r + 1, Nat.succ_le_succ hrLe, fun _ hlt => ?_, fun hhi => ?_⟩
      · cases r with
        | zero => simpa using hgt
        | succ r' => exact hLo (Nat.zero_lt_succ _) (by simpa using hlt)
      · exact hHi (by simpa using hhi)

private theorem vcm_gap1d_open {p : Pt3} {Dom : CReal → Prop} (f : CReal → CReal)
    (hDom : ∃ r0 : CReal, (0 : CReal) < r0 ∧ ∀ q : Pt3, Ball p r0 q → Dom q.1)
    (hCont : ∀ ε, (0 : CReal) < ε → ∃ δ, (0 : CReal) < δ ∧
      ∀ x', Dom x' → (x' - p.1) * (x' - p.1) < δ * δ →
        (f x' - f p.1) * (f x' - f p.1) < ε * ε)
    (sign : Bool) (hStrict : if sign then f p.1 < p.2.1 else p.2.1 < f p.1) :
    ∃ r : CReal, (0 : CReal) < r ∧ ∀ q : Pt3, Ball p r q →
      (if sign then f q.1 < q.2.1 else q.2.1 < f q.1) := by
  have h2ne : (2 : CReal) ≠ 0 := ((vcm_ofRat_lt_iff 0 2).mpr (by decide)).2.symm
  obtain ⟨r0, hr0, hD⟩ := hDom
  cases sign
  · let gap := (f p.1 - p.2.1) / (2 : CReal)
    have hGapPos : (0 : CReal) < gap := vcm_half_pos (by grind)
    obtain ⟨δ, hδ, hC⟩ := hCont gap hGapPos
    obtain ⟨r1, hr1, hr1a, hr1b⟩ := vcm_min_pos hδ hGapPos
    obtain ⟨r, hr, hra, hrb⟩ := vcm_min_pos hr0 hr1
    have hle1 : r ≤ δ := CReal.le_trans hrb hr1a
    have hle2 : r ≤ gap := CReal.le_trans hrb hr1b
    refine ⟨r, hr, fun q hq => ?_⟩
    have hDomQ : Dom q.1 := hD q (vcm_ball_mono hr hra hq)
    unfold Ball distSq at hq
    have hsqX : (q.1 - p.1) * (q.1 - p.1) < δ * δ := by
      have hnn1 := vcm_sq_nonneg (p.2.1 - q.2.1); have hnn2 := vcm_sq_nonneg (p.2.2 - q.2.2)
      have hle := CReal.le_trans (CReal.mul_le_mul_of_nonneg_left hle1 hr.1)
        (CReal.mul_le_mul_of_nonneg_right hle1 hδ.1)
      have hSym : (q.1 - p.1) * (q.1 - p.1) = (p.1 - q.1) * (p.1 - q.1) := by grind
      rw [hSym]; clear hCont hC hD; grind
    have hsqY : (q.2.1 - p.2.1) * (q.2.1 - p.2.1) < gap * gap := by
      have hnn1 := vcm_sq_nonneg (p.1 - q.1); have hnn2 := vcm_sq_nonneg (p.2.2 - q.2.2)
      have hle := CReal.le_trans (CReal.mul_le_mul_of_nonneg_left hle2 hr.1)
        (CReal.mul_le_mul_of_nonneg_right hle2 hGapPos.1)
      have hSym : (q.2.1 - p.2.1) * (q.2.1 - p.2.1) = (p.2.1 - q.2.1) * (p.2.1 - q.2.1) := by grind
      rw [hSym]; clear hCont hC hD; grind
    have hF := vcm_abs_of_sq_lt hGapPos (hC q.1 hDomQ hsqX)
    have hY := vcm_abs_of_sq_lt hGapPos hsqY
    have h2g : gap + gap = f p.1 - p.2.1 := by
      dsimp only [gap]; rw [CReal.div_eq_mul_inv]; clear hCont hC hD; grind
    clear hCont hC hD hsqX hsqY hq; grind
  · let gap := (p.2.1 - f p.1) / (2 : CReal)
    have hGapPos : (0 : CReal) < gap := vcm_half_pos (by grind)
    obtain ⟨δ, hδ, hC⟩ := hCont gap hGapPos
    obtain ⟨r1, hr1, hr1a, hr1b⟩ := vcm_min_pos hδ hGapPos
    obtain ⟨r, hr, hra, hrb⟩ := vcm_min_pos hr0 hr1
    have hle1 : r ≤ δ := CReal.le_trans hrb hr1a
    have hle2 : r ≤ gap := CReal.le_trans hrb hr1b
    refine ⟨r, hr, fun q hq => ?_⟩
    have hDomQ : Dom q.1 := hD q (vcm_ball_mono hr hra hq)
    unfold Ball distSq at hq
    have hsqX : (q.1 - p.1) * (q.1 - p.1) < δ * δ := by
      have hnn1 := vcm_sq_nonneg (p.2.1 - q.2.1); have hnn2 := vcm_sq_nonneg (p.2.2 - q.2.2)
      have hle := CReal.le_trans (CReal.mul_le_mul_of_nonneg_left hle1 hr.1)
        (CReal.mul_le_mul_of_nonneg_right hle1 hδ.1)
      have hSym : (q.1 - p.1) * (q.1 - p.1) = (p.1 - q.1) * (p.1 - q.1) := by grind
      rw [hSym]; clear hCont hC hD; grind
    have hsqY : (q.2.1 - p.2.1) * (q.2.1 - p.2.1) < gap * gap := by
      have hnn1 := vcm_sq_nonneg (p.1 - q.1); have hnn2 := vcm_sq_nonneg (p.2.2 - q.2.2)
      have hle := CReal.le_trans (CReal.mul_le_mul_of_nonneg_left hle2 hr.1)
        (CReal.mul_le_mul_of_nonneg_right hle2 hGapPos.1)
      have hSym : (q.2.1 - p.2.1) * (q.2.1 - p.2.1) = (p.2.1 - q.2.1) * (p.2.1 - q.2.1) := by grind
      rw [hSym]; clear hCont hC hD; grind
    have hF := vcm_abs_of_sq_lt hGapPos (hC q.1 hDomQ hsqX)
    have hY := vcm_abs_of_sq_lt hGapPos hsqY
    have h2g : gap + gap = p.2.1 - f p.1 := by
      dsimp only [gap]; rw [CReal.div_eq_mul_inv]; clear hCont hC hD; grind
    clear hCont hC hD hsqX hsqY hq; grind

private theorem vcm_gap2d_open {p : Pt3} {Dom : CReal → CReal → Prop}
    (f : CReal × CReal → CReal)
    (hDom : ∃ r0 : CReal, (0 : CReal) < r0 ∧ ∀ q : Pt3, Ball p r0 q → Dom q.1 q.2.1)
    (hCont : ∀ ε, (0 : CReal) < ε → ∃ δ, (0 : CReal) < δ ∧
      ∀ x' y', Dom x' y' →
        (x' - p.1) * (x' - p.1) + (y' - p.2.1) * (y' - p.2.1) < δ * δ →
        (f (x', y') - f (p.1, p.2.1)) * (f (x', y') - f (p.1, p.2.1)) < ε * ε)
    (sign : Bool) (hStrict : if sign then f (p.1, p.2.1) < p.2.2 else p.2.2 < f (p.1, p.2.1)) :
    ∃ r : CReal, (0 : CReal) < r ∧ ∀ q : Pt3, Ball p r q →
      (if sign then f (q.1, q.2.1) < q.2.2 else q.2.2 < f (q.1, q.2.1)) := by
  have h2ne : (2 : CReal) ≠ 0 := ((vcm_ofRat_lt_iff 0 2).mpr (by decide)).2.symm
  obtain ⟨r0, hr0, hD⟩ := hDom
  cases sign
  · let gap := (f (p.1, p.2.1) - p.2.2) / (2 : CReal)
    have hGapPos : (0 : CReal) < gap := vcm_half_pos (by grind)
    obtain ⟨δ, hδ, hC⟩ := hCont gap hGapPos
    obtain ⟨r1, hr1, hr1a, hr1b⟩ := vcm_min_pos hδ hGapPos
    obtain ⟨r, hr, hra, hrb⟩ := vcm_min_pos hr0 hr1
    have hle1 : r ≤ δ := CReal.le_trans hrb hr1a
    have hle2 : r ≤ gap := CReal.le_trans hrb hr1b
    refine ⟨r, hr, fun q hq => ?_⟩
    have hDomQ : Dom q.1 q.2.1 := hD q (vcm_ball_mono hr hra hq)
    unfold Ball distSq at hq
    have hsqXY : (q.1 - p.1) * (q.1 - p.1) + (q.2.1 - p.2.1) * (q.2.1 - p.2.1) < δ * δ := by
      have hnn := vcm_sq_nonneg (p.2.2 - q.2.2)
      have hle := CReal.le_trans (CReal.mul_le_mul_of_nonneg_left hle1 hr.1)
        (CReal.mul_le_mul_of_nonneg_right hle1 hδ.1)
      have hS1 : (q.1 - p.1) * (q.1 - p.1) = (p.1 - q.1) * (p.1 - q.1) := by grind
      have hS2 : (q.2.1 - p.2.1) * (q.2.1 - p.2.1) = (p.2.1 - q.2.1) * (p.2.1 - q.2.1) := by grind
      rw [hS1, hS2]; clear hCont hC hD; grind
    have hsqZ : (q.2.2 - p.2.2) * (q.2.2 - p.2.2) < gap * gap := by
      have hnn1 := vcm_sq_nonneg (p.1 - q.1); have hnn2 := vcm_sq_nonneg (p.2.1 - q.2.1)
      have hle := CReal.le_trans (CReal.mul_le_mul_of_nonneg_left hle2 hr.1)
        (CReal.mul_le_mul_of_nonneg_right hle2 hGapPos.1)
      have hS : (q.2.2 - p.2.2) * (q.2.2 - p.2.2) = (p.2.2 - q.2.2) * (p.2.2 - q.2.2) := by grind
      rw [hS]; clear hCont hC hD; grind
    have hF := vcm_abs_of_sq_lt hGapPos (hC q.1 q.2.1 hDomQ hsqXY)
    have hZ := vcm_abs_of_sq_lt hGapPos hsqZ
    have h2g : gap + gap = f (p.1, p.2.1) - p.2.2 := by
      dsimp only [gap]; rw [CReal.div_eq_mul_inv]; clear hCont hC hD; grind
    clear hCont hC hD hsqXY hsqZ hq; grind
  · let gap := (p.2.2 - f (p.1, p.2.1)) / (2 : CReal)
    have hGapPos : (0 : CReal) < gap := vcm_half_pos (by grind)
    obtain ⟨δ, hδ, hC⟩ := hCont gap hGapPos
    obtain ⟨r1, hr1, hr1a, hr1b⟩ := vcm_min_pos hδ hGapPos
    obtain ⟨r, hr, hra, hrb⟩ := vcm_min_pos hr0 hr1
    have hle1 : r ≤ δ := CReal.le_trans hrb hr1a
    have hle2 : r ≤ gap := CReal.le_trans hrb hr1b
    refine ⟨r, hr, fun q hq => ?_⟩
    have hDomQ : Dom q.1 q.2.1 := hD q (vcm_ball_mono hr hra hq)
    unfold Ball distSq at hq
    have hsqXY : (q.1 - p.1) * (q.1 - p.1) + (q.2.1 - p.2.1) * (q.2.1 - p.2.1) < δ * δ := by
      have hnn := vcm_sq_nonneg (p.2.2 - q.2.2)
      have hle := CReal.le_trans (CReal.mul_le_mul_of_nonneg_left hle1 hr.1)
        (CReal.mul_le_mul_of_nonneg_right hle1 hδ.1)
      have hS1 : (q.1 - p.1) * (q.1 - p.1) = (p.1 - q.1) * (p.1 - q.1) := by grind
      have hS2 : (q.2.1 - p.2.1) * (q.2.1 - p.2.1) = (p.2.1 - q.2.1) * (p.2.1 - q.2.1) := by grind
      rw [hS1, hS2]; clear hCont hC hD; grind
    have hsqZ : (q.2.2 - p.2.2) * (q.2.2 - p.2.2) < gap * gap := by
      have hnn1 := vcm_sq_nonneg (p.1 - q.1); have hnn2 := vcm_sq_nonneg (p.2.1 - q.2.1)
      have hle := CReal.le_trans (CReal.mul_le_mul_of_nonneg_left hle2 hr.1)
        (CReal.mul_le_mul_of_nonneg_right hle2 hGapPos.1)
      have hS : (q.2.2 - p.2.2) * (q.2.2 - p.2.2) = (p.2.2 - q.2.2) * (p.2.2 - q.2.2) := by grind
      rw [hS]; clear hCont hC hD; grind
    have hF := vcm_abs_of_sq_lt hGapPos (hC q.1 q.2.1 hDomQ hsqXY)
    have hZ := vcm_abs_of_sq_lt hGapPos hsqZ
    have h2g : gap + gap = p.2.2 - f (p.1, p.2.1) := by
      dsimp only [gap]; rw [CReal.div_eq_mul_inv]; clear hCont hC hD; grind
    clear hCont hC hD hsqXY hsqZ hq; grind

private theorem vcm_open_gap_inj {xs : List CReal}
    (hInc : ∀ (i j : Nat) (hi : i < xs.length) (hj : j < xs.length), i < j →
      xs[i]'hi < xs[j]'hj)
    {i1 i2 : Nat} (hi1 : i1 ≤ xs.length) (hi2 : i2 ≤ xs.length) {t : CReal}
    (hL1 : ∀ (_ : 0 < i1) (hlt : i1 - 1 < xs.length), xs[i1 - 1]'hlt < t)
    (hH1 : ∀ (hhi : i1 < xs.length), t < xs[i1]'hhi)
    (hL2 : ∀ (_ : 0 < i2) (hlt : i2 - 1 < xs.length), xs[i2 - 1]'hlt < t)
    (hH2 : ∀ (hhi : i2 < xs.length), t < xs[i2]'hhi) : i1 = i2 := by
  apply Classical.byContradiction; intro hne
  rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
  · have h1 := hH1 (by omega); have h2 := hL2 (by omega) (by omega)
    by_cases hAdj : i1 = i2 - 1
    · have hEq : xs[i1]'(by omega) = xs[i2 - 1]'(by omega) := by congr 1
      rw [hEq] at h1; exact (vcm_lt_iff.mp h1).2 h2.1
    · have h3 := hInc i1 (i2 - 1) (by omega) (by omega) (by omega)
      have hlt' : t < t := ⟨CReal.le_trans h1.1 (CReal.le_trans h3.1 h2.1),
        fun _ => (vcm_lt_iff.mp h1).2 (CReal.le_trans h3.1 h2.1)⟩
      exact hlt'.2 rfl
  · have h1 := hH2 (by omega); have h2 := hL1 (by omega) (by omega)
    by_cases hAdj : i2 = i1 - 1
    · have hEq : xs[i2]'(by omega) = xs[i1 - 1]'(by omega) := by congr 1
      rw [hEq] at h1; exact (vcm_lt_iff.mp h1).2 h2.1
    · have h3 := hInc i2 (i1 - 1) (by omega) (by omega) (by omega)
      have hlt' : t < t := ⟨CReal.le_trans h1.1 (CReal.le_trans h3.1 h2.1),
        fun _ => (vcm_lt_iff.mp h1).2 (CReal.le_trans h3.1 h2.1)⟩
      exact hlt'.2 rfl

private theorem vcm_base2d_find_and_inj (fs : List VkCad3dFiber2DInModel) (f0 b0 : Nat) :
    (∀ s ∈ (vkCad3dBuildBase2DAux fs f0 b0).2,
      f0 ≤ s.fiberIdx ∧ s.fiberIdx < f0 + fs.length ∧
      ∃ (hf : s.fiberIdx - f0 < fs.length),
        s.yPos < 2 * (fs[s.fiberIdx - f0]'hf).yVals.length + 1) ∧
    (∀ (f' j' : Nat) (hf' : f' < fs.length) (_ : j' < 2 * (fs[f']'hf').yVals.length + 1),
      ∃ (b : Nat) (hb : b < (vkCad3dBuildBase2DAux fs f0 b0).2.length),
        ((vkCad3dBuildBase2DAux fs f0 b0).2[b]'hb).fiberIdx = f0 + f' ∧
        ((vkCad3dBuildBase2DAux fs f0 b0).2[b]'hb).yPos = j' ∧
        ((vkCad3dBuildBase2DAux fs f0 b0).2[b]'hb).dim2 = (fs[f']'hf').dimX + (1 - j' % 2)) ∧
    (∀ (i1 i2 : Nat) (h1 : i1 < (vkCad3dBuildBase2DAux fs f0 b0).2.length)
       (h2 : i2 < (vkCad3dBuildBase2DAux fs f0 b0).2.length),
      ((vkCad3dBuildBase2DAux fs f0 b0).2[i1]'h1).fiberIdx =
        ((vkCad3dBuildBase2DAux fs f0 b0).2[i2]'h2).fiberIdx →
      ((vkCad3dBuildBase2DAux fs f0 b0).2[i1]'h1).yPos =
        ((vkCad3dBuildBase2DAux fs f0 b0).2[i2]'h2).yPos → i1 = i2) := by
  induction fs generalizing f0 b0 with
  | nil =>
    exact ⟨fun _ h => by simp [vkCad3dBuildBase2DAux] at h,
      fun _ _ hf => by simp at hf, fun _ _ h1 => by simp [vkCad3dBuildBase2DAux] at h1⟩
  | cons fi rest ih =>
    have hR := ih (f0 + 1) (b0 + (2 * fi.yVals.length + 1))
    refine ⟨fun s hs => ?_, fun f' j' hf' hj' => ?_, fun i1 i2 h1 h2 hf hy => ?_⟩
    · dsimp only [vkCad3dBuildBase2DAux] at hs
      rcases List.mem_append.mp hs with h1 | h2
      · rcases List.mem_map.mp h1 with ⟨j, hj, rfl⟩
        exact ⟨Nat.le_refl _, by simp, by simp, by simp [List.mem_range.mp hj]⟩
      · obtain ⟨hge, hlt, hfl, hyp⟩ := hR.1 s h2
        refine ⟨by omega, by simp; omega, by simp; omega, ?_⟩
        have hEq : s.fiberIdx - f0 = (s.fiberIdx - (f0 + 1)) + 1 := by omega
        simpa [hEq] using hyp
    · dsimp only [vkCad3dBuildBase2DAux]
      cases f' with
      | zero =>
        simp only [List.getElem_cons_zero] at hj' ⊢
        refine ⟨j', by simp; omega, ?_, ?_, ?_⟩
        · rw [List.getElem_append_left (by simp; omega), List.getElem_map, List.getElem_range]
          exact (Nat.add_zero f0).symm
        · rw [List.getElem_append_left (by simp; omega), List.getElem_map, List.getElem_range]
        · rw [List.getElem_append_left (by simp; omega), List.getElem_map, List.getElem_range]
      | succ f'' =>
        obtain ⟨b, hb, h1, h2, h3⟩ := hR.2.1 f'' j' (Nat.lt_of_succ_lt_succ hf')
          (by simpa [List.getElem_cons_succ] using hj')
        let mkS (j : Nat) : VkCad3dBaseSample2DModel :=
          { sxQ := fi.sxQ, syQ := vkCad3dFiberSampleY fi.yVals j, q := 2
            fiberIdx := f0, yPos := j, dim2 := fi.dimX + (1 - j % 2) }
        have hGe : ((List.range (2 * fi.yVals.length + 1)).map mkS).length ≤
            2 * fi.yVals.length + 1 + b := by simp
        have hSAt : ((List.range (2 * fi.yVals.length + 1)).map mkS ++
            (vkCad3dBuildBase2DAux rest (f0 + 1) (b0 + (2 * fi.yVals.length + 1))).2)[
              (2 * fi.yVals.length + 1) + b]'(by simp; omega) =
            (vkCad3dBuildBase2DAux rest (f0 + 1) (b0 + (2 * fi.yVals.length + 1))).2[b]'hb := by
          rw [List.getElem_append_right hGe]; simp
        refine ⟨(2 * fi.yVals.length + 1) + b, by simp; omega, ?_, ?_, ?_⟩
        · change VkCad3dBaseSample2DModel.fiberIdx (((List.range (2 * fi.yVals.length + 1)).map mkS
            ++ (vkCad3dBuildBase2DAux rest (f0 + 1) (b0 + (2 * fi.yVals.length + 1))).2)[
              (2 * fi.yVals.length + 1) + b]'(by simp; omega)) = _
          rw [hSAt]; omega
        · change VkCad3dBaseSample2DModel.yPos (((List.range (2 * fi.yVals.length + 1)).map mkS
            ++ (vkCad3dBuildBase2DAux rest (f0 + 1) (b0 + (2 * fi.yVals.length + 1))).2)[
              (2 * fi.yVals.length + 1) + b]'(by simp; omega)) = _
          rw [hSAt]; exact h2
        · change VkCad3dBaseSample2DModel.dim2 (((List.range (2 * fi.yVals.length + 1)).map mkS
            ++ (vkCad3dBuildBase2DAux rest (f0 + 1) (b0 + (2 * fi.yVals.length + 1))).2)[
              (2 * fi.yVals.length + 1) + b]'(by simp; omega)) = _
          rw [hSAt]; simpa [List.getElem_cons_succ] using h3
    · dsimp only [vkCad3dBuildBase2DAux] at h1 h2 hf hy
      let mkS (j : Nat) : VkCad3dBaseSample2DModel :=
        { sxQ := fi.sxQ, syQ := vkCad3dFiberSampleY fi.yVals j, q := 2
          fiberIdx := f0, yPos := j, dim2 := fi.dimX + (1 - j % 2) }
      let tailS := (vkCad3dBuildBase2DAux rest (f0 + 1) (b0 + (2 * fi.yVals.length + 1))).2
      have hLenL : ((List.range (2 * fi.yVals.length + 1)).map mkS).length =
          2 * fi.yVals.length + 1 := by simp
      change i1 < ((List.range (2 * fi.yVals.length + 1)).map mkS ++ tailS).length at h1
      change i2 < ((List.range (2 * fi.yVals.length + 1)).map mkS ++ tailS).length at h2
      change (((List.range (2 * fi.yVals.length + 1)).map mkS ++ tailS)[i1]'h1).fiberIdx =
        (((List.range (2 * fi.yVals.length + 1)).map mkS ++ tailS)[i2]'h2).fiberIdx at hf
      change (((List.range (2 * fi.yVals.length + 1)).map mkS ++ tailS)[i1]'h1).yPos =
        (((List.range (2 * fi.yVals.length + 1)).map mkS ++ tailS)[i2]'h2).yPos at hy
      by_cases h1l : i1 < 2 * fi.yVals.length + 1
      · by_cases h2l : i2 < 2 * fi.yVals.length + 1
        · rw [List.getElem_append_left (by rw [hLenL]; omega),
            List.getElem_append_left (by rw [hLenL]; omega),
            List.getElem_map, List.getElem_map, List.getElem_range, List.getElem_range] at hy
          exact hy
        · rw [List.getElem_append_left (by rw [hLenL]; omega),
            List.getElem_append_right (by rw [hLenL]; omega),
            List.getElem_map, List.getElem_range] at hf
          have h2' : i2 - (2 * fi.yVals.length + 1) < tailS.length := by
            rw [List.length_append, hLenL] at h2; omega
          have hge := (hR.1 _ (List.getElem_mem h2')).1
          simp only [hLenL] at hf; dsimp only [mkS] at hf; omega
      · by_cases h2l : i2 < 2 * fi.yVals.length + 1
        · rw [List.getElem_append_right (by rw [hLenL]; omega),
            List.getElem_append_left (by rw [hLenL]; omega),
            List.getElem_map, List.getElem_range] at hf
          have h1' : i1 - (2 * fi.yVals.length + 1) < tailS.length := by
            rw [List.length_append, hLenL] at h1; omega
          have hge := (hR.1 _ (List.getElem_mem h1')).1
          simp only [hLenL] at hf; dsimp only [mkS] at hf; omega
        · rw [List.getElem_append_right (by rw [hLenL]; omega),
            List.getElem_append_right (by rw [hLenL]; omega)] at hf hy
          simp only [hLenL] at hf hy
          have h1' : i1 - (2 * fi.yVals.length + 1) < tailS.length := by
            rw [List.length_append, hLenL] at h1; omega
          have h2' : i2 - (2 * fi.yVals.length + 1) < tailS.length := by
            rw [List.length_append, hLenL] at h2; omega
          have hEq := hR.2.2 (i1 - (2 * fi.yVals.length + 1)) (i2 - (2 * fi.yVals.length + 1))
            h1' h2' hf hy
          omega

private theorem vcm_cell_open {solA solB : VkabSolidDescModel}
    {fibers : List VkCad3dFiber2DInModel} {zStacks : List VkCad3dZStackInModel}
    {cx : VkCad3dComplexModel} (w : VkCad3dFiberGeomWitness solA solB fibers zStacks)
    (hBZLen : cx.base.length = zStacks.length) (hBSLen : cx.base.length = cx.samples.length)
    (hSampsEq : cx.samples = (vkCad3dBuildBase2D fibers).2)
    (hFibLtFn : ∀ (b : Nat) (hb : b < cx.samples.length),
      (cx.samples[b]'hb).fiberIdx < fibers.length)
    (c : Nat) (p : Pt3) (hIn : vkCad3dCellRegion w.xEv w.ySec w.zSec cx c p) :
    Interior (vkCad3dCellRegion w.xEv w.ySec w.zSec cx c) p := by
  rcases hIn with ⟨hc, hb, hSec, hDim, ⟨hfEv, hjEv, ⟨hxLo, hxHi⟩, hyLo, hyHi⟩, hzLo, hzHi⟩
  let cl := cx.cells3[c]'hc; let sm := cx.samples[cl.baseId]'hb
  have hFibLt : sm.fiberIdx < fibers.length := hFibLtFn cl.baseId hb
  have hBaseLtZ : cl.baseId < zStacks.length := by dsimp only [cl]; omega
  have hSmGetD : (vkCad3dBuildBase2D fibers).2.getD cl.baseId default = sm := by
    rw [← hSampsEq, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hb]; rfl
  have hXRad : ∃ rx : CReal, (0 : CReal) < rx ∧
      ∀ x' : CReal, (x' - p.1) * (x' - p.1) < rx * rx →
        vkCad3dOpenXInterval w.xEv sm.fiberIdx x' := by
    let i := sm.fiberIdx / 2
    have hL : ∃ r1 : CReal, (0 : CReal) < r1 ∧ ∀ x', (x' - p.1) * (x' - p.1) < r1 * r1 →
        ∀ (_ : 0 < i) (hlt : i - 1 < w.xEv.length), w.xEv[i - 1]'hlt < x' := by
      by_cases h : 0 < i ∧ i - 1 < w.xEv.length
      · have hlt := hxLo h.1 h.2
        refine ⟨p.1 - w.xEv[i - 1]'h.2, by grind, fun x' hx' _ _ => ?_⟩
        have hA := vcm_abs_of_sq_lt (by grind : (0 : CReal) < p.1 - w.xEv[i - 1]'h.2) hx'; grind
      · exact ⟨(1 : CReal), vcm_zero_lt_one, fun _ _ h1 h2 => absurd ⟨h1, h2⟩ h⟩
    have hU : ∃ r2 : CReal, (0 : CReal) < r2 ∧ ∀ x', (x' - p.1) * (x' - p.1) < r2 * r2 →
        ∀ (hhi : i < w.xEv.length), x' < w.xEv[i]'hhi := by
      by_cases h : i < w.xEv.length
      · have hlt := hxHi h
        refine ⟨w.xEv[i]'h - p.1, by grind, fun x' hx' _ => ?_⟩
        have hA := vcm_abs_of_sq_lt (by grind : (0 : CReal) < w.xEv[i]'h - p.1) hx'; grind
      · exact ⟨(1 : CReal), vcm_zero_lt_one, fun _ _ hhi => absurd hhi h⟩
    obtain ⟨r1, hr1, hL1⟩ := hL; obtain ⟨r2, hr2, hU2⟩ := hU
    obtain ⟨rx, hrx, hrx1, hrx2⟩ := vcm_min_pos hr1 hr2
    refine ⟨rx, hrx, fun x' hx' => ⟨hL1 x' ?_, hU2 x' ?_⟩⟩
    · have hle := CReal.le_trans (CReal.mul_le_mul_of_nonneg_left hrx1 hrx.1)
        (CReal.mul_le_mul_of_nonneg_right hrx1 hr1.1)
      exact ⟨CReal.le_trans hx'.1 hle, fun heq => hx'.2 (CReal.le_antisymm hx'.1 (heq ▸ hle))⟩
    · have hle := CReal.le_trans (CReal.mul_le_mul_of_nonneg_left hrx2 hrx.1)
        (CReal.mul_le_mul_of_nonneg_right hrx2 hr2.1)
      exact ⟨CReal.le_trans hx'.1 hle, fun heq => hx'.2 (CReal.le_antisymm hx'.1 (heq ▸ hle))⟩
  obtain ⟨rx, hrx, hXOk⟩ := hXRad
  have hXBall : ∃ r0 : CReal, (0 : CReal) < r0 ∧
      ∀ q : Pt3, Ball p r0 q → vkCad3dOpenXInterval w.xEv sm.fiberIdx q.1 := by
    refine ⟨rx, hrx, fun q hq => hXOk q.1 ?_⟩
    unfold Ball distSq at hq
    have hnn1 := vcm_sq_nonneg (p.2.1 - q.2.1); have hnn2 := vcm_sq_nonneg (p.2.2 - q.2.2)
    have hSym : (q.1 - p.1) * (q.1 - p.1) = (p.1 - q.1) * (p.1 - q.1) := by grind
    rw [hSym]; clear hXOk hFibLtFn; grind
  have hYLoR : ∃ r : CReal, (0 : CReal) < r ∧ ∀ q, Ball p r q →
      ∀ (_ : 0 < sm.yPos / 2) (hlt : sm.yPos / 2 - 1 < (w.ySec sm.fiberIdx).length),
        ((w.ySec sm.fiberIdx)[sm.yPos / 2 - 1]'hlt) q.1 < q.2.1 := by
    by_cases h : 0 < sm.yPos / 2 ∧ sm.yPos / 2 - 1 < (w.ySec sm.fiberIdx).length
    · obtain ⟨r, hr, hOk⟩ := vcm_gap1d_open ((w.ySec sm.fiberIdx)[sm.yPos / 2 - 1]'h.2) hXBall
        (w.hyCont sm.fiberIdx (sm.yPos / 2 - 1) hFibLt hfEv h.2 p.1 ⟨hxLo, hxHi⟩) true
        (hyLo h.1 h.2)
      exact ⟨r, hr, fun q hq _ _ => hOk q hq⟩
    · exact ⟨(1 : CReal), vcm_zero_lt_one, fun _ _ h1 h2 => absurd ⟨h1, h2⟩ h⟩
  have hYHiR : ∃ r : CReal, (0 : CReal) < r ∧ ∀ q, Ball p r q →
      ∀ (hhi : sm.yPos / 2 < (w.ySec sm.fiberIdx).length),
        q.2.1 < ((w.ySec sm.fiberIdx)[sm.yPos / 2]'hhi) q.1 := by
    by_cases h : sm.yPos / 2 < (w.ySec sm.fiberIdx).length
    · obtain ⟨r, hr, hOk⟩ := vcm_gap1d_open ((w.ySec sm.fiberIdx)[sm.yPos / 2]'h) hXBall
        (w.hyCont sm.fiberIdx (sm.yPos / 2) hFibLt hfEv h p.1 ⟨hxLo, hxHi⟩) false (hyHi h)
      exact ⟨r, hr, fun q hq _ => hOk q hq⟩
    · exact ⟨(1 : CReal), vcm_zero_lt_one, fun _ _ hhi => absurd hhi h⟩
  obtain ⟨ry1, hry1, hY1⟩ := hYLoR; obtain ⟨ry2, hry2, hY2⟩ := hYHiR
  obtain ⟨rxy, hrxy, hrxy1, hrxy2⟩ := vcm_min_pos hrx hry1
  obtain ⟨rBase, hrBase, hrB1, hrB2⟩ := vcm_min_pos hrxy hry2
  have hBaseOk : ∀ q : Pt3, Ball p rBase q →
      vkCad3dOpenBaseRegion w.xEv w.ySec sm.fiberIdx sm.yPos q.1 q.2.1 := by
    intro q hq
    refine ⟨hfEv, hjEv, ?_, ?_, ?_⟩
    · have hB := vcm_ball_mono hrBase (CReal.le_trans hrB1 hrxy1) hq
      have hSq : (q.1 - p.1) * (q.1 - p.1) < rx * rx := by
        unfold Ball distSq at hB
        have hnn1 := vcm_sq_nonneg (p.2.1 - q.2.1); have hnn2 := vcm_sq_nonneg (p.2.2 - q.2.2)
        have hSym : (q.1 - p.1) * (q.1 - p.1) = (p.1 - q.1) * (p.1 - q.1) := by grind
        rw [hSym]; clear hXOk hY1 hY2 hXBall hFibLtFn; grind
      exact hXOk q.1 hSq
    · exact hY1 q (vcm_ball_mono hrBase (CReal.le_trans hrB1 hrxy2) hq)
    · exact hY2 q (vcm_ball_mono hrBase hrB2 hq)
  have hBaseBall : ∃ r0 : CReal, (0 : CReal) < r0 ∧
      ∀ q : Pt3, Ball p r0 q →
        vkCad3dOpenBaseRegion w.xEv w.ySec sm.fiberIdx sm.yPos q.1 q.2.1 :=
    ⟨rBase, hrBase, hBaseOk⟩
  have hBaseP : vkCad3dOpenBaseRegion w.xEv w.ySec sm.fiberIdx sm.yPos p.1 p.2.1 :=
    ⟨hfEv, hjEv, ⟨hxLo, hxHi⟩, hyLo, hyHi⟩
  have hZLoR : ∃ r : CReal, (0 : CReal) < r ∧ ∀ q, Ball p r q →
      ∀ (_ : 0 < cl.stackPos / 2) (hlt : cl.stackPos / 2 - 1 < (w.zSec cl.baseId).length),
        ((w.zSec cl.baseId)[cl.stackPos / 2 - 1]'hlt) (q.1, q.2.1) < q.2.2 := by
    by_cases h : 0 < cl.stackPos / 2 ∧ cl.stackPos / 2 - 1 < (w.zSec cl.baseId).length
    · have hCt := w.hzCont cl.baseId (cl.stackPos / 2 - 1) hBaseLtZ h.2 p.1 p.2.1
      dsimp only at hCt; rw [hSmGetD] at hCt
      obtain ⟨r, hr, hOk⟩ := vcm_gap2d_open ((w.zSec cl.baseId)[cl.stackPos / 2 - 1]'h.2)
        hBaseBall (hCt hDim hBaseP) true (hzLo h.1 h.2)
      exact ⟨r, hr, fun q hq _ _ => hOk q hq⟩
    · exact ⟨(1 : CReal), vcm_zero_lt_one, fun _ _ h1 h2 => absurd ⟨h1, h2⟩ h⟩
  have hZHiR : ∃ r : CReal, (0 : CReal) < r ∧ ∀ q, Ball p r q →
      ∀ (hhi : cl.stackPos / 2 < (w.zSec cl.baseId).length),
        q.2.2 < ((w.zSec cl.baseId)[cl.stackPos / 2]'hhi) (q.1, q.2.1) := by
    by_cases h : cl.stackPos / 2 < (w.zSec cl.baseId).length
    · have hCt := w.hzCont cl.baseId (cl.stackPos / 2) hBaseLtZ h p.1 p.2.1
      dsimp only at hCt; rw [hSmGetD] at hCt
      obtain ⟨r, hr, hOk⟩ := vcm_gap2d_open ((w.zSec cl.baseId)[cl.stackPos / 2]'h)
        hBaseBall (hCt hDim hBaseP) false (hzHi h)
      exact ⟨r, hr, fun q hq _ => hOk q hq⟩
    · exact ⟨(1 : CReal), vcm_zero_lt_one, fun _ _ hhi => absurd hhi h⟩
  obtain ⟨rz1, hrz1, hZ1⟩ := hZLoR; obtain ⟨rz2, hrz2, hZ2⟩ := hZHiR
  obtain ⟨rc, hrc, hrc1, hrc2⟩ := vcm_min_pos hrBase hrz1
  obtain ⟨r, hr, hr1, hr2⟩ := vcm_min_pos hrc hrz2
  refine ⟨r, hr, fun q hq => ⟨hc, hb, hSec, hDim, ?_, ?_, ?_⟩⟩
  · exact hBaseOk q (vcm_ball_mono hr (CReal.le_trans hr1 hrc1) hq)
  · exact hZ1 q (vcm_ball_mono hr (CReal.le_trans hr1 hrc2) hq)
  · exact hZ2 q (vcm_ball_mono hr hr2 hq)

/-- Constructive `AtotalCad3DSemantic` discharge: proves ALL 9 fields of `AtotalCad3DSemantic`
for the constructively built cell complex `cx` over `(vkabSolidSet3 solA, vkabSolidSet3 solB)`! -/
public theorem vkCad3d_cell_region_semantic {solA solB : VkabSolidDescModel}
    {fibers : List VkCad3dFiber2DInModel} {zStacks : List VkCad3dZStackInModel}
    {exAdjs : List AtotalCadAdjModel} {exSheets : List AtotalSheetModel}
    {cx : VkCad3dComplexModel}
    (hFib : VkCad3dFibersValid fibers)
    (hZLen : zStacks.length = (vkCad3dBuildBase2D fibers).1.length)
    (hZVal : ∀ (b : Nat) (hb : b < zStacks.length), VkCad3dZStackValid (zStacks[b]'hb))
    (hSolA : VkCad3dSolidDescValid solA) (hSolB : VkCad3dSolidDescValid solB)
    (hBuild : vkCad3dBuildComplex solA solB fibers zStacks exAdjs exSheets = some cx)
    (hCellsBound : cx.cells3.length ≤ atotalMaxCells)
    (hAdjsBound : cx.adjs.length ≤ atotalMaxAdjs)
    (hSheetsBound : cx.sheets.length ≤ atotalMaxSheets)
    (hExA : VkCad3dExtraAdjsValid cx.base cx.cells3 exAdjs)
    (hExS : VkCad3dExtraSheetsValid cx.cells3.length exSheets)
    (w : VkCad3dFiberGeomWitness solA solB fibers zStacks)
    (hDelin : VkCad3dDelineable solA solB cx (vkCad3dCellRegion w.xEv w.ySec w.zSec cx)) :
    AtotalCad3DSemantic cx.base cx.cells3 (vkabSolidSet3 solA) (vkabSolidSet3 solB)
      (vkCad3dSkeletonK w.xEv w.ySec w.zSec cx)
      (vkCad3dCellRegion w.xEv w.ySec w.zSec cx) := by
  obtain ⟨hCadWf, _, hBSLen, hBZLen, hBaseInfo⟩ :=
    vkCad3d_build_complex_wf hFib hZLen hZVal hSolA hSolB hBuild
      hCellsBound hAdjsBound hSheetsBound hExA hExS
  have hSampsEq : cx.samples = (vkCad3dBuildBase2D fibers).2 := by
    unfold vkCad3dBuildComplex at hBuild
    rcases hB2 : vkCad3dBuildBase2D fibers with ⟨b0, s0⟩
    rw [hB2] at hBuild; dsimp only at hBuild
    cases hL : vkCad3dLiftAllStacks solA solB b0 s0 zStacks with
    | none => rw [hL] at hBuild; cases hBuild
    | some pr => rw [hL] at hBuild; simp only [Option.some.injEq] at hBuild; subst hBuild; rfl
  have hB2FI := vcm_base2d_find_and_inj fibers 0 0
  rw [← vkCad3dBuildBase2D, ← hSampsEq] at hB2FI
  have hCellOpen : ∀ c : Nat, atotalIsOpen3DCell cx.base cx.cells3 c →
      ∀ p : Pt3, vkCad3dCellRegion w.xEv w.ySec w.zSec cx c p →
        Interior (vkCad3dCellRegion w.xEv w.ySec w.zSec cx c) p := fun c _ p hIn =>
    vcm_cell_open w hBZLen hBSLen hSampsEq
      (fun b hb => by have := (hB2FI.1 (cx.samples[b]'hb) (List.getElem_mem hb)).2.1; omega) c p hIn
  refine ⟨vcm_isRegularClosed_regularize _, vcm_isRegularClosed_regularize _, ?_, ?_,
    hCellOpen, ?_, ?_, ?_, ?_⟩
  · -- IsClosed3 K
    intro p hp ⟨c, hOp, hIn⟩
    obtain ⟨r, hr, hBall⟩ := hCellOpen c hOp p hIn
    obtain ⟨q, hq, hKq⟩ := hp r hr; exact hKq ⟨c, hOp, hBall q hq⟩
  · -- EmptyInterior3 K
    intro p ⟨r, hr, hSub⟩
    have hr3 : (0 : CReal) < r / (3 : CReal) :=
      vcm_div_pos hr ((vcm_ofRat_lt_iff 0 3).mpr (by decide))
    obtain ⟨x', hx1, hx2, hxAv⟩ :=
      vcm_exists_in_open_avoiding w.xEv (p.1 - r / (3 : CReal)) (p.1 + r / (3 : CReal)) (by grind)
    obtain ⟨ix, hixLe, hxLo, hxHi⟩ := vcm_find_open_gap w.xEv x' w.hxInc hxAv
    have hfLt : 2 * ix < fibers.length := by rw [w.hxLen]; omega
    have hXInt : vkCad3dOpenXInterval w.xEv (2 * ix) x' :=
      ⟨fun h1 h2 => by simpa [show 2 * ix / 2 = ix by omega] using hxLo (by omega) (by omega),
       fun h2 => by simpa [show 2 * ix / 2 = ix by omega] using hxHi (by omega)⟩
    obtain ⟨y', hy1, hy2, hyAv⟩ := vcm_exists_in_open_avoiding ((w.ySec (2 * ix)).map (· x'))
      (p.2.1 - r / (3 : CReal)) (p.2.1 + r / (3 : CReal)) (by grind)
    obtain ⟨iy, hiyLe, hyLo, hyHi⟩ := vcm_find_open_gap ((w.ySec (2 * ix)).map (· x')) y'
      (fun i j hi hj hij => by
        simp only [List.getElem_map]
        exact w.hyInc (2 * ix) i j hfLt (by omega) (by simp at hi; exact hi)
          (by simp at hj; exact hj) x' hXInt hij)
      hyAv
    have hjLt : 2 * iy < 2 * (fibers[2 * ix]'hfLt).yVals.length + 1 := by
      have := w.hyLen (2 * ix) hfLt; simp at hiyLe; omega
    obtain ⟨b, hbS, hbF, hbY, hbD⟩ := hB2FI.2.1 (2 * ix) (2 * iy) hfLt hjLt
    have hbB : b < cx.base.length := by omega
    have hbZ : b < zStacks.length := by omega
    have hDxEven : (fibers[2 * ix]'hfLt).dimX = 1 := by
      have := (hFib.2.2.2.2 (2 * ix) hfLt).2.2.1; omega
    have hSmGetD : (vkCad3dBuildBase2D fibers).2.getD b default = cx.samples[b]'hbS := by
      rw [← hSampsEq, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hbS]; rfl
    have hBaseXY : vkCad3dOpenBaseRegion w.xEv w.ySec (cx.samples[b]'hbS).fiberIdx
        (cx.samples[b]'hbS).yPos x' y' := by
      rw [hbF, hbY, Nat.zero_add]
      refine ⟨by omega, by omega, hXInt, fun h1 h2 => ?_, fun h2 => ?_⟩
      · have hRaw := hyLo (by omega) (by simp [show 2 * iy / 2 = iy by omega] at h2 ⊢; exact h2)
        simp only [List.getElem_map] at hRaw
        have hEl : ∀ (j1 j2 : Nat) (_ : j1 = j2) (hl1 : j1 < (w.ySec (2 * ix)).length)
            (hl2 : j2 < (w.ySec (2 * ix)).length),
            ((w.ySec (2 * ix))[j1]'hl1) x' = ((w.ySec (2 * ix))[j2]'hl2) x' := by
          intro _ _ e _ _; subst e; rfl
        rw [hEl _ _ (by omega : 2 * iy / 2 - 1 = iy - 1) h2 (by omega)]; exact hRaw
      · have hRaw := hyHi (by simp [show 2 * iy / 2 = iy by omega] at h2 ⊢; exact h2)
        simp only [List.getElem_map] at hRaw
        have hEl : ∀ (j1 j2 : Nat) (_ : j1 = j2) (hl1 : j1 < (w.ySec (2 * ix)).length)
            (hl2 : j2 < (w.ySec (2 * ix)).length),
            ((w.ySec (2 * ix))[j1]'hl1) x' = ((w.ySec (2 * ix))[j2]'hl2) x' := by
          intro _ _ e _ _; subst e; rfl
        rw [hEl _ _ (by omega : 2 * iy / 2 = iy) h2 (by omega)]; exact hRaw
    obtain ⟨z', hz1, hz2, hzAv⟩ := vcm_exists_in_open_avoiding ((w.zSec b).map (· (x', y')))
      (p.2.2 - r / (3 : CReal)) (p.2.2 + r / (3 : CReal)) (by grind)
    obtain ⟨iz, hizLe, hzLo, hzHi⟩ := vcm_find_open_gap ((w.zSec b).map (· (x', y'))) z'
      (fun i j hi hj hij => by
        simp only [List.getElem_map]
        have hInc := w.hzInc b i j hbZ (by simp at hi; exact hi) (by simp at hj; exact hj) x' y'
        dsimp only at hInc; rw [hSmGetD] at hInc
        exact hInc (by rw [hbD, hDxEven]; omega) hBaseXY hij)
      hzAv
    have hSLen : (cx.base[b]'hbB).stackLen = 2 * (w.zSec b).length + 1 := by
      rw [w.hzLen b hbZ]; exact (hBaseInfo b hbB hbS hbZ).2
    have hDim2 : (cx.base[b]'hbB).dim2 = 2 := by
      rw [(hBaseInfo b hbB hbS hbZ).1, hbD, hDxEven]; omega
    have hBwf := hCadWf.2.2.2.2.2.1 b hbB
    let c := (cx.base[b]'hbB).stackFirst + 2 * iz
    have hizLt : 2 * iz < (cx.base[b]'hbB).stackLen := by simp at hizLe; omega
    have hcLt : c < cx.cells3.length := by have := hBwf.2.2.2.2.2.2.1; omega
    have hCellP := hBwf.2.2.2.2.2.2.2.2.2.2.2 (2 * iz) hizLt hcLt
    have hOp : atotalIsOpen3DCell cx.base cx.cells3 c :=
      ⟨hcLt, by rw [hCellP.2.1]; exact hbB,
       by have hBeq : cx.base[(cx.cells3[c]'hcLt).baseId]'(by rw [hCellP.2.1]; exact hbB) =
            cx.base[b]'hbB := by congr 1; exact hCellP.2.1
          rw [hBeq]; exact hDim2,
       by dsimp only [c]; rw [hCellP.2.2.2.1]; omega⟩
    have hInC : vkCad3dCellRegion w.xEv w.ySec w.zSec cx c (x', y', z') := by
      have hSmEq : cx.samples[(cx.cells3[c]'hcLt).baseId]'(by rw [hCellP.2.1]; exact hbS) =
          cx.samples[b]'hbS := by congr 1; exact hCellP.2.1
      rw [Nat.zero_add] at hbF
      refine ⟨hcLt, by rw [hCellP.2.1]; exact hbS, by dsimp only [c]; rw [hCellP.2.2.2.1]; omega,
        by rw [hSmEq, hbD, hDxEven]; omega,
        ⟨by rw [hSmEq, hbF]; omega, by rw [hSmEq, hbY]; omega,
         ⟨fun h1 h2 => by
            have hEq : (cx.samples[(cx.cells3[c]'hcLt).baseId]'(by
                rw [hCellP.2.1]; exact hbS)).fiberIdx / 2 = ix := by rw [hSmEq, hbF]; omega
            simpa [hEq] using hxLo (by omega) (by omega),
          fun h2 => by
            have hEq : (cx.samples[(cx.cells3[c]'hcLt).baseId]'(by
                rw [hCellP.2.1]; exact hbS)).fiberIdx / 2 = ix := by rw [hSmEq, hbF]; omega
            simpa [hEq] using hxHi (by omega)⟩,
         fun h1 h2 => by
          have hEqF : (cx.samples[(cx.cells3[c]'hcLt).baseId]'(by
              rw [hCellP.2.1]; exact hbS)).fiberIdx = 2 * ix := by rw [hSmEq]; exact hbF
          have hEqY : (cx.samples[(cx.cells3[c]'hcLt).baseId]'(by
              rw [hCellP.2.1]; exact hbS)).yPos / 2 = iy := by rw [hSmEq, hbY]; omega
          have hRaw := hyLo (by omega) (by simp [hEqF, hEqY] at h2 ⊢; exact h2)
          simp only [List.getElem_map] at hRaw
          have hEl : ∀ (f1 f2 : Nat) (_ : f1 = f2) (j1 j2 : Nat) (_ : j1 = j2)
              (hl1 : j1 < (w.ySec f1).length) (hl2 : j2 < (w.ySec f2).length),
              ((w.ySec f1)[j1]'hl1) x' = ((w.ySec f2)[j2]'hl2) x' := by
            intro _ _ e1 _ _ e2 _ _; subst e1; subst e2; rfl
          rw [hEl _ _ hEqF _ _ (by omega : _ = iy - 1) h2 (by rw [← hEqF]; omega)]
          exact hRaw,
         fun h2 => by
          have hEqF : (cx.samples[(cx.cells3[c]'hcLt).baseId]'(by
              rw [hCellP.2.1]; exact hbS)).fiberIdx = 2 * ix := by rw [hSmEq]; exact hbF
          have hEqY : (cx.samples[(cx.cells3[c]'hcLt).baseId]'(by
              rw [hCellP.2.1]; exact hbS)).yPos / 2 = iy := by rw [hSmEq, hbY]; omega
          have hRaw := hyHi (by simp [hEqF, hEqY] at h2 ⊢; exact h2)
          simp only [List.getElem_map] at hRaw
          have hEl : ∀ (f1 f2 : Nat) (_ : f1 = f2) (j1 j2 : Nat) (_ : j1 = j2)
              (hl1 : j1 < (w.ySec f1).length) (hl2 : j2 < (w.ySec f2).length),
              ((w.ySec f1)[j1]'hl1) x' = ((w.ySec f2)[j2]'hl2) x' := by
            intro _ _ e1 _ _ e2 _ _; subst e1; subst e2; rfl
          rw [hEl _ _ hEqF _ _ hEqY h2 (by rw [← hEqF, ← hEqY]; exact h2)]
          exact hRaw⟩,
        fun h1 h2 => by
          have hEqB : (cx.cells3[c]'hcLt).baseId = b := hCellP.2.1
          have hEqZ : (cx.cells3[c]'hcLt).stackPos / 2 = iz := by rw [hCellP.2.2.1]; omega
          have hRaw := hzLo (by omega) (by simp [hEqB, hEqZ] at h2 ⊢; exact h2)
          simp only [List.getElem_map] at hRaw
          have hEl : ∀ (b1 b2 : Nat) (_ : b1 = b2) (j1 j2 : Nat) (_ : j1 = j2)
              (hl1 : j1 < (w.zSec b1).length) (hl2 : j2 < (w.zSec b2).length),
              ((w.zSec b1)[j1]'hl1) (x', y') = ((w.zSec b2)[j2]'hl2) (x', y') := by
            intro _ _ e1 _ _ e2 _ _; subst e1; subst e2; rfl
          rw [hEl _ _ hEqB _ _ (by omega : _ = iz - 1) h2 (by rw [← hEqB]; omega)]
          exact hRaw,
        fun h2 => by
          have hEqB : (cx.cells3[c]'hcLt).baseId = b := hCellP.2.1
          have hEqZ : (cx.cells3[c]'hcLt).stackPos / 2 = iz := by rw [hCellP.2.2.1]; omega
          have hRaw := hzHi (by simp [hEqB, hEqZ] at h2 ⊢; exact h2)
          simp only [List.getElem_map] at hRaw
          have hEl : ∀ (b1 b2 : Nat) (_ : b1 = b2) (j1 j2 : Nat) (_ : j1 = j2)
              (hl1 : j1 < (w.zSec b1).length) (hl2 : j2 < (w.zSec b2).length),
              ((w.zSec b1)[j1]'hl1) (x', y') = ((w.zSec b2)[j2]'hl2) (x', y') := by
            intro _ _ e1 _ _ e2 _ _; subst e1; subst e2; rfl
          rw [hEl _ _ hEqB _ _ hEqZ h2 (by rw [← hEqB, ← hEqZ]; exact h2)]
          exact hRaw⟩
    have hInBall : Ball p r (x', y', z') := by
      unfold Ball distSq
      have hsx := vcm_sq_lt_of_abs (a := p.1 - x') (b := r / (3 : CReal)) (by grind) (by grind)
      have hsy := vcm_sq_lt_of_abs (a := p.2.1 - y') (b := r / (3 : CReal)) (by grind) (by grind)
      have hsz := vcm_sq_lt_of_abs (a := p.2.2 - z') (b := r / (3 : CReal)) (by grind) (by grind)
      have h3ne : (3 : CReal) ≠ 0 := ((vcm_ofRat_lt_iff 0 3).mpr (by decide)).2.symm
      have hrr : (3 : CReal) * ((r / (3 : CReal)) * (r / (3 : CReal))) < r * r := by
        have hpos : (0 : CReal) < r * r := vcm_mul_pos hr hr
        have h3eq : (9 : CReal) * ((r / (3 : CReal)) * (r / (3 : CReal))) = r * r := by
          rw [CReal.div_eq_mul_inv]; clear hSub hCellOpen hB2FI hBaseInfo hZVal hDelin hFib hCadWf
            hXInt hBaseXY hSmGetD hxLo hxHi hyLo hyHi hzLo hzHi hxAv hyAv hzAv hBwf hCellP hOp hInC
          grind
        clear hSub hCellOpen hB2FI hBaseInfo hZVal hDelin hFib hCadWf
          hXInt hBaseXY hSmGetD hxLo hxHi hyLo hyHi hzLo hzHi hxAv hyAv hzAv hBwf hCellP hOp hInC
        grind
      clear hSub hCellOpen hB2FI hBaseInfo hZVal hDelin hFib hCadWf
        hXInt hBaseXY hSmGetD hxLo hxHi hyLo hyHi hzLo hzHi hxAv hyAv hzAv hBwf hCellP hOp hInC
      grind
    exact hSub (x', y', z') hInBall ⟨c, hOp, hInC⟩
  · -- disjK
    intro c hOp p hIn hK; exact hK ⟨c, hOp, hIn⟩
  · -- pairwise
    intro c1 c2 _ _ hne p hIn1 hIn2
    rcases hIn1 with ⟨hc1, hb1, hSec1, hDim1, ⟨hf1, hj1, ⟨hxL1, hxH1⟩, hyL1, hyH1⟩, hzL1, hzH1⟩
    rcases hIn2 with ⟨hc2, hb2, hSec2, _, ⟨hf2, hj2, ⟨hxL2, hxH2⟩, hyL2, hyH2⟩, hzL2, hzH2⟩
    let cl1 := cx.cells3[c1]'hc1; let cl2 := cx.cells3[c2]'hc2
    let sm1 := cx.samples[cl1.baseId]'hb1; let sm2 := cx.samples[cl2.baseId]'hb2
    change sm1.fiberIdx % 2 = 0 at hf1; change sm2.fiberIdx % 2 = 0 at hf2
    change sm1.yPos % 2 = 0 at hj1; change sm2.yPos % 2 = 0 at hj2
    change cl1.isSection = 0 at hSec1; change cl2.isSection = 0 at hSec2
    change sm1.dim2 = 2 at hDim1
    have hF1Lt : sm1.fiberIdx < fibers.length := by
      have := (hB2FI.1 sm1 (List.getElem_mem hb1)).2.1; omega
    have hF2Lt : sm2.fiberIdx < fibers.length := by
      have := (hB2FI.1 sm2 (List.getElem_mem hb2)).2.1; omega
    have hFibEq : sm1.fiberIdx = sm2.fiberIdx := by
      have hXLen := w.hxLen
      have hI := vcm_open_gap_inj (i1 := sm1.fiberIdx / 2) (i2 := sm2.fiberIdx / 2)
        w.hxInc (by omega) (by omega) hxL1 hxH1 hxL2 hxH2
      omega
    have hY1Lt : sm1.yPos < 2 * (fibers[sm1.fiberIdx]'hF1Lt).yVals.length + 1 := by
      obtain ⟨_, _, _, hyp⟩ := hB2FI.1 sm1 (List.getElem_mem hb1)
      simpa [Nat.sub_zero] using hyp
    have hY2Lt : sm2.yPos < 2 * (fibers[sm1.fiberIdx]'hF1Lt).yVals.length + 1 := by
      obtain ⟨_, _, _, hyp⟩ := hB2FI.1 sm2 (List.getElem_mem hb2)
      simpa [Nat.sub_zero, hFibEq] using hyp
    have hYEq : sm1.yPos = sm2.yPos := by
      have hI := vcm_open_gap_inj (xs := (w.ySec sm1.fiberIdx).map (· p.1))
        (i1 := sm1.yPos / 2) (i2 := sm2.yPos / 2)
        (fun i j hi hj hij => by
          simp only [List.getElem_map]
          exact w.hyInc sm1.fiberIdx i j hF1Lt hf1 (by simp at hi; exact hi)
            (by simp at hj; exact hj) p.1 ⟨hxL1, hxH1⟩ hij)
        (by rw [List.length_map, w.hyLen sm1.fiberIdx hF1Lt]; omega)
        (by rw [List.length_map, w.hyLen sm1.fiberIdx hF1Lt]; omega)
        (fun h1 h2 => by simp at h2 ⊢; exact hyL1 h1 h2)
        (fun h2 => by simp at h2 ⊢; exact hyH1 h2)
        (fun h1 h2 => by simp at h2 ⊢; rw [← hFibEq] at hyL2; exact hyL2 h1 h2)
        (fun h2 => by simp at h2 ⊢; rw [← hFibEq] at hyH2; exact hyH2 h2)
      omega
    have hBaseEq : cl1.baseId = cl2.baseId := hB2FI.2.2 cl1.baseId cl2.baseId hb1 hb2 hFibEq hYEq
    have hSm1GetD : (vkCad3dBuildBase2D fibers).2.getD cl1.baseId default = sm1 := by
      rw [← hSampsEq, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hb1]; rfl
    have hLocate : ∀ (ci : Nat) (hci : ci < cx.cells3.length),
        ∃ (hbi : (cx.cells3[ci]'hci).baseId < cx.base.length),
          (cx.cells3[ci]'hci).stackPos < (cx.base[(cx.cells3[ci]'hci).baseId]'hbi).stackLen ∧
          ci = (cx.base[(cx.cells3[ci]'hci).baseId]'hbi).stackFirst + (cx.cells3[ci]'hci).stackPos ∧
          (cx.cells3[ci]'hci).isSection = (cx.cells3[ci]'hci).stackPos % 2 := by
      intro ci hci
      have hSum := hCadWf.2.2.2.2.2.2.1; have hBase := hCadWf.2.2.2.2.2.1
      have hFind : ∀ n (hn : n ≤ cx.base.length), ci < atotalStackPrefixSum cx.base n →
          ∃ (b : Nat) (hb : b < cx.base.length) (k : Nat),
            k < (cx.base[b]'hb).stackLen ∧ ci = (cx.base[b]'hb).stackFirst + k := by
        intro n; induction n with
        | zero => intro _ hlt; simp [atotalStackPrefixSum] at hlt
        | succ m ih =>
          intro hm hlt
          rw [atotalStackPrefixSum, List.getElem?_eq_getElem (by omega)] at hlt
          dsimp only at hlt
          by_cases hltm : ci < atotalStackPrefixSum cx.base m
          · exact ih (by omega) hltm
          · have hbm := hBase m (by omega)
            refine ⟨m, by omega, ci - atotalStackPrefixSum cx.base m, by omega, ?_⟩
            rw [hbm.2.2.2.1]; omega
      obtain ⟨b, hb, k, hk, hEq⟩ := hFind cx.base.length (Nat.le_refl _) (by rw [hSum]; exact hci)
      have hP := (hBase b hb).2.2.2.2.2.2.2.2.2.2.2 k hk (by rw [← hEq]; exact hci)
      have hCeq : cx.cells3[(cx.base[b]'hb).stackFirst + k]'(by rw [← hEq]; exact hci) =
          cx.cells3[ci]'hci := by congr 1; exact hEq.symm
      rw [hCeq] at hP
      refine ⟨by rw [hP.2.1]; exact hb, ?_, ?_, ?_⟩
      · have hBeq : cx.base[(cx.cells3[ci]'hci).baseId]'(by rw [hP.2.1]; exact hb) =
            cx.base[b]'hb := by congr 1; exact hP.2.1
        rw [hBeq, hP.2.2.1]; exact hk
      · have hBeq : cx.base[(cx.cells3[ci]'hci).baseId]'(by rw [hP.2.1]; exact hb) =
            cx.base[b]'hb := by congr 1; exact hP.2.1
        rw [hBeq, hP.2.2.1]; exact hEq
      · rw [hP.2.2.1]; exact hP.2.2.2.1
    obtain ⟨hb1', hC1sp, hC1eq, hC1sec⟩ := hLocate c1 hc1
    obtain ⟨hb2', hC2sp, hC2eq, hC2sec⟩ := hLocate c2 hc2
    change cl1.stackPos < (cx.base[cl1.baseId]'hb1').stackLen at hC1sp
    change cl2.stackPos < (cx.base[cl2.baseId]'hb2').stackLen at hC2sp
    change cl1.isSection = cl1.stackPos % 2 at hC1sec
    change cl2.isSection = cl2.stackPos % 2 at hC2sec
    have hb1Z : cl1.baseId < zStacks.length := by dsimp only [cl1]; omega
    have hZ1Lt : cl1.stackPos < 2 * (w.zSec cl1.baseId).length + 1 := by
      rw [w.hzLen cl1.baseId hb1Z, ← (hBaseInfo cl1.baseId hb1' hb1 hb1Z).2]
      exact hC1sp
    have hZ2Lt : cl2.stackPos < 2 * (w.zSec cl1.baseId).length + 1 := by
      rw [w.hzLen cl1.baseId hb1Z, ← (hBaseInfo cl1.baseId hb1' hb1 hb1Z).2]
      have hBeq : cx.base[cl1.baseId]'hb1' = cx.base[cl2.baseId]'hb2' := by congr 1
      rw [hBeq]; exact hC2sp
    have hPosEq : cl1.stackPos = cl2.stackPos := by
      have hEven1 : cl1.stackPos % 2 = 0 := by omega
      have hEven2 : cl2.stackPos % 2 = 0 := by omega
      have hI := vcm_open_gap_inj (xs := (w.zSec cl1.baseId).map (· (p.1, p.2.1)))
        (i1 := cl1.stackPos / 2) (i2 := cl2.stackPos / 2)
        (fun i j hi hj hij => by
          simp only [List.getElem_map]
          have hInc := w.hzInc cl1.baseId i j hb1Z (by simp at hi; exact hi)
            (by simp at hj; exact hj) p.1 p.2.1
          dsimp only at hInc; rw [hSm1GetD] at hInc
          exact hInc hDim1 ⟨hf1, hj1, ⟨hxL1, hxH1⟩, hyL1, hyH1⟩ hij)
        (by rw [List.length_map]; omega)
        (by rw [List.length_map]; omega)
        (fun h1 h2 => by simp at h2 ⊢; exact hzL1 h1 h2)
        (fun h2 => by simp at h2 ⊢; exact hzH1 h2)
        (fun h1 h2 => by simp at h2 ⊢; rw [← hBaseEq] at hzL2; exact hzL2 h1 h2)
        (fun h2 => by simp at h2 ⊢; rw [← hBaseEq] at hzH2; exact hzH2 h2)
      omega
    have hBeq : cx.base[cl1.baseId]'hb1' = cx.base[cl2.baseId]'hb2' := by congr 1
    apply hne; rw [hC1eq, hC2eq]; change (cx.base[cl1.baseId]'hb1').stackFirst + cl1.stackPos =
      (cx.base[cl2.baseId]'hb2').stackFirst + cl2.stackPos
    rw [hBeq, hPosEq]
  · -- coverOffK
    intro p hNotK; exact Classical.byContradiction hNotK
  · -- signInv (direct discharge via `vkCad3d_classify_csg_q_sound`!)
    intro c hc hOp p hIn
    have hDel := hDelin c hc hOp
    let cl := cx.cells3[c]'hc; let bc := cx.base.getD cl.baseId default
    have hSum := hCadWf.2.2.2.2.2.2.1; have hBase := hCadWf.2.2.2.2.2.1
    have hFind : ∀ n (hn : n ≤ cx.base.length), c < atotalStackPrefixSum cx.base n →
        ∃ (b : Nat) (hb : b < cx.base.length) (k : Nat),
          k < (cx.base[b]'hb).stackLen ∧ c = (cx.base[b]'hb).stackFirst + k := by
      intro n; induction n with
      | zero => intro _ hlt; simp [atotalStackPrefixSum] at hlt
      | succ m ih =>
        intro hm hlt
        rw [atotalStackPrefixSum, List.getElem?_eq_getElem (by omega)] at hlt
        dsimp only at hlt
        by_cases hltm : c < atotalStackPrefixSum cx.base m
        · exact ih (by omega) hltm
        · have hbm := hBase m (by omega)
          refine ⟨m, by omega, c - atotalStackPrefixSum cx.base m, by omega, ?_⟩
          rw [hbm.2.2.2.1]; omega
    obtain ⟨b0, hb0, k0, hk0, hEq0⟩ := hFind cx.base.length (Nat.le_refl _) (by rw [hSum]; exact hc)
    have hBwf := hBase b0 hb0
    have hCellP := hBwf.2.2.2.2.2.2.2.2.2.2.2 k0 hk0 (by rw [← hEq0]; exact hc)
    have hCellEq :
        cx.cells3[(cx.base[b0]'hb0).stackFirst + k0]'(by rw [← hEq0]; exact hc) = cl := by
      congr 1; exact hEq0.symm
    rw [hCellEq] at hCellP
    have hbEq : cl.baseId = b0 := hCellP.2.1
    have hspEq : cl.stackPos = k0 := hCellP.2.2.1
    have hbcEq : bc = cx.base[b0]'hb0 := by
      dsimp only [bc]; rw [hbEq, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hb0]; rfl
    by_cases hUnb : cl.stackPos = 0 ∨ cl.stackPos + 1 = bc.stackLen
    · have hOut := hDel.1 hUnb p hIn
      have hU := hCellP.2.2.2.2.2.2.2.2.2.1 (by rw [← hspEq, ← hbcEq]; exact hUnb)
      have hUInA : cl.inA = 0 := hU.2.2.2.1
      have hUInB : cl.inB = 0 := hU.2.2.2.2
      exact ⟨⟨fun h => absurd h hOut.1, fun h => by change cl.inA = 1 at h; omega⟩,
        ⟨fun h => absurd h hOut.2, fun h => by change cl.inB = 1 at h; omega⟩⟩
    · have hMid : 0 < cl.stackPos ∧ cl.stackPos + 1 < bc.stackLen := by
        rw [hspEq, hbcEq] at hUnb ⊢; omega
      have hk0Pos : 0 < k0 := by rw [← hspEq]; exact hMid.1
      have hk0Lt : k0 + 1 < (cx.base[b0]'hb0).stackLen := by
        have := hMid.2; rw [hspEq, hbcEq] at this; exact this
      obtain ⟨_, hConst, _, _⟩ := hDel.2 hMid
      have hSec0 : cl.isSection = 0 := by rcases hOp with ⟨_, _, _, h⟩; exact h
      have hLiftInfo : cl.sigmaA = vkCad3dClassifyCsgQ solA
            { xQ := (cx.samples.getD cl.baseId default).sxQ
              yQ := (cx.samples.getD cl.baseId default).syQ, zQ := cl.zLo + cl.zHi, q := 2 } ∧
          cl.sigmaB = vkCad3dClassifyCsgQ solB
            { xQ := (cx.samples.getD cl.baseId default).sxQ
              yQ := (cx.samples.getD cl.baseId default).syQ, zQ := cl.zLo + cl.zHi, q := 2 } ∧
          vkCad3dRatPt3Valid
            { xQ := (cx.samples.getD cl.baseId default).sxQ
              yQ := (cx.samples.getD cl.baseId default).syQ, zQ := cl.zLo + cl.zHi, q := 2 } := by
        unfold vkCad3dBuildComplex at hBuild
        rcases hB2 : vkCad3dBuildBase2D fibers with ⟨base0, samps0⟩
        rw [hB2] at hBuild; dsimp only at hBuild
        cases hLift : vkCad3dLiftAllStacks solA solB base0 samps0 zStacks with
        | none => rw [hLift] at hBuild; cases hBuild
        | some pr =>
          rcases pr with ⟨base1, cells1⟩
          rw [hLift] at hBuild; simp only [Option.some.injEq] at hBuild; subst hBuild
          have hB0 := vcm_base2d_aux_props fibers 0 0 (fun f hf => by
            have := (hFib.2.2.2.2 f hf).2.2.1; omega)
          rw [← vkCad3dBuildBase2D, hB2] at hB0; dsimp only at hB0
          have hSB := vcm_samp_bounds fibers 0 0 (fun f hf =>
            let h := hFib.2.2.2.2 f hf; ⟨h.1, h.2.1, fun k hk => (h.2.2.2.2.2 k hk).1⟩)
          rw [← vkCad3dBuildBase2D, hB2] at hSB; dsimp only at hSB
          have hLA := vcm_lift_all_wf hSolA hSolB hB0.2.1 (by rw [hZLen, hB2])
            (fun i hi => let h := hB0.2.2 i hi (by omega);
              ⟨by have := h.1; omega, h.2.1, h.2.2.1, h.2.2.2.1⟩)
            hSB hZVal base0.length 0 0 base1 cells1 (Nat.zero_add _) hLift
          have hB1Len : base1.length = base0.length := hLA.1
          dsimp only at hb0
          have hLb := hLA.2.2 b0 hb0 (by omega); dsimp only at hLb
          have hSfEq : (base1[b0]'hb0).stackFirst = atotalStackPrefixSum base1 b0 := by
            have h0 := hLb.2.2.2.2.1; rw [Nat.zero_add] at h0; exact h0
          have hIdxEq : atotalStackPrefixSum base1 b0 + k0 = c := by rw [hEq0, hSfEq]
          have hkP := hLb.2.2.2.2.2.2.2 k0 hk0 (by rw [hIdxEq]; exact hc)
          have hEqC :
              cells1[atotalStackPrefixSum base1 b0 + k0]'(by rw [hIdxEq]; exact hc) = cl := by
            congr 1
          rw [hEqC] at hkP
          have hm := hkP.2.2.2.2.2.2.2.2.2.2.1 ⟨hk0Pos, hk0Lt, hSec0⟩
          have hS0Len : samps0.length = base0.length := hB0.2.1
          have hSmB := hSB _ (List.getElem_mem (by omega : b0 < samps0.length))
          have hSmEq : samps0.getD cl.baseId default = samps0[b0]'(by omega) := by
            rw [hbEq, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]; rfl
          have hZLo1 := hm.2.2.2.2.2.1; have hZLo2 := hm.2.2.2.2.2.2.1
          have hZHi1 := hm.2.2.2.2.2.2.2.1; have hZHi2 := hm.2.2.2.2.2.2.2.2.1
          dsimp only; rw [hSmEq]; simp only [Nat.zero_add] at hm
          exact ⟨hm.2.2.2.2.2.2.2.2.2.1, hm.2.2.2.2.2.2.2.2.2.2, by
            unfold vkCad3dRatPt3Valid vkCad3dMaxQ vkCad3dInScaledQ vkCad3dCoordBound
            dsimp only; omega⟩
      have hMidP := hCellP.2.2.2.2.2.2.2.2.2.2.1 ⟨hk0Pos, hk0Lt, hSec0⟩
      have hSgnA := vkCad3d_classify_csg_q_sound hSolA hLiftInfo.2.2
      have hSgnB := vkCad3d_classify_csg_q_sound hSolB hLiftInfo.2.2
      rw [(hConst p hIn).1, (hConst p hIn).2]
      constructor
      · rcases hMidP.2.1 with hNeg | hPos
        · have hIn1 : cl.inA = 1 := by rw [hMidP.2.2.2.1, hNeg]; rfl
          exact ⟨fun _ => hIn1, fun _ => hSgnA.2.1 (by rw [← hLiftInfo.1, hNeg]; omega)⟩
        · have hIn0 : cl.inA = 0 := by rw [hMidP.2.2.2.1, hPos]; decide
          exact ⟨fun h => absurd h (hSgnA.2.2 (by rw [← hLiftInfo.1, hPos]; omega)),
            fun h => by rw [hIn0] at h; omega⟩
      · rcases hMidP.2.2.1 with hNeg | hPos
        · have hIn1 : cl.inB = 1 := by rw [hMidP.2.2.2.2, hNeg]; rfl
          exact ⟨fun _ => hIn1, fun _ => hSgnB.2.1 (by rw [← hLiftInfo.2.1, hNeg]; omega)⟩
        · have hIn0 : cl.inB = 0 := by rw [hMidP.2.2.2.2, hPos]; decide
          exact ⟨fun h => absurd h (hSgnB.2.2 (by rw [← hLiftInfo.2.1, hPos]; omega)),
            fun h => by rw [hIn0] at h; omega⟩

/-! ## 3. Conditional Fiber-Witness CAD Totality Refinement Theorem -/

/-- **Bridge Lemma**: `VkCad3dAllBranchRingsWf` is definitionally identical to
`AtotalAllBranchRingsWf`. -/
public theorem vkCad3d_allBranchRingsWf_iff (cells : List AtotalCadCell3Model)
    (branches : List AtotalBranchModel) (sectors : List AtotalJetSectorModel) :
    VkCad3dAllBranchRingsWf cells branches sectors ↔
      AtotalAllBranchRingsWf cells branches sectors :=
  Iff.rfl

/-- **Conditional Fiber-Witness 3D Collins CAD Totality Refinement**:
Discharges `AtotalCadWf`, `AtotalCad3DSemantic`, and `AtotalSheetsWf` into
`AnalyticTotalMath.analyticTotal_conditional_totality_set3` given valid bounded analytic solids
`(solA, solB)`, valid caller-supplied 2D fiber and 3D z-stack tables, a locally-delineable
open-region `VkCad3dFiberGeomWitness` + `VkCad3dDelineable`, and valid branch/star certificates
within capacity bounds. (This is a conditional witness refinement, not an unconditional existence
theorem `∀ solA solB, ∃ ...`; see `VKernelCad3DWitnessMath.lean` for a concrete curved-surface
instantiation on concentric 3D spheres proving joint satisfiability of all hypotheses.)
Under these hypotheses, `vkCad3dRunBoolean` produces a regularized 3D solid `res` satisfying:
1. `SetEq3 (atotalKeptSolidSet3 cx.base res.cells3 cellRegion)`
   `(RegOp op (vkabSolidSet3 solA) (vkabSolidSet3 solB))`,
2. Exact 2-chain boundary flux conservation across all separating sheets,
3. Exact fixed-point-free `2k`-sheet manifold pinch twin involution on every branch,
4. Exact `d ≥ 3` triple/high-valence vertex-star link-sphere balance (`∂(∂C) = 0`). -/
public theorem vkCad3d_constructive_cad3d_totality_set3
    {solA solB : VkabSolidDescModel}
    {fibers : List VkCad3dFiber2DInModel} {zStacks : List VkCad3dZStackInModel}
    {exAdjs : List AtotalCadAdjModel} {exSheets : List AtotalSheetModel}
    {branches : List AtotalBranchModel} {sectors : List AtotalJetSectorModel}
    {verts : List AtotalVertStarModel} {incids : List AtotalVertIncidModel}
    {cx : VkCad3dComplexModel} {op capFaces capTwins : Nat}
    (hop : op ≤ 2)
    (hFib : VkCad3dFibersValid fibers)
    (hZLen : zStacks.length = (vkCad3dBuildBase2D fibers).1.length)
    (hZVal : ∀ (b : Nat) (hb : b < zStacks.length), VkCad3dZStackValid (zStacks[b]'hb))
    (hSolA : VkCad3dSolidDescValid solA) (hSolB : VkCad3dSolidDescValid solB)
    (hBuild : vkCad3dBuildComplex solA solB fibers zStacks exAdjs exSheets = some cx)
    (hCellsBound : cx.cells3.length ≤ atotalMaxCells)
    (hAdjsBound : cx.adjs.length ≤ atotalMaxAdjs)
    (hSheetsBound : cx.sheets.length ≤ atotalMaxSheets)
    (hExA : VkCad3dExtraAdjsValid cx.base cx.cells3 exAdjs)
    (hExS : VkCad3dExtraSheetsValid cx.cells3.length exSheets)
    (w : VkCad3dFiberGeomWitness solA solB fibers zStacks)
    (hDelin : VkCad3dDelineable solA solB cx (vkCad3dCellRegion w.xEv w.ySec w.zSec cx))
    (hBrWf : AtotalBranchesWf branches sectors.length verts.length)
    (hSecVal : ∀ i (hi : i < sectors.length), atotalJetValid (sectors[i]'hi))
    (hSecDist : ∀ (b : Nat) (hb : b < branches.length),
      let br := branches[b]'hb
      AtotalJetsDistinct ((sectors.drop br.sectorFirst).take br.sectorDeg))
    (hSortedRings : ∀ sectors', atotalSortAllBranchesAux sectors branches = some sectors' →
      VkCad3dAllBranchRingsWf (atotalRegularizeBool3D cx.base cx.cells3 cx.adjs op)
        branches sectors')
    (hVertStars : AtotalVertStarsOk (atotalRegularizeBool3D cx.base cx.cells3 cx.adjs op)
      cx.sheets branches.length verts incids)
    (hCapF : cx.sheets.length ≤ capFaces ∧ capFaces ≤ atotalMaxSheets)
    (hCapT : sectors.length ≤ capTwins ∧ capTwins ≤ atotalMaxSectors) :
    AtotalCadWf cx.base cx.cells3 cx.adjs ∧
    AtotalCad3DSemantic cx.base cx.cells3 (vkabSolidSet3 solA) (vkabSolidSet3 solB)
      (vkCad3dSkeletonK w.xEv w.ySec w.zSec cx) (vkCad3dCellRegion w.xEv w.ySec w.zSec cx) ∧
    AtotalPipelineAllOk cx.base cx.cells3 cx.adjs cx.sheets branches sectors verts incids
      op atotalCtxActive capFaces capTwins ∧
    ∃ res : AtotalPipelineResult,
      vkCad3dRunBoolean solA solB fibers zStacks exAdjs exSheets branches sectors op = some res ∧
      SetEq3 (atotalKeptSolidSet3 cx.base res.cells3 (vkCad3dCellRegion w.xEv w.ySec w.zSec cx))
        (RegOp (atotalOpOfNat op) (vkabSolidSet3 solA) (vkabSolidSet3 solB)) ∧
      (∀ fluxFn : Nat → CReal,
        atotalTotalCellsFlux res.cells3 fluxFn cx.sheets =
          atotalTotalBoundaryFlux fluxFn res.bndFaces) ∧
      (∀ (b : Nat) (hb : b < branches.length),
        let br := branches[b]'hb
        AtotalPinchTwinsValid
          (atotalDecomposeBranchPinch res.cells3 res.sectors br.sectorFirst br.sectorDeg)) ∧
      (∀ (v : Nat) (hv : v < verts.length),
        let vt := verts[v]'hv
        let survFn (j : Nat) : Bool :=
          let inc := incids.getD (vt.incFirst + j) default
          let sh := cx.sheets.getD inc.sheetId default
          (res.cells3.getD sh.cellBelow default).keep3d !=
            (res.cells3.getD sh.cellAbove default).keep3d
        let dirFn (j : Nat) : Nat := (incids.getD (vt.incFirst + j) default).dirIn
        let shFn (j : Nat) : Nat := (incids.getD (vt.incFirst + j) default).sheetId
        ((List.range vt.incCount).filter survFn).length % 2 = 0 ∧
        ∀ sid : Nat,
          ((List.range vt.incCount).filter (fun j => survFn j && decide (shFn j = sid) &&
            decide (dirFn j = 1))).length =
          ((List.range vt.incCount).filter (fun j => survFn j && decide (shFn j = sid) &&
            decide (dirFn j = 0))).length) := by
  have hWf := vkCad3d_build_complex_wf hFib hZLen hZVal hSolA hSolB hBuild
    hCellsBound hAdjsBound hSheetsBound hExA hExS
  have hSem := vkCad3d_cell_region_semantic hFib hZLen hZVal hSolA hSolB hBuild
    hCellsBound hAdjsBound hSheetsBound hExA hExS w hDelin
  obtain ⟨hAllOk, res, hRun, hSetEq, hFlux, hPinch, hStars⟩ :=
    analyticTotal_conditional_totality_set3 hop hWf.1 hSem (hWf.2.1 op)
      hBrWf hSecVal hSecDist
      (fun s' hs' => (vkCad3d_allBranchRingsWf_iff ..).mp (hSortedRings s' hs'))
      hVertStars hCapF hCapT
  exact ⟨hWf.1, hSem, hAllOk, res, by unfold vkCad3dRunBoolean; rw [hBuild]; exact hRun,
    hSetEq, hFlux, hPinch, hStars⟩

/-! ## 4. 100% `#assert_std3` Guard on Every Public Declaration -/

#assert_std3 vkCad3d_build_complex_wf
#assert_std3 vkCad3d_cell_region_semantic
#assert_std3 vkCad3d_allBranchRingsWf_iff
#assert_std3 vkCad3d_constructive_cad3d_totality_set3

end LeanQbe.T.Examples.BRep.Proofs
