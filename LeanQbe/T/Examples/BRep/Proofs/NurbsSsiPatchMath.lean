/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Flint.Ref.Real
public import LeanQbe.T.Examples.BRep.Ref.Set3
public import LeanQbe.T.Examples.BRep.Ref.Geom
public import LeanQbe.T.Examples.BRep.Ref.VKernelAnalyticBool
public import LeanQbe.T.Examples.BRep.Ref.NurbsSsi
public import LeanQbe.T.Examples.BRep.Proofs.NurbsSsiMath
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
# Flagship `CReal³` Mathematical Soundness Proofs for `NativeBRepNurbsSsi` (Exports 3–4)
  (`BRep/Proofs/NurbsSsiPatchMath.lean`)

Zero-Mathlib (`<= std3`, `0 sorry`, `0 maxHeartbeats`, `0 maxRecDepth`, `100% #assert_std3`):
1. Shared patch / Bernstein / AABB helpers (`nurbsSsi_patch_den_pos`,
   `nurbsSsi_patchAxisBound_sound`, `nsp_bernstein2_bounds`, etc.)
2. `nurbs_patch_aabb_sound` & **`nurbs_subdivide_patch_exact_and_hull`** (Export 3)
3. **`nurbs_revolve_patch_exact_circle`** (Export 4)

Exports 5–6 (`nurbs_analytic_hull_prune_sound`, `nurbs_plane_hull_prune_sound`,
`nurbs_patch_pair_disjoint_sound`, `nurbs_patch_pair_transverse_sound`) live in
`LeanQbe.T.Examples.BRep.Proofs.NurbsSsiPatchPruneMath`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.BRep.Proofs

open LeanQbe.T.Examples.Flint.Ref
open LeanQbe.T.Examples.Flint.Proofs
open LeanQbe.T.Examples.BRep.Ref

/-! ## 0. Local `Lean.Grind.Field CReal` & Shared Helpers -/

private noncomputable def nspPowNC (x : CReal) : Nat → CReal
  | 0 => (1 : CReal)
  | n + 1 => x * nspPowNC x n

private noncomputable def nspZPowNC (x : CReal) : Int → CReal
  | .ofNat n => nspPowNC x n
  | .negSucc n => (nspPowNC x (n + 1))⁻¹

public theorem nsp_ofRat_lt_iff (p q : Rat) : CReal.ofRat p < CReal.ofRat q ↔ p < q := by
  constructor
  · rintro ⟨hle, hne⟩
    have hpq : p ≤ q := (CReal.ofRat_le_iff p q).mp hle
    exact Rat.not_le.mp fun hqp => hne (congrArg CReal.ofRat (Rat.le_antisymm hpq hqp))
  · intro hlt
    exact ⟨(CReal.ofRat_le_iff p q).mpr (Rat.le_of_lt hlt),
      fun heq => Rat.ne_of_lt hlt (CReal.ofRat_inj.mp heq)⟩

private theorem nsp_inv_one : (1 : CReal)⁻¹ = (1 : CReal) := by
  have h := CReal.mul_inv_cancel (x := (1 : CReal)) CReal.one_ne_zero
  rwa [CReal.one_mul] at h

private theorem nsp_inv_inv (a : CReal) : (a⁻¹)⁻¹ = a := by
  by_cases ha : a = 0
  · subst ha; rw [CReal.inv_zero, CReal.inv_zero]
  · have hne : a⁻¹ ≠ 0 := fun h0 => by
      have h1 := CReal.mul_inv_cancel ha; rw [h0, CReal.mul_zero] at h1
      exact CReal.one_ne_zero h1.symm
    have h1 : a⁻¹ * (a⁻¹)⁻¹ = 1 := CReal.mul_inv_cancel hne
    have h2 : a * (a⁻¹ * (a⁻¹)⁻¹) = a * 1 := congrArg (a * ·) h1
    rw [← CReal.mul_assoc, CReal.mul_inv_cancel ha, CReal.one_mul, CReal.mul_one] at h2
    exact h2

private theorem nsp_zpow_neg (a : CReal) (n : Int) :
    nspZPowNC a (-n) = (nspZPowNC a n)⁻¹ := by
  cases n with
  | ofNat k => cases k with | zero => exact nsp_inv_one.symm | succ _ => rfl
  | negSucc j => exact (nsp_inv_inv (nspPowNC a (j + 1))).symm

private noncomputable local instance : Pow CReal Nat := ⟨nspPowNC⟩
private noncomputable local instance : Pow CReal Int := ⟨nspZPowNC⟩

private noncomputable local instance : Lean.Grind.Field CReal where
  nsmul := ⟨fun (n : Nat) (a : CReal) => (n : CReal) * a⟩
  zsmul := ⟨fun (i : Int) (a : CReal) => (i : CReal) * a⟩
  add_assoc := CReal.add_assoc; add_comm := CReal.add_comm; add_zero := CReal.add_zero
  neg_add_cancel := CReal.neg_add_cancel; sub_eq_add_neg := CReal.sub_eq_add_neg
  mul_assoc := CReal.mul_assoc; mul_comm := CReal.mul_comm; mul_one := CReal.mul_one
  one_mul := CReal.one_mul; left_distrib := CReal.mul_add; right_distrib := CReal.add_mul
  zero_mul := CReal.zero_mul; mul_zero := CReal.mul_zero; pow_zero _ := rfl
  pow_succ a n := CReal.mul_comm a (nspPowNC a n)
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
  zpow_succ a n := by rw [← Int.natCast_add_one]; exact CReal.mul_comm a (nspPowNC a n)
  zpow_neg := nsp_zpow_neg

private local instance : Lean.Grind.IsCharP CReal 0 :=
  Lean.Grind.IsCharP.mk' 0 CReal fun x => by
    change CReal.ofRat (x : Rat) = CReal.ofRat 0 ↔ x % 0 = 0
    rw [CReal.ofRat_inj, Nat.mod_zero]
    refine ⟨fun h => Classical.byContradiction fun hne => ?_, fun h => by subst h; rfl⟩
    have hpos : (0 : Rat) < (x : Rat) := Rat.natCast_pos.mpr (Nat.pos_of_ne_zero hne)
    rw [h] at hpos; exact absurd hpos (by decide)

private local instance : Lean.Grind.NoNatZeroDivisors CReal :=
  Lean.Grind.Field.noNatZeroDivisors.ofIsCharPZero

public theorem nsp_ofI_add (a b : Int) :
    nurbsSsiCRealOfInt (a + b) = nurbsSsiCRealOfInt a + nurbsSsiCRealOfInt b := by
  unfold nurbsSsiCRealOfInt; rw [Rat.intCast_add, CReal.ofRat_add]
public theorem nsp_ofI_mul (a b : Int) :
    nurbsSsiCRealOfInt (a * b) = nurbsSsiCRealOfInt a * nurbsSsiCRealOfInt b := by
  unfold nurbsSsiCRealOfInt; rw [Rat.intCast_mul, CReal.ofRat_mul]
public theorem nsp_ofI_neg (a : Int) :
    nurbsSsiCRealOfInt (-a) = -nurbsSsiCRealOfInt a := by
  unfold nurbsSsiCRealOfInt; rw [Rat.intCast_neg, CReal.ofRat_neg]
public theorem nsp_ofI_le {a b : Int} (h : a ≤ b) :
    nurbsSsiCRealOfInt a ≤ nurbsSsiCRealOfInt b :=
  (CReal.ofRat_le_iff _ _).mpr (by exact_mod_cast h)
public theorem nsp_ofI_lt {a b : Int} (h : a < b) :
    nurbsSsiCRealOfInt a < nurbsSsiCRealOfInt b :=
  (nsp_ofRat_lt_iff _ _).mpr (by exact_mod_cast h)
public theorem nsp_ofI_pos {a : Int} (h : 0 < a) : (0 : CReal) < nurbsSsiCRealOfInt a :=
  nsp_ofI_lt h
public theorem nsp_ofI_ne_zero {a : Int} (h : a ≠ 0) : nurbsSsiCRealOfInt a ≠ 0 :=
  fun heq => h (by have := CReal.ofRat_inj.mp heq; exact_mod_cast this)

public theorem nsp_lt_of_lt_of_le {a b c : CReal} (h1 : a < b) (h2 : b ≤ c) : a < c :=
  ⟨CReal.le_trans h1.1 h2, fun h => h1.2 (CReal.le_antisymm h1.1 (h ▸ h2))⟩
public theorem nsp_add_le {a b c d : CReal} (h1 : a ≤ b) (h2 : c ≤ d) : a + c ≤ b + d :=
  CReal.le_trans (CReal.add_le_add_right c h1) (CReal.add_le_add_left b h2)
public theorem nsp_mul_nonneg {a b : CReal} (ha : (0 : CReal) ≤ a) (hb : (0 : CReal) ≤ b) :
    (0 : CReal) ≤ a * b := by
  simpa [CReal.zero_mul] using CReal.mul_le_mul_of_nonneg_right ha hb
private theorem nsp_inv_pos {a : CReal} (ha : (0 : CReal) < a) : (0 : CReal) < a⁻¹ := by
  have hne : a ≠ 0 := fun h => ha.2 h.symm
  have h1 : a * a⁻¹ = 1 := CReal.mul_inv_cancel hne
  rcases CReal.le_total (0 : CReal) a⁻¹ with hge | hle
  · exact ⟨hge, fun h0 => by rw [← h0, CReal.mul_zero] at h1; exact CReal.one_ne_zero h1.symm⟩
  · have h2 := CReal.mul_le_mul_of_nonneg_left hle ha.1
    rw [h1, CReal.mul_zero] at h2
    have h01 : (0 : CReal) < 1 := (nsp_ofRat_lt_iff 0 1).mpr (by decide)
    exact absurd (CReal.le_antisymm h01.1 h2) h01.2
public theorem nsp_div_le_of_le_mul {a b c : CReal} (hb : (0 : CReal) < b) (h : a ≤ c * b) :
    a / b ≤ c := by
  have h1 := CReal.mul_le_mul_of_nonneg_right h (nsp_inv_pos hb).1
  have hne : b ≠ 0 := fun hz => hb.2 hz.symm
  rw [CReal.div_eq_mul_inv]; grind
public theorem nsp_le_div_of_mul_le {a b c : CReal} (hb : (0 : CReal) < b) (h : a * b ≤ c) :
    a ≤ c / b := by
  have h1 := CReal.mul_le_mul_of_nonneg_right h (nsp_inv_pos hb).1
  have hne : b ≠ 0 := fun hz => hb.2 hz.symm
  rw [CReal.div_eq_mul_inv]; grind
public theorem nsp_div_lt_of_lt_mul {a b c : CReal} (hb : (0 : CReal) < b) (h : a < c * b) :
    a / b < c := by
  refine ⟨nsp_div_le_of_le_mul hb h.1, fun heq => h.2 ?_⟩
  have hne : b ≠ 0 := fun hz => hb.2 hz.symm
  grind
public theorem nsp_lt_div_of_mul_lt {a b c : CReal} (hb : (0 : CReal) < b) (h : a * b < c) :
    a < c / b := by
  refine ⟨nsp_le_div_of_mul_le hb h.1, fun heq => h.2 ?_⟩
  have hne : b ≠ 0 := fun hz => hb.2 hz.symm
  grind

public theorem nsp_sumUpTo_add (f g : Nat → CReal) : ∀ n,
    sumUpTo (fun i => f i + g i) n = sumUpTo f n + sumUpTo g n
  | 0 => rfl
  | n + 1 => by simp only [sumUpTo]; rw [nsp_sumUpTo_add f g n]; grind
public theorem nsp_sumUpTo_mul_left (c : CReal) (f : Nat → CReal) : ∀ n,
    sumUpTo (fun i => c * f i) n = c * sumUpTo f n
  | 0 => rfl
  | n + 1 => by simp only [sumUpTo]; rw [nsp_sumUpTo_mul_left c f n]; grind
public theorem nsp_sumUpTo_mul_right (c : CReal) (f : Nat → CReal) : ∀ n,
    sumUpTo (fun i => f i * c) n = sumUpTo f n * c
  | 0 => rfl
  | n + 1 => by simp only [sumUpTo]; rw [nsp_sumUpTo_mul_right c f n]; grind
public theorem nsp_sumUpTo_congr {f g : Nat → CReal} : ∀ n,
    (∀ i, i ≤ n → f i = g i) → sumUpTo f n = sumUpTo g n
  | 0, h => h 0 (Nat.le_refl 0)
  | n + 1, h => by
    simp only [sumUpTo]
    rw [nsp_sumUpTo_congr n (fun i hi => h i (Nat.le_succ_of_le hi)), h (n + 1) (Nat.le_refl _)]
public theorem nsp_sumUpTo_le {f g : Nat → CReal} : ∀ n,
    (∀ i, i ≤ n → f i ≤ g i) → sumUpTo f n ≤ sumUpTo g n
  | 0, h => h 0 (Nat.le_refl 0)
  | n + 1, h => by
    simp only [sumUpTo]
    exact nsp_add_le (nsp_sumUpTo_le n (fun i hi => h i (Nat.le_succ_of_le hi)))
      (h (n + 1) (Nat.le_refl _))
public theorem nsp_sumUpTo_nonneg {f : Nat → CReal} : ∀ n,
    (∀ i, i ≤ n → (0 : CReal) ≤ f i) → (0 : CReal) ≤ sumUpTo f n
  | 0, h => h 0 (Nat.le_refl 0)
  | n + 1, h => by
    simp only [sumUpTo]
    exact CReal.add_nonneg (nsp_sumUpTo_nonneg n (fun i hi => h i (Nat.le_succ_of_le hi)))
      (h (n + 1) (Nat.le_refl _))

private theorem nsp_two_pos : (0 : CReal) < (2 : CReal) := nsp_ofI_pos (by decide)
private theorem nsp_two_ne : (2 : CReal) ≠ 0 := fun z => nsp_two_pos.2 z.symm
private theorem nsp_add_sub_cancel_left (a b : CReal) : a + b - a = b := by grind

private theorem nsp_dot_comm (a1 a2 a3 b1 b2 b3 : CReal) :
    a1 * b1 + a2 * b2 + a3 * b3 = b1 * a1 + b2 * a2 + b3 * a3 := by grind

private theorem nsp_dot_neg_left (a1 a2 a3 b1 b2 b3 : CReal) :
    (-a1) * b1 + (-a2) * b2 + (-a3) * b3 = -(a1 * b1 + a2 * b2 + a3 * b3) := by grind

private theorem nsp_div_sq_add (a b d : CReal) (hd : d ≠ 0) :
    (a / d) * (a / d) + (b / d) * (b / d) = (a * a + b * b) / (d * d) := by grind

private theorem nsp_div_cancel_left {c a b : CReal} (hc : c ≠ 0) (hb : b ≠ 0) :
    (c * a) / (c * b) = a / b := by grind

public theorem nsp_foldl_min_le (xs : List Int) (init : Int) :
    xs.foldl (fun acc v => if v < acc then v else acc) init ≤ init ∧
    ∀ x ∈ xs, xs.foldl (fun acc v => if v < acc then v else acc) init ≤ x := by
  induction xs generalizing init with
  | nil => exact ⟨Int.le_refl _, fun _ h => nomatch h⟩
  | cons a t ih =>
    simp only [List.foldl_cons]
    have ⟨h1, h2⟩ := ih (if a < init then a else init)
    have hstep : (if a < init then a else init) ≤ init ∧ (if a < init then a else init) ≤ a := by
      split <;> omega
    exact ⟨Int.le_trans h1 hstep.1, fun x hx =>
      (List.mem_cons.mp hx).elim (fun h => by rw [h]; exact Int.le_trans h1 hstep.2) (h2 x)⟩

public theorem nsp_le_foldl_max (xs : List Int) (init : Int) :
    init ≤ xs.foldl (fun acc v => if acc < v then v else acc) init ∧
    ∀ x ∈ xs, x ≤ xs.foldl (fun acc v => if acc < v then v else acc) init := by
  induction xs generalizing init with
  | nil => exact ⟨Int.le_refl _, fun _ h => nomatch h⟩
  | cons a t ih =>
    simp only [List.foldl_cons]
    have ⟨h1, h2⟩ := ih (if init < a then a else init)
    have hstep : init ≤ (if init < a then a else init) ∧ a ≤ (if init < a then a else init) := by
      split <;> omega
    exact ⟨Int.le_trans hstep.1 h1, fun x hx =>
      (List.mem_cons.mp hx).elim (fun h => by rw [h]; exact Int.le_trans hstep.2 h1) (h2 x)⟩

public theorem nsp_mem_patchIndices {du dv i j : Nat} (hi : i ≤ du) (hj : j ≤ dv) :
    (i, j) ∈ nurbsSsiPatchIndices du dv := by
  unfold nurbsSsiPatchIndices
  rw [List.mem_flatMap]
  exact ⟨i, List.mem_range.mpr (by omega), List.mem_map.mpr ⟨j, List.mem_range.mpr (by omega), rfl⟩⟩

/-- General tensor-product Bernstein convex-hull enclosure (`du, dv ≤ 3`). -/
public theorem nsp_bernstein2_bounds {du dv : Nat} (hdu : du ≤ 3) (hdv : dv ≤ 3)
    {u v : CReal} (hu0 : (0 : CReal) ≤ u) (hu1 : u ≤ 1) (hv0 : (0 : CReal) ≤ v) (hv1 : v ≤ 1)
    {f : Nat → Nat → CReal} {lo hi : CReal}
    (hlo : ∀ i j, i ≤ du → j ≤ dv → lo ≤ f i j)
    (hhi : ∀ i j, i ≤ du → j ≤ dv → f i j ≤ hi) :
    lo ≤ sumUpTo (fun i =>
      sumUpTo (fun j => nurbsSsiBernstein du i u * nurbsSsiBernstein dv j v * f i j) dv) du ∧
    sumUpTo (fun i =>
      sumUpTo (fun j => nurbsSsiBernstein du i u * nurbsSsiBernstein dv j v * f i j) dv) du
        ≤ hi := by
  have hsum1 : sumUpTo (fun i =>
      sumUpTo (fun j => nurbsSsiBernstein du i u * nurbsSsiBernstein dv j v) dv) du = 1 := by
    have hin (i : Nat) :
        sumUpTo (fun j => nurbsSsiBernstein du i u * nurbsSsiBernstein dv j v) dv =
        nurbsSsiBernstein du i u := by
      rw [nsp_sumUpTo_mul_left, nurbsSsi_bernstein_sum_one_03 dv hdv v, CReal.mul_one]
    rw [nsp_sumUpTo_congr du (fun i _ => hin i), nurbsSsi_bernstein_sum_one_03 du hdu u]
  constructor
  · have hEq : lo = sumUpTo (fun i =>
        sumUpTo (fun j => nurbsSsiBernstein du i u * nurbsSsiBernstein dv j v * lo) dv) du := by
      have h1 (i : Nat) :
          sumUpTo (fun j => nurbsSsiBernstein du i u * nurbsSsiBernstein dv j v * lo) dv =
          sumUpTo (fun j => nurbsSsiBernstein du i u * nurbsSsiBernstein dv j v) dv * lo :=
        nsp_sumUpTo_mul_right lo _ dv
      rw [nsp_sumUpTo_congr du (fun i _ => h1 i), nsp_sumUpTo_mul_right lo _ du,
        hsum1, CReal.one_mul]
    rw [hEq]
    refine nsp_sumUpTo_le du fun i hi' => nsp_sumUpTo_le dv fun j hj' => ?_
    exact CReal.mul_le_mul_of_nonneg_left (hlo i j hi' hj')
      (nsp_mul_nonneg (nurbsSsi_bernstein_nonneg du i hu0 hu1)
        (nurbsSsi_bernstein_nonneg dv j hv0 hv1))
  · have hEq : hi = sumUpTo (fun i =>
        sumUpTo (fun j => nurbsSsiBernstein du i u * nurbsSsiBernstein dv j v * hi) dv) du := by
      have h1 (i : Nat) :
          sumUpTo (fun j => nurbsSsiBernstein du i u * nurbsSsiBernstein dv j v * hi) dv =
          sumUpTo (fun j => nurbsSsiBernstein du i u * nurbsSsiBernstein dv j v) dv * hi :=
        nsp_sumUpTo_mul_right hi _ dv
      rw [nsp_sumUpTo_congr du (fun i _ => h1 i), nsp_sumUpTo_mul_right hi _ du,
        hsum1, CReal.one_mul]
    rw [hEq]
    refine nsp_sumUpTo_le du fun i hi' => nsp_sumUpTo_le dv fun j hj' => ?_
    exact CReal.mul_le_mul_of_nonneg_left (hhi i j hi' hj')
      (nsp_mul_nonneg (nurbsSsi_bernstein_nonneg du i hu0 hu1)
        (nurbsSsi_bernstein_nonneg dv j hv0 hv1))

/-- Positive patch denominator `W(u, v) > 0` for any valid patch. -/
public theorem nurbsSsi_patch_den_pos {p : NurbsSsiPatchModel} {cb wb : Int}
    (hv : NurbsSsiPatchValid p cb wb) {u v : CReal}
    (hu0 : (0 : CReal) ≤ u) (hu1 : u ≤ 1) (hv0 : (0 : CReal) ≤ v) (hv1 : v ≤ 1) :
    (0 : CReal) < nurbsSsiPatchHomog p 3 u v := by
  have hge := (nsp_bernstein2_bounds hv.2.2.1 hv.2.2.2.2.1 hu0 hu1 hv0 hv1
    (f := fun i j => nurbsSsiCRealOfInt (nurbsSsiCtrlComp (nurbsSsiCtrlAt p.ctrl (i * 4 + j)) 3))
    (lo := 1) (hi := nurbsSsiCRealOfInt wb)
    (fun i j hi hj => by
      simp only [nurbsSsiCtrlComp]; exact nsp_ofI_le (hv.2.2.2.2.2 i j hi hj).2.2.2.1)
    (fun i j hi hj => by
      simp only [nurbsSsiCtrlComp]; exact nsp_ofI_le (hv.2.2.2.2.2 i j hi hj).2.2.2.2)).1
  exact nsp_lt_of_lt_of_le ((nsp_ofRat_lt_iff 0 1).mpr (by decide)) hge

/-! ## 1. Export 3: Patch Convex-Hull AABB & Exact de Casteljau Midpoint Subdivision -/

public theorem nurbsSsi_patchAxisBound_sound {p : NurbsSsiPatchModel} {cb wb : Int}
    (hv : NurbsSsiPatchValid p cb wb) (axis : Nat) {u v : CReal}
    (hu0 : (0 : CReal) ≤ u) (hu1 : u ≤ 1) (hv0 : (0 : CReal) ≤ v) (hv1 : v ≤ 1) :
    let lo := nurbsSsiCRealOfInt (nurbsSsiPatchAxisBound p axis false) /
      nurbsSsiCRealOfInt nurbsSsiAabbScale
    let hi := nurbsSsiCRealOfInt (nurbsSsiPatchAxisBound p axis true) /
      nurbsSsiCRealOfInt nurbsSsiAabbScale
    lo ≤ nurbsSsiPatchHomog p axis u v / nurbsSsiPatchHomog p 3 u v ∧
    nurbsSsiPatchHomog p axis u v / nurbsSsiPatchHomog p 3 u v ≤ hi := by
  have hWPos := nurbsSsi_patch_den_pos hv hu0 hu1 hv0 hv1
  have hSPos : (0 : CReal) < nurbsSsiCRealOfInt nurbsSsiAabbScale := nsp_ofI_pos (by decide)
  have hSNe : nurbsSsiCRealOfInt nurbsSsiAabbScale ≠ 0 := fun z => hSPos.2 z.symm
  have hPtBound (i j : Nat) (hi' : i ≤ p.degU) (hj' : j ≤ p.degV) :
      let pt := nurbsSsiCtrlAt p.ctrl (i * 4 + j)
      nurbsSsiPatchAxisBound p axis false * pt.w ≤ nurbsSsiCtrlComp pt axis * nurbsSsiAabbScale ∧
      nurbsSsiCtrlComp pt axis * nurbsSsiAabbScale ≤ nurbsSsiPatchAxisBound p axis true * pt.w := by
    let pt := nurbsSsiCtrlAt p.ctrl (i * 4 + j)
    have hwPos : 1 ≤ pt.w := (hv.2.2.2.2.2 i j hi' hj').2.2.2.1
    have hmem := nsp_mem_patchIndices hi' hj'
    have hfl := nurbsSsi_floorDiv_spec
      (v := nurbsSsiCtrlComp pt axis * nurbsSsiAabbScale) (d := pt.w.toNat) (by omega)
    have hcl := nurbsSsi_ceilDiv_spec
      (v := nurbsSsiCtrlComp pt axis * nurbsSsiAabbScale) (d := pt.w.toNat) (by omega)
    have hwEq : ((pt.w.toNat : Nat) : Int) = pt.w := by omega
    rw [hwEq] at hfl hcl
    have hMinLe : nurbsSsiPatchAxisBound p axis false ≤
        nurbsSsiFloorDiv (nurbsSsiCtrlComp pt axis * nurbsSsiAabbScale) pt.w.toNat := by
      unfold nurbsSsiPatchAxisBound
      simp only [Bool.not_false, ↓reduceIte]
      cases hvals : (nurbsSsiPatchIndices p.degU p.degV).map
          (fun x => let pt' := nurbsSsiCtrlAt p.ctrl (x.1 * 4 + x.2)
            nurbsSsiFloorDiv (nurbsSsiCtrlComp pt' axis * nurbsSsiAabbScale) pt'.w.toNat) with
      | nil =>
        have : nurbsSsiFloorDiv (nurbsSsiCtrlComp pt axis * nurbsSsiAabbScale) pt.w.toNat ∈
            ([] : List Int) := hvals ▸ List.mem_map.mpr ⟨(i, j), hmem, rfl⟩
        cases this
      | cons v0 vs =>
        have hin : nurbsSsiFloorDiv (nurbsSsiCtrlComp pt axis * nurbsSsiAabbScale) pt.w.toNat ∈
            v0 :: vs := hvals ▸ List.mem_map.mpr ⟨(i, j), hmem, rfl⟩
        rcases List.mem_cons.mp hin with rfl | ht
        · exact (nsp_foldl_min_le vs _).1
        · exact (nsp_foldl_min_le vs _).2 _ ht
    have hLeMax : nurbsSsiCeilDiv (nurbsSsiCtrlComp pt axis * nurbsSsiAabbScale) pt.w.toNat ≤
        nurbsSsiPatchAxisBound p axis true := by
      unfold nurbsSsiPatchAxisBound
      simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      cases hvals : (nurbsSsiPatchIndices p.degU p.degV).map
          (fun x => let pt' := nurbsSsiCtrlAt p.ctrl (x.1 * 4 + x.2)
            nurbsSsiCeilDiv (nurbsSsiCtrlComp pt' axis * nurbsSsiAabbScale) pt'.w.toNat) with
      | nil =>
        have : nurbsSsiCeilDiv (nurbsSsiCtrlComp pt axis * nurbsSsiAabbScale) pt.w.toNat ∈
            ([] : List Int) := hvals ▸ List.mem_map.mpr ⟨(i, j), hmem, rfl⟩
        cases this
      | cons v0 vs =>
        have hin : nurbsSsiCeilDiv (nurbsSsiCtrlComp pt axis * nurbsSsiAabbScale) pt.w.toNat ∈
            v0 :: vs := hvals ▸ List.mem_map.mpr ⟨(i, j), hmem, rfl⟩
        rcases List.mem_cons.mp hin with rfl | ht
        · exact (nsp_le_foldl_max vs _).1
        · exact (nsp_le_foldl_max vs _).2 _ ht
    constructor
    · exact Int.le_trans
        (Int.mul_le_mul_of_nonneg_right hMinLe (Int.le_trans (by decide) hwPos)) hfl.1
    · exact Int.le_trans hcl.2
        (Int.mul_le_mul_of_nonneg_right hLeMax (Int.le_trans (by decide) hwPos))
  constructor
  · apply nsp_le_div_of_mul_le hWPos
    rw [CReal.div_eq_mul_inv, CReal.mul_assoc,
      CReal.mul_comm (nurbsSsiCRealOfInt nurbsSsiAabbScale)⁻¹,
      ← CReal.mul_assoc, ← CReal.div_eq_mul_inv]
    apply nsp_div_le_of_le_mul hSPos
    rw [CReal.mul_comm (nurbsSsiPatchHomog p axis u v)]
    unfold nurbsSsiPatchHomog
    rw [← nsp_sumUpTo_mul_left, ← nsp_sumUpTo_mul_left]
    refine nsp_sumUpTo_le p.degU fun i hi' => ?_
    rw [← nsp_sumUpTo_mul_left, ← nsp_sumUpTo_mul_left]
    refine nsp_sumUpTo_le p.degV fun j hj' => ?_
    have hb := (hPtBound i j hi' hj').1
    have hbC : nurbsSsiCRealOfInt (nurbsSsiPatchAxisBound p axis false) *
        nurbsSsiCRealOfInt (nurbsSsiCtrlComp (nurbsSsiCtrlAt p.ctrl (i * 4 + j)) 3) ≤
        nurbsSsiCRealOfInt nurbsSsiAabbScale *
        nurbsSsiCRealOfInt (nurbsSsiCtrlComp (nurbsSsiCtrlAt p.ctrl (i * 4 + j)) axis) := by
      simp only [nurbsSsiCtrlComp, ← nsp_ofI_mul]
      rw [Int.mul_comm nurbsSsiAabbScale]; exact nsp_ofI_le hb
    have hbn := nsp_mul_nonneg (nurbsSsi_bernstein_nonneg p.degU i hu0 hu1)
      (nurbsSsi_bernstein_nonneg p.degV j hv0 hv1)
    have hm := CReal.mul_le_mul_of_nonneg_left hbC hbn
    have hL : nurbsSsiCRealOfInt (nurbsSsiPatchAxisBound p axis false) *
        (nurbsSsiBernstein p.degU i u * nurbsSsiBernstein p.degV j v *
          nurbsSsiCRealOfInt (nurbsSsiCtrlComp (nurbsSsiCtrlAt p.ctrl (i * 4 + j)) 3)) =
        nurbsSsiBernstein p.degU i u * nurbsSsiBernstein p.degV j v *
          (nurbsSsiCRealOfInt (nurbsSsiPatchAxisBound p axis false) *
            nurbsSsiCRealOfInt (nurbsSsiCtrlComp (nurbsSsiCtrlAt p.ctrl (i * 4 + j)) 3)) := by grind
    have hR : nurbsSsiCRealOfInt nurbsSsiAabbScale *
        (nurbsSsiBernstein p.degU i u * nurbsSsiBernstein p.degV j v *
          nurbsSsiCRealOfInt (nurbsSsiCtrlComp (nurbsSsiCtrlAt p.ctrl (i * 4 + j)) axis)) =
        nurbsSsiBernstein p.degU i u * nurbsSsiBernstein p.degV j v *
          (nurbsSsiCRealOfInt nurbsSsiAabbScale *
            nurbsSsiCRealOfInt
              (nurbsSsiCtrlComp (nurbsSsiCtrlAt p.ctrl (i * 4 + j)) axis)) := by grind
    rw [hL, hR]; exact hm
  · apply nsp_div_le_of_le_mul hWPos
    rw [CReal.div_eq_mul_inv, CReal.mul_assoc,
      CReal.mul_comm (nurbsSsiCRealOfInt nurbsSsiAabbScale)⁻¹,
      ← CReal.mul_assoc, ← CReal.div_eq_mul_inv]
    apply nsp_le_div_of_mul_le hSPos
    rw [CReal.mul_comm (nurbsSsiPatchHomog p axis u v)]
    unfold nurbsSsiPatchHomog
    rw [← nsp_sumUpTo_mul_left, ← nsp_sumUpTo_mul_left]
    refine nsp_sumUpTo_le p.degU fun i hi' => ?_
    rw [← nsp_sumUpTo_mul_left, ← nsp_sumUpTo_mul_left]
    refine nsp_sumUpTo_le p.degV fun j hj' => ?_
    have hb := (hPtBound i j hi' hj').2
    have hbC : nurbsSsiCRealOfInt nurbsSsiAabbScale *
        nurbsSsiCRealOfInt (nurbsSsiCtrlComp (nurbsSsiCtrlAt p.ctrl (i * 4 + j)) axis) ≤
        nurbsSsiCRealOfInt (nurbsSsiPatchAxisBound p axis true) *
        nurbsSsiCRealOfInt (nurbsSsiCtrlComp (nurbsSsiCtrlAt p.ctrl (i * 4 + j)) 3) := by
      simp only [nurbsSsiCtrlComp, ← nsp_ofI_mul]
      rw [Int.mul_comm nurbsSsiAabbScale]; exact nsp_ofI_le hb
    have hbn := nsp_mul_nonneg (nurbsSsi_bernstein_nonneg p.degU i hu0 hu1)
      (nurbsSsi_bernstein_nonneg p.degV j hv0 hv1)
    have hm := CReal.mul_le_mul_of_nonneg_left hbC hbn
    have hL : nurbsSsiCRealOfInt nurbsSsiAabbScale *
        (nurbsSsiBernstein p.degU i u * nurbsSsiBernstein p.degV j v *
          nurbsSsiCRealOfInt (nurbsSsiCtrlComp (nurbsSsiCtrlAt p.ctrl (i * 4 + j)) axis)) =
        nurbsSsiBernstein p.degU i u * nurbsSsiBernstein p.degV j v *
          (nurbsSsiCRealOfInt nurbsSsiAabbScale *
            nurbsSsiCRealOfInt
              (nurbsSsiCtrlComp (nurbsSsiCtrlAt p.ctrl (i * 4 + j)) axis)) := by grind
    have hR : nurbsSsiCRealOfInt (nurbsSsiPatchAxisBound p axis true) *
        (nurbsSsiBernstein p.degU i u * nurbsSsiBernstein p.degV j v *
          nurbsSsiCRealOfInt (nurbsSsiCtrlComp (nurbsSsiCtrlAt p.ctrl (i * 4 + j)) 3)) =
        nurbsSsiBernstein p.degU i u * nurbsSsiBernstein p.degV j v *
          (nurbsSsiCRealOfInt (nurbsSsiPatchAxisBound p axis true) *
            nurbsSsiCRealOfInt (nurbsSsiCtrlComp (nurbsSsiCtrlAt p.ctrl (i * 4 + j)) 3)) := by grind
    rw [hL, hR]; exact hm

/-- Standalone convex-hull AABB containment theorem for any valid rational Bézier patch. -/
public theorem nurbs_patch_aabb_sound {p : NurbsSsiPatchModel} {cb wb : Int}
    (hv : NurbsSsiPatchValid p cb wb) {u v : CReal}
    (hu0 : (0 : CReal) ≤ u) (hu1 : u ≤ 1) (hv0 : (0 : CReal) ≤ v) (hv1 : v ≤ 1) :
    InBox3 (nurbsSsiPatchEvalCReal p u v) (nurbsSsiBoxToRat (nurbsSsiPatchAABB p)) := by
  have hx := nurbsSsi_patchAxisBound_sound hv 0 hu0 hu1 hv0 hv1
  have hy := nurbsSsi_patchAxisBound_sound hv 1 hu0 hu1 hv0 hv1
  have hz := nurbsSsi_patchAxisBound_sound hv 2 hu0 hu1 hv0 hv1
  have hdivRat (a : Int) :
      CReal.ofRat ((a : Rat) / (nurbsSsiAabbScale : Rat)) =
      nurbsSsiCRealOfInt a / nurbsSsiCRealOfInt nurbsSsiAabbScale := by
    have hsNe : (nurbsSsiAabbScale : Rat) ≠ 0 := by decide
    have hsCNe : CReal.ofRat (nurbsSsiAabbScale : Rat) ≠ 0 := nsp_ofI_ne_zero (by decide)
    unfold nurbsSsiCRealOfInt
    have h1 : CReal.ofRat ((a : Rat) / (nurbsSsiAabbScale : Rat)) *
        CReal.ofRat (nurbsSsiAabbScale : Rat) = CReal.ofRat (a : Rat) := by
      rw [← CReal.ofRat_mul, Rat.div_mul_cancel hsNe]
    grind
  unfold InBox3 nurbsSsiBoxToRat nurbsSsiPatchAABB nurbsSsiPatchEvalCReal
  simp only [hdivRat]
  exact ⟨hx.1, hx.2, hy.1, hy.2, hz.1, hz.2⟩

/-- 1D midpoint de Casteljau polynomial identity (`2^d`-scaled) for degrees `1, 2, 3`. -/
private theorem nsp_subdiv1D_bern_eq (d : Nat) (hd1 : 1 ≤ d) (hd3 : d ≤ 3)
    (p0 p1 p2 p3 : NurbsSsiCtrlPtModel) (comp : Nat) (t : CReal) (isHi : Bool) :
    sumUpTo (fun i => nurbsSsiBernstein d i t *
      nurbsSsiCRealOfInt (nurbsSsiCtrlComp (nurbsSsiSubdiv1D d p0 p1 p2 p3 i isHi) comp)) d =
    nurbsSsiCRealOfInt ((2 ^ d : Nat) : Int) *
      sumUpTo (fun i => nurbsSsiBernstein d i (if !isHi then t / 2 else (1 + t) / 2) *
        nurbsSsiCRealOfInt (nurbsSsiCtrlComp (if i = 0 then p0 else if i = 1 then p1
          else if i = 2 then p2 else p3) comp)) d := by
  have hcompAdd (a b : NurbsSsiCtrlPtModel) :
      nurbsSsiCtrlComp (nurbsSsiCtrlAdd a b) comp =
        nurbsSsiCtrlComp a comp + nurbsSsiCtrlComp b comp := by
    unfold nurbsSsiCtrlComp nurbsSsiCtrlAdd; split <;> (try split) <;> (try split) <;> rfl
  have hcompScale (k : Int) (a : NurbsSsiCtrlPtModel) :
      nurbsSsiCtrlComp (nurbsSsiCtrlScale k a) comp = k * nurbsSsiCtrlComp a comp := by
    unfold nurbsSsiCtrlComp nurbsSsiCtrlScale; split <;> (try split) <;> (try split) <;> rfl
  have hb10 : CReal.ofRat (Int.ofNat (binomNat 1 0)) = (1 : CReal) := rfl
  have hb11 : CReal.ofRat (Int.ofNat (binomNat 1 1)) = (1 : CReal) := rfl
  have hb20 : CReal.ofRat (Int.ofNat (binomNat 2 0)) = (1 : CReal) := rfl
  have hb21 : CReal.ofRat (Int.ofNat (binomNat 2 1)) = (2 : CReal) := rfl
  have hb22 : CReal.ofRat (Int.ofNat (binomNat 2 2)) = (1 : CReal) := rfl
  have hb30 : CReal.ofRat (Int.ofNat (binomNat 3 0)) = (1 : CReal) := rfl
  have hb31 : CReal.ofRat (Int.ofNat (binomNat 3 1)) = (3 : CReal) := rfl
  have hb32 : CReal.ofRat (Int.ofNat (binomNat 3 2)) = (3 : CReal) := rfl
  have hb33 : CReal.ofRat (Int.ofNat (binomNat 3 3)) = (1 : CReal) := rfl
  have hs10 : 1 - 0 = 1 := rfl; have hs11 : 1 - 1 = 0 := rfl
  have hs20 : 2 - 0 = 2 := rfl; have hs21 : 2 - 1 = 1 := rfl; have hs22 : 2 - 2 = 0 := rfl
  have hs30 : 3 - 0 = 3 := rfl; have hs31 : 3 - 1 = 2 := rfl
  have hs32 : 3 - 2 = 1 := rfl; have hs33 : 3 - 3 = 0 := rfl
  have hi2 : nurbsSsiCRealOfInt 2 = (2 : CReal) := rfl
  have hi3 : nurbsSsiCRealOfInt 3 = (3 : CReal) := rfl
  have hi4 : nurbsSsiCRealOfInt 4 = (4 : CReal) := rfl
  have hi8 : nurbsSsiCRealOfInt 8 = (8 : CReal) := rfl
  have hp21 : nurbsSsiCRealOfInt ((2 ^ 1 : Nat) : Int) = (2 : CReal) := rfl
  have hp22 : nurbsSsiCRealOfInt ((2 ^ 2 : Nat) : Int) = (4 : CReal) := rfl
  have hp23 : nurbsSsiCRealOfInt ((2 ^ 3 : Nat) : Int) = (8 : CReal) := rfl
  have h2Ne : (2 : CReal) ≠ 0 := nsp_two_ne
  have hd : d = 1 ∨ d = 2 ∨ d = 3 := by omega
  rcases hd with rfl | rfl | rfl <;> cases isHi <;>
    (simp only [sumUpTo, nurbsSsiBernstein, nurbsSsiSubdiv1D, hcompAdd, hcompScale,
      hb10, hb11, hb20, hb21, hb22, hb30, hb31, hb32, hb33,
      hs10, hs11, hs20, hs30, nurbsSsiCPow,
      nsp_ofI_add, nsp_ofI_mul, hi2, hi3, hi4, hi8, hp21, hp22, hp23,
      show (1 : Nat) ≠ 0 by decide, show (2 : Nat) ≠ 0 by decide, show (2 : Nat) ≠ 1 by decide,
      show (3 : Nat) ≠ 0 by decide, show (3 : Nat) ≠ 1 by decide, show (3 : Nat) ≠ 2 by decide,
      Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
     generalize nurbsSsiCRealOfInt (nurbsSsiCtrlComp p0 comp) = a0
     generalize nurbsSsiCRealOfInt (nurbsSsiCtrlComp p1 comp) = a1
     generalize nurbsSsiCRealOfInt (nurbsSsiCtrlComp p2 comp) = a2
     generalize nurbsSsiCRealOfInt (nurbsSsiCtrlComp p3 comp) = a3
     clear hcompAdd hcompScale hb10 hb11 hb20 hb21 hb22 hb30 hb31 hb32 hb33
       hs10 hs11 hs20 hs21 hs22 hs30 hs31 hs32 hs33 hi2 hi3 hi4 hi8 hp21 hp22 hp23 hd1 hd3
     grind)

/-- **[EXPORT 3 FLAGSHIP]** Exact de Casteljau midpoint patch subdivision preserves positive
weights, reproduces the original patch on `[0, 1/2]` and `[1/2, 1]` identically in `CReal³`,
and encloses every point inside its certified convex-hull AABB! -/
public theorem nurbs_subdivide_patch_exact_and_hull {p : NurbsSsiPatchModel} {splitDir : Nat}
    (hv : NurbsSsiPatchValid p 1048576 65536) (_hdir : splitDir ≤ 1) :
    let lo := nurbsSsiSubdivideHalf p splitDir false
    let hi := nurbsSsiSubdivideHalf p splitDir true
    NurbsSsiPatchValid lo (8 * 1048576) (8 * 65536) ∧
    NurbsSsiPatchValid hi (8 * 1048576) (8 * 65536) ∧
    (∀ u v : CReal, (0 : CReal) ≤ u → u ≤ 1 → (0 : CReal) ≤ v → v ≤ 1 →
      nurbsSsiPatchEvalCReal lo u v =
        (if splitDir = 0 then nurbsSsiPatchEvalCReal p (u / 2) v
         else nurbsSsiPatchEvalCReal p u (v / 2)) ∧
      nurbsSsiPatchEvalCReal hi u v =
        (if splitDir = 0 then nurbsSsiPatchEvalCReal p ((1 + u) / 2) v
         else nurbsSsiPatchEvalCReal p u ((1 + v) / 2)) ∧
      InBox3 (nurbsSsiPatchEvalCReal lo u v) (nurbsSsiBoxToRat (nurbsSsiPatchAABB lo)) ∧
      InBox3 (nurbsSsiPatchEvalCReal hi u v) (nurbsSsiBoxToRat (nurbsSsiPatchAABB hi))) := by
  have hSubValid (isHi : Bool) :
      NurbsSsiPatchValid (nurbsSsiSubdivideHalf p splitDir isHi) (8 * 1048576) (8 * 65536) := by
    obtain ⟨_, hdu1, hdu3, hdv1, hdv3, hpts⟩ := hv
    refine ⟨by simp [nurbsSsiSubdivideHalf], hdu1, hdu3, hdv1, hdv3, fun i j hi' hj' => ?_⟩
    dsimp only [nurbsSsiSubdivideHalf] at hi' hj'
    have hidx : i * 4 + j < 16 := by omega
    have hdiv : (i * 4 + j) / 4 = i := by omega
    have hmod : (i * 4 + j) % 4 = j := by omega
    simp only [nurbsSsiSubdivideHalf, nurbsSsiCtrlAt, List.getD_eq_getElem?_getD,
      List.getElem?_ofFn, hidx, ↓reduceDIte, Option.getD_some, hdiv, hmod, hi', hj', and_self,
      ↓reduceIte]
    have h1dValid (d idx : Nat) (p0 p1 p2 p3 : NurbsSsiCtrlPtModel) (hd1 : 1 ≤ d) (hd3 : d ≤ 3)
        (h0 : nurbsSsiInSym p0.wx 1048576 ∧ nurbsSsiInSym p0.wy 1048576 ∧
          nurbsSsiInSym p0.wz 1048576 ∧ 1 ≤ p0.w ∧ p0.w ≤ 65536)
        (h1 : nurbsSsiInSym p1.wx 1048576 ∧ nurbsSsiInSym p1.wy 1048576 ∧
          nurbsSsiInSym p1.wz 1048576 ∧ 1 ≤ p1.w ∧ p1.w ≤ 65536)
        (h2 : 2 ≤ d → nurbsSsiInSym p2.wx 1048576 ∧ nurbsSsiInSym p2.wy 1048576 ∧
          nurbsSsiInSym p2.wz 1048576 ∧ 1 ≤ p2.w ∧ p2.w ≤ 65536)
        (h3 : d = 3 → nurbsSsiInSym p3.wx 1048576 ∧ nurbsSsiInSym p3.wy 1048576 ∧
          nurbsSsiInSym p3.wz 1048576 ∧ 1 ≤ p3.w ∧ p3.w ≤ 65536) :
        let r := nurbsSsiSubdiv1D d p0 p1 p2 p3 idx isHi
        nurbsSsiInSym r.wx (8 * 1048576) ∧ nurbsSsiInSym r.wy (8 * 1048576) ∧
        nurbsSsiInSym r.wz (8 * 1048576) ∧ 1 ≤ r.w ∧ r.w ≤ 8 * 65536 := by
      have hd : d = 1 ∨ d = 2 ∨ d = 3 := by omega
      rcases hd with rfl | rfl | rfl
      · unfold nurbsSsiSubdiv1D nurbsSsiCtrlAdd nurbsSsiCtrlScale nurbsSsiInSym at *
        cases isHi <;> (by_cases hix : idx = 0 <;> simp [hix] <;> omega)
      · have h2' := h2 (by omega)
        unfold nurbsSsiSubdiv1D nurbsSsiCtrlAdd nurbsSsiCtrlScale nurbsSsiInSym at *
        cases isHi <;>
          (by_cases h0' : idx = 0 <;> by_cases h1' : idx = 1 <;> simp [h0', h1'] <;> omega)
      · have h2' := h2 (by omega); have h3' := h3 rfl
        unfold nurbsSsiSubdiv1D nurbsSsiCtrlAdd nurbsSsiCtrlScale nurbsSsiInSym at *
        cases isHi <;>
          (by_cases h0' : idx = 0 <;> by_cases h1' : idx = 1 <;> by_cases h2'' : idx = 2 <;>
            simp [h0', h1', h2''] <;> omega)
    by_cases hsd : splitDir = 0
    · rw [ite_eq_left hsd]
      exact h1dValid p.degU i _ _ _ _ hdu1 hdu3
        (by
          have h := hpts 0 j (by omega) hj'; dsimp only at h
          rw [show 0 * 4 + j = j by omega] at h; exact h)
        (by
          have h := hpts 1 j (by omega) hj'; dsimp only at h
          rw [show 1 * 4 + j = 4 + j by omega] at h; exact h)
        (fun h2 => by
          have h := hpts 2 j (by omega) hj'; dsimp only at h
          rw [show 2 * 4 + j = 8 + j by omega] at h; exact h)
        (fun h3 => by
          have h := hpts 3 j (by omega) hj'; dsimp only at h
          rw [show 3 * 4 + j = 12 + j by omega] at h; exact h)
    · rw [ite_eq_right hsd]
      exact h1dValid p.degV j _ _ _ _ hdv1 hdv3
        (by
          have h := hpts i 0 hi' (by omega); dsimp only at h
          rw [show i * 4 + 0 = i * 4 by omega] at h; exact h)
        (by have h := hpts i 1 hi' (by omega); dsimp only at h; exact h)
        (fun h2 => by have h := hpts i 2 hi' (by omega); dsimp only at h; exact h)
        (fun h3 => by have h := hpts i 3 hi' (by omega); dsimp only at h; exact h)
  have hvLo := hSubValid false
  have hvHi := hSubValid true
  refine ⟨hvLo, hvHi, fun u v hu0 hu1 hv0 hv1 => ?_⟩
  have hHomogEq (isHi : Bool) (comp : Nat) :
      nurbsSsiPatchHomog (nurbsSsiSubdivideHalf p splitDir isHi) comp u v =
      nurbsSsiCRealOfInt ((2 ^ (if splitDir = 0 then p.degU else p.degV) : Nat) : Int) *
        (if splitDir = 0 then
          nurbsSsiPatchHomog p comp (if !isHi then u / 2 else (1 + u) / 2) v
        else
          nurbsSsiPatchHomog p comp u (if !isHi then v / 2 else (1 + v) / 2)) := by
    by_cases hsd : splitDir = 0
    · simp only [hsd, ↓reduceIte]
      have hswap (q : NurbsSsiPatchModel) (u' v' : CReal) :
          nurbsSsiPatchHomog q comp u' v' =
          sumUpTo (fun j => nurbsSsiBernstein q.degV j v' *
            sumUpTo (fun i => nurbsSsiBernstein q.degU i u' *
              nurbsSsiCRealOfInt
                (nurbsSsiCtrlComp (nurbsSsiCtrlAt q.ctrl (i * 4 + j)) comp)) q.degU) q.degV := by
        unfold nurbsSsiPatchHomog
        have hcomm : ∀ n m (g : Nat → Nat → CReal),
            sumUpTo (fun i => sumUpTo (fun j => g i j) m) n =
            sumUpTo (fun j => sumUpTo (fun i => g i j) n) m := by
          intro n m g
          induction n with
          | zero => simp [sumUpTo]
          | succ n ihn => simp only [sumUpTo]; rw [ihn, ← nsp_sumUpTo_add]
        rw [hcomm q.degU q.degV]
        refine nsp_sumUpTo_congr q.degV fun j _ => ?_
        rw [← nsp_sumUpTo_mul_left]
        refine nsp_sumUpTo_congr q.degU fun i _ => by grind
      rw [hswap (nurbsSsiSubdivideHalf p 0 isHi) u v, hswap p _ v, ← nsp_sumUpTo_mul_left]
      have hduS : (nurbsSsiSubdivideHalf p 0 isHi).degU = p.degU := rfl
      have hdvS : (nurbsSsiSubdivideHalf p 0 isHi).degV = p.degV := rfl
      rw [hduS, hdvS]
      refine nsp_sumUpTo_congr p.degV fun j hj => ?_
      have hinner : sumUpTo (fun i => nurbsSsiBernstein p.degU i u *
          nurbsSsiCRealOfInt (nurbsSsiCtrlComp
            (nurbsSsiCtrlAt (nurbsSsiSubdivideHalf p 0 isHi).ctrl (i * 4 + j)) comp)) p.degU =
          nurbsSsiCRealOfInt ((2 ^ p.degU : Nat) : Int) *
            sumUpTo (fun i => nurbsSsiBernstein p.degU i (if !isHi then u / 2 else (1 + u) / 2) *
              nurbsSsiCRealOfInt
                (nurbsSsiCtrlComp (nurbsSsiCtrlAt p.ctrl (i * 4 + j)) comp)) p.degU := by
        have hL : sumUpTo (fun i => nurbsSsiBernstein p.degU i u *
            nurbsSsiCRealOfInt (nurbsSsiCtrlComp
              (nurbsSsiCtrlAt (nurbsSsiSubdivideHalf p 0 isHi).ctrl (i * 4 + j)) comp)) p.degU =
            sumUpTo (fun i => nurbsSsiBernstein p.degU i u *
              nurbsSsiCRealOfInt (nurbsSsiCtrlComp (nurbsSsiSubdiv1D p.degU
                (nurbsSsiCtrlAt p.ctrl j) (nurbsSsiCtrlAt p.ctrl (4 + j))
                (nurbsSsiCtrlAt p.ctrl (8 + j)) (nurbsSsiCtrlAt p.ctrl (12 + j))
                i isHi) comp)) p.degU := by
          refine nsp_sumUpTo_congr p.degU fun i hi => ?_
          have h16 : i * 4 + j < 16 := by have := hv.2.2.1; have := hv.2.2.2.2.1; omega
          have hd : (i * 4 + j) / 4 = i := by have := hv.2.2.2.2.1; omega
          have hm : (i * 4 + j) % 4 = j := by have := hv.2.2.2.2.1; omega
          simp only [nurbsSsiSubdivideHalf, nurbsSsiCtrlAt, List.getD_eq_getElem?_getD,
            List.getElem?_ofFn, h16, ↓reduceDIte, Option.getD_some, hd, hm, hi, hj, and_self,
            ↓reduceIte]
        rw [hL, nsp_subdiv1D_bern_eq p.degU hv.2.1 hv.2.2.1 _ _ _ _ comp u isHi]
        congr 1
        refine nsp_sumUpTo_congr p.degU fun i hi => ?_
        have hi3 : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by have := hv.2.2.1; omega
        rcases hi3 with rfl | rfl | rfl | rfl <;> simp
      rw [hinner]; grind
    · simp only [hsd, ↓reduceIte]
      unfold nurbsSsiPatchHomog
      have hduS : (nurbsSsiSubdivideHalf p splitDir isHi).degU = p.degU := rfl
      have hdvS : (nurbsSsiSubdivideHalf p splitDir isHi).degV = p.degV := rfl
      rw [hduS, hdvS, ← nsp_sumUpTo_mul_left]
      refine nsp_sumUpTo_congr p.degU fun i hi => ?_
      have hL : sumUpTo (fun j => nurbsSsiBernstein p.degU i u * nurbsSsiBernstein p.degV j v *
          nurbsSsiCRealOfInt (nurbsSsiCtrlComp
            (nurbsSsiCtrlAt (nurbsSsiSubdivideHalf p splitDir isHi).ctrl (i * 4 + j)) comp))
            p.degV =
          nurbsSsiBernstein p.degU i u * sumUpTo (fun j => nurbsSsiBernstein p.degV j v *
            nurbsSsiCRealOfInt (nurbsSsiCtrlComp (nurbsSsiSubdiv1D p.degV
              (nurbsSsiCtrlAt p.ctrl (i * 4)) (nurbsSsiCtrlAt p.ctrl (i * 4 + 1))
              (nurbsSsiCtrlAt p.ctrl (i * 4 + 2)) (nurbsSsiCtrlAt p.ctrl (i * 4 + 3))
              j isHi) comp)) p.degV := by
        rw [← nsp_sumUpTo_mul_left]
        refine nsp_sumUpTo_congr p.degV fun j hj => ?_
        have h16 : i * 4 + j < 16 := by have := hv.2.2.1; have := hv.2.2.2.2.1; omega
        have hd : (i * 4 + j) / 4 = i := by have := hv.2.2.2.2.1; omega
        have hm : (i * 4 + j) % 4 = j := by have := hv.2.2.2.2.1; omega
        simp only [nurbsSsiSubdivideHalf, nurbsSsiCtrlAt, List.getD_eq_getElem?_getD,
          List.getElem?_ofFn, h16, ↓reduceDIte, Option.getD_some, hd, hm, hi, hj, and_self,
          hsd, ↓reduceIte]
        grind
      have hR : sumUpTo (fun j => nurbsSsiBernstein p.degU i u *
          nurbsSsiBernstein p.degV j (if !isHi then v / 2 else (1 + v) / 2) *
          nurbsSsiCRealOfInt (nurbsSsiCtrlComp (nurbsSsiCtrlAt p.ctrl (i * 4 + j)) comp)) p.degV =
          nurbsSsiBernstein p.degU i u * sumUpTo (fun j =>
            nurbsSsiBernstein p.degV j (if !isHi then v / 2 else (1 + v) / 2) *
            nurbsSsiCRealOfInt (nurbsSsiCtrlComp (if j = 0 then nurbsSsiCtrlAt p.ctrl (i * 4)
              else if j = 1 then nurbsSsiCtrlAt p.ctrl (i * 4 + 1)
              else if j = 2 then nurbsSsiCtrlAt p.ctrl (i * 4 + 2)
              else nurbsSsiCtrlAt p.ctrl (i * 4 + 3)) comp)) p.degV := by
        rw [← nsp_sumUpTo_mul_left]
        refine nsp_sumUpTo_congr p.degV fun j hj => ?_
        have hj3 : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by have := hv.2.2.2.2.1; omega
        rcases hj3 with rfl | rfl | rfl | rfl <;> (simp; grind)
      rw [hL, hR, nsp_subdiv1D_bern_eq p.degV hv.2.2.2.1 hv.2.2.2.2.1 _ _ _ _ comp v isHi]; grind
  have h2Pos :
      nurbsSsiCRealOfInt ((2 ^ (if splitDir = 0 then p.degU else p.degV) : Nat) : Int) ≠ 0 :=
    nsp_ofI_ne_zero (by have := Nat.two_pow_pos (if splitDir = 0 then p.degU else p.degV); omega)
  have hEvalEq (isHi : Bool) :
      nurbsSsiPatchEvalCReal (nurbsSsiSubdivideHalf p splitDir isHi) u v =
      if splitDir = 0 then nurbsSsiPatchEvalCReal p (if !isHi then u / 2 else (1 + u) / 2) v
      else nurbsSsiPatchEvalCReal p u (if !isHi then v / 2 else (1 + v) / 2) := by
    have h0 := hHomogEq isHi 0; have h1 := hHomogEq isHi 1
    have h2 := hHomogEq isHi 2; have h3 := hHomogEq isHi 3
    by_cases hsd : splitDir = 0
    · simp only [hsd, ↓reduceIte] at h0 h1 h2 h3 ⊢
      have hu'0 : (0 : CReal) ≤ if !isHi then u / 2 else (1 + u) / 2 := by
        cases isHi <;> simp only [Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        · exact nsp_le_div_of_mul_le nsp_two_pos (by simpa [CReal.zero_mul] using hu0)
        · exact nsp_le_div_of_mul_le nsp_two_pos
            (by
              rw [CReal.zero_mul]
              exact CReal.add_nonneg ((nsp_ofRat_lt_iff 0 1).mpr (by decide)).1 hu0)
      have hu'1 : (if !isHi then u / 2 else (1 + u) / 2) ≤ 1 := by
        cases isHi <;> simp only [Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        · exact nsp_div_le_of_le_mul nsp_two_pos
            (CReal.le_trans hu1
              (by rw [CReal.one_mul]; exact (CReal.ofRat_le_iff 1 2).mpr (by decide)))
        · exact nsp_div_le_of_le_mul nsp_two_pos
            (by have := CReal.add_le_add_left (1 : CReal) hu1
                have h2eq : (1 : CReal) + 1 = 1 * (2 : CReal) := by grind
                rwa [h2eq] at this)
      have hWNe : nurbsSsiPatchHomog p 3 (if !isHi then u / 2 else (1 + u) / 2) v ≠ 0 :=
        fun z => (nurbsSsi_patch_den_pos hv hu'0 hu'1 hv0 hv1).2 z.symm
      have h2u : nurbsSsiCRealOfInt ((2 ^ p.degU : Nat) : Int) ≠ 0 := by simpa [hsd] using h2Pos
      unfold nurbsSsiPatchEvalCReal
      rw [h0, h1, h2, h3]
      exact Prod.ext (nsp_div_cancel_left h2u hWNe)
        (Prod.ext (nsp_div_cancel_left h2u hWNe) (nsp_div_cancel_left h2u hWNe))
    · simp only [hsd, ↓reduceIte] at h0 h1 h2 h3 ⊢
      have hv'0 : (0 : CReal) ≤ if !isHi then v / 2 else (1 + v) / 2 := by
        cases isHi <;> simp only [Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        · exact nsp_le_div_of_mul_le nsp_two_pos (by simpa [CReal.zero_mul] using hv0)
        · exact nsp_le_div_of_mul_le nsp_two_pos
            (by
              rw [CReal.zero_mul]
              exact CReal.add_nonneg ((nsp_ofRat_lt_iff 0 1).mpr (by decide)).1 hv0)
      have hv'1 : (if !isHi then v / 2 else (1 + v) / 2) ≤ 1 := by
        cases isHi <;> simp only [Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        · exact nsp_div_le_of_le_mul nsp_two_pos
            (CReal.le_trans hv1
              (by rw [CReal.one_mul]; exact (CReal.ofRat_le_iff 1 2).mpr (by decide)))
        · exact nsp_div_le_of_le_mul nsp_two_pos
            (by have := CReal.add_le_add_left (1 : CReal) hv1
                have h2eq : (1 : CReal) + 1 = 1 * (2 : CReal) := by grind
                rwa [h2eq] at this)
      have hWNe : nurbsSsiPatchHomog p 3 u (if !isHi then v / 2 else (1 + v) / 2) ≠ 0 :=
        fun z => (nurbsSsi_patch_den_pos hv hu0 hu1 hv'0 hv'1).2 z.symm
      have h2v : nurbsSsiCRealOfInt ((2 ^ p.degV : Nat) : Int) ≠ 0 := by simpa [hsd] using h2Pos
      unfold nurbsSsiPatchEvalCReal
      rw [h0, h1, h2, h3]
      exact Prod.ext (nsp_div_cancel_left h2v hWNe)
        (Prod.ext (nsp_div_cancel_left h2v hWNe) (nsp_div_cancel_left h2v hWNe))
  exact ⟨by simpa using hEvalEq false, by simpa using hEvalEq true,
    nurbs_patch_aabb_sound hvLo hu0 hu1 hv0 hv1, nurbs_patch_aabb_sound hvHi hu0 hu1 hv0 hv1⟩

/-! ## 2. Export 4: Exact 4-Quadrant `(1,1,2)` Revolved NURBS Surface (`CReal³`) -/

private theorem nsp_revolve_div_eq (sc oc wc e0 e1 u Sw Sz Sr : CReal)
    (hSc : sc ≠ 0) (h1u2 : 1 + u * u ≠ 0) (hSw : Sw ≠ 0) :
    (sc * oc * (1 + u * u) * Sw + wc * (1 + u * u) * Sz +
      (e0 * (1 - u * u) + e1 * (2 * u)) * Sr) /
    (sc * (1 + u * u) * Sw) =
    oc + (((1 - u * u) / (1 + u * u)) * (Sr / Sw) * e0 +
          ((2 * u) / (1 + u * u)) * (Sr / Sw) * e1 + (Sz / Sw) * wc) / sc := by
  have hD : sc * (1 + u * u) * Sw ≠ 0 := by grind
  have h1 : (sc * oc * (1 + u * u) * Sw + wc * (1 + u * u) * Sz +
      (e0 * (1 - u * u) + e1 * (2 * u)) * Sr) =
      (oc + (((1 - u * u) / (1 + u * u)) * (Sr / Sw) * e0 +
            ((2 * u) / (1 + u * u)) * (Sr / Sw) * e1 + (Sz / Sw) * wc) / sc) *
      (sc * (1 + u * u) * Sw) := by grind
  rw [h1]; grind

/-- Closed-form `CReal³` evaluation of quadrant `q` of `nurbsSsiRevolveQuad`. -/
private theorem nsp_revolve_quad_eval_formula {frame : VkabSurfModel}
    {prof : List NurbsSsiCtrlPtModel} {degV q : Nat}
    (hfr : NurbsSsiFrameValid frame 1024 16384) (hpr : NurbsSsiProfileValid prof degV) (hq : q < 4)
    {u v : CReal} (_hu0 : (0 : CReal) ≤ u) (_hu1 : u ≤ 1) (hv0 : (0 : CReal) ≤ v) (hv1 : v ≤ 1) :
    let Q := nurbsSsiRevolveQuad frame prof degV q
    let (r, z) := nurbsSsiProfileEvalCReal prof degV v
    let sc := nurbsSsiCRealOfInt (frame.frameScale : Int)
    let cu := (1 - u * u) / (1 + u * u)
    let su := (2 * u) / (1 + u * u)
    let (e0x, e0y, e0z) :=
      if q = 0 then
        (nurbsSsiCRealOfInt frame.ux, nurbsSsiCRealOfInt frame.uy, nurbsSsiCRealOfInt frame.uz)
      else if q = 1 then
        (nurbsSsiCRealOfInt frame.vx, nurbsSsiCRealOfInt frame.vy, nurbsSsiCRealOfInt frame.vz)
      else if q = 2 then
        (-nurbsSsiCRealOfInt frame.ux, -nurbsSsiCRealOfInt frame.uy, -nurbsSsiCRealOfInt frame.uz)
      else
        (-nurbsSsiCRealOfInt frame.vx, -nurbsSsiCRealOfInt frame.vy, -nurbsSsiCRealOfInt frame.vz)
    let (e1x, e1y, e1z) :=
      if q = 0 then
        (nurbsSsiCRealOfInt frame.vx, nurbsSsiCRealOfInt frame.vy, nurbsSsiCRealOfInt frame.vz)
      else if q = 1 then
        (-nurbsSsiCRealOfInt frame.ux, -nurbsSsiCRealOfInt frame.uy, -nurbsSsiCRealOfInt frame.uz)
      else if q = 2 then
        (-nurbsSsiCRealOfInt frame.vx, -nurbsSsiCRealOfInt frame.vy, -nurbsSsiCRealOfInt frame.vz)
      else
        (nurbsSsiCRealOfInt frame.ux, nurbsSsiCRealOfInt frame.uy, nurbsSsiCRealOfInt frame.uz)
    nurbsSsiPatchEvalCReal Q u v =
      (nurbsSsiCRealOfInt frame.cx +
        (cu * r * e0x + su * r * e1x + z * nurbsSsiCRealOfInt frame.wx) / sc,
       nurbsSsiCRealOfInt frame.cy +
        (cu * r * e0y + su * r * e1y + z * nurbsSsiCRealOfInt frame.wy) / sc,
       nurbsSsiCRealOfInt frame.cz +
        (cu * r * e0z + su * r * e1z + z * nurbsSsiCRealOfInt frame.wz) / sc) := by
  have hWProfPos : (0 : CReal) < sumUpTo (fun j =>
      nurbsSsiBernstein degV j v * nurbsSsiCRealOfInt (nurbsSsiCtrlAt prof j).w) degV := by
    have hsum1 := nurbsSsi_bernstein_sum_one degV hpr.1 hpr.2.1 v
    have hge1 : (1 : CReal) ≤ sumUpTo (fun j =>
        nurbsSsiBernstein degV j v * nurbsSsiCRealOfInt (nurbsSsiCtrlAt prof j).w) degV := by
      rw [← hsum1]
      refine nsp_sumUpTo_le degV fun j hj => ?_
      have hw : (1 : CReal) ≤ nurbsSsiCRealOfInt (nurbsSsiCtrlAt prof j).w :=
        nsp_ofI_le (hpr.2.2.2 j hj).2.2.2.1
      simpa [CReal.mul_one] using
        CReal.mul_le_mul_of_nonneg_left hw (nurbsSsi_bernstein_nonneg degV j hv0 hv1)
    exact nsp_lt_of_lt_of_le ((nsp_ofRat_lt_iff 0 1).mpr (by decide)) hge1
  have hWProfNe : sumUpTo (fun j =>
      nurbsSsiBernstein degV j v * nurbsSsiCRealOfInt (nurbsSsiCtrlAt prof j).w) degV ≠ 0 :=
    fun z => hWProfPos.2 z.symm
  have h1u2Pos : (0 : CReal) < 1 + u * u :=
    nsp_lt_of_lt_of_le ((nsp_ofRat_lt_iff 0 1).mpr (by decide))
      (by
        have := CReal.add_le_add_left (1 : CReal) (CReal.sq_nonneg u)
        rwa [CReal.add_zero] at this)
  have h1u2Ne : (1 : CReal) + u * u ≠ 0 := fun z => h1u2Pos.2 z.symm
  have hScNe : nurbsSsiCRealOfInt (frame.frameScale : Int) ≠ 0 :=
    nsp_ofI_ne_zero (by have := hfr.1; omega)
  let Q := nurbsSsiRevolveQuad frame prof degV q
  let e0I : Int × Int × Int :=
    if q = 0 then (frame.ux, frame.uy, frame.uz)
    else if q = 1 then (frame.vx, frame.vy, frame.vz)
    else if q = 2 then (-frame.ux, -frame.uy, -frame.uz)
    else (-frame.vx, -frame.vy, -frame.vz)
  let e1I : Int × Int × Int :=
    if q = 0 then (frame.vx, frame.vy, frame.vz)
    else if q = 1 then (-frame.ux, -frame.uy, -frame.uz)
    else if q = 2 then (-frame.vx, -frame.vy, -frame.vz)
    else (frame.ux, frame.uy, frame.uz)
  have hb20 : CReal.ofRat (Int.ofNat (binomNat 2 0)) = (1 : CReal) := rfl
  have hb21 : CReal.ofRat (Int.ofNat (binomNat 2 1)) = (2 : CReal) := rfl
  have hb22 : CReal.ofRat (Int.ofNat (binomNat 2 2)) = (1 : CReal) := rfl
  have hs20 : 2 - 0 = 2 := rfl; have hs21 : 2 - 1 = 1 := rfl; have hs22 : 2 - 2 = 0 := rfl
  have hi1 : nurbsSsiCRealOfInt 1 = (1 : CReal) := rfl
  have hi2 : nurbsSsiCRealOfInt 2 = (2 : CReal) := rfl
  have hHomogW : nurbsSsiPatchHomog Q 3 u v =
      nurbsSsiCRealOfInt (frame.frameScale : Int) * (1 + u * u) *
        sumUpTo (fun j =>
          nurbsSsiBernstein degV j v * nurbsSsiCRealOfInt (nurbsSsiCtrlAt prof j).w) degV := by
    unfold nurbsSsiPatchHomog
    have hdu : Q.degU = 2 := rfl; have hdv : Q.degV = degV := rfl
    rw [hdu, hdv]
    simp only [sumUpTo, nurbsSsiBernstein, hb20, hb21, hb22, hs20, hs21, hs22, nurbsSsiCPow]
    have hrow (b : CReal) (i : Nat) (fac : Int)
        (hfac : ∀ j, j ≤ degV → (nurbsSsiCtrlAt Q.ctrl (i * 4 + j)).w =
          fac * ((frame.frameScale : Int) * (nurbsSsiCtrlAt prof j).w)) :
        sumUpTo (fun j => b * nurbsSsiBernstein degV j v *
          nurbsSsiCRealOfInt (nurbsSsiCtrlComp (nurbsSsiCtrlAt Q.ctrl (i * 4 + j)) 3)) degV =
        b * nurbsSsiCRealOfInt fac * nurbsSsiCRealOfInt (frame.frameScale : Int) *
          sumUpTo (fun j =>
            nurbsSsiBernstein degV j v * nurbsSsiCRealOfInt (nurbsSsiCtrlAt prof j).w) degV := by
      rw [← nsp_sumUpTo_mul_left]
      refine nsp_sumUpTo_congr degV fun j hj => ?_
      have h3 : nurbsSsiCtrlComp (nurbsSsiCtrlAt Q.ctrl (i * 4 + j)) 3 =
          (nurbsSsiCtrlAt Q.ctrl (i * 4 + j)).w := rfl
      rw [h3, hfac j hj, nsp_ofI_mul, nsp_ofI_mul]; grind
    have hr0 := hrow (1 * 1 * ((1 - u) * ((1 - u) * 1))) 0 1 (fun j hj => by
      have h16 : 0 * 4 + j < 16 := by have := hpr.2.1; omega
      have hd : (0 * 4 + j) / 4 = 0 := by have := hpr.2.1; omega
      have hm : (0 * 4 + j) % 4 = j := by have := hpr.2.1; omega
      simp only [Q, nurbsSsiRevolveQuad, nurbsSsiCtrlAt, List.getD_eq_getElem?_getD,
        List.getElem?_ofFn, h16, ↓reduceDIte, Option.getD_some, hd, hm, Nat.zero_le, hj, and_self,
        ↓reduceIte, Int.one_mul])
    have hr1 := hrow (2 * (u * 1) * ((1 - u) * 1)) 1 1 (fun j hj => by
      have h16 : 1 * 4 + j < 16 := by have := hpr.2.1; omega
      have hd : (1 * 4 + j) / 4 = 1 := by have := hpr.2.1; omega
      have hm : (1 * 4 + j) % 4 = j := by have := hpr.2.1; omega
      simp only [Q, nurbsSsiRevolveQuad, nurbsSsiCtrlAt, List.getD_eq_getElem?_getD,
        List.getElem?_ofFn, h16, ↓reduceDIte, Option.getD_some, hd, hm, show 1 ≤ 2 by decide, hj,
        and_self, show (1 : Nat) ≠ 0 by decide, ↓reduceIte, Int.one_mul])
    have hr2 := hrow (1 * (u * (u * 1)) * 1) 2 2 (fun j hj => by
      have h16 : 2 * 4 + j < 16 := by have := hpr.2.1; omega
      have hd : (2 * 4 + j) / 4 = 2 := by have := hpr.2.1; omega
      have hm : (2 * 4 + j) % 4 = j := by have := hpr.2.1; omega
      simp only [Q, nurbsSsiRevolveQuad, nurbsSsiCtrlAt, List.getD_eq_getElem?_getD,
        List.getElem?_ofFn, h16, ↓reduceDIte, Option.getD_some, hd, hm, Nat.le_refl, hj,
        and_self, show (2 : Nat) ≠ 0 by decide, show (2 : Nat) ≠ 1 by decide, ↓reduceIte])
    have hGoalEq :
        sumUpTo (fun j => 1 * 1 * ((1 - u) * ((1 - u) * 1)) * nurbsSsiBernstein degV j v *
          nurbsSsiCRealOfInt (nurbsSsiCtrlComp (nurbsSsiCtrlAt Q.ctrl (0 * 4 + j)) 3)) degV +
        sumUpTo (fun j => 2 * (u * 1) * ((1 - u) * 1) * nurbsSsiBernstein degV j v *
          nurbsSsiCRealOfInt (nurbsSsiCtrlComp (nurbsSsiCtrlAt Q.ctrl (1 * 4 + j)) 3)) degV +
        sumUpTo (fun j => 1 * (u * (u * 1)) * 1 * nurbsSsiBernstein degV j v *
          nurbsSsiCRealOfInt (nurbsSsiCtrlComp (nurbsSsiCtrlAt Q.ctrl (2 * 4 + j)) 3)) degV =
        nurbsSsiCRealOfInt (frame.frameScale : Int) * (1 + u * u) *
          sumUpTo (fun j =>
            nurbsSsiBernstein degV j v * nurbsSsiCRealOfInt (nurbsSsiCtrlAt prof j).w) degV := by
      rw [hr0, hr1, hr2, hi1, hi2]
      generalize sumUpTo (fun j =>
        nurbsSsiBernstein degV j v * nurbsSsiCRealOfInt (nurbsSsiCtrlAt prof j).w) degV = sw
      generalize nurbsSsiCRealOfInt (frame.frameScale : Int) = sc
      clear hr0 hr1 hr2 hrow hb20 hb21 hb22 hs20 hs21 hs22 hi1 hi2
        hWProfPos hWProfNe h1u2Pos h1u2Ne hScNe
      grind
    exact hGoalEq
  have hHomogAxis (comp : Nat) (oc wc e0c e1c : Int)
      (hpt0 : ∀ j, j ≤ degV → nurbsSsiCtrlComp (nurbsSsiCtrlAt Q.ctrl (0 * 4 + j)) comp =
        (frame.frameScale : Int) * (nurbsSsiCtrlAt prof j).w * oc +
        (nurbsSsiCtrlAt prof j).wy * wc + (nurbsSsiCtrlAt prof j).wx * e0c)
      (hpt1 : ∀ j, j ≤ degV → nurbsSsiCtrlComp (nurbsSsiCtrlAt Q.ctrl (1 * 4 + j)) comp =
        (frame.frameScale : Int) * (nurbsSsiCtrlAt prof j).w * oc +
        (nurbsSsiCtrlAt prof j).wy * wc + (nurbsSsiCtrlAt prof j).wx * (e0c + e1c))
      (hpt2 : ∀ j, j ≤ degV → nurbsSsiCtrlComp (nurbsSsiCtrlAt Q.ctrl (2 * 4 + j)) comp =
        2 * ((frame.frameScale : Int) * (nurbsSsiCtrlAt prof j).w * oc +
        (nurbsSsiCtrlAt prof j).wy * wc + (nurbsSsiCtrlAt prof j).wx * e1c)) :
      nurbsSsiPatchHomog Q comp u v =
      (nurbsSsiCRealOfInt (frame.frameScale : Int) * nurbsSsiCRealOfInt oc * (1 + u * u)) *
        sumUpTo (fun j =>
          nurbsSsiBernstein degV j v * nurbsSsiCRealOfInt (nurbsSsiCtrlAt prof j).w) degV +
      (nurbsSsiCRealOfInt wc * (1 + u * u)) *
        sumUpTo (fun j =>
          nurbsSsiBernstein degV j v * nurbsSsiCRealOfInt (nurbsSsiCtrlAt prof j).wy) degV +
      (nurbsSsiCRealOfInt e0c * (1 - u * u) + nurbsSsiCRealOfInt e1c * (2 * u)) *
        sumUpTo (fun j =>
          nurbsSsiBernstein degV j v * nurbsSsiCRealOfInt (nurbsSsiCtrlAt prof j).wx) degV := by
    unfold nurbsSsiPatchHomog
    have hdu : Q.degU = 2 := rfl; have hdv : Q.degV = degV := rfl
    rw [hdu, hdv]
    simp only [sumUpTo, nurbsSsiBernstein]
    simp only [hb20, hb21, hb22, hs20, hs21, hs22, nurbsSsiCPow]
    let Sw := sumUpTo (fun j =>
      nurbsSsiBernstein degV j v * nurbsSsiCRealOfInt (nurbsSsiCtrlAt prof j).w) degV
    let Sz := sumUpTo (fun j =>
      nurbsSsiBernstein degV j v * nurbsSsiCRealOfInt (nurbsSsiCtrlAt prof j).wy) degV
    let Sr := sumUpTo (fun j =>
      nurbsSsiBernstein degV j v * nurbsSsiCRealOfInt (nurbsSsiCtrlAt prof j).wx) degV
    have hlin (b : CReal) (cW cZ cR : CReal) (g : Nat → CReal)
        (hg : ∀ j, j ≤ degV → g j =
          cW * nurbsSsiCRealOfInt (nurbsSsiCtrlAt prof j).w +
          cZ * nurbsSsiCRealOfInt (nurbsSsiCtrlAt prof j).wy +
          cR * nurbsSsiCRealOfInt (nurbsSsiCtrlAt prof j).wx) :
        sumUpTo (fun j => b * nurbsSsiBernstein degV j v * g j) degV =
        b * (cW * Sw + cZ * Sz + cR * Sr) := by
      have h1 : sumUpTo (fun j => b * nurbsSsiBernstein degV j v * g j) degV =
          sumUpTo (fun j =>
            (b * cW) *
              (nurbsSsiBernstein degV j v * nurbsSsiCRealOfInt (nurbsSsiCtrlAt prof j).w) +
            ((b * cZ) *
              (nurbsSsiBernstein degV j v * nurbsSsiCRealOfInt (nurbsSsiCtrlAt prof j).wy) +
             (b * cR) *
              (nurbsSsiBernstein degV j v * nurbsSsiCRealOfInt (nurbsSsiCtrlAt prof j).wx)))
            degV := by
        refine nsp_sumUpTo_congr degV fun j hj => by rw [hg j hj]; grind
      rw [h1, nsp_sumUpTo_add, nsp_sumUpTo_add, nsp_sumUpTo_mul_left, nsp_sumUpTo_mul_left,
        nsp_sumUpTo_mul_left]; grind
    have hr0 := hlin (1 * 1 * ((1 - u) * ((1 - u) * 1)))
      (nurbsSsiCRealOfInt (frame.frameScale : Int) * nurbsSsiCRealOfInt oc)
      (nurbsSsiCRealOfInt wc) (nurbsSsiCRealOfInt e0c)
      (fun j => nurbsSsiCRealOfInt (nurbsSsiCtrlComp (nurbsSsiCtrlAt Q.ctrl (0 * 4 + j)) comp))
      (fun j hj => by rw [hpt0 j hj]; simp only [nsp_ofI_add, nsp_ofI_mul]; grind)
    have hr1 := hlin (2 * (u * 1) * ((1 - u) * 1))
      (nurbsSsiCRealOfInt (frame.frameScale : Int) * nurbsSsiCRealOfInt oc)
      (nurbsSsiCRealOfInt wc) (nurbsSsiCRealOfInt e0c + nurbsSsiCRealOfInt e1c)
      (fun j => nurbsSsiCRealOfInt (nurbsSsiCtrlComp (nurbsSsiCtrlAt Q.ctrl (1 * 4 + j)) comp))
      (fun j hj => by rw [hpt1 j hj]; simp only [nsp_ofI_add, nsp_ofI_mul]; grind)
    have hr2 := hlin (1 * (u * (u * 1)) * 1)
      (2 * nurbsSsiCRealOfInt (frame.frameScale : Int) * nurbsSsiCRealOfInt oc)
      (2 * nurbsSsiCRealOfInt wc) (2 * nurbsSsiCRealOfInt e1c)
      (fun j => nurbsSsiCRealOfInt (nurbsSsiCtrlComp (nurbsSsiCtrlAt Q.ctrl (2 * 4 + j)) comp))
      (fun j hj => by rw [hpt2 j hj]; simp only [nsp_ofI_add, nsp_ofI_mul, hi2]; grind)
    have hGoalEq :
        sumUpTo (fun j => 1 * 1 * ((1 - u) * ((1 - u) * 1)) * nurbsSsiBernstein degV j v *
          nurbsSsiCRealOfInt (nurbsSsiCtrlComp (nurbsSsiCtrlAt Q.ctrl (0 * 4 + j)) comp)) degV +
        sumUpTo (fun j => 2 * (u * 1) * ((1 - u) * 1) * nurbsSsiBernstein degV j v *
          nurbsSsiCRealOfInt (nurbsSsiCtrlComp (nurbsSsiCtrlAt Q.ctrl (1 * 4 + j)) comp)) degV +
        sumUpTo (fun j => 1 * (u * (u * 1)) * 1 * nurbsSsiBernstein degV j v *
          nurbsSsiCRealOfInt (nurbsSsiCtrlComp (nurbsSsiCtrlAt Q.ctrl (2 * 4 + j)) comp)) degV =
        (nurbsSsiCRealOfInt (frame.frameScale : Int) * nurbsSsiCRealOfInt oc * (1 + u * u)) * Sw +
        (nurbsSsiCRealOfInt wc * (1 + u * u)) * Sz +
        (nurbsSsiCRealOfInt e0c * (1 - u * u) + nurbsSsiCRealOfInt e1c * (2 * u)) * Sr := by
      rw [hr0, hr1, hr2]
      generalize nurbsSsiCRealOfInt (frame.frameScale : Int) = sc
      generalize nurbsSsiCRealOfInt oc = ocC; generalize nurbsSsiCRealOfInt wc = wcC
      generalize nurbsSsiCRealOfInt e0c = e0C; generalize nurbsSsiCRealOfInt e1c = e1C
      clear hr0 hr1 hr2 hlin hpt0 hpt1 hpt2 hb20 hb21 hb22 hs20 hs21 hs22 hi1 hi2
        hHomogW hWProfPos hWProfNe h1u2Pos h1u2Ne hScNe
      grind
    exact hGoalEq
  have hQpt (i j : Nat) (hi : i ≤ 2) (hj : j ≤ degV) :
      nurbsSsiCtrlAt Q.ctrl (i * 4 + j) =
        let pt := nurbsSsiCtrlAt prof j
        let sw := (frame.frameScale : Int) * pt.w
        let ox := sw * frame.cx + pt.wy * frame.wx
        let oy := sw * frame.cy + pt.wy * frame.wy
        let oz := sw * frame.cz + pt.wy * frame.wz
        if i = 0 then ⟨ox + pt.wx * e0I.1, oy + pt.wx * e0I.2.1, oz + pt.wx * e0I.2.2, sw⟩
        else if i = 1 then
          ⟨ox + pt.wx * (e0I.1 + e1I.1), oy + pt.wx * (e0I.2.1 + e1I.2.1),
           oz + pt.wx * (e0I.2.2 + e1I.2.2), sw⟩
        else ⟨2 * (ox + pt.wx * e1I.1), 2 * (oy + pt.wx * e1I.2.1),
              2 * (oz + pt.wx * e1I.2.2), 2 * sw⟩ := by
    have h16 : i * 4 + j < 16 := by have := hpr.2.1; omega
    have hd : (i * 4 + j) / 4 = i := by have := hpr.2.1; omega
    have hm : (i * 4 + j) % 4 = j := by have := hpr.2.1; omega
    simp only [Q, nurbsSsiRevolveQuad, nurbsSsiCtrlAt, List.getD_eq_getElem?_getD,
      List.getElem?_ofFn, h16, ↓reduceDIte, Option.getD_some, hd, hm, hi, hj, and_self, ↓reduceIte]
    have hqC : q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3 := by omega
    rcases hqC with rfl | rfl | rfl | rfl <;>
      simp only [e0I, e1I, ↓reduceIte, show (1 : Nat) ≠ 0 by decide, show (2 : Nat) ≠ 0 by decide,
        show (2 : Nat) ≠ 1 by decide, show (3 : Nat) ≠ 0 by decide, show (3 : Nat) ≠ 1 by decide,
        show (3 : Nat) ≠ 2 by decide]
  have hX := hHomogAxis 0 frame.cx frame.wx e0I.1 e1I.1
    (fun j hj => by rw [hQpt 0 j (by decide) hj]; rfl)
    (fun j hj => by rw [hQpt 1 j (by decide) hj]; rfl)
    (fun j hj => by rw [hQpt 2 j (by decide) hj]; rfl)
  have hY := hHomogAxis 1 frame.cy frame.wy e0I.2.1 e1I.2.1
    (fun j hj => by rw [hQpt 0 j (by decide) hj]; rfl)
    (fun j hj => by rw [hQpt 1 j (by decide) hj]; rfl)
    (fun j hj => by rw [hQpt 2 j (by decide) hj]; rfl)
  have hZ := hHomogAxis 2 frame.cz frame.wz e0I.2.2 e1I.2.2
    (fun j hj => by rw [hQpt 0 j (by decide) hj]; rfl)
    (fun j hj => by rw [hQpt 1 j (by decide) hj]; rfl)
    (fun j hj => by rw [hQpt 2 j (by decide) hj]; rfl)
  have hqCases : q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3 := by omega
  rcases hqCases with rfl | rfl | rfl | rfl <;>
    (unfold nurbsSsiPatchEvalCReal nurbsSsiProfileEvalCReal
     dsimp only [Q, e0I, e1I] at hX hY hZ hHomogW ⊢
     simp only [↓reduceIte, show (1 : Nat) ≠ 0 by decide, show (2 : Nat) ≠ 0 by decide,
       show (2 : Nat) ≠ 1 by decide, show (3 : Nat) ≠ 0 by decide, show (3 : Nat) ≠ 1 by decide,
       show (3 : Nat) ≠ 2 by decide] at hX hY hZ ⊢
     rw [hX, hY, hZ, hHomogW]
     try simp only [nsp_ofI_neg]
     exact Prod.ext (nsp_revolve_div_eq _ _ _ _ _ _ _ _ _ hScNe h1u2Ne hWProfNe)
       (Prod.ext (nsp_revolve_div_eq _ _ _ _ _ _ _ _ _ hScNe h1u2Ne hWProfNe)
                 (nsp_revolve_div_eq _ _ _ _ _ _ _ _ _ hScNe h1u2Ne hWProfNe)))

private theorem nsp_revolve_ortho_radial (ux uy uz vx vy vz wx wy wz sc r z cu su : CReal)
    (hSc : sc ≠ 0) (_hUU : ux * ux + uy * uy + uz * uz = sc * sc)
    (hVV : vx * vx + vy * vy + vz * vz = sc * sc)
    (hWW : wx * wx + wy * wy + wz * wz = sc * sc)
    (_hUV : ux * vx + uy * vy + uz * vz = 0)
    (hVW : vx * wx + vy * wy + vz * wz = 0)
    (hWU : wx * ux + wy * uy + wz * uz = 0)
    (hCS : cu * cu + su * su = 1) (e0x e0y e0z e1x e1y e1z : CReal)
    (hE0W : e0x * wx + e0y * wy + e0z * wz = 0)
    (hE1W : e1x * wx + e1y * wy + e1z * wz = 0)
    (hP : (e0x * ux + e0y * uy + e0z * uz) * (e0x * ux + e0y * uy + e0z * uz) +
          (e0x * vx + e0y * vy + e0z * vz) * (e0x * vx + e0y * vy + e0z * vz) = sc * sc * (sc * sc))
    (hQ : (e1x * ux + e1y * uy + e1z * uz) * (e1x * ux + e1y * uy + e1z * uz) +
          (e1x * vx + e1y * vy + e1z * vz) * (e1x * vx + e1y * vy + e1z * vz) = sc * sc * (sc * sc))
    (hPQ : (e0x * ux + e0y * uy + e0z * uz) * (e1x * ux + e1y * uy + e1z * uz) +
           (e0x * vx + e0y * vy + e0z * vz) * (e1x * vx + e1y * vy + e1z * vz) = 0) :
    let dx := (cu * r * e0x + su * r * e1x + z * wx) / sc
    let dy := (cu * r * e0y + su * r * e1y + z * wy) / sc
    let dz := (cu * r * e0z + su * r * e1z + z * wz) / sc
    let lx := dx * ux + dy * uy + dz * uz
    let ly := dx * vx + dy * vy + dz * vz
    let lz := dx * wx + dy * wy + dz * wz
    (lx * lx + ly * ly) / (sc * sc) = r * r ∧ lz / sc = z := by
  dsimp only
  have hlx : ((cu * r * e0x + su * r * e1x + z * wx) / sc * ux +
      (cu * r * e0y + su * r * e1y + z * wy) / sc * uy +
      (cu * r * e0z + su * r * e1z + z * wz) / sc * uz) =
      (cu * r * (e0x * ux + e0y * uy + e0z * uz) +
        su * r * (e1x * ux + e1y * uy + e1z * uz)) / sc := by
    have : z * (wx * ux + wy * uy + wz * uz) = 0 := by rw [hWU, CReal.mul_zero]
    grind
  have hly : ((cu * r * e0x + su * r * e1x + z * wx) / sc * vx +
      (cu * r * e0y + su * r * e1y + z * wy) / sc * vy +
      (cu * r * e0z + su * r * e1z + z * wz) / sc * vz) =
      (cu * r * (e0x * vx + e0y * vy + e0z * vz) +
        su * r * (e1x * vx + e1y * vy + e1z * vz)) / sc := by
    have : z * (vx * wx + vy * wy + vz * wz) = 0 := by rw [hVW, CReal.mul_zero]
    grind
  have hlz : ((cu * r * e0x + su * r * e1x + z * wx) / sc * wx +
      (cu * r * e0y + su * r * e1y + z * wy) / sc * wy +
      (cu * r * e0z + su * r * e1z + z * wz) / sc * wz) = z * sc := by
    have : cu * r * (e0x * wx + e0y * wy + e0z * wz) = 0 := by rw [hE0W, CReal.mul_zero]
    have : su * r * (e1x * wx + e1y * wy + e1z * wz) = 0 := by rw [hE1W, CReal.mul_zero]
    have : z * (wx * wx + wy * wy + wz * wz) = z * (sc * sc) := by rw [hWW]
    grind
  rw [hlx, hly, hlz]
  constructor
  · generalize e0x * ux + e0y * uy + e0z * uz = a at hP hPQ ⊢
    generalize e0x * vx + e0y * vy + e0z * vz = b at hP hPQ ⊢
    generalize e1x * ux + e1y * uy + e1z * uz = c at hQ hPQ ⊢
    generalize e1x * vx + e1y * vy + e1z * vz = d at hQ hPQ ⊢
    clear hlx hly hlz _hUU hVV hWW _hUV hVW hWU hE0W hE1W
    grind
  · grind

/-- **[EXPORT 4 FLAGSHIP]** Every point on the 4-quadrant revolved NURBS surface has strictly
positive control weights, lies at exact squared radial distance `r(v)²` from the revolution axis,
has axial coordinate `z(v)`, and shares all 4 quadrant seams identically in `CReal³`! -/
public theorem nurbs_revolve_patch_exact_circle {frame : VkabSurfModel}
    {prof : List NurbsSsiCtrlPtModel} {degV : Nat}
    (hfr : NurbsSsiFrameValid frame 1024 16384) (hpr : NurbsSsiProfileValid prof degV) :
    let Q := fun q => nurbsSsiRevolveQuad frame prof degV q
    (∀ q < 4, ∀ i ≤ 2, ∀ j ≤ degV, 0 < (nurbsSsiCtrlAt (Q q).ctrl (i * 4 + j)).w) ∧
    (∀ q < 4, ∀ u v : CReal, (0 : CReal) ≤ u → u ≤ 1 → (0 : CReal) ≤ v → v ≤ 1 →
      let pt := nurbsSsiPatchEvalCReal (Q q) u v
      let (r, z) := nurbsSsiProfileEvalCReal prof degV v
      nurbsSsiAxisRadialDistSq frame pt = r * r ∧
      (nurbsSsiSurfLocalCReal frame pt).2.2 / nurbsSsiCRealOfInt (frame.frameScale : Int) = z) ∧
    (∀ q < 4, ∀ v : CReal, (0 : CReal) ≤ v → v ≤ 1 →
      nurbsSsiPatchEvalCReal (Q q) 1 v = nurbsSsiPatchEvalCReal (Q ((q + 1) % 4)) 0 v) := by
  have hScNe : nurbsSsiCRealOfInt (frame.frameScale : Int) ≠ 0 :=
    nsp_ofI_ne_zero (by have := hfr.1; omega)
  -- Lift orthonormal frame identities into `CReal`!
  have hfr0 := hfr
  obtain ⟨hSc1, _, _, _, _, _, _, _, _, _, _, _, _, _, hUU, hVV, hWW, hUV, hVW, hWU, _⟩ := hfr0
  have h0C : nurbsSsiCRealOfInt 0 = (0 : CReal) := rfl
  have hUUC : nurbsSsiCRealOfInt frame.ux * nurbsSsiCRealOfInt frame.ux +
      nurbsSsiCRealOfInt frame.uy * nurbsSsiCRealOfInt frame.uy +
      nurbsSsiCRealOfInt frame.uz * nurbsSsiCRealOfInt frame.uz =
      nurbsSsiCRealOfInt (frame.frameScale : Int) *
        nurbsSsiCRealOfInt (frame.frameScale : Int) := by
    have := congrArg nurbsSsiCRealOfInt hUU; simpa [nsp_ofI_add, nsp_ofI_mul] using this
  have hVVC : nurbsSsiCRealOfInt frame.vx * nurbsSsiCRealOfInt frame.vx +
      nurbsSsiCRealOfInt frame.vy * nurbsSsiCRealOfInt frame.vy +
      nurbsSsiCRealOfInt frame.vz * nurbsSsiCRealOfInt frame.vz =
      nurbsSsiCRealOfInt (frame.frameScale : Int) *
        nurbsSsiCRealOfInt (frame.frameScale : Int) := by
    have := congrArg nurbsSsiCRealOfInt hVV; simpa [nsp_ofI_add, nsp_ofI_mul] using this
  have hWWC : nurbsSsiCRealOfInt frame.wx * nurbsSsiCRealOfInt frame.wx +
      nurbsSsiCRealOfInt frame.wy * nurbsSsiCRealOfInt frame.wy +
      nurbsSsiCRealOfInt frame.wz * nurbsSsiCRealOfInt frame.wz =
      nurbsSsiCRealOfInt (frame.frameScale : Int) *
        nurbsSsiCRealOfInt (frame.frameScale : Int) := by
    have := congrArg nurbsSsiCRealOfInt hWW; simpa [nsp_ofI_add, nsp_ofI_mul] using this
  have hUVC : nurbsSsiCRealOfInt frame.ux * nurbsSsiCRealOfInt frame.vx +
      nurbsSsiCRealOfInt frame.uy * nurbsSsiCRealOfInt frame.vy +
      nurbsSsiCRealOfInt frame.uz * nurbsSsiCRealOfInt frame.vz = 0 := by
    have := congrArg nurbsSsiCRealOfInt hUV; simpa [nsp_ofI_add, nsp_ofI_mul, h0C] using this
  have hVWC : nurbsSsiCRealOfInt frame.vx * nurbsSsiCRealOfInt frame.wx +
      nurbsSsiCRealOfInt frame.vy * nurbsSsiCRealOfInt frame.wy +
      nurbsSsiCRealOfInt frame.vz * nurbsSsiCRealOfInt frame.wz = 0 := by
    have := congrArg nurbsSsiCRealOfInt hVW; simpa [nsp_ofI_add, nsp_ofI_mul, h0C] using this
  have hWUC : nurbsSsiCRealOfInt frame.wx * nurbsSsiCRealOfInt frame.ux +
      nurbsSsiCRealOfInt frame.wy * nurbsSsiCRealOfInt frame.uy +
      nurbsSsiCRealOfInt frame.wz * nurbsSsiCRealOfInt frame.uz = 0 := by
    have := congrArg nurbsSsiCRealOfInt hWU; simpa [nsp_ofI_add, nsp_ofI_mul, h0C] using this
  refine ⟨?_, ?_, ?_⟩
  · intro q _ i hi j hj
    have h16 : i * 4 + j < 16 := by have := hpr.2.1; omega
    have hd : (i * 4 + j) / 4 = i := by have := hpr.2.1; omega
    have hm : (i * 4 + j) % 4 = j := by have := hpr.2.1; omega
    simp only [nurbsSsiRevolveQuad, nurbsSsiCtrlAt, List.getD_eq_getElem?_getD,
      List.getElem?_ofFn, h16, ↓reduceDIte, Option.getD_some, hd, hm, hi, hj, and_self, ↓reduceIte]
    have hsw : 0 < (frame.frameScale : Int) * (nurbsSsiCtrlAt prof j).w :=
      Int.mul_pos (by omega) (hpr.2.2.2 j hj).2.2.2.1
    by_cases h0 : i = 0
    · simp only [h0, ↓reduceIte]; exact hsw
    · by_cases h1 : i = 1
      · simp only [h1, ↓reduceIte]; exact hsw
      · simp only [h0, h1, ↓reduceIte]; exact Int.mul_pos (by decide) hsw
  · intro q hq u v hu0 hu1 hv0 hv1
    have hform := nsp_revolve_quad_eval_formula hfr hpr hq hu0 hu1 hv0 hv1
    have h1u2Pos : (0 : CReal) < 1 + u * u :=
      nsp_lt_of_lt_of_le ((nsp_ofRat_lt_iff 0 1).mpr (by decide))
        (by
          have := CReal.add_le_add_left (1 : CReal) (CReal.sq_nonneg u)
          rwa [CReal.add_zero] at this)
    have h1u2Ne : (1 : CReal) + u * u ≠ 0 := fun z => h1u2Pos.2 z.symm
    have hCS : ((1 - u * u) / (1 + u * u)) * ((1 - u * u) / (1 + u * u)) +
        ((2 * u) / (1 + u * u)) * ((2 * u) / (1 + u * u)) = 1 := by
      have hsq : (1 - u * u) * (1 - u * u) + (2 * u) * (2 * u) = (1 + u * u) * (1 + u * u) := by
        clear hform hUUC hVVC hWWC hUVC hVWC hWUC hScNe hfr hpr h1u2Pos h1u2Ne; grind
      rw [nsp_div_sq_add (1 - u * u) (2 * u) (1 + u * u) h1u2Ne, hsq]
      have hNe2 : (1 + u * u) * (1 + u * u) ≠ 0 :=
        fun z => (CReal.mul_eq_zero_iff.mp z).elim h1u2Ne h1u2Ne
      rw [CReal.div_eq_mul_inv, CReal.mul_inv_cancel hNe2]
    have hqC : q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3 := by omega
    have hUW : nurbsSsiCRealOfInt frame.ux * nurbsSsiCRealOfInt frame.wx +
        nurbsSsiCRealOfInt frame.uy * nurbsSsiCRealOfInt frame.wy +
        nurbsSsiCRealOfInt frame.uz * nurbsSsiCRealOfInt frame.wz = 0 := by
      rw [nsp_dot_comm]; exact hWUC
    have hVU : nurbsSsiCRealOfInt frame.vx * nurbsSsiCRealOfInt frame.ux +
        nurbsSsiCRealOfInt frame.vy * nurbsSsiCRealOfInt frame.uy +
        nurbsSsiCRealOfInt frame.vz * nurbsSsiCRealOfInt frame.uz = 0 := by
      rw [nsp_dot_comm]; exact hUVC
    have hNegUU : (-nurbsSsiCRealOfInt frame.ux) * nurbsSsiCRealOfInt frame.ux +
        (-nurbsSsiCRealOfInt frame.uy) * nurbsSsiCRealOfInt frame.uy +
        (-nurbsSsiCRealOfInt frame.uz) * nurbsSsiCRealOfInt frame.uz =
        -(nurbsSsiCRealOfInt (frame.frameScale : Int) *
          nurbsSsiCRealOfInt (frame.frameScale : Int)) := by
      rw [nsp_dot_neg_left, hUUC]
    have hNegUV : (-nurbsSsiCRealOfInt frame.ux) * nurbsSsiCRealOfInt frame.vx +
        (-nurbsSsiCRealOfInt frame.uy) * nurbsSsiCRealOfInt frame.vy +
        (-nurbsSsiCRealOfInt frame.uz) * nurbsSsiCRealOfInt frame.vz = 0 := by
      rw [nsp_dot_neg_left, hUVC, CReal.neg_zero]
    have hNegUW : (-nurbsSsiCRealOfInt frame.ux) * nurbsSsiCRealOfInt frame.wx +
        (-nurbsSsiCRealOfInt frame.uy) * nurbsSsiCRealOfInt frame.wy +
        (-nurbsSsiCRealOfInt frame.uz) * nurbsSsiCRealOfInt frame.wz = 0 := by
      rw [nsp_dot_neg_left, hUW, CReal.neg_zero]
    have hNegVU : (-nurbsSsiCRealOfInt frame.vx) * nurbsSsiCRealOfInt frame.ux +
        (-nurbsSsiCRealOfInt frame.vy) * nurbsSsiCRealOfInt frame.uy +
        (-nurbsSsiCRealOfInt frame.vz) * nurbsSsiCRealOfInt frame.uz = 0 := by
      rw [nsp_dot_neg_left, hVU, CReal.neg_zero]
    have hNegVV : (-nurbsSsiCRealOfInt frame.vx) * nurbsSsiCRealOfInt frame.vx +
        (-nurbsSsiCRealOfInt frame.vy) * nurbsSsiCRealOfInt frame.vy +
        (-nurbsSsiCRealOfInt frame.vz) * nurbsSsiCRealOfInt frame.vz =
        -(nurbsSsiCRealOfInt (frame.frameScale : Int) *
          nurbsSsiCRealOfInt (frame.frameScale : Int)) := by
      rw [nsp_dot_neg_left, hVVC]
    have hNegVW : (-nurbsSsiCRealOfInt frame.vx) * nurbsSsiCRealOfInt frame.wx +
        (-nurbsSsiCRealOfInt frame.vy) * nurbsSsiCRealOfInt frame.wy +
        (-nurbsSsiCRealOfInt frame.vz) * nurbsSsiCRealOfInt frame.wz = 0 := by
      rw [nsp_dot_neg_left, hVWC, CReal.neg_zero]
    rcases hqC with rfl | rfl | rfl | rfl
    · dsimp only at hform; rw [hform]
      unfold nurbsSsiAxisRadialDistSq nurbsSsiSurfLocalCReal; dsimp only
      simp only [nsp_add_sub_cancel_left]
      exact nsp_revolve_ortho_radial _ _ _ _ _ _ _ _ _ _ _ _ _ _
        hScNe hUUC hVVC hWWC hUVC hVWC hWUC hCS
        (nurbsSsiCRealOfInt frame.ux) (nurbsSsiCRealOfInt frame.uy) (nurbsSsiCRealOfInt frame.uz)
        (nurbsSsiCRealOfInt frame.vx) (nurbsSsiCRealOfInt frame.vy) (nurbsSsiCRealOfInt frame.vz)
        hUW hVWC (by rw [hUUC, hUVC, CReal.mul_zero, CReal.add_zero])
        (by rw [hVU, hVVC, CReal.mul_zero, CReal.zero_add])
        (by rw [hVU, hUVC, CReal.mul_zero, CReal.zero_mul, CReal.add_zero])
    · dsimp only at hform; rw [hform]
      unfold nurbsSsiAxisRadialDistSq nurbsSsiSurfLocalCReal; dsimp only
      simp only [nsp_add_sub_cancel_left]
      exact nsp_revolve_ortho_radial _ _ _ _ _ _ _ _ _ _ _ _ _ _
        hScNe hUUC hVVC hWWC hUVC hVWC hWUC hCS
        (nurbsSsiCRealOfInt frame.vx) (nurbsSsiCRealOfInt frame.vy) (nurbsSsiCRealOfInt frame.vz)
        (-nurbsSsiCRealOfInt frame.ux) (-nurbsSsiCRealOfInt frame.uy) (-nurbsSsiCRealOfInt frame.uz)
        hVWC hNegUW (by rw [hVU, hVVC, CReal.mul_zero, CReal.zero_add])
        (by
          rw [hNegUU, hNegUV, CReal.mul_zero, CReal.add_zero,
            CReal.neg_mul, CReal.mul_neg, CReal.neg_neg])
        (by rw [hVU, hNegUV, CReal.mul_zero, CReal.zero_mul, CReal.add_zero])
    · dsimp only at hform; rw [hform]
      unfold nurbsSsiAxisRadialDistSq nurbsSsiSurfLocalCReal; dsimp only
      simp only [nsp_add_sub_cancel_left]
      exact nsp_revolve_ortho_radial _ _ _ _ _ _ _ _ _ _ _ _ _ _
        hScNe hUUC hVVC hWWC hUVC hVWC hWUC hCS
        (-nurbsSsiCRealOfInt frame.ux) (-nurbsSsiCRealOfInt frame.uy) (-nurbsSsiCRealOfInt frame.uz)
        (-nurbsSsiCRealOfInt frame.vx) (-nurbsSsiCRealOfInt frame.vy) (-nurbsSsiCRealOfInt frame.vz)
        hNegUW hNegVW
        (by
          rw [hNegUU, hNegUV, CReal.mul_zero, CReal.add_zero,
            CReal.neg_mul, CReal.mul_neg, CReal.neg_neg])
        (by
          rw [hNegVU, hNegVV, CReal.mul_zero, CReal.zero_add,
            CReal.neg_mul, CReal.mul_neg, CReal.neg_neg])
        (by rw [hNegVU, hNegUV, CReal.mul_zero, CReal.zero_mul, CReal.add_zero])
    · dsimp only at hform; rw [hform]
      unfold nurbsSsiAxisRadialDistSq nurbsSsiSurfLocalCReal; dsimp only
      simp only [nsp_add_sub_cancel_left]
      exact nsp_revolve_ortho_radial _ _ _ _ _ _ _ _ _ _ _ _ _ _
        hScNe hUUC hVVC hWWC hUVC hVWC hWUC hCS
        (-nurbsSsiCRealOfInt frame.vx) (-nurbsSsiCRealOfInt frame.vy) (-nurbsSsiCRealOfInt frame.vz)
        (nurbsSsiCRealOfInt frame.ux) (nurbsSsiCRealOfInt frame.uy) (nurbsSsiCRealOfInt frame.uz)
        hNegVW hUW
        (by
          rw [hNegVU, hNegVV, CReal.mul_zero, CReal.zero_add,
            CReal.neg_mul, CReal.mul_neg, CReal.neg_neg])
        (by rw [hUUC, hUVC, CReal.mul_zero, CReal.add_zero])
        (by rw [hNegVU, hUVC, CReal.mul_zero, CReal.zero_mul, CReal.add_zero])
  · intro q hq v hv0 hv1
    have h01 : (0 : CReal) ≤ 1 := ((nsp_ofRat_lt_iff 0 1).mpr (by decide)).1
    have hL := nsp_revolve_quad_eval_formula hfr hpr hq h01 (CReal.le_refl 1) hv0 hv1
    have hR := nsp_revolve_quad_eval_formula hfr hpr (q := (q + 1) % 4) (by omega)
      (CReal.le_refl 0) h01 hv0 hv1
    have hqC : q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3 := by omega
    rcases hqC with rfl | rfl | rfl | rfl <;>
      (dsimp only at hL hR; rw [hL, hR]
       refine Prod.ext (by grind) (Prod.ext (by grind) (by grind)))

#assert_std3 LeanQbe.T.Examples.BRep.Proofs.nsp_ofRat_lt_iff
#assert_std3 LeanQbe.T.Examples.BRep.Proofs.nsp_ofI_add
#assert_std3 LeanQbe.T.Examples.BRep.Proofs.nsp_ofI_mul
#assert_std3 LeanQbe.T.Examples.BRep.Proofs.nsp_ofI_neg
#assert_std3 LeanQbe.T.Examples.BRep.Proofs.nsp_ofI_le
#assert_std3 LeanQbe.T.Examples.BRep.Proofs.nsp_ofI_lt
#assert_std3 LeanQbe.T.Examples.BRep.Proofs.nsp_ofI_pos
#assert_std3 LeanQbe.T.Examples.BRep.Proofs.nsp_ofI_ne_zero
#assert_std3 LeanQbe.T.Examples.BRep.Proofs.nsp_lt_of_lt_of_le
#assert_std3 LeanQbe.T.Examples.BRep.Proofs.nsp_add_le
#assert_std3 LeanQbe.T.Examples.BRep.Proofs.nsp_mul_nonneg
#assert_std3 LeanQbe.T.Examples.BRep.Proofs.nsp_div_le_of_le_mul
#assert_std3 LeanQbe.T.Examples.BRep.Proofs.nsp_le_div_of_mul_le
#assert_std3 LeanQbe.T.Examples.BRep.Proofs.nsp_div_lt_of_lt_mul
#assert_std3 LeanQbe.T.Examples.BRep.Proofs.nsp_lt_div_of_mul_lt
#assert_std3 LeanQbe.T.Examples.BRep.Proofs.nsp_sumUpTo_add
#assert_std3 LeanQbe.T.Examples.BRep.Proofs.nsp_sumUpTo_mul_left
#assert_std3 LeanQbe.T.Examples.BRep.Proofs.nsp_sumUpTo_mul_right
#assert_std3 LeanQbe.T.Examples.BRep.Proofs.nsp_sumUpTo_congr
#assert_std3 LeanQbe.T.Examples.BRep.Proofs.nsp_sumUpTo_le
#assert_std3 LeanQbe.T.Examples.BRep.Proofs.nsp_sumUpTo_nonneg
#assert_std3 LeanQbe.T.Examples.BRep.Proofs.nsp_foldl_min_le
#assert_std3 LeanQbe.T.Examples.BRep.Proofs.nsp_le_foldl_max
#assert_std3 LeanQbe.T.Examples.BRep.Proofs.nsp_mem_patchIndices
#assert_std3 LeanQbe.T.Examples.BRep.Proofs.nsp_bernstein2_bounds
#assert_std3 LeanQbe.T.Examples.BRep.Proofs.nurbsSsi_patch_den_pos
#assert_std3 LeanQbe.T.Examples.BRep.Proofs.nurbsSsi_patchAxisBound_sound
#assert_std3 LeanQbe.T.Examples.BRep.Proofs.nurbs_patch_aabb_sound
#assert_std3 LeanQbe.T.Examples.BRep.Proofs.nurbs_subdivide_patch_exact_and_hull
#assert_std3 LeanQbe.T.Examples.BRep.Proofs.nurbs_revolve_patch_exact_circle

end LeanQbe.T.Examples.BRep.Proofs
