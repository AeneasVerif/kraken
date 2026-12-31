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
import LeanQbe.T.Examples.Flint.Proofs.RealAlgebra
import LeanQbe.T.Examples.BRep.Proofs.VKernelAnalyticBoolMath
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
# Core Exact 128-Bit, `CReal³` Continuity, Rational 5-Surface/CSG, & Stage-1 Sort Proofs
  (`BRep/Proofs/VKernelCad3DCoreMath.lean`)

Zero-Mathlib (`<= std3`, `0 sorry`, `0 admit`, `0 maxHeartbeats`, `0` ISA imports,
`0` `Flint.Proofs.RealGrind`, `0` `BRep.Proofs.CRealBridge`, local private `vkCad3dCorePowNC`,
`100%` `#assert_std3`, strict `vkCad3d*` / `VkCad3d*` public prefix for `[M7]`):
1. Exact 128-bit arithmetic (`vkCad3d_umul64_hi_exact`, `vkCad3d_mul128_hi_exact`,
   `vkCad3d_cmp_mul128_exact`).
2. `CReal³` polynomial continuity (`vkCad3d_surf_cont_at`) and exact scaled rational (`1 ≤ q ≤ 4`)
   5-surface / CSG DAG soundness (`vkCad3d_surf_local_q_bounds`,
   `vkCad3d_surf_eval_sign_q_exact_set3`, `vkCad3d_classify_csg_q_sound` yielding `Interior`
   and `vkabSolidSet3` agreement!).
3. Stage-1 exact 128-bit rational sort & dedup strict-ordering (`vkCad3d_sort_dedup_strict`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.BRep.Proofs

open LeanQbe.T.Examples.Flint.Ref
open LeanQbe.T.Examples.Flint.Proofs
open LeanQbe.T.Examples.BRep.Ref

/-! ## 0. Local Private `noncomputable` `Lean.Grind.Field CReal` (`0` `RealGrind`/`CRealBridge`) -/

private noncomputable def vkCad3dCorePowNC (x : CReal) : Nat → CReal
  | 0 => (1 : CReal)
  | n + 1 => x * vkCad3dCorePowNC x n

private noncomputable def vkCad3dCoreZPowNC (x : CReal) : Int → CReal
  | .ofNat n => vkCad3dCorePowNC x n
  | .negSucc n => (vkCad3dCorePowNC x (n + 1))⁻¹

private theorem vcc_ofRat_lt_iff (p q : Rat) : CReal.ofRat p < CReal.ofRat q ↔ p < q := by
  constructor
  · rintro ⟨hle, hne⟩
    have hpq : p ≤ q := (CReal.ofRat_le_iff p q).mp hle
    exact Rat.not_le.mp fun hqp => hne (congrArg CReal.ofRat (Rat.le_antisymm hpq hqp))
  · intro hlt
    exact ⟨(CReal.ofRat_le_iff p q).mpr (Rat.le_of_lt hlt),
      fun heq => Rat.ne_of_lt hlt (CReal.ofRat_inj.mp heq)⟩

private theorem vcc_lt_iff {a b : CReal} : a < b ↔ a ≤ b ∧ ¬ b ≤ a :=
  ⟨fun ⟨h1, h2⟩ => ⟨h1, fun hba => h2 (CReal.le_antisymm h1 hba)⟩,
   fun ⟨h1, h2⟩ => ⟨h1, fun heq => h2 (heq ▸ CReal.le_refl _)⟩⟩

private theorem vcc_zero_lt_one : (0 : CReal) < (1 : CReal) :=
  (vcc_ofRat_lt_iff 0 1).mpr (by decide)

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
    vkCad3dCoreZPowNC a (-n) = (vkCad3dCoreZPowNC a n)⁻¹ := by
  cases n with
  | ofNat k => cases k with | zero => exact vcc_inv_one.symm | succ _ => rfl
  | negSucc j => exact (vcc_inv_inv (vkCad3dCorePowNC a (j + 1))).symm

private theorem vcc_mul_lt_left {a b c : CReal} (h : a < b) (hc : (0 : CReal) < c) :
    c * a < c * b := by
  refine ⟨CReal.mul_le_mul_of_nonneg_left h.1 hc.1, fun heq => ?_⟩
  have h0 : c * (b - a) = 0 := by rw [CReal.mul_sub, heq, CReal.sub_self]
  rcases CReal.mul_eq_zero_iff.mp h0 with hc0 | hba0
  · exact hc.2 hc0.symm
  · exact h.2 (CReal.sub_eq_zero_iff.mp hba0).symm

private theorem vcc_mul_lt_right {a b c : CReal} (h : a < b) (hc : (0 : CReal) < c) :
    a * c < b * c := by
  rw [CReal.mul_comm a c, CReal.mul_comm b c]; exact vcc_mul_lt_left h hc

private noncomputable local instance : Pow CReal Nat := ⟨vkCad3dCorePowNC⟩
private noncomputable local instance : Pow CReal Int := ⟨vkCad3dCoreZPowNC⟩

private noncomputable local instance : Lean.Grind.Field CReal where
  nsmul := ⟨fun (n : Nat) (a : CReal) => (n : CReal) * a⟩
  zsmul := ⟨fun (i : Int) (a : CReal) => (i : CReal) * a⟩
  add_assoc := CReal.add_assoc; add_comm := CReal.add_comm; add_zero := CReal.add_zero
  neg_add_cancel := CReal.neg_add_cancel; sub_eq_add_neg := CReal.sub_eq_add_neg
  mul_assoc := CReal.mul_assoc; mul_comm := CReal.mul_comm; mul_one := CReal.mul_one
  one_mul := CReal.one_mul; left_distrib := CReal.mul_add; right_distrib := CReal.add_mul
  zero_mul := CReal.zero_mul; mul_zero := CReal.mul_zero; pow_zero _ := rfl
  pow_succ a n := CReal.mul_comm a (vkCad3dCorePowNC a n)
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
  zpow_succ a n := by rw [← Int.natCast_add_one]; exact CReal.mul_comm a (vkCad3dCorePowNC a n)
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
  zero_lt_one := vcc_zero_lt_one
  mul_lt_mul_of_pos_left := vcc_mul_lt_left
  mul_lt_mul_of_pos_right := vcc_mul_lt_right

private noncomputable abbrev vccI (z : Int) : CReal := CReal.ofRat (z : Rat)

private theorem vccI_add (a b : Int) : vccI (a + b) = vccI a + vccI b := by
  rw [vccI, Rat.intCast_add, CReal.ofRat_add]
private theorem vccI_sub (a b : Int) : vccI (a - b) = vccI a - vccI b := by
  rw [vccI, Rat.intCast_sub, CReal.ofRat_sub]
private theorem vccI_mul (a b : Int) : vccI (a * b) = vccI a * vccI b := by
  rw [vccI, Rat.intCast_mul, CReal.ofRat_mul]
private theorem vccI_le_iff (a b : Int) : vccI a ≤ vccI b ↔ a ≤ b := by
  rw [vccI, CReal.ofRat_le_iff, Rat.intCast_le_intCast]
private theorem vccI_lt_iff (a b : Int) : vccI a < vccI b ↔ a < b := by
  rw [vcc_lt_iff, vccI_le_iff, vccI_le_iff]; omega

private theorem vcc_sq_nonneg (x : CReal) : (0 : CReal) ≤ x * x := by
  rcases CReal.le_total (0 : CReal) x with h | h
  · have := CReal.mul_le_mul_of_nonneg_left h h; simpa [CReal.mul_zero] using this
  · have hneg : (0 : CReal) ≤ -x := by grind
    have := CReal.mul_le_mul_of_nonneg_left hneg hneg
    have hsq : (-x) * (-x) = x * x := by grind
    rw [CReal.mul_zero, hsq] at this; exact this

private theorem vcc_mul_pos {a b : CReal} (ha : (0 : CReal) < a) (hb : (0 : CReal) < b) :
    (0 : CReal) < a * b := by
  have := vcc_mul_lt_left hb ha; rwa [CReal.mul_zero] at this

private theorem vcc_inv_pos {a : CReal} (ha : (0 : CReal) < a) : (0 : CReal) < a⁻¹ := by
  rcases CReal.le_total a⁻¹ (0 : CReal) with h | h
  · exfalso
    have h1 := CReal.mul_le_mul_of_nonneg_left h ha.1
    rw [CReal.mul_inv_cancel ha.2.symm, CReal.mul_zero] at h1
    exact (vcc_lt_iff.mp vcc_zero_lt_one).2 h1
  · refine ⟨h, fun h0 => ?_⟩
    have h1 := CReal.mul_inv_cancel ha.2.symm
    rw [← h0, CReal.mul_zero] at h1; exact CReal.one_ne_zero h1.symm

private theorem vcc_div_pos {a b : CReal} (ha : (0 : CReal) < a) (hb : (0 : CReal) < b) :
    (0 : CReal) < a / b := by
  rw [CReal.div_eq_mul_inv]; exact vcc_mul_pos ha (vcc_inv_pos hb)

private theorem vcc_min_pos {a b : CReal} (ha : (0 : CReal) < a) (hb : (0 : CReal) < b) :
    ∃ r : CReal, (0 : CReal) < r ∧ r ≤ a ∧ r ≤ b := by
  rcases CReal.le_total a b with h | h
  · exact ⟨a, ha, CReal.le_refl _, h⟩
  · exact ⟨b, hb, h, CReal.le_refl _⟩

private theorem vcc_ball_self (p : Pt3) {r : CReal} (hr : (0 : CReal) < r) : Ball p r p := by
  unfold Ball distSq; have h0 := vcc_mul_pos hr hr; grind

private theorem vcc_ball_mono {p q : Pt3} {r1 r2 : CReal} (hr : (0 : CReal) < r1)
    (hle : r1 ≤ r2) (hb : Ball p r1 q) : Ball p r2 q := by
  have hrr := CReal.le_trans (CReal.mul_le_mul_of_nonneg_left hle hr.1)
    (CReal.mul_le_mul_of_nonneg_right hle (CReal.le_trans hr.1 hle))
  exact ⟨CReal.le_trans hb.1 hrr, fun heq => hb.2 (CReal.le_antisymm hb.1 (heq ▸ hrr))⟩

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
  · have hlt := vcc_mul_lt_left h2 hb
    have hle := CReal.mul_le_mul_of_nonneg_right h2.1 ha
    exact ⟨CReal.le_trans hle hlt.1, fun heq => hlt.2 (CReal.le_antisymm hlt.1 (heq ▸ hle))⟩
  · have hlt := vcc_mul_lt_left (by grind : -a < b) hb
    have hle := CReal.mul_le_mul_of_nonneg_right (by grind : -a ≤ b) (by grind : (0 : CReal) ≤ -a)
    have hsq : (-a) * (-a) = a * a := by grind
    rw [hsq] at hle
    exact ⟨CReal.le_trans hle hlt.1, fun heq => hlt.2 (CReal.le_antisymm hlt.1 (heq ▸ hle))⟩

/-! ## 1. Polynomial Continuity on `CReal³` (`VkCad3dContAt`) -/

/-- Continuity of `f : Pt3 → CReal` at `p : Pt3` in the Euclidean ball topology. -/
@[expose] public def VkCad3dContAt (f : Pt3 → CReal) (p : Pt3) : Prop :=
  ∀ ε : CReal, (0 : CReal) < ε → ∃ r : CReal, (0 : CReal) < r ∧
    ∀ q : Pt3, Ball p r q → -ε < f q - f p ∧ f q - f p < ε

public theorem vkCad3d_contAt_const (c : CReal) (p : Pt3) : VkCad3dContAt (fun _ => c) p := by
  intro ε hε; exact ⟨(1 : CReal), vcc_zero_lt_one, fun _ _ => by grind⟩

public theorem vkCad3d_contAt_x (p : Pt3) : VkCad3dContAt (fun q => q.1) p := by
  intro ε hε; refine ⟨ε, hε, fun q hq => ?_⟩
  unfold Ball distSq at hq
  have h1 := vcc_sq_nonneg (p.2.1 - q.2.1); have h2 := vcc_sq_nonneg (p.2.2 - q.2.2)
  have hS : (q.1 - p.1) * (q.1 - p.1) = (p.1 - q.1) * (p.1 - q.1) := by grind
  exact vcc_abs_of_sq_lt hε (by rw [hS]; grind)

public theorem vkCad3d_contAt_y (p : Pt3) : VkCad3dContAt (fun q => q.2.1) p := by
  intro ε hε; refine ⟨ε, hε, fun q hq => ?_⟩
  unfold Ball distSq at hq
  have h1 := vcc_sq_nonneg (p.1 - q.1); have h2 := vcc_sq_nonneg (p.2.2 - q.2.2)
  have hS : (q.2.1 - p.2.1) * (q.2.1 - p.2.1) = (p.2.1 - q.2.1) * (p.2.1 - q.2.1) := by grind
  exact vcc_abs_of_sq_lt hε (by rw [hS]; grind)

public theorem vkCad3d_contAt_z (p : Pt3) : VkCad3dContAt (fun q => q.2.2) p := by
  intro ε hε; refine ⟨ε, hε, fun q hq => ?_⟩
  unfold Ball distSq at hq
  have h1 := vcc_sq_nonneg (p.1 - q.1); have h2 := vcc_sq_nonneg (p.2.1 - q.2.1)
  have hS : (q.2.2 - p.2.2) * (q.2.2 - p.2.2) = (p.2.2 - q.2.2) * (p.2.2 - q.2.2) := by grind
  exact vcc_abs_of_sq_lt hε (by rw [hS]; grind)

public theorem vkCad3d_contAt_add {f g : Pt3 → CReal} {p : Pt3}
    (hf : VkCad3dContAt f p) (hg : VkCad3dContAt g p) :
    VkCad3dContAt (fun q => f q + g q) p := by
  intro ε hε
  have h2 : (0 : CReal) < (2 : CReal) := (vcc_ofRat_lt_iff 0 2).mpr (by decide)
  have h2ne : (2 : CReal) ≠ 0 := h2.2.symm
  obtain ⟨r1, hr1, hF⟩ := hf (ε / (2 : CReal)) (vcc_div_pos hε h2)
  obtain ⟨r2, hr2, hG⟩ := hg (ε / (2 : CReal)) (vcc_div_pos hε h2)
  obtain ⟨r, hr, hr1', hr2'⟩ := vcc_min_pos hr1 hr2
  refine ⟨r, hr, fun q hq => ?_⟩
  have hA := hF q (vcc_ball_mono hr hr1' hq); have hB := hG q (vcc_ball_mono hr hr2' hq)
  have hS : ε / (2 : CReal) + ε / (2 : CReal) = ε := by rw [CReal.div_eq_mul_inv]; grind
  grind

public theorem vkCad3d_contAt_sub {f g : Pt3 → CReal} {p : Pt3}
    (hf : VkCad3dContAt f p) (hg : VkCad3dContAt g p) :
    VkCad3dContAt (fun q => f q - g q) p := by
  intro ε hε
  have h2 : (0 : CReal) < (2 : CReal) := (vcc_ofRat_lt_iff 0 2).mpr (by decide)
  have h2ne : (2 : CReal) ≠ 0 := h2.2.symm
  obtain ⟨r1, hr1, hF⟩ := hf (ε / (2 : CReal)) (vcc_div_pos hε h2)
  obtain ⟨r2, hr2, hG⟩ := hg (ε / (2 : CReal)) (vcc_div_pos hε h2)
  obtain ⟨r, hr, hr1', hr2'⟩ := vcc_min_pos hr1 hr2
  refine ⟨r, hr, fun q hq => ?_⟩
  have hA := hF q (vcc_ball_mono hr hr1' hq); have hB := hG q (vcc_ball_mono hr hr2' hq)
  have hS : ε / (2 : CReal) + ε / (2 : CReal) = ε := by rw [CReal.div_eq_mul_inv]; grind
  grind

public theorem vkCad3d_contAt_mul {f g : Pt3 → CReal} {p : Pt3}
    (hf : VkCad3dContAt f p) (hg : VkCad3dContAt g p) :
    VkCad3dContAt (fun q => f q * g q) p := by
  intro ε hε
  have h4 : (0 : CReal) < (4 : CReal) := (vcc_ofRat_lt_iff 0 4).mpr (by decide)
  have h4ne : (4 : CReal) ≠ 0 := h4.2.symm
  let mf := (1 : CReal) + f p * f p; let mg := (1 : CReal) + g p * g p
  have hmfPos : (0 : CReal) < mf := by have := vcc_sq_nonneg (f p); grind
  have hmgPos : (0 : CReal) < mg := by have := vcc_sq_nonneg (g p); grind
  have hmfGe : -mf ≤ f p ∧ f p ≤ mf := by
    have := vcc_sq_nonneg (f p - (1 : CReal)); have := vcc_sq_nonneg (f p + (1 : CReal)); grind
  have hmgGe : -mg ≤ g p ∧ g p ≤ mg := by
    have := vcc_sq_nonneg (g p - (1 : CReal)); have := vcc_sq_nonneg (g p + (1 : CReal)); grind
  let e4 := ε / (4 : CReal)
  have he4Pos : (0 : CReal) < e4 := vcc_div_pos hε h4
  obtain ⟨δ1, hδ1, hδ1a, hδ1b⟩ := vcc_min_pos vcc_zero_lt_one (vcc_div_pos he4Pos hmgPos)
  obtain ⟨δ2, hδ2, hδ2a, hδ2b⟩ := vcc_min_pos he4Pos (vcc_div_pos he4Pos hmfPos)
  obtain ⟨r1, hr1, hF⟩ := hf δ1 hδ1; obtain ⟨r2, hr2, hG⟩ := hg δ2 hδ2
  obtain ⟨r, hr, hr1', hr2'⟩ := vcc_min_pos hr1 hr2
  refine ⟨r, hr, fun q hq => ?_⟩
  have hA := hF q (vcc_ball_mono hr hr1' hq); have hB := hG q (vcc_ball_mono hr hr2' hq)
  have hMulB : ∀ x y A B : CReal, -A ≤ x → x ≤ A → -B ≤ y → y ≤ B →
      -(A * B) ≤ x * y ∧ x * y ≤ A * B := by
    intro x y A B hx1 hx2 hy1 hy2
    have := CReal.mul_le_mul_of_nonneg_left
      (by grind : (0 : CReal) ≤ B - y) (by grind : (0 : CReal) ≤ A - x)
    have := CReal.mul_le_mul_of_nonneg_left
      (by grind : (0 : CReal) ≤ B + y) (by grind : (0 : CReal) ≤ A + x)
    have := CReal.mul_le_mul_of_nonneg_left
      (by grind : (0 : CReal) ≤ B + y) (by grind : (0 : CReal) ≤ A - x)
    have := CReal.mul_le_mul_of_nonneg_left
      (by grind : (0 : CReal) ≤ B - y) (by grind : (0 : CReal) ≤ A + x)
    grind
  have hT1 := hMulB (f q - f p) (g q - g p) δ1 δ2 hA.1.1 hA.2.1 hB.1.1 hB.2.1
  have hT2 := hMulB (f q - f p) (g p) δ1 mg hA.1.1 hA.2.1 hmgGe.1 hmgGe.2
  have hT3 := hMulB (f p) (g q - g p) mf δ2 hmfGe.1 hmfGe.2 hB.1.1 hB.2.1
  have h1le : δ1 * δ2 ≤ e4 := by
    have := CReal.mul_le_mul_of_nonneg_right hδ1a hδ2.1; grind
  have h2le : δ1 * mg ≤ e4 := by
    have := CReal.mul_le_mul_of_nonneg_right hδ1b hmgPos.1
    rw [CReal.div_eq_mul_inv, CReal.mul_assoc, CReal.inv_mul_cancel hmgPos.2.symm,
      CReal.mul_one] at this; exact this
  have h3le : mf * δ2 ≤ e4 := by
    have := CReal.mul_le_mul_of_nonneg_left hδ2b hmfPos.1
    rw [CReal.div_eq_mul_inv, CReal.mul_comm e4, ← CReal.mul_assoc,
      CReal.mul_inv_cancel hmfPos.2.symm, CReal.one_mul] at this; exact this
  have h4eq : e4 + e4 + e4 + e4 = ε := by
    have h4mul : (4 : CReal) * e4 = ε := by
      dsimp only [e4]; rw [CReal.div_eq_mul_inv, CReal.mul_comm ε, ← CReal.mul_assoc,
        CReal.mul_inv_cancel h4ne, CReal.one_mul]
    have h4sum : (4 : CReal) * e4 = e4 + e4 + e4 + e4 := by
      have h4def : (4 : CReal) = (1 : CReal) + (1 : CReal) + (1 : CReal) + (1 : CReal) := by
        change vccI 4 = vccI 1 + vccI 1 + vccI 1 + vccI 1
        rw [← vccI_add, ← vccI_add, ← vccI_add]; rfl
      rw [h4def, CReal.add_mul, CReal.add_mul, CReal.add_mul, CReal.one_mul]
    rw [← h4sum, h4mul]
  have hNegLe : ∀ a b : CReal, a ≤ b → -b ≤ -a := fun a b h => by
    have h1 := CReal.add_le_add_right (-a + -b) h
    have hL : a + (-a + -b) = -b := by
      rw [← CReal.add_assoc, CReal.add_comm a (-a), CReal.neg_add_cancel,
        CReal.add_comm, CReal.add_zero]
    have hR : b + (-a + -b) = -a := by
      rw [CReal.add_comm (-a) (-b), ← CReal.add_assoc, CReal.add_comm b (-b), CReal.neg_add_cancel,
        CReal.add_comm, CReal.add_zero]
    rwa [hL, hR] at h1
  have hAddLe : ∀ a b c d : CReal, a ≤ b → c ≤ d → a + c ≤ b + d := fun a b c d h1 h2 =>
    CReal.le_trans (CReal.add_le_add_right c h1)
      (by rw [CReal.add_comm b c, CReal.add_comm b d]; exact CReal.add_le_add_right b h2)
  have hDiff : f q * g q - f p * g p =
      (f q - f p) * (g q - g p) + (f q - f p) * g p + f p * (g q - g p) := by
    rw [CReal.sub_mul, CReal.mul_sub, CReal.mul_sub, CReal.sub_mul]
    clear hT1 hT2 hT3 h1le h2le h3le hMulB hA hB hF hG hr1 hr2 hr1' hr2' hδ1a hδ1b hδ2a hδ2b
      hmfGe hmgGe hmfPos hmgPos h4 h4ne h4eq hNegLe hAddLe
    generalize f q * g q = a; generalize f q * g p = b; generalize f p * g q = c
    generalize f p * g p = d; grind
  rw [hDiff]
  have hS1L : -e4 ≤ (f q - f p) * (g q - g p) := CReal.le_trans (hNegLe _ _ h1le) hT1.1
  have hS1U : (f q - f p) * (g q - g p) ≤ e4 := CReal.le_trans hT1.2 h1le
  have hS2L : -e4 ≤ (f q - f p) * g p := CReal.le_trans (hNegLe _ _ h2le) hT2.1
  have hS2U : (f q - f p) * g p ≤ e4 := CReal.le_trans hT2.2 h2le
  have hS3L : -e4 ≤ f p * (g q - g p) := CReal.le_trans (hNegLe _ _ h3le) hT3.1
  have hS3U : f p * (g q - g p) ≤ e4 := CReal.le_trans hT3.2 h3le
  have hSumU : (f q - f p) * (g q - g p) + (f q - f p) * g p + f p * (g q - g p) ≤ e4 + e4 + e4 :=
    hAddLe _ _ _ _ (hAddLe _ _ _ _ hS1U hS2U) hS3U
  have hSumL : -e4 + -e4 + -e4 ≤
      (f q - f p) * (g q - g p) + (f q - f p) * g p + f p * (g q - g p) :=
    hAddLe _ _ _ _ (hAddLe _ _ _ _ hS1L hS2L) hS3L
  clear hT1 hT2 hT3 h1le h2le h3le hMulB hA hB hF hG hr1 hr2 hr1' hr2' hδ1a hδ1b hδ2a hδ2b
    hmfGe hmgGe hmfPos hmgPos h4 h4ne hS1L hS1U hS2L hS2U hS3L hS3U hNegLe hAddLe hDiff
  generalize (f q - f p) * (g q - g p) + (f q - f p) * g p + f p * (g q - g p) = S at hSumU hSumL ⊢
  grind

public theorem vkCad3d_contAt_pos_ball {f : Pt3 → CReal} {p : Pt3}
    (hf : VkCad3dContAt f p) (hPos : (0 : CReal) < f p) :
    ∃ r : CReal, (0 : CReal) < r ∧ ∀ q : Pt3, Ball p r q → (0 : CReal) < f q := by
  obtain ⟨r, hr, hB⟩ := hf (f p) hPos
  exact ⟨r, hr, fun q hq => by have := (hB q hq).1; grind⟩

public theorem vkCad3d_contAt_neg_ball {f : Pt3 → CReal} {p : Pt3}
    (hf : VkCad3dContAt f p) (hNeg : f p < (0 : CReal)) :
    ∃ r : CReal, (0 : CReal) < r ∧ ∀ q : Pt3, Ball p r q → f q < (0 : CReal) := by
  obtain ⟨r, hr, hB⟩ := hf (-f p) (by grind)
  exact ⟨r, hr, fun q hq => by have := (hB q hq).2; grind⟩

/-- Every analytic surface implicit function `vkabSurfEvalReal s` is continuous at every `p`. -/
public theorem vkCad3d_surf_cont_at (s : VkabSurfModel) (p : Pt3) :
    VkCad3dContAt (vkabSurfEvalReal s) p := by
  have hC := vkCad3d_contAt_const; have hA := @vkCad3d_contAt_add
  have hS := @vkCad3d_contAt_sub; have hM := @vkCad3d_contAt_mul
  have hdx : VkCad3dContAt (fun q => q.1 - vccI s.cx) p := hS (vkCad3d_contAt_x p) (hC _ p)
  have hdy : VkCad3dContAt (fun q => q.2.1 - vccI s.cy) p := hS (vkCad3d_contAt_y p) (hC _ p)
  have hdz : VkCad3dContAt (fun q => q.2.2 - vccI s.cz) p := hS (vkCad3d_contAt_z p) (hC _ p)
  have hlx : VkCad3dContAt (fun q => (q.1 - vccI s.cx) * vccI s.ux +
      (q.2.1 - vccI s.cy) * vccI s.uy + (q.2.2 - vccI s.cz) * vccI s.uz) p :=
    hA (hA (hM hdx (hC _ p)) (hM hdy (hC _ p))) (hM hdz (hC _ p))
  have hly : VkCad3dContAt (fun q => (q.1 - vccI s.cx) * vccI s.vx +
      (q.2.1 - vccI s.cy) * vccI s.vy + (q.2.2 - vccI s.cz) * vccI s.vz) p :=
    hA (hA (hM hdx (hC _ p)) (hM hdy (hC _ p))) (hM hdz (hC _ p))
  have hlz : VkCad3dContAt (fun q => (q.1 - vccI s.cx) * vccI s.wx +
      (q.2.1 - vccI s.cy) * vccI s.wy + (q.2.2 - vccI s.cz) * vccI s.wz) p :=
    hA (hA (hM hdx (hC _ p)) (hM hdy (hC _ p))) (hM hdz (hC _ p))
  have hrho2 := hA (hM hlx hlx) (hM hly hly)
  have hlz2 := hM hlz hlz
  have hEqOf : ∀ f : Pt3 → CReal, (∀ q, vkabSurfEvalReal s q = f q) →
      VkCad3dContAt f p → VkCad3dContAt (vkabSurfEvalReal s) p := by
    intro f hf hCf; have : vkabSurfEvalReal s = f := funext hf; rwa [this]
  let sr1 := vccI (s.frameScale : Int) * vccI s.r1
  let sr2 := vccI (s.frameScale : Int) * vccI s.r2
  by_cases h1 : s.kind = vkabSurfPlane
  · exact hEqOf _ (fun q => by
      unfold vkabSurfEvalReal; rw [ite_eq_left_iff.mpr fun h => absurd h1 h]) hlz
  · by_cases h2 : s.kind = vkabSurfCylinder
    · exact hEqOf _ (fun q => by
        unfold vkabSurfEvalReal
        rw [ite_eq_right_iff.mpr fun h => absurd h h1, ite_eq_left_iff.mpr fun h => absurd h2 h])
        (hS hrho2 (hC (sr1 * sr1) p))
    · by_cases h3 : s.kind = vkabSurfCone
      · exact hEqOf _ (fun q => by
          unfold vkabSurfEvalReal
          rw [ite_eq_right_iff.mpr fun h => absurd h h1,
            ite_eq_right_iff.mpr fun h => absurd h h2,
            ite_eq_left_iff.mpr fun h => absurd h3 h])
          (hS (hM (hC (vccI s.r2 * vccI s.r2) p) hrho2)
              (hM (hC (vccI s.r1 * vccI s.r1) p) hlz2))
      · by_cases h4 : s.kind = vkabSurfSphere
        · exact hEqOf _ (fun q => by
            unfold vkabSurfEvalReal
            rw [ite_eq_right_iff.mpr fun h => absurd h h1,
              ite_eq_right_iff.mpr fun h => absurd h h2,
              ite_eq_right_iff.mpr fun h => absurd h h3,
              ite_eq_left_iff.mpr fun h => absurd h4 h])
            (hS (hA hrho2 hlz2) (hC (sr1 * sr1) p))
        · have hq := hS (hA (hA hrho2 hlz2) (hC (sr1 * sr1) p)) (hC (sr2 * sr2) p)
          exact hEqOf _ (fun q => by
            unfold vkabSurfEvalReal
            rw [ite_eq_right_iff.mpr fun h => absurd h h1,
              ite_eq_right_iff.mpr fun h => absurd h h2,
              ite_eq_right_iff.mpr fun h => absurd h h3,
              ite_eq_right_iff.mpr fun h => absurd h h4])
            (hS (hM hq hq) (hM (hC (vccI 4 * (sr1 * sr1)) p) hrho2))

/-! ## 2. Exact 128-Bit & Scaled Rational (`1 ≤ q ≤ 4`) 5-Surface / CSG Soundness -/

public theorem vkCad3d_umul64_hi_exact (ua ub : Nat) (hua : ua < 2 ^ 64) (hub : ub < 2 ^ 64) :
    vkCad3dUmul64Hi ua ub = vkabUmul64Hi ua ub ∧
    let a0 := ua % 2 ^ 32; let a1 := ua / 2 ^ 32
    let b0 := ub % 2 ^ 32; let b1 := ub / 2 ^ 32
    let mid := (a0 * b0) / 2 ^ 32 + (a0 * b1) % 2 ^ 32 + (a1 * b0) % 2 ^ 32
    a1 * b1 + (a0 * b1) / 2 ^ 32 + (a1 * b0) / 2 ^ 32 + mid / 2 ^ 32 = vkCad3dUmul64Hi ua ub ∧
    a1 * b1 + (a0 * b1) / 2 ^ 32 + (a1 * b0) / 2 ^ 32 + mid / 2 ^ 32 < 2 ^ 64 := by
  have h := vkab_umul64_hi_exact ua ub hua hub
  exact ⟨rfl, h.1, h.2⟩

public theorem vkCad3d_mul128_hi_exact (a b : BitVec 64) :
    let uhi := BitVec.ofNat 64 (vkCad3dUmul64Hi a.toNat b.toNat)
    let h1 := if a.slt 0#64 then uhi - b else uhi
    let h2 := if b.slt 0#64 then h1 - a else h1
    h2 = BitVec.ofInt 64 (vkCad3dMul128Hi a.toInt b.toInt) ∧
    vkCad3dInI64 (vkCad3dMul128Hi a.toInt b.toInt) :=
  vkab_mul128_hi_exact a b

public theorem vkCad3d_cmp_mul128_exact (a b c d : BitVec 64) :
    let h1 := BitVec.ofInt 64 (vkCad3dMul128Hi a.toInt b.toInt)
    let h2 := BitVec.ofInt 64 (vkCad3dMul128Hi c.toInt d.toInt)
    let l1 := a * b; let l2 := c * d
    (if h1.slt h2 then (-1 : Int)
     else if h2.slt h1 then 1
     else if l1 < l2 then -1
     else if l2 < l1 then 1
     else 0) = vkCad3dCmpMul128 a.toInt b.toInt c.toInt d.toInt :=
  vkab_cmp_mul128_exact a b c d

/-- Exact overflow-free `i64` bounds for `brep_vkcad3d_eval_surf_sign_q` (`1 ≤ q ≤ 4`). -/
public theorem vkCad3d_surf_local_q_bounds {s : VkabSurfModel} {px py pz : Int} {q : Nat}
    (hs : VkabSurfValid s) (hq : 1 ≤ q ∧ q ≤ vkCad3dMaxQ)
    (hx : vkCad3dInScaledQ q px) (hy : vkCad3dInScaledQ q py) (hz : vkCad3dInScaledQ q pz) :
    let (lx, ly, lz) := vkCad3dSurfLocalQ s px py pz q
    let qsc : Int := (q : Int) * (s.frameScale : Int)
    let qsr1 := qsc * s.r1; let qsr2 := qsc * s.r2
    let rho2 := lx * lx + ly * ly; let lz2 := lz * lz
    (-(131072 : Int) ≤ px - (q : Int) * s.cx ∧ px - (q : Int) * s.cx ≤ 131072) ∧
    (-(131072 : Int) ≤ py - (q : Int) * s.cy ∧ py - (q : Int) * s.cy ≤ 131072) ∧
    (-(131072 : Int) ≤ pz - (q : Int) * s.cz ∧ pz - (q : Int) * s.cz ≤ 131072) ∧
    (-(402653184 : Int) ≤ lx ∧ lx ≤ 402653184) ∧
    (-(402653184 : Int) ≤ ly ∧ ly ≤ 402653184) ∧
    (-(402653184 : Int) ≤ lz ∧ lz ≤ 402653184) ∧
    (0 ≤ rho2 ∧ rho2 ≤ 324259173170675712) ∧
    (0 ≤ lz2 ∧ lz2 ≤ 162129586585337856) ∧
    vkCad3dInI64 (rho2 - qsr1 * qsr1) ∧
    vkCad3dInI64 (rho2 + lz2 - qsr1 * qsr1) ∧
    vkCad3dInI64 (rho2 + lz2 + qsr1 * qsr1 - qsr2 * qsr2) ∧
    vkCad3dInI64 (4 * (qsr1 * qsr1)) := by
  obtain ⟨_, _, hs1, hsM, hcx, hcy, hcz, hux, huy, huz, hvx, hvy, hvz, hwx, hwy, hwz,
    hr1, hr2, _⟩ := hs
  unfold vkCad3dMaxQ at hq
  unfold vkCad3dInScaledQ vkCad3dCoordBound at hx hy hz
  unfold vkabInCoord vkabCoordBound at hcx hcy hcz hr1 hr2
  unfold vkabInFrame vkabFrameScaleMaxI at hux huy huz hvx hvy hvz hwx hwy hwz
  have hmul : ∀ a b M N : Int, -M ≤ a → a ≤ M → -N ≤ b → b ≤ N →
      -(M * N) ≤ a * b ∧ a * b ≤ M * N := fun a b M N ha1 ha2 hb1 hb2 => by
    have := Int.mul_nonneg (by omega : 0 ≤ M - a) (by omega : 0 ≤ N - b)
    have := Int.mul_nonneg (by omega : 0 ≤ M + a) (by omega : 0 ≤ N + b)
    have := Int.mul_nonneg (by omega : 0 ≤ M - a) (by omega : 0 ≤ N + b)
    have := Int.mul_nonneg (by omega : 0 ≤ M + a) (by omega : 0 ≤ N - b)
    grind
  have hqcx := hmul (q : Int) s.cx 4 16384 (by omega) (by omega) hcx.1 hcx.2
  have hqcy := hmul (q : Int) s.cy 4 16384 (by omega) (by omega) hcy.1 hcy.2
  have hqcz := hmul (q : Int) s.cz 4 16384 (by omega) (by omega) hcz.1 hcz.2
  have hadd3 : ∀ a b c M : Int, -M ≤ a ∧ a ≤ M → -M ≤ b ∧ b ≤ M → -M ≤ c ∧ c ≤ M →
      -(3 * M) ≤ a + b + c ∧ a + b + c ≤ 3 * M := fun _ _ _ _ ha hb hc => by omega
  have hdx : -(131072 : Int) ≤ px - (q : Int) * s.cx ∧ px - (q : Int) * s.cx ≤ 131072 := by omega
  have hdy : -(131072 : Int) ≤ py - (q : Int) * s.cy ∧ py - (q : Int) * s.cy ≤ 131072 := by omega
  have hdz : -(131072 : Int) ≤ pz - (q : Int) * s.cz ∧ pz - (q : Int) * s.cz ≤ 131072 := by omega
  dsimp only [vkCad3dSurfLocalQ]
  have hlx : -(402653184 : Int) ≤
      (px - (q : Int) * s.cx) * s.ux + (py - (q : Int) * s.cy) * s.uy +
      (pz - (q : Int) * s.cz) * s.uz ∧
      (px - (q : Int) * s.cx) * s.ux + (py - (q : Int) * s.cy) * s.uy +
      (pz - (q : Int) * s.cz) * s.uz ≤ 402653184 :=
    hadd3 _ _ _ 134217728
      (hmul _ s.ux 131072 1024 hdx.1 hdx.2 hux.1 hux.2)
      (hmul _ s.uy 131072 1024 hdy.1 hdy.2 huy.1 huy.2)
      (hmul _ s.uz 131072 1024 hdz.1 hdz.2 huz.1 huz.2)
  have hly : -(402653184 : Int) ≤
      (px - (q : Int) * s.cx) * s.vx + (py - (q : Int) * s.cy) * s.vy +
      (pz - (q : Int) * s.cz) * s.vz ∧
      (px - (q : Int) * s.cx) * s.vx + (py - (q : Int) * s.cy) * s.vy +
      (pz - (q : Int) * s.cz) * s.vz ≤ 402653184 :=
    hadd3 _ _ _ 134217728
      (hmul _ s.vx 131072 1024 hdx.1 hdx.2 hvx.1 hvx.2)
      (hmul _ s.vy 131072 1024 hdy.1 hdy.2 hvy.1 hvy.2)
      (hmul _ s.vz 131072 1024 hdz.1 hdz.2 hvz.1 hvz.2)
  have hlz : -(402653184 : Int) ≤
      (px - (q : Int) * s.cx) * s.wx + (py - (q : Int) * s.cy) * s.wy +
      (pz - (q : Int) * s.cz) * s.wz ∧
      (px - (q : Int) * s.cx) * s.wx + (py - (q : Int) * s.cy) * s.wy +
      (pz - (q : Int) * s.cz) * s.wz ≤ 402653184 :=
    hadd3 _ _ _ 134217728
      (hmul _ s.wx 131072 1024 hdx.1 hdx.2 hwx.1 hwx.2)
      (hmul _ s.wy 131072 1024 hdy.1 hdy.2 hwy.1 hwy.2)
      (hmul _ s.wz 131072 1024 hdz.1 hdz.2 hwz.1 hwz.2)
  have hlx2 := hmul _ _ 402653184 402653184 hlx.1 hlx.2 hlx.1 hlx.2
  have hly2 := hmul _ _ 402653184 402653184 hly.1 hly.2 hly.1 hly.2
  have hlz2 := hmul _ _ 402653184 402653184 hlz.1 hlz.2 hlz.1 hlz.2
  have hqsc := hmul (q : Int) (s.frameScale : Int) 4 1024 (by omega) (by omega)
    (by omega) (by unfold vkabFrameScaleMax at hsM; omega)
  have hqsr1 := hmul _ s.r1 4096 16384 hqsc.1 hqsc.2 hr1.1 hr1.2
  have hqsr2 := hmul _ s.r2 4096 16384 hqsc.1 hqsc.2 hr2.1 hr2.2
  have hqsr1_2 := hmul _ _ 67108864 67108864 hqsr1.1 hqsr1.2 hqsr1.1 hqsr1.2
  have hqsr2_2 := hmul _ _ 67108864 67108864 hqsr2.1 hqsr2.2 hqsr2.1 hqsr2.2
  have hsqNN : ∀ z : Int, 0 ≤ z * z := fun z => by
    rcases Int.le_total 0 z with h | h
    · exact Int.mul_nonneg h h
    · have := Int.mul_nonneg (by omega : 0 ≤ -z) (by omega : 0 ≤ -z); grind
  have hnn1 := hsqNN ((px - (q : Int) * s.cx) * s.ux +
    (py - (q : Int) * s.cy) * s.uy + (pz - (q : Int) * s.cz) * s.uz)
  have hnn2 := hsqNN ((px - (q : Int) * s.cx) * s.vx +
    (py - (q : Int) * s.cy) * s.vy + (pz - (q : Int) * s.cz) * s.vz)
  have hnn3 := hsqNN ((px - (q : Int) * s.cx) * s.wx +
    (py - (q : Int) * s.cy) * s.wy + (pz - (q : Int) * s.cz) * s.wz)
  clear hsqNN hmul hadd3 hqcx hqcy hqcz hcx hcy hcz hux huy huz hvx hvy hvz hwx hwy hwz
    hr1 hr2 hs1 hsM hq hx hy hz hqsc hqsr1 hqsr2
  unfold vkCad3dInI64; refine ⟨hdx, hdy, hdz, hlx, hly, hlz, ⟨by omega, by omega⟩,
    ⟨hnn3, by omega⟩, ⟨by omega, by omega⟩, ⟨by omega, by omega⟩,
    ⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩

/-- Exact homogeneity bridge across all 5 analytic surfaces (Plane, Cyl, Cone, Sph, Tor). -/
public theorem vkCad3d_surf_eval_sign_q_exact_set3 {s : VkabSurfModel} {pt : VkCad3dRatPt3Model}
    (hq : 1 ≤ pt.q) :
    let vR := vkabSurfEvalReal s (vkCad3dRatPt3ToPt3 pt)
    let vI := vkCad3dSurfEvalRawQ s pt.xQ pt.yQ pt.zQ pt.q
    (vI < 0 ↔ vR < (0 : CReal)) ∧ (vI = 0 ↔ vR = (0 : CReal)) ∧ (0 < vI ↔ (0 : CReal) < vR) := by
  have hqPos : (0 : CReal) < vccI (pt.q : Int) := (vccI_lt_iff 0 (pt.q : Int)).mpr (by omega)
  have hqNe : vccI (pt.q : Int) ≠ (0 : CReal) := hqPos.2.symm
  have hq2Pos := vcc_mul_pos hqPos hqPos
  have hq4Pos := vcc_mul_pos hq2Pos hq2Pos
  have hScale : ∀ (k vR : CReal) (vI : Int), (0 : CReal) < k → vccI vI = k * vR →
      (vI < 0 ↔ vR < (0 : CReal)) ∧ (vI = 0 ↔ vR = (0 : CReal)) ∧ (0 < vI ↔ (0 : CReal) < vR) := by
    intro k vR vI hk heq
    have hlt : vI < 0 ↔ vR < (0 : CReal) := by
      rw [← vccI_lt_iff vI 0, heq]; constructor
      · intro h; apply Classical.byContradiction; intro hge
        have := CReal.mul_le_mul_of_nonneg_left (by grind : (0 : CReal) ≤ vR) hk.1
        rw [CReal.mul_zero] at this; exact (vcc_lt_iff.mp h).2 this
      · intro h; have := vcc_mul_lt_left h hk; rwa [CReal.mul_zero] at this
    have hgt : 0 < vI ↔ (0 : CReal) < vR := by
      rw [← vccI_lt_iff 0 vI, heq]; constructor
      · intro h; apply Classical.byContradiction; intro hle
        have := CReal.mul_le_mul_of_nonneg_left (by grind : vR ≤ (0 : CReal)) hk.1
        rw [CReal.mul_zero] at this; exact (vcc_lt_iff.mp h).2 this
      · intro h; have := vcc_mul_lt_left h hk; rwa [CReal.mul_zero] at this
    refine ⟨hlt, ⟨fun hz => ?_, fun hz => ?_⟩, hgt⟩
    · rw [hz] at heq; rcases CReal.mul_eq_zero_iff.mp heq.symm with hk0 | hv0
      · exact absurd hk0 hk.2.symm
      · exact hv0
    · rw [hz, CReal.mul_zero] at heq
      have h1 := (vccI_le_iff vI 0).mp (heq ▸ CReal.le_refl _)
      have h2 := (vccI_le_iff 0 vI).mp (heq.symm ▸ CReal.le_refl _)
      omega
  have hqMulDiv : ∀ a : Int,
      vccI (pt.q : Int) * (vccI a / vccI (pt.q : Int)) = vccI a := fun a => by
    rw [CReal.div_eq_mul_inv, CReal.mul_comm (vccI a), ← CReal.mul_assoc,
      CReal.mul_inv_cancel hqNe, CReal.one_mul]
  have hdx : vccI (pt.xQ - (pt.q : Int) * s.cx) =
      vccI (pt.q : Int) * (vccI pt.xQ / vccI (pt.q : Int) - vccI s.cx) := by
    rw [vccI_sub, vccI_mul, CReal.mul_sub, hqMulDiv]
  have hdy : vccI (pt.yQ - (pt.q : Int) * s.cy) =
      vccI (pt.q : Int) * (vccI pt.yQ / vccI (pt.q : Int) - vccI s.cy) := by
    rw [vccI_sub, vccI_mul, CReal.mul_sub, hqMulDiv]
  have hdz : vccI (pt.zQ - (pt.q : Int) * s.cz) =
      vccI (pt.q : Int) * (vccI pt.zQ / vccI (pt.q : Int) - vccI s.cz) := by
    rw [vccI_sub, vccI_mul, CReal.mul_sub, hqMulDiv]
  let lxR : CReal := (vccI pt.xQ / vccI (pt.q : Int) - vccI s.cx) * vccI s.ux +
      (vccI pt.yQ / vccI (pt.q : Int) - vccI s.cy) * vccI s.uy +
      (vccI pt.zQ / vccI (pt.q : Int) - vccI s.cz) * vccI s.uz
  let lyR : CReal := (vccI pt.xQ / vccI (pt.q : Int) - vccI s.cx) * vccI s.vx +
      (vccI pt.yQ / vccI (pt.q : Int) - vccI s.cy) * vccI s.vy +
      (vccI pt.zQ / vccI (pt.q : Int) - vccI s.cz) * vccI s.vz
  let lzR : CReal := (vccI pt.xQ / vccI (pt.q : Int) - vccI s.cx) * vccI s.wx +
      (vccI pt.yQ / vccI (pt.q : Int) - vccI s.cy) * vccI s.wy +
      (vccI pt.zQ / vccI (pt.q : Int) - vccI s.cz) * vccI s.wz
  have hLin : ∀ qC a b c u v w : CReal,
      (qC * a) * u + (qC * b) * v + (qC * c) * w = qC * (a * u + b * v + c * w) := by
    intros; simp only [CReal.mul_add, CReal.mul_assoc]
  have hlx : vccI (vkCad3dSurfLocalQ s pt.xQ pt.yQ pt.zQ pt.q).1 = vccI (pt.q : Int) * lxR := by
    unfold vkCad3dSurfLocalQ; dsimp only [lxR]; simp only [vccI_add, vccI_mul, hdx, hdy, hdz]
    exact hLin ..
  have hly : vccI (vkCad3dSurfLocalQ s pt.xQ pt.yQ pt.zQ pt.q).2.1 = vccI (pt.q : Int) * lyR := by
    unfold vkCad3dSurfLocalQ; dsimp only [lyR]; simp only [vccI_add, vccI_mul, hdx, hdy, hdz]
    exact hLin ..
  have hlz : vccI (vkCad3dSurfLocalQ s pt.xQ pt.yQ pt.zQ pt.q).2.2 = vccI (pt.q : Int) * lzR := by
    unfold vkCad3dSurfLocalQ; dsimp only [lzR]; simp only [vccI_add, vccI_mul, hdx, hdy, hdz]
    exact hLin ..
  have hMulSq : ∀ qC a : CReal, (qC * a) * (qC * a) = (qC * qC) * (a * a) := fun qC a => by
    calc (qC * a) * (qC * a) = qC * (a * (qC * a)) := CReal.mul_assoc ..
      _ = qC * ((a * qC) * a) := by rw [← CReal.mul_assoc a qC a]
      _ = qC * ((qC * a) * a) := by rw [CReal.mul_comm a qC]
      _ = qC * (qC * (a * a)) := by rw [CReal.mul_assoc qC a a]
      _ = (qC * qC) * (a * a) := (CReal.mul_assoc ..).symm
  have hMulSq3 : ∀ qC u v : CReal, (qC * u * v) * (qC * u * v) =
      (qC * qC) * ((u * v) * (u * v)) := fun qC u v => by
    rw [CReal.mul_assoc qC u v, hMulSq]
  dsimp only
  by_cases hPl : s.kind = vkabSurfPlane
  · have hR : vkabSurfEvalReal s (vkCad3dRatPt3ToPt3 pt) = lzR := by
      unfold vkabSurfEvalReal vkCad3dRatPt3ToPt3; dsimp only
      rw [ite_eq_left_iff.mpr fun h => absurd hPl h]
    have hI : vkCad3dSurfEvalRawQ s pt.xQ pt.yQ pt.zQ pt.q =
        (vkCad3dSurfLocalQ s pt.xQ pt.yQ pt.zQ pt.q).2.2 := by
      unfold vkCad3dSurfEvalRawQ; dsimp only; rw [ite_eq_left_iff.mpr fun h => absurd hPl h]
    rw [hR, hI]; exact hScale _ _ _ hqPos hlz
  · by_cases hCy : s.kind = vkabSurfCylinder
    · have hR : vkabSurfEvalReal s (vkCad3dRatPt3ToPt3 pt) =
          lxR * lxR + lyR * lyR -
          (vccI (s.frameScale : Int) * vccI s.r1) * (vccI (s.frameScale : Int) * vccI s.r1) := by
        unfold vkabSurfEvalReal vkCad3dRatPt3ToPt3; dsimp only
        rw [ite_eq_right_iff.mpr fun h => absurd h hPl, ite_eq_left_iff.mpr fun h => absurd hCy h]
      have hI : vkCad3dSurfEvalRawQ s pt.xQ pt.yQ pt.zQ pt.q =
          ((vkCad3dSurfLocalQ s pt.xQ pt.yQ pt.zQ pt.q).1 *
           (vkCad3dSurfLocalQ s pt.xQ pt.yQ pt.zQ pt.q).1 +
           (vkCad3dSurfLocalQ s pt.xQ pt.yQ pt.zQ pt.q).2.1 *
           (vkCad3dSurfLocalQ s pt.xQ pt.yQ pt.zQ pt.q).2.1) -
          ((pt.q : Int) * (s.frameScale : Int) * s.r1) *
          ((pt.q : Int) * (s.frameScale : Int) * s.r1) := by
        unfold vkCad3dSurfEvalRawQ; dsimp only
        rw [ite_eq_right_iff.mpr fun h => absurd h hPl, ite_eq_left_iff.mpr fun h => absurd hCy h]
      rw [hR, hI]; refine hScale _ _ _ hq2Pos ?_
      rw [vccI_sub, vccI_add, vccI_mul, vccI_mul, vccI_mul, vccI_mul, vccI_mul,
        hlx, hly, hMulSq, hMulSq, hMulSq3]
      generalize lxR * lxR = a2; generalize lyR * lyR = b2
      rw [CReal.mul_sub, CReal.mul_add]
    · by_cases hCo : s.kind = vkabSurfCone
      · have hR : vkabSurfEvalReal s (vkCad3dRatPt3ToPt3 pt) =
            (vccI s.r2 * vccI s.r2) * (lxR * lxR + lyR * lyR) -
            (vccI s.r1 * vccI s.r1) * (lzR * lzR) := by
          unfold vkabSurfEvalReal vkCad3dRatPt3ToPt3; dsimp only
          rw [ite_eq_right_iff.mpr fun h => absurd h hPl,
            ite_eq_right_iff.mpr fun h => absurd h hCy, ite_eq_left_iff.mpr fun h => absurd hCo h]
        have hI : vkCad3dSurfEvalRawQ s pt.xQ pt.yQ pt.zQ pt.q =
            (s.r2 * s.r2) * ((vkCad3dSurfLocalQ s pt.xQ pt.yQ pt.zQ pt.q).1 *
              (vkCad3dSurfLocalQ s pt.xQ pt.yQ pt.zQ pt.q).1 +
              (vkCad3dSurfLocalQ s pt.xQ pt.yQ pt.zQ pt.q).2.1 *
              (vkCad3dSurfLocalQ s pt.xQ pt.yQ pt.zQ pt.q).2.1) -
            (s.r1 * s.r1) * ((vkCad3dSurfLocalQ s pt.xQ pt.yQ pt.zQ pt.q).2.2 *
              (vkCad3dSurfLocalQ s pt.xQ pt.yQ pt.zQ pt.q).2.2) := by
          unfold vkCad3dSurfEvalRawQ; dsimp only
          rw [ite_eq_right_iff.mpr fun h => absurd h hPl,
            ite_eq_right_iff.mpr fun h => absurd h hCy, ite_eq_left_iff.mpr fun h => absurd hCo h]
        rw [hR, hI]; refine hScale _ _ _ hq2Pos ?_
        rw [vccI_sub, vccI_mul, vccI_mul, vccI_add, vccI_mul, vccI_mul, vccI_mul, vccI_mul,
          vccI_mul, hlx, hly, hlz, hMulSq, hMulSq, hMulSq]
        generalize vccI (pt.q : Int) * vccI (pt.q : Int) = q2
        generalize lxR * lxR = a2; generalize lyR * lyR = b2; generalize lzR * lzR = c2
        generalize vccI s.r1 * vccI s.r1 = r1; generalize vccI s.r2 * vccI s.r2 = r2; grind
      · by_cases hSp : s.kind = vkabSurfSphere
        · have hR : vkabSurfEvalReal s (vkCad3dRatPt3ToPt3 pt) =
              lxR * lxR + lyR * lyR + lzR * lzR -
              (vccI (s.frameScale : Int) * vccI s.r1) *
                (vccI (s.frameScale : Int) * vccI s.r1) := by
            unfold vkabSurfEvalReal vkCad3dRatPt3ToPt3; dsimp only
            rw [ite_eq_right_iff.mpr fun h => absurd h hPl,
              ite_eq_right_iff.mpr fun h => absurd h hCy,
              ite_eq_right_iff.mpr fun h => absurd h hCo,
              ite_eq_left_iff.mpr fun h => absurd hSp h]
          have hI : vkCad3dSurfEvalRawQ s pt.xQ pt.yQ pt.zQ pt.q =
              ((vkCad3dSurfLocalQ s pt.xQ pt.yQ pt.zQ pt.q).1 *
               (vkCad3dSurfLocalQ s pt.xQ pt.yQ pt.zQ pt.q).1 +
               (vkCad3dSurfLocalQ s pt.xQ pt.yQ pt.zQ pt.q).2.1 *
               (vkCad3dSurfLocalQ s pt.xQ pt.yQ pt.zQ pt.q).2.1 +
               (vkCad3dSurfLocalQ s pt.xQ pt.yQ pt.zQ pt.q).2.2 *
               (vkCad3dSurfLocalQ s pt.xQ pt.yQ pt.zQ pt.q).2.2) -
              ((pt.q : Int) * (s.frameScale : Int) * s.r1) *
              ((pt.q : Int) * (s.frameScale : Int) * s.r1) := by
            unfold vkCad3dSurfEvalRawQ; dsimp only
            rw [ite_eq_right_iff.mpr fun h => absurd h hPl,
              ite_eq_right_iff.mpr fun h => absurd h hCy,
              ite_eq_right_iff.mpr fun h => absurd h hCo,
              ite_eq_left_iff.mpr fun h => absurd hSp h]
          rw [hR, hI]; refine hScale _ _ _ hq2Pos ?_
          rw [vccI_sub, vccI_add, vccI_add, vccI_mul, vccI_mul, vccI_mul, vccI_mul, vccI_mul,
            vccI_mul, hlx, hly, hlz, hMulSq, hMulSq, hMulSq, hMulSq3]
          generalize lxR * lxR = a2; generalize lyR * lyR = b2; generalize lzR * lzR = c2
          rw [CReal.mul_sub, CReal.mul_add, CReal.mul_add]
        · let sr1 := vccI (s.frameScale : Int) * vccI s.r1
          let sr2 := vccI (s.frameScale : Int) * vccI s.r2
          let rhoR := lxR * lxR + lyR * lyR
          let qR := rhoR + lzR * lzR + sr1 * sr1 - sr2 * sr2
          have hR : vkabSurfEvalReal s (vkCad3dRatPt3ToPt3 pt) =
              qR * qR - (vccI 4 * (sr1 * sr1)) * rhoR := by
            unfold vkabSurfEvalReal vkCad3dRatPt3ToPt3; dsimp only
            rw [ite_eq_right_iff.mpr fun h => absurd h hPl,
              ite_eq_right_iff.mpr fun h => absurd h hCy,
              ite_eq_right_iff.mpr fun h => absurd h hCo,
              ite_eq_right_iff.mpr fun h => absurd h hSp]
          have hI : vkCad3dSurfEvalRawQ s pt.xQ pt.yQ pt.zQ pt.q =
              let (lx, ly, lz) := vkCad3dSurfLocalQ s pt.xQ pt.yQ pt.zQ pt.q
              let qsr1 := (pt.q : Int) * (s.frameScale : Int) * s.r1
              let qsr2 := (pt.q : Int) * (s.frameScale : Int) * s.r2
              let qv := (lx * lx + ly * ly) + lz * lz + qsr1 * qsr1 - qsr2 * qsr2
              qv * qv - (4 * (qsr1 * qsr1)) * (lx * lx + ly * ly) := by
            unfold vkCad3dSurfEvalRawQ; dsimp only
            rw [ite_eq_right_iff.mpr fun h => absurd h hPl,
              ite_eq_right_iff.mpr fun h => absurd h hCy,
              ite_eq_right_iff.mpr fun h => absurd h hCo,
              ite_eq_right_iff.mpr fun h => absurd h hSp]
          rw [hR, hI]; refine hScale _ _ _ hq4Pos ?_
          dsimp only [qR, rhoR, sr1, sr2]
          generalize (vkCad3dSurfLocalQ s pt.xQ pt.yQ pt.zQ pt.q).1 = lx at hlx ⊢
          generalize (vkCad3dSurfLocalQ s pt.xQ pt.yQ pt.zQ pt.q).2.1 = ly at hly ⊢
          generalize (vkCad3dSurfLocalQ s pt.xQ pt.yQ pt.zQ pt.q).2.2 = lz at hlz ⊢
          generalize lxR = a at hlx ⊢; generalize lyR = b at hly ⊢; generalize lzR = c at hlz ⊢
          have h1 : vccI (lx * lx + ly * ly) =
              (vccI (pt.q : Int) * vccI (pt.q : Int)) * (a * a + b * b) := by
            rw [vccI_add, vccI_mul, vccI_mul, hlx, hly, hMulSq, hMulSq, CReal.mul_add]
          have h2 : vccI (lz * lz) = (vccI (pt.q : Int) * vccI (pt.q : Int)) * (c * c) := by
            rw [vccI_mul, hlz, hMulSq]
          have h3 : vccI (((pt.q : Int) * (s.frameScale : Int) * s.r1) *
              ((pt.q : Int) * (s.frameScale : Int) * s.r1)) =
              (vccI (pt.q : Int) * vccI (pt.q : Int)) *
              ((vccI (s.frameScale : Int) * vccI s.r1) *
                (vccI (s.frameScale : Int) * vccI s.r1)) := by
            rw [vccI_mul, vccI_mul, vccI_mul, hMulSq3]
          have h4 : vccI (((pt.q : Int) * (s.frameScale : Int) * s.r2) *
              ((pt.q : Int) * (s.frameScale : Int) * s.r2)) =
              (vccI (pt.q : Int) * vccI (pt.q : Int)) *
              ((vccI (s.frameScale : Int) * vccI s.r2) *
                (vccI (s.frameScale : Int) * vccI s.r2)) := by
            rw [vccI_mul, vccI_mul, vccI_mul, hMulSq3]
          rw [vccI_sub, vccI_mul, vccI_mul, vccI_mul, vccI_sub, vccI_add, vccI_add,
            h1, h2, h3, h4]
          generalize vccI (pt.q : Int) * vccI (pt.q : Int) = q2
          generalize a * a + b * b = rho; generalize c * c = z2
          generalize (vccI (s.frameScale : Int) * vccI s.r1) *
            (vccI (s.frameScale : Int) * vccI s.r1) = U1
          generalize (vccI (s.frameScale : Int) * vccI s.r2) *
            (vccI (s.frameScale : Int) * vccI s.r2) = U2
          generalize vccI 4 = f4
          have hQ : q2 * rho + q2 * z2 + q2 * U1 - q2 * U2 = q2 * (rho + z2 + U1 - U2) := by
            simp only [CReal.mul_add, CReal.mul_sub]
          rw [hQ]; generalize rho + z2 + U1 - U2 = Q
          have hT1 : (q2 * Q) * (q2 * Q) = (q2 * q2) * (Q * Q) := hMulSq q2 Q
          have hT2 : f4 * (q2 * U1) * (q2 * rho) = (q2 * q2) * (f4 * U1 * rho) := by
            clear h1 h2 h3 h4 hQ hR hI hlx hly hlz hdx hdy hdz hqMulDiv hScale hLin hMulSq hMulSq3
            grind
          rw [hT1, hT2, ← CReal.mul_sub]

private theorem vcc_le_of_not_lt {a b : CReal} (h : ¬ a < b) : b ≤ a := by
  rcases CReal.le_total b a with hba | hab
  · exact hba
  · by_cases heq : a = b
    · rw [heq]; exact CReal.le_refl _
    · exact absurd ⟨hab, heq⟩ h

private theorem vcc_sub_neg_iff {a b : CReal} : a - b < (0 : CReal) ↔ a < b := by
  constructor
  · intro h
    refine ⟨?_, fun heq => by rw [heq, CReal.sub_self] at h; exact h.2 rfl⟩
    have h1 := CReal.add_le_add_right b h.1
    rw [CReal.sub_eq_add_neg, CReal.add_assoc, CReal.neg_add_cancel, CReal.add_zero,
      CReal.add_comm (0 : CReal) b, CReal.add_zero] at h1
    exact h1
  · intro h
    refine ⟨?_, fun heq => h.2 (CReal.sub_eq_zero_iff.mp heq)⟩
    have h1 := CReal.add_le_add_right (-b) h.1
    rw [← CReal.sub_eq_add_neg, CReal.add_comm b (-b), CReal.neg_add_cancel] at h1
    exact h1

private theorem vcc_sub_pos_iff {a b : CReal} : (0 : CReal) < a - b ↔ b < a := by
  constructor
  · intro h
    refine ⟨?_, fun heq => by rw [heq, CReal.sub_self] at h; exact h.2 rfl⟩
    have h1 := CReal.add_le_add_right b h.1
    rw [CReal.add_comm (0 : CReal) b, CReal.add_zero, CReal.sub_eq_add_neg, CReal.add_assoc,
      CReal.neg_add_cancel, CReal.add_zero] at h1
    exact h1
  · intro h
    refine ⟨?_, fun heq => h.2 (CReal.sub_eq_zero_iff.mp heq.symm).symm⟩
    have h1 := CReal.add_le_add_right (-b) h.1
    rw [CReal.add_comm b (-b), CReal.neg_add_cancel, ← CReal.sub_eq_add_neg] at h1
    exact h1

/-- Exact bottom-up CSG DAG sign soundness with open-ball `Interior` & `vkabSolidSet3` bridge:
whenever `vkCad3dClassifyCsgQ sol pt < 0`, `pt` lies strictly in `Interior rawSet` (and hence in
`vkabSolidSet3 sol`); whenever `0 < vkCad3dClassifyCsgQ sol pt`, `pt` lies strictly in
`Interior (¬ rawSet)` (and hence NOT in `vkabSolidSet3 sol`)! -/
public theorem vkCad3d_classify_csg_q_sound {sol : VkabSolidDescModel} {pt : VkCad3dRatPt3Model}
    (hSol : VkCad3dSolidDescValid sol) (hPt : vkCad3dRatPt3Valid pt) :
    let sgn := vkCad3dClassifyCsgQ sol pt
    let pR := vkCad3dRatPt3ToPt3 pt
    (sgn = -1 ∨ sgn = 0 ∨ sgn = 1) ∧
    (sgn < 0 → vkabSolidSet3 sol pR) ∧ (0 < sgn → ¬ vkabSolidSet3 sol pR) := by
  have hInterAnd : ∀ S1 S2 : Set3, ∀ p, Interior S1 p → Interior S2 p →
      Interior (fun q => S1 q ∧ S2 q) p := by
    intro S1 S2 p ⟨r1, hr1, h1⟩ ⟨r2, hr2, h2⟩
    obtain ⟨r, hr, hle1, hle2⟩ := vcc_min_pos hr1 hr2
    exact ⟨r, hr, fun q hq => ⟨h1 q (vcc_ball_mono hr hle1 hq), h2 q (vcc_ball_mono hr hle2 hq)⟩⟩
  have hInterMono : ∀ S1 S2 : Set3, (∀ q, S1 q → S2 q) → ∀ p, Interior S1 p → Interior S2 p := by
    intro S1 S2 hSub p ⟨r, hr, h⟩; exact ⟨r, hr, fun q hq => hSub q (h q hq)⟩
  have hStep : ∀ (nds : List VkabCsgNodeModel) (accI : List Int) (accS : List Set3),
      accI.length = accS.length →
      (∀ k, k < accI.length →
        let v := accI.getD k 1; let S := accS.getD k (fun _ => False)
        (v = -1 ∨ v = 0 ∨ v = 1) ∧
        (v < 0 → Interior S (vkCad3dRatPt3ToPt3 pt)) ∧
        (0 < v → Interior (fun q => ¬ S q) (vkCad3dRatPt3ToPt3 pt))) →
      (∀ j (hj : j < nds.length),
        VkCad3dCsgNodeValid sol.surfs.length (accI.length + j) (nds[j]'hj)) →
      let outI := vkCad3dEvalCsgAuxQ sol.surfs pt nds accI
      let outS := vkabSolidRawSet3Aux sol.surfs nds accS
      outI.length = accI.length + nds.length ∧ outS.length = accS.length + nds.length ∧
      ∀ k, k < outI.length →
        let v := outI.getD k 1; let S := outS.getD k (fun _ => False)
        (v = -1 ∨ v = 0 ∨ v = 1) ∧
        (v < 0 → Interior S (vkCad3dRatPt3ToPt3 pt)) ∧
        (0 < v → Interior (fun q => ¬ S q) (vkCad3dRatPt3ToPt3 pt)) := by
    intro nds; induction nds with
    | nil =>
      intro accI accS _ hInv _
      exact ⟨by simp [vkCad3dEvalCsgAuxQ], by simp [vkabSolidRawSet3Aux], hInv⟩
    | cons nd rest ih =>
      intro accI accS hLen hInv hVal
      have hNd := hVal 0 (Nat.zero_lt_succ _)
      simp only [Nat.add_zero, List.getElem_cons_zero] at hNd
      let curS : Set3 :=
        if nd.op = vkabCsgLeaf then
          let s := sol.surfs.getD nd.leftIdx default
          let base := vkabSurfHalfSet3 s nd.rightIdx
          if nd.hasSlab = 0 then base
          else fun p =>
            let ofI (v : Int) : CReal := CReal.ofRat (v : Rat)
            let lz := (p.1 - ofI s.cx) * ofI s.wx + (p.2.1 - ofI s.cy) * ofI s.wy +
              (p.2.2 - ofI s.cz) * ofI s.wz
            base p ∧ ofI nd.zLo ≤ lz ∧ lz ≤ ofI nd.zHi
        else if nd.op = vkabCsgUnion then
          fun p => (accS.getD nd.leftIdx (fun _ => False)) p ∨
                   (accS.getD nd.rightIdx (fun _ => False)) p
        else if nd.op = vkabCsgInter then
          fun p => (accS.getD nd.leftIdx (fun _ => False)) p ∧
                   (accS.getD nd.rightIdx (fun _ => False)) p
        else if nd.op = vkabCsgDiff then
          fun p => (accS.getD nd.leftIdx (fun _ => False)) p ∧
                   ¬ (accS.getD nd.rightIdx (fun _ => False)) p
        else fun p => ¬ (accS.getD nd.leftIdx (fun _ => False)) p
      have hNew :
          let v := vkCad3dEvalCsgNodeStepQ sol.surfs pt accI nd
          (v = -1 ∨ v = 0 ∨ v = 1) ∧
          (v < 0 → Interior curS (vkCad3dRatPt3ToPt3 pt)) ∧
          (0 < v → Interior (fun q => ¬ curS q) (vkCad3dRatPt3ToPt3 pt)) := by
        dsimp only [vkCad3dEvalCsgNodeStepQ, curS]
        unfold VkCad3dCsgNodeValid at hNd
        by_cases hLf : nd.op = vkabCsgLeaf
        · simp only [hLf, ↓reduceIte] at hNd ⊢
          let s := sol.surfs.getD nd.leftIdx default
          have hEx := vkCad3d_surf_eval_sign_q_exact_set3 (s := s) (pt := pt) hPt.1
          have hContS := vkCad3d_surf_cont_at s (vkCad3dRatPt3ToPt3 pt)
          have hBase : let b := vkCad3dSurfEvalSignQ s pt.xQ pt.yQ pt.zQ pt.q nd.rightIdx
              (b = -1 ∨ b = 0 ∨ b = 1) ∧
              (b < 0 → Interior (vkabSurfHalfSet3 s nd.rightIdx) (vkCad3dRatPt3ToPt3 pt)) ∧
              (0 < b → Interior (fun q => ¬ vkabSurfHalfSet3 s nd.rightIdx q)
                (vkCad3dRatPt3ToPt3 pt)) := by
            unfold vkCad3dSurfEvalSignQ vkCad3dIntSign vkabSurfHalfSet3; dsimp only
            by_cases hIn : nd.rightIdx = 0
            · simp only [hIn, ↓reduceIte]
              by_cases hNeg : vkCad3dSurfEvalRawQ s pt.xQ pt.yQ pt.zQ pt.q < 0
              · simp only [hNeg, ↓reduceIte]
                obtain ⟨r, hr, hB⟩ := vkCad3d_contAt_neg_ball hContS (hEx.1.mp hNeg)
                exact ⟨Or.inl trivial, fun _ => ⟨r, hr, fun q hq => (hB q hq).1⟩, fun h => by omega⟩
              · by_cases hPos : 0 < vkCad3dSurfEvalRawQ s pt.xQ pt.yQ pt.zQ pt.q
                · simp only [hNeg, hPos, ↓reduceIte]
                  obtain ⟨r, hr, hB⟩ := vkCad3d_contAt_pos_ball hContS (hEx.2.2.mp hPos)
                  exact ⟨Or.inr (Or.inr trivial), fun h => by omega,
                    fun _ => ⟨r, hr, fun q hq hle => (vcc_lt_iff.mp (hB q hq)).2 hle⟩⟩
                · simp only [hNeg, hPos, ↓reduceIte]
                  exact ⟨Or.inr (Or.inl trivial), fun h => by omega, fun h => by omega⟩
            · simp only [hIn, ↓reduceIte]
              by_cases hNeg : vkCad3dSurfEvalRawQ s pt.xQ pt.yQ pt.zQ pt.q < 0
              · simp only [hNeg, ↓reduceIte]
                obtain ⟨r, hr, hB⟩ := vkCad3d_contAt_neg_ball hContS (hEx.1.mp hNeg)
                exact ⟨Or.inr (Or.inr rfl), fun h => by omega,
                  fun _ => ⟨r, hr, fun q hq hle => (vcc_lt_iff.mp (hB q hq)).2 hle⟩⟩
              · by_cases hPos : 0 < vkCad3dSurfEvalRawQ s pt.xQ pt.yQ pt.zQ pt.q
                · simp only [hNeg, hPos, ↓reduceIte]
                  obtain ⟨r, hr, hB⟩ := vkCad3d_contAt_pos_ball hContS (hEx.2.2.mp hPos)
                  exact ⟨Or.inl trivial, fun _ => ⟨r, hr, fun q hq => (hB q hq).1⟩,
                    fun h => by omega⟩
                · simp only [hNeg, hPos, ↓reduceIte]
                  exact ⟨Or.inr (Or.inl rfl), fun h => by omega, fun h => by omega⟩
          by_cases hSl : nd.hasSlab = 0
          · simp only [hSl, ↓reduceIte]; exact hBase
          · simp only [hSl, ↓reduceIte]
            let lzFn : Pt3 → CReal := fun p =>
              (p.1 - vccI s.cx) * vccI s.wx + (p.2.1 - vccI s.cy) * vccI s.wy +
              (p.2.2 - vccI s.cz) * vccI s.wz
            have hContLz : VkCad3dContAt lzFn (vkCad3dRatPt3ToPt3 pt) :=
              vkCad3d_contAt_add
                (vkCad3d_contAt_add
                  (vkCad3d_contAt_mul (vkCad3d_contAt_sub (vkCad3d_contAt_x _)
                    (vkCad3d_contAt_const _ _)) (vkCad3d_contAt_const _ _))
                  (vkCad3d_contAt_mul (vkCad3d_contAt_sub (vkCad3d_contAt_y _)
                    (vkCad3d_contAt_const _ _)) (vkCad3d_contAt_const _ _)))
                (vkCad3d_contAt_mul (vkCad3d_contAt_sub (vkCad3d_contAt_z _)
                  (vkCad3d_contAt_const _ _)) (vkCad3d_contAt_const _ _))
            have hq1 : 1 ≤ pt.q := hPt.1
            have hqPos : (0 : CReal) < vccI (pt.q : Int) :=
              (vccI_lt_iff 0 (pt.q : Int)).mpr (by omega)
            have hqNe : vccI (pt.q : Int) ≠ 0 := hqPos.2.symm
            have hlzEq : vccI (vkCad3dSurfLocalQ s pt.xQ pt.yQ pt.zQ pt.q).2.2 =
                vccI (pt.q : Int) * lzFn (vkCad3dRatPt3ToPt3 pt) := by
              have hqMD : ∀ a : Int, vccI (pt.q : Int) * (vccI a / vccI (pt.q : Int)) = vccI a :=
                fun a => by rw [CReal.div_eq_mul_inv, CReal.mul_comm (vccI a), ← CReal.mul_assoc,
                  CReal.mul_inv_cancel hqNe, CReal.one_mul]
              dsimp only [vkCad3dSurfLocalQ, vkCad3dRatPt3ToPt3, lzFn]
              simp only [vccI_add, vccI_sub, vccI_mul, CReal.mul_add, CReal.mul_sub,
                ← CReal.mul_assoc, hqMD]
            have hSlab :
                let lzI := (vkCad3dSurfLocalQ s pt.xQ pt.yQ pt.zQ pt.q).2.2
                let qzlo := (pt.q : Int) * nd.zLo; let qzhi := (pt.q : Int) * nd.zHi
                let ss : Int := if lzI < qzlo ∨ qzhi < lzI then 1
                  else if lzI = qzlo ∨ lzI = qzhi then 0 else -1
                (ss = -1 ∨ ss = 0 ∨ ss = 1) ∧
                (ss < 0 → Interior (fun q => vccI nd.zLo ≤ lzFn q ∧ lzFn q ≤ vccI nd.zHi)
                  (vkCad3dRatPt3ToPt3 pt)) ∧
                (0 < ss → Interior (fun q => ¬ (vccI nd.zLo ≤ lzFn q ∧ lzFn q ≤ vccI nd.zHi))
                  (vkCad3dRatPt3ToPt3 pt)) := by
              dsimp only
              split
              case isTrue hor =>
                refine ⟨Or.inr (Or.inr rfl), fun h => by omega, fun _ => ?_⟩
                rcases hor with hlt | hgt
                · have hltR : lzFn (vkCad3dRatPt3ToPt3 pt) < vccI nd.zLo := by
                    have h1 := (vccI_lt_iff _ _).mpr hlt; rw [hlzEq, vccI_mul] at h1
                    apply Classical.byContradiction; intro hge
                    exact (vcc_lt_iff.mp h1).2
                      (CReal.mul_le_mul_of_nonneg_left (vcc_le_of_not_lt hge) hqPos.1)
                  obtain ⟨r, hr, hB⟩ := vkCad3d_contAt_neg_ball
                    (vkCad3d_contAt_sub hContLz (vkCad3d_contAt_const _ _))
                    (vcc_sub_neg_iff.mpr hltR)
                  exact ⟨r, hr, fun q hq ⟨h1, _⟩ =>
                    (vcc_lt_iff.mp (vcc_sub_neg_iff.mp (hB q hq))).2 h1⟩
                · have hgtR : vccI nd.zHi < lzFn (vkCad3dRatPt3ToPt3 pt) := by
                    have h1 := (vccI_lt_iff _ _).mpr hgt; rw [hlzEq, vccI_mul] at h1
                    apply Classical.byContradiction; intro hle
                    exact (vcc_lt_iff.mp h1).2
                      (CReal.mul_le_mul_of_nonneg_left (vcc_le_of_not_lt hle) hqPos.1)
                  obtain ⟨r, hr, hB⟩ := vkCad3d_contAt_pos_ball
                    (vkCad3d_contAt_sub hContLz (vkCad3d_contAt_const _ _))
                    (vcc_sub_pos_iff.mpr hgtR)
                  exact ⟨r, hr, fun q hq ⟨_, h2⟩ =>
                    (vcc_lt_iff.mp (vcc_sub_pos_iff.mp (hB q hq))).2 h2⟩
              case isFalse h1 =>
                split
                case isTrue _ => exact ⟨Or.inr (Or.inl rfl), fun h => by omega, fun h => by omega⟩
                case isFalse h2 =>
                  refine ⟨Or.inl rfl, fun _ => ?_, fun h => by omega⟩
                  have hLoR : vccI nd.zLo < lzFn (vkCad3dRatPt3ToPt3 pt) := by
                    have hlt := (vccI_lt_iff _ _).mpr (by omega :
                      (pt.q : Int) * nd.zLo < (vkCad3dSurfLocalQ s pt.xQ pt.yQ pt.zQ pt.q).2.2)
                    rw [hlzEq, vccI_mul] at hlt; apply Classical.byContradiction; intro hle
                    exact (vcc_lt_iff.mp hlt).2
                      (CReal.mul_le_mul_of_nonneg_left (vcc_le_of_not_lt hle) hqPos.1)
                  have hHiR : lzFn (vkCad3dRatPt3ToPt3 pt) < vccI nd.zHi := by
                    have hlt := (vccI_lt_iff _ _).mpr (by omega :
                      (vkCad3dSurfLocalQ s pt.xQ pt.yQ pt.zQ pt.q).2.2 < (pt.q : Int) * nd.zHi)
                    rw [hlzEq, vccI_mul] at hlt; apply Classical.byContradiction; intro hge
                    exact (vcc_lt_iff.mp hlt).2
                      (CReal.mul_le_mul_of_nonneg_left (vcc_le_of_not_lt hge) hqPos.1)
                  obtain ⟨r1, hr1, hB1⟩ := vkCad3d_contAt_pos_ball
                    (vkCad3d_contAt_sub hContLz (vkCad3d_contAt_const _ _))
                    (vcc_sub_pos_iff.mpr hLoR)
                  obtain ⟨r2, hr2, hB2⟩ := vkCad3d_contAt_neg_ball
                    (vkCad3d_contAt_sub hContLz (vkCad3d_contAt_const _ _))
                    (vcc_sub_neg_iff.mpr hHiR)
                  obtain ⟨r, hr, hr1', hr2'⟩ := vcc_min_pos hr1 hr2
                  exact ⟨r, hr, fun q hq =>
                    ⟨(vcc_sub_pos_iff.mp (hB1 q (vcc_ball_mono hr hr1' hq))).1,
                     (vcc_sub_neg_iff.mp (hB2 q (vcc_ball_mono hr hr2' hq))).1⟩⟩
            dsimp only at hBase hSlab ⊢
            let baseI := vkCad3dSurfEvalSignQ s pt.xQ pt.yQ pt.zQ pt.q nd.rightIdx
            let slabI : Int :=
              if (vkCad3dSurfLocalQ s pt.xQ pt.yQ pt.zQ pt.q).2.2 < (pt.q : Int) * nd.zLo ∨
                 (pt.q : Int) * nd.zHi < (vkCad3dSurfLocalQ s pt.xQ pt.yQ pt.zQ pt.q).2.2 then 1
              else if (vkCad3dSurfLocalQ s pt.xQ pt.yQ pt.zQ pt.q).2.2 = (pt.q : Int) * nd.zLo ∨
                  (vkCad3dSurfLocalQ s pt.xQ pt.yQ pt.zQ pt.q).2.2 = (pt.q : Int) * nd.zHi then 0
              else -1
            change (let v := if baseI < slabI then slabI else baseI; (v = -1 ∨ v = 0 ∨ v = 1) ∧
              (v < 0 → Interior (fun q => vkabSurfHalfSet3 s nd.rightIdx q ∧
                vccI nd.zLo ≤ lzFn q ∧ lzFn q ≤ vccI nd.zHi) (vkCad3dRatPt3ToPt3 pt)) ∧
              (0 < v → Interior (fun q => ¬ (vkabSurfHalfSet3 s nd.rightIdx q ∧
                vccI nd.zLo ≤ lzFn q ∧ lzFn q ≤ vccI nd.zHi)) (vkCad3dRatPt3ToPt3 pt)))
            by_cases hBS : baseI < slabI
            · rw [ite_eq_left_iff.mpr fun h => absurd hBS h]
              exact ⟨hSlab.1, fun h => hInterAnd _ _ _ (hBase.2.1 (by omega)) (hSlab.2.1 h),
                fun h => hInterMono _ _ (fun _ hN ⟨_, h2⟩ => hN h2) _ (hSlab.2.2 h)⟩
            · rw [ite_eq_right_iff.mpr fun h => absurd h hBS]
              exact ⟨hBase.1, fun h => hInterAnd _ _ _ (hBase.2.1 h) (hSlab.2.1 (by omega)),
                fun h => hInterMono _ _ (fun _ hN ⟨h1, _⟩ => hN h1) _ (hBase.2.2 h)⟩
        · by_cases hUn : nd.op = vkabCsgUnion
          · rw [ite_eq_right_iff.mpr fun h => absurd h hLf,
              ite_eq_left_iff.mpr fun h => absurd (Or.inl hUn) h] at hNd
            have hV : vkCad3dEvalCsgNodeStepQ sol.surfs pt accI nd =
                if accI.getD nd.rightIdx 1 < accI.getD nd.leftIdx 1 then
                  accI.getD nd.rightIdx 1 else accI.getD nd.leftIdx 1 := by
              unfold vkCad3dEvalCsgNodeStepQ
              rw [ite_eq_right_iff.mpr fun h => absurd h hLf,
                ite_eq_left_iff.mpr fun h => absurd hUn h]
            have hS : curS = fun p => (accS.getD nd.leftIdx (fun _ => False)) p ∨
                (accS.getD nd.rightIdx (fun _ => False)) p := by
              dsimp only [curS]
              rw [ite_eq_right_iff.mpr fun h => absurd h hLf,
                ite_eq_left_iff.mpr fun h => absurd hUn h]
            change (let v := vkCad3dEvalCsgNodeStepQ sol.surfs pt accI nd;
              (v = -1 ∨ v = 0 ∨ v = 1) ∧
              (v < 0 → Interior curS (vkCad3dRatPt3ToPt3 pt)) ∧
              (0 < v → Interior (fun q => ¬ curS q) (vkCad3dRatPt3ToPt3 pt)))
            rw [hV, hS]; dsimp only
            have hL := hInv nd.leftIdx hNd.1; have hR := hInv nd.rightIdx hNd.2
            split
            · exact ⟨hR.1, fun h => hInterMono _ _ (fun _ => Or.inr) _ (hR.2.1 h),
                fun h => hInterMono _ _ (fun _ ⟨h1, h2⟩ hor => hor.elim h1 h2) _
                  (hInterAnd _ _ _ (hL.2.2 (by omega)) (hR.2.2 h))⟩
            · exact ⟨hL.1, fun h => hInterMono _ _ (fun _ => Or.inl) _ (hL.2.1 h),
                fun h => hInterMono _ _ (fun _ ⟨h1, h2⟩ hor => hor.elim h1 h2) _
                  (hInterAnd _ _ _ (hL.2.2 h) (hR.2.2 (by omega)))⟩
          · by_cases hIn : nd.op = vkabCsgInter
            · rw [ite_eq_right_iff.mpr fun h => absurd h hLf,
                ite_eq_left_iff.mpr fun h => absurd (Or.inr (Or.inl hIn)) h] at hNd
              have hV : vkCad3dEvalCsgNodeStepQ sol.surfs pt accI nd =
                  if accI.getD nd.leftIdx 1 < accI.getD nd.rightIdx 1 then
                    accI.getD nd.rightIdx 1 else accI.getD nd.leftIdx 1 := by
                unfold vkCad3dEvalCsgNodeStepQ
                rw [ite_eq_right_iff.mpr fun h => absurd h hLf,
                  ite_eq_right_iff.mpr fun h => absurd h hUn,
                  ite_eq_left_iff.mpr fun h => absurd hIn h]
              have hS : curS = fun p => (accS.getD nd.leftIdx (fun _ => False)) p ∧
                  (accS.getD nd.rightIdx (fun _ => False)) p := by
                dsimp only [curS]
                rw [ite_eq_right_iff.mpr fun h => absurd h hLf,
                  ite_eq_right_iff.mpr fun h => absurd h hUn,
                  ite_eq_left_iff.mpr fun h => absurd hIn h]
              change (let v := vkCad3dEvalCsgNodeStepQ sol.surfs pt accI nd;
                (v = -1 ∨ v = 0 ∨ v = 1) ∧
                (v < 0 → Interior curS (vkCad3dRatPt3ToPt3 pt)) ∧
                (0 < v → Interior (fun q => ¬ curS q) (vkCad3dRatPt3ToPt3 pt)))
              rw [hV, hS]; dsimp only
              have hL := hInv nd.leftIdx hNd.1; have hR := hInv nd.rightIdx hNd.2
              split
              · exact ⟨hR.1, fun h => hInterAnd _ _ _ (hL.2.1 (by omega)) (hR.2.1 h),
                  fun h => hInterMono _ _ (fun _ hN ⟨_, h2⟩ => hN h2) _ (hR.2.2 h)⟩
              · exact ⟨hL.1, fun h => hInterAnd _ _ _ (hL.2.1 h) (hR.2.1 (by omega)),
                  fun h => hInterMono _ _ (fun _ hN ⟨h1, _⟩ => hN h1) _ (hL.2.2 h)⟩
            · by_cases hDf : nd.op = vkabCsgDiff
              · rw [ite_eq_right_iff.mpr fun h => absurd h hLf,
                  ite_eq_left_iff.mpr fun h => absurd (Or.inr (Or.inr hDf)) h] at hNd
                have hV : vkCad3dEvalCsgNodeStepQ sol.surfs pt accI nd =
                    if accI.getD nd.leftIdx 1 < -(accI.getD nd.rightIdx 1) then
                      -(accI.getD nd.rightIdx 1) else accI.getD nd.leftIdx 1 := by
                  unfold vkCad3dEvalCsgNodeStepQ
                  rw [ite_eq_right_iff.mpr fun h => absurd h hLf,
                    ite_eq_right_iff.mpr fun h => absurd h hUn,
                    ite_eq_right_iff.mpr fun h => absurd h hIn,
                    ite_eq_left_iff.mpr fun h => absurd hDf h]
                have hS : curS = fun p => (accS.getD nd.leftIdx (fun _ => False)) p ∧
                    ¬ (accS.getD nd.rightIdx (fun _ => False)) p := by
                  dsimp only [curS]
                  rw [ite_eq_right_iff.mpr fun h => absurd h hLf,
                    ite_eq_right_iff.mpr fun h => absurd h hUn,
                    ite_eq_right_iff.mpr fun h => absurd h hIn,
                    ite_eq_left_iff.mpr fun h => absurd hDf h]
                change (let v := vkCad3dEvalCsgNodeStepQ sol.surfs pt accI nd;
                  (v = -1 ∨ v = 0 ∨ v = 1) ∧
                  (v < 0 → Interior curS (vkCad3dRatPt3ToPt3 pt)) ∧
                  (0 < v → Interior (fun q => ¬ curS q) (vkCad3dRatPt3ToPt3 pt)))
                rw [hV, hS]; dsimp only
                have hL := hInv nd.leftIdx hNd.1; have hR := hInv nd.rightIdx hNd.2
                split
                · refine ⟨by rcases hR.1 with h | h | h <;> omega,
                    fun h => hInterAnd _ _ _ (hL.2.1 (by omega)) (hR.2.2 (by omega)),
                    fun h => hInterMono _ _ (fun _ h2 ⟨_, hN⟩ => hN h2) _ (hR.2.1 (by omega))⟩
                · refine ⟨hL.1, fun h => hInterAnd _ _ _ (hL.2.1 h) (hR.2.2 (by omega)),
                    fun h => hInterMono _ _ (fun _ hN ⟨h1, _⟩ => hN h1) _ (hL.2.2 h)⟩
              · by_cases hCp : nd.op = vkabCsgComp
                · rw [ite_eq_right_iff.mpr fun h => absurd h hLf,
                    ite_eq_right_iff.mpr fun h => by rcases h with h | h | h <;> contradiction,
                    ite_eq_left_iff.mpr fun h => absurd hCp h] at hNd
                  have hV : vkCad3dEvalCsgNodeStepQ sol.surfs pt accI nd =
                      -(accI.getD nd.leftIdx 1) := by
                    unfold vkCad3dEvalCsgNodeStepQ
                    rw [ite_eq_right_iff.mpr fun h => absurd h hLf,
                      ite_eq_right_iff.mpr fun h => absurd h hUn,
                      ite_eq_right_iff.mpr fun h => absurd h hIn,
                      ite_eq_right_iff.mpr fun h => absurd h hDf]
                  have hS : curS = fun p => ¬ (accS.getD nd.leftIdx (fun _ => False)) p := by
                    dsimp only [curS]
                    rw [ite_eq_right_iff.mpr fun h => absurd h hLf,
                      ite_eq_right_iff.mpr fun h => absurd h hUn,
                      ite_eq_right_iff.mpr fun h => absurd h hIn,
                      ite_eq_right_iff.mpr fun h => absurd h hDf]
                  change (let v := vkCad3dEvalCsgNodeStepQ sol.surfs pt accI nd;
                    (v = -1 ∨ v = 0 ∨ v = 1) ∧
                    (v < 0 → Interior curS (vkCad3dRatPt3ToPt3 pt)) ∧
                    (0 < v → Interior (fun q => ¬ curS q) (vkCad3dRatPt3ToPt3 pt)))
                  rw [hV, hS]; dsimp only
                  have hL := hInv nd.leftIdx hNd
                  refine ⟨by rcases hL.1 with h | h | h <;> omega,
                    fun h => hL.2.2 (by omega),
                    fun h => hInterMono _ _ (fun _ h1 hN => hN h1) _ (hL.2.1 (by omega))⟩
                · rw [ite_eq_right_iff.mpr fun h => absurd h hLf,
                    ite_eq_right_iff.mpr fun h => by rcases h with h | h | h <;> contradiction,
                    ite_eq_right_iff.mpr fun h => absurd h hCp] at hNd
                  exact False.elim hNd
      have hInv' : ∀ k, k < (accI ++ [vkCad3dEvalCsgNodeStepQ sol.surfs pt accI nd]).length →
          let v := (accI ++ [vkCad3dEvalCsgNodeStepQ sol.surfs pt accI nd]).getD k 1
          let S := (accS ++ [curS]).getD k (fun _ => False)
          (v = -1 ∨ v = 0 ∨ v = 1) ∧
          (v < 0 → Interior S (vkCad3dRatPt3ToPt3 pt)) ∧
          (0 < v → Interior (fun q => ¬ S q) (vkCad3dRatPt3ToPt3 pt)) := by
        intro k hk; simp only [List.length_append, List.length_singleton] at hk
        by_cases hkl : k < accI.length
        · have h1 : (accI ++ [vkCad3dEvalCsgNodeStepQ sol.surfs pt accI nd]).getD k 1 =
              accI.getD k 1 := by
            rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
              List.getElem?_append_left hkl]
          have h2 : (accS ++ [curS]).getD k (fun _ => False) = accS.getD k (fun _ => False) := by
            rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
              List.getElem?_append_left (by omega)]
          dsimp only; rw [h1, h2]; exact hInv k hkl
        · have hke : k = accI.length := by omega
          subst hke
          have h1 : (accI ++ [vkCad3dEvalCsgNodeStepQ sol.surfs pt accI nd]).getD accI.length 1 =
              vkCad3dEvalCsgNodeStepQ sol.surfs pt accI nd := by
            rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (Nat.le_refl _),
              Nat.sub_self]; rfl
          have h2 : (accS ++ [curS]).getD accI.length (fun _ => False) = curS := by
            rw [List.getD_eq_getElem?_getD, hLen, List.getElem?_append_right (Nat.le_refl _),
              Nat.sub_self]; rfl
          dsimp only; rw [h1, h2]; exact hNew
      have hRec := ih (accI ++ [vkCad3dEvalCsgNodeStepQ sol.surfs pt accI nd])
        (accS ++ [curS]) (by simp [hLen]) hInv' (fun j hj => by
          have := hVal (j + 1) (Nat.succ_lt_succ hj)
          simpa [Nat.add_assoc, Nat.add_comm 1] using this)
      refine ⟨by simpa [vkCad3dEvalCsgAuxQ, Nat.add_assoc, Nat.add_comm 1] using hRec.1,
        by simpa [vkabSolidRawSet3Aux, curS, Nat.add_assoc, Nat.add_comm 1] using hRec.2.1,
        by simpa [vkCad3dEvalCsgAuxQ, vkabSolidRawSet3Aux, curS] using hRec.2.2⟩
  have hAll := hStep sol.nodes [] [] rfl (fun _ hk => by simp at hk)
    (fun j hj => by simpa using (hSol.2.2.2.2 j hj).1)
  have hPos : 0 < sol.nodes.length := hSol.2.2.1
  have hFin := hAll.2.2 (sol.nodes.length - 1) (by rw [hAll.1]; omega)
  refine ⟨hFin.1, fun hNeg r hr => ⟨vkCad3dRatPt3ToPt3 pt, vcc_ball_self _ hr, hFin.2.1 hNeg⟩,
    fun hPosS hReg => ?_⟩
  obtain ⟨r, hr, hOut⟩ := hFin.2.2 hPosS
  obtain ⟨q, hq, r', hr', hIn⟩ := hReg r hr
  exact hOut q hq (hIn q (vcc_ball_self q hr'))

/-! ## 3. Stage-1 Exact Rational Event Sort & Dedup Soundness -/

private theorem vcc_ratEv_lt_trans {a b c : VkCad3dRatEventModel}
    (ha : 0 < a.den) (hb : 0 < b.den) (hc : 0 < c.den)
    (hab : vkCad3dRatEventLt a b) (hbc : vkCad3dRatEventLt b c) : vkCad3dRatEventLt a c := by
  unfold vkCad3dRatEventLt at hab hbc ⊢
  have h1 := Int.mul_lt_mul_of_pos_right hab (by omega : (0 : Int) < c.den)
  have h2 := Int.mul_lt_mul_of_pos_right hbc (by omega : (0 : Int) < a.den)
  have h3 : (b.den : Int) * (a.num * (c.den : Int)) < (b.den : Int) * (c.num * (a.den : Int)) := by
    grind
  apply Classical.byContradiction; intro hge
  have := Int.mul_le_mul_of_nonneg_left (by omega : c.num * (a.den : Int) ≤ a.num * (c.den : Int))
    (by omega : (0 : Int) ≤ (b.den : Int))
  omega

private theorem vcc_insertDownEv_len (j : Nat) (xs : List VkCad3dRatEventModel) :
    (vkCad3dInsertDownEv xs j).length = xs.length := by
  induction j generalizing xs with
  | zero => rfl
  | succ j ih =>
    unfold vkCad3dInsertDownEv; dsimp only; split
    · rw [ih]; simp [vkCad3dSwapEv]
    · rfl

private theorem vcc_insertDownEv_tail (j : Nat) (xs : List VkCad3dRatEventModel) (idx : Nat)
    (hj : j < idx) (hidx : idx < xs.length) :
    (vkCad3dInsertDownEv xs j)[idx]'(by rw [vcc_insertDownEv_len]; exact hidx) = xs[idx]'hidx := by
  induction j generalizing xs with
  | zero => rfl
  | succ j ih =>
    unfold vkCad3dInsertDownEv; dsimp only; split
    · rw [ih _ (by omega) (by simp [vkCad3dSwapEv]; omega)]
      simp [vkCad3dSwapEv, List.getElem_set_ne (by omega : j + 1 ≠ idx),
        List.getElem_set_ne (by omega : j ≠ idx)]
    · rfl

private theorem vcc_insertDownEv_mem_le (j : Nat) (xs : List VkCad3dRatEventModel)
    (e : VkCad3dRatEventModel) (hj : j < xs.length)
    (hall : ∀ i (hi : i < xs.length), i ≤ j → ¬ vkCad3dRatEventLt e (xs[i]'hi)) :
    ∀ i (hi : i < (vkCad3dInsertDownEv xs j).length), i ≤ j →
      ¬ vkCad3dRatEventLt e ((vkCad3dInsertDownEv xs j)[i]'hi) := by
  induction j generalizing xs with
  | zero => intro i hi hij; exact hall i hi hij
  | succ j ih =>
    intro i hi hij; unfold vkCad3dInsertDownEv at hi ⊢; dsimp only at hi ⊢
    by_cases hgt : vkCad3dRatEventCmp (xs.getD j default) (xs.getD (j + 1) default) > 0
    · simp only [hgt, ↓reduceIte] at hi ⊢
      by_cases hik : i = j + 1
      · subst hik
        rw [vcc_insertDownEv_tail j _ (j + 1) (by omega) (by simp [vkCad3dSwapEv]; omega)]
        have hEq : (vkCad3dSwapEv xs j (j + 1))[j + 1]'(by simp [vkCad3dSwapEv]; omega) =
            xs[j]'(by omega) := by
          simp [vkCad3dSwapEv, List.getElem_set_self, List.getD_eq_getElem?_getD,
            List.getElem?_eq_getElem (by omega : j < xs.length)]
        rw [hEq]; exact hall j (by omega) (by omega)
      · refine ih (vkCad3dSwapEv xs j (j + 1)) (by simp [vkCad3dSwapEv]; omega)
          (fun r hr hrj => ?_) i hi (by omega)
        by_cases hrk : r = j
        · subst r
          have hEq : (vkCad3dSwapEv xs j (j + 1))[j]'(by simp [vkCad3dSwapEv]; omega) =
              xs[j + 1]'hj := by
            simp [vkCad3dSwapEv, List.getElem_set_ne (by omega : j + 1 ≠ j),
              List.getElem_set_self, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj]
          rw [hEq]; exact hall (j + 1) hj (Nat.le_refl _)
        · have hEq : (vkCad3dSwapEv xs j (j + 1))[r]'hr =
              xs[r]'(by simp [vkCad3dSwapEv] at hr; omega) := by
            simp [vkCad3dSwapEv, List.getElem_set_ne (by omega : j + 1 ≠ r),
              List.getElem_set_ne (by omega : j ≠ r)]
          rw [hEq]; exact hall r (by simp [vkCad3dSwapEv] at hr; omega) (by omega)
    · simp only [hgt, ↓reduceIte] at hi ⊢; exact hall i hi hij

/-- Stage-1 soundness: `vkCad3dSortDedupEvents` produces a strictly increasing list of exact
rational x-events (`∀ i < j, num_i/den_i < num_j/den_j`). -/
public theorem vkCad3d_sort_dedup_strict {evs : List VkCad3dRatEventModel}
    (hVal : ∀ e ∈ evs, vkCad3dRatEventValid e) :
    VkCad3dEventsStrictlySorted (vkCad3dSortDedupEvents evs) ∧
    (∀ e ∈ vkCad3dSortDedupEvents evs, 0 < e.den) := by
  have hSwapMem : ∀ (xs : List VkCad3dRatEventModel) (i j : Nat),
      i < xs.length → j < xs.length →
      (∀ e ∈ xs, 0 < e.den) → ∀ e ∈ vkCad3dSwapEv xs i j, 0 < e.den := by
    intro xs i j hi hj hD e he; unfold vkCad3dSwapEv at he
    rcases List.mem_iff_getElem.mp he with ⟨k, hk, rfl⟩
    by_cases hkj : k = j
    · subst hkj; rw [List.getElem_set_self, List.getD_eq_getElem?_getD,
        List.getElem?_eq_getElem hi]; exact hD _ (List.getElem_mem hi)
    · rw [List.getElem_set_ne (by omega)]
      by_cases hki : k = i
      · subst hki; rw [List.getElem_set_self, List.getD_eq_getElem?_getD,
          List.getElem?_eq_getElem hj]; exact hD _ (List.getElem_mem hj)
      · rw [List.getElem_set_ne (by omega)]
        exact hD _ (List.getElem_mem (by simp at hk; omega))
  have hInsDown : ∀ (j : Nat) (xs : List VkCad3dRatEventModel),
      j < xs.length → (∀ e ∈ xs, 0 < e.den) →
      (∀ a b (ha : a < xs.length) (hb : b < xs.length), a < b → b < j →
        ¬ vkCad3dRatEventLt (xs[b]'hb) (xs[a]'ha)) →
      let ys := vkCad3dInsertDownEv xs j
      ys.length = xs.length ∧ (∀ e ∈ ys, 0 < e.den) ∧
      (∀ a b (ha : a < ys.length) (hb : b < ys.length), a < b → b ≤ j →
        ¬ vkCad3dRatEventLt (ys[b]'hb) (ys[a]'ha)) := by
    intro j; induction j with
    | zero => intro xs _ hD _; exact ⟨rfl, hD, fun _ _ _ _ hab hbj => by omega⟩
    | succ j ih =>
      intro xs hj hD hS; unfold vkCad3dInsertDownEv; dsimp only
      have hj0 : j < xs.length := by omega
      have hgj : xs.getD j default = xs[j]'hj0 := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj0]; rfl
      have hgj1 : xs.getD (j + 1) default = xs[j + 1]'hj := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj]; rfl
      by_cases hgt : vkCad3dRatEventCmp (xs.getD j default) (xs.getD (j + 1) default) > 0
      · simp only [hgt, ↓reduceIte]
        have hlt : vkCad3dRatEventLt (xs[j + 1]'hj) (xs[j]'hj0) := by
          rw [hgj, hgj1] at hgt
          unfold vkCad3dRatEventCmp vkCad3dCmpMul128 vkCad3dIntSign at hgt
          unfold vkCad3dRatEventLt
          by_cases h1 : (xs[j]'hj0).num * ((xs[j + 1]'hj).den : Int) -
              (xs[j + 1]'hj).num * ((xs[j]'hj0).den : Int) < 0
          · simp only [h1, ↓reduceIte] at hgt; omega
          · by_cases h2 : 0 < (xs[j]'hj0).num * ((xs[j + 1]'hj).den : Int) -
                (xs[j + 1]'hj).num * ((xs[j]'hj0).den : Int)
            · omega
            · simp only [h1, h2, ↓reduceIte] at hgt; omega
        have hSwLen : (vkCad3dSwapEv xs j (j + 1)).length = xs.length := by simp [vkCad3dSwapEv]
        have hRec := ih (vkCad3dSwapEv xs j (j + 1)) (by omega)
          (hSwapMem xs j (j + 1) hj0 hj hD) (fun a b ha hb hab hbj => by
            have geA : (vkCad3dSwapEv xs j (j + 1))[a]'ha = xs[a]'(by omega) := by
              simp [vkCad3dSwapEv, List.getElem_set_ne (by omega : j + 1 ≠ a),
                List.getElem_set_ne (by omega : j ≠ a)]
            have geB : (vkCad3dSwapEv xs j (j + 1))[b]'hb = xs[b]'(by omega) := by
              simp [vkCad3dSwapEv, List.getElem_set_ne (by omega : j + 1 ≠ b),
                List.getElem_set_ne (by omega : j ≠ b)]
            rw [geA, geB]; exact hS a b (by omega) (by omega) hab (by omega))
        refine ⟨by omega, hRec.2.1, fun a b ha hb hab hbj => ?_⟩
        by_cases hble : b ≤ j
        · exact hRec.2.2 a b ha hb hab hble
        · have hbe : b = j + 1 := by omega
          subst hbe
          rw [vcc_insertDownEv_tail j _ (j + 1) (by omega) (by omega)]
          have hTop : (vkCad3dSwapEv xs j (j + 1))[j + 1]'(by omega) = xs[j]'hj0 := by
            simp [vkCad3dSwapEv, List.getElem_set_self, List.getD_eq_getElem?_getD,
              List.getElem?_eq_getElem hj0]
          rw [hTop]
          refine vcc_insertDownEv_mem_le j (vkCad3dSwapEv xs j (j + 1)) (xs[j]'hj0) (by omega)
            (fun r hr hrj => ?_) a ha (by omega)
          by_cases hrEq : r = j
          · subst r
            have hE : (vkCad3dSwapEv xs j (j + 1))[j]'hr = xs[j + 1]'hj := by
              simp [vkCad3dSwapEv, List.getElem_set_ne (by omega : j + 1 ≠ j),
                List.getElem_set_self, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj]
            rw [hE]; unfold vkCad3dRatEventLt at hlt ⊢; omega
          · have hE : (vkCad3dSwapEv xs j (j + 1))[r]'hr = xs[r]'(by omega) := by
              simp [vkCad3dSwapEv, List.getElem_set_ne (by omega : j + 1 ≠ r),
                List.getElem_set_ne (by omega : j ≠ r)]
            rw [hE]; exact hS r j (by omega) hj0 (by omega) (by omega)
      · simp only [hgt, ↓reduceIte]
        have hge : ¬ vkCad3dRatEventLt (xs[j + 1]'hj) (xs[j]'hj0) := by
          rw [hgj, hgj1] at hgt
          unfold vkCad3dRatEventCmp vkCad3dCmpMul128 vkCad3dIntSign at hgt
          unfold vkCad3dRatEventLt; intro hlt
          have h1 : ¬ ((xs[j]'hj0).num * ((xs[j + 1]'hj).den : Int) -
              (xs[j + 1]'hj).num * ((xs[j]'hj0).den : Int) < 0) := by omega
          have h2 : 0 < (xs[j]'hj0).num * ((xs[j + 1]'hj).den : Int) -
              (xs[j + 1]'hj).num * ((xs[j]'hj0).den : Int) := by omega
          simp only [h1, h2, ↓reduceIte] at hgt; omega
        refine ⟨trivial, hD, fun a b ha hb hab hbj => ?_⟩
        by_cases hble : b ≤ j
        · exact hS a b ha hb hab (by omega)
        · have hbe : b = j + 1 := by omega
          subst hbe
          by_cases haj : a = j
          · subst haj; exact hge
          · intro hlt; apply hS a j ha hj0 (by omega) (by omega)
            have haD := hD _ (List.getElem_mem ha)
            have hjD := hD _ (List.getElem_mem hj0)
            have hbD := hD _ (List.getElem_mem hj)
            have hle1 : (xs[j]'hj0).num * ((xs[j + 1]'hj).den : Int) ≤
                (xs[j + 1]'hj).num * ((xs[j]'hj0).den : Int) := by
              unfold vkCad3dRatEventLt at hge; omega
            have m1 := Int.mul_le_mul_of_nonneg_right hle1 (by omega : (0 : Int) ≤ (xs[a]'ha).den)
            have m2 := Int.mul_lt_mul_of_pos_right hlt (by omega : (0 : Int) < (xs[j]'hj0).den)
            have m3 : ((xs[j + 1]'hj).den : Int) * ((xs[j]'hj0).num * ((xs[a]'ha).den : Int)) <
                ((xs[j + 1]'hj).den : Int) * ((xs[a]'ha).num * ((xs[j]'hj0).den : Int)) := by
              have hEq1 : (xs[j]'hj0).num * ((xs[j + 1]'hj).den : Int) * ((xs[a]'ha).den : Int) =
                  ((xs[j + 1]'hj).den : Int) * ((xs[j]'hj0).num * ((xs[a]'ha).den : Int)) := by
                rw [Int.mul_comm (xs[j]'hj0).num, Int.mul_assoc]
              have hEq2 : (xs[j + 1]'hj).num * ((xs[j]'hj0).den : Int) * ((xs[a]'ha).den : Int) =
                  (xs[j + 1]'hj).num * ((xs[a]'ha).den : Int) * ((xs[j]'hj0).den : Int) := by
                rw [Int.mul_assoc, Int.mul_comm ((xs[j]'hj0).den : Int), ← Int.mul_assoc]
              have hEq3 : (xs[a]'ha).num * ((xs[j + 1]'hj).den : Int) * ((xs[j]'hj0).den : Int) =
                  ((xs[j + 1]'hj).den : Int) * ((xs[a]'ha).num * ((xs[j]'hj0).den : Int)) := by
                rw [Int.mul_comm (xs[a]'ha).num, Int.mul_assoc]
              omega
            unfold vkCad3dRatEventLt; apply Classical.byContradiction; intro hng
            have := Int.mul_le_mul_of_nonneg_left
              (by omega : (xs[a]'ha).num * ((xs[j]'hj0).den : Int) ≤
                          (xs[j]'hj0).num * ((xs[a]'ha).den : Int))
              (by omega : (0 : Int) ≤ (xs[j + 1]'hj).den)
            omega
  have hSortLoop : ∀ (rem i : Nat) (xs : List VkCad3dRatEventModel),
      i + rem = xs.length → 0 < i → (∀ e ∈ xs, 0 < e.den) →
      (∀ a b (ha : a < xs.length) (hb : b < xs.length), a < b → b < i →
        ¬ vkCad3dRatEventLt (xs[b]'hb) (xs[a]'ha)) →
      let ys := vkCad3dSortEventsAux xs i rem
      ys.length = xs.length ∧ (∀ e ∈ ys, 0 < e.den) ∧
      ∀ a b (ha : a < ys.length) (hb : b < ys.length), a < b →
        ¬ vkCad3dRatEventLt (ys[b]'hb) (ys[a]'ha) := by
    intro rem; induction rem with
    | zero =>
      intro i xs hi _ hD hS
      refine ⟨rfl, hD, fun a b ha hb hab => hS a b ha hb hab (by change b < xs.length at hb; omega)⟩
    | succ r ih =>
      intro i xs hi _ hD hS
      have h1 := hInsDown i xs (by omega) hD hS
      have h2 := ih (i + 1) (vkCad3dInsertDownEv xs i) (by omega) (by omega) h1.2.1
        (fun a b ha hb hab hbi => h1.2.2 a b ha hb hab (by omega))
      exact ⟨by
          change (vkCad3dSortEventsAux (vkCad3dInsertDownEv xs i) (i + 1) r).length = xs.length
          omega,
        h2.2.1, h2.2.2⟩
  have hSorted : let ys := vkCad3dSortEvents evs
      (∀ e ∈ ys, 0 < e.den) ∧
      ∀ a b (ha : a < ys.length) (hb : b < ys.length), a < b →
        ¬ vkCad3dRatEventLt (ys[b]'hb) (ys[a]'ha) := by
    unfold vkCad3dSortEvents
    by_cases hle : evs.length ≤ 1
    · simp only [hle, ↓reduceIte]
      exact ⟨fun e he => (hVal e he).1, fun a b ha hb hab => by omega⟩
    · simp only [hle, ↓reduceIte]
      have h := hSortLoop (evs.length - 1) 1 evs (by omega) (by omega)
        (fun e he => (hVal e he).1) (fun a b _ _ hab hbi => by omega)
      exact ⟨h.2.1, h.2.2⟩
  have hGetLastSnoc : ∀ {α : Type} (ls : List α) (x : α), (ls ++ [x]).getLast? = some x := by
    intro α ls x; induction ls with
    | nil => rfl
    | cons _ rest ih =>
      cases rest with
      | nil => rfl
      | cons _ _ => exact ih
  have hDedup : ∀ (rest acc : List VkCad3dRatEventModel),
      (∀ e ∈ acc, 0 < e.den) → (∀ e ∈ rest, 0 < e.den) →
      VkCad3dEventsStrictlySorted acc →
      (∀ a b (ha : a < rest.length) (hb : b < rest.length), a < b →
        ¬ vkCad3dRatEventLt (rest[b]'hb) (rest[a]'ha)) →
      (∀ last, acc.getLast? = some last → ∀ e ∈ rest, ¬ vkCad3dRatEventLt e last) →
      VkCad3dEventsStrictlySorted (vkCad3dDedupEventsAux acc rest) ∧
      (∀ e ∈ vkCad3dDedupEventsAux acc rest, 0 < e.den) := by
    intro rest; induction rest with
    | nil => intro acc hDa _ hS _ _; exact ⟨hS, hDa⟩
    | cons e tl ih =>
      intro acc hDa hDr hS hR hGe; unfold vkCad3dDedupEventsAux
      have heD : 0 < e.den := hDr e (List.mem_cons_self ..)
      have hTlD : ∀ x ∈ tl, 0 < x.den := fun x hx => hDr x (List.mem_cons_of_mem e hx)
      have hTlR : ∀ a b (ha : a < tl.length) (hb : b < tl.length), a < b →
          ¬ vkCad3dRatEventLt (tl[b]'hb) (tl[a]'ha) := fun a b ha hb hab =>
        hR (a + 1) (b + 1) (Nat.succ_lt_succ ha) (Nat.succ_lt_succ hb) (Nat.succ_lt_succ hab)
      cases hLast : acc.getLast? with
      | none =>
        refine ih [e] (fun x hx => by simp at hx; subst hx; exact heD) hTlD
          (fun i j hi hj hij => by simp at hi hj; omega) hTlR (fun l hl x hx => ?_)
        simp at hl; subst hl
        rcases List.mem_iff_getElem.mp hx with ⟨idx, hidx, rfl⟩
        exact hR 0 (idx + 1) (Nat.zero_lt_succ _) (Nat.succ_lt_succ hidx) (Nat.zero_lt_succ _)
      | some last =>
        have hLenPos : 0 < acc.length := by cases acc with | nil => cases hLast | cons _ _ => simp
        have hLastEq : acc[acc.length - 1]'(by omega) = last := by
          rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem (by omega)] at hLast
          exact Option.some.inj hLast
        have hLastD : 0 < last.den := hDa last (hLastEq ▸ List.getElem_mem (by omega))
        by_cases hEq : vkCad3dRatEventCmp last e = 0
        · simp only [hEq, ↓reduceIte]
          let merged := { last with srcMask := last.srcMask ||| e.srcMask }
          have hDropEq : acc.dropLast ++ [merged] = acc.set (acc.length - 1) merged := by
            apply List.ext_getElem (by simp; omega)
            intro k hk1 hk2
            by_cases hkl : k < acc.length - 1
            · rw [List.getElem_append_left (by simp; omega), List.getElem_dropLast,
                List.getElem_set_ne (by omega)]
            · have hke : k = acc.length - 1 := by simp at hk1; omega
              subst hke
              rw [List.getElem_append_right (by simp), List.getElem_set_self]; simp
          refine ih (acc.dropLast ++ [merged]) (fun x hx => ?_) hTlD (fun i j hi hj hij => ?_)
            hTlR (fun l hl x hx => ?_)
          · rw [hDropEq] at hx; rcases List.mem_iff_getElem.mp hx with ⟨k, hk, rfl⟩
            by_cases hkl : k = acc.length - 1
            · subst hkl; rw [List.getElem_set_self]; exact hLastD
            · rw [List.getElem_set_ne (by omega)]
              exact hDa _ (List.getElem_mem (by simp at hk; omega))
          · have hLenDrop : (acc.dropLast ++ [merged]).length = acc.length := by rw [hDropEq]; simp
            have hGetD : ∀ (l1 l2 : List VkCad3dRatEventModel) (hEqL : l1 = l2) (t : Nat)
                (ht : t < l1.length), l1[t]'ht = l2[t]'(hEqL ▸ ht) := fun _ _ hEqL _ _ => by
              subst hEqL; rfl
            rw [hGetD _ _ hDropEq i hi, hGetD _ _ hDropEq j hj]
            by_cases hjl : j = acc.length - 1
            · subst hjl; rw [List.getElem_set_ne (by omega), List.getElem_set_self]
              have := hS i (acc.length - 1) (by omega) (by omega) hij
              rw [hLastEq] at this; exact this
            · rw [List.getElem_set_ne (by omega), List.getElem_set_ne (by omega)]
              exact hS i j (by omega) (by omega) hij
          · rw [hGetLastSnoc] at hl; cases hl
            exact hGe last hLast x (List.mem_cons_of_mem e hx)
        · simp only [hEq, ↓reduceIte]
          have hLt : vkCad3dRatEventLt last e := by
            have hNotGt := hGe last hLast e (List.mem_cons_self ..)
            unfold vkCad3dRatEventCmp vkCad3dCmpMul128 vkCad3dIntSign at hEq
            unfold vkCad3dRatEventLt at hNotGt ⊢
            by_cases h1 : last.num * (e.den : Int) - e.num * (last.den : Int) < 0
            · omega
            · by_cases h2 : 0 < last.num * (e.den : Int) - e.num * (last.den : Int)
              · omega
              · simp only [h1, h2, ↓reduceIte] at hEq; exact False.elim (hEq trivial)
          refine ih (acc ++ [e]) (fun x hx => ?_) hTlD (fun i j hi hj hij => ?_) hTlR
            (fun l hl x hx => ?_)
          · rcases List.mem_append.mp hx with h1 | h2
            · exact hDa x h1
            · simp at h2; subst h2; exact heD
          · by_cases hjl : j < acc.length
            · rw [List.getElem_append_left (by omega), List.getElem_append_left hjl]
              exact hS i j (by omega) hjl hij
            · have hje : j = acc.length := by simp at hj; omega
              subst hje
              have hRight : (acc ++ [e])[acc.length]'hj = e := by
                rw [List.getElem_append_right (Nat.le_refl _)]; simp
              rw [List.getElem_append_left (by omega), hRight]
              by_cases hil : i = acc.length - 1
              · subst hil; rw [hLastEq]; exact hLt
              · exact vcc_ratEv_lt_trans (hDa _ (List.getElem_mem (by omega))) hLastD heD
                  (hLastEq ▸ hS i (acc.length - 1) (by omega) (by omega) (by omega)) hLt
          · rw [hGetLastSnoc] at hl; cases hl
            rcases List.mem_iff_getElem.mp hx with ⟨idx, hidx, rfl⟩
            exact hR 0 (idx + 1) (Nat.zero_lt_succ _) (Nat.succ_lt_succ hidx) (Nat.zero_lt_succ _)
  exact hDedup (vkCad3dSortEvents evs) [] (fun _ h => by cases h) hSorted.1
    (fun _ _ hi => by simp at hi) hSorted.2 (fun _ h => by cases h)

/-! ## 4. 100% `#assert_std3` Guard on Every Public Declaration -/

#assert_std3 VkCad3dContAt
#assert_std3 vkCad3d_contAt_const
#assert_std3 vkCad3d_contAt_x
#assert_std3 vkCad3d_contAt_y
#assert_std3 vkCad3d_contAt_z
#assert_std3 vkCad3d_contAt_add
#assert_std3 vkCad3d_contAt_sub
#assert_std3 vkCad3d_contAt_mul
#assert_std3 vkCad3d_contAt_pos_ball
#assert_std3 vkCad3d_contAt_neg_ball
#assert_std3 vkCad3d_surf_cont_at
#assert_std3 vkCad3d_umul64_hi_exact
#assert_std3 vkCad3d_mul128_hi_exact
#assert_std3 vkCad3d_cmp_mul128_exact
#assert_std3 vkCad3d_surf_local_q_bounds
#assert_std3 vkCad3d_surf_eval_sign_q_exact_set3
#assert_std3 vkCad3d_classify_csg_q_sound
#assert_std3 vkCad3d_sort_dedup_strict

end LeanQbe.T.Examples.BRep.Proofs
