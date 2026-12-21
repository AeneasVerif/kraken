/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.NumOpt.Proofs.L0.L0VerifiedSolverSpecs
import LeanQbe.T.Examples.NumOpt.Proofs.L0.L0Solver.MathHelpers
import LeanQbe.T.Examples.NumOpt.Proofs.L0.L0Solver.LeafMath
import LeanQbe.T.Examples.NumOpt.Proofs.Convex.CheckerHelpers
import LeanQbe.T.FlatLemmas
meta import LeanQbe.T.Logic.FrameCalc.C0Stepper
meta import LeanQbe.T.Logic.FrameCalc.Std.C0
meta import LeanQbe.T.Native.Std3Guard

/-!
# `NumOpt.Proofs.L0Solver.LeafPrimalBound`: WP Proofs for `half_conj_hi` & `leaf_primal_upper`

Verifies functions 7 & 8 of `bwen_l0_verified_solver.h` (`<= std3`, zero `sorry`):
1. `bwen_l0_vsolv_half_conj_hi_wp`: outward-rounded soundness + `L0CompleteRegime` tightness &
   no-overflow for `bwen_l0_vsolv_half_conj_hi`.
2. `bwen_l0_vsolv_leaf_primal_upper_wp`: outward-rounded soundness (`P_hi ≥ unifiedL0Obj P lam0 β`)
   + `L0CompleteRegime` tightness (`ok = true ∧ P_hi ≤ unifiedL0Obj P lam0 β + l0LeafPrimalFpErr`)
   for `bwen_l0_vsolv_leaf_primal_upper`.
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.canonAddr true
set_option framecalc.normIdx true
set_option framecalc.foldPk true

namespace LeanQbe.T.Examples.NumOpt.Proofs.L0Solver.LeafPrimalBound

open Std Std.ExtHashMap LeanQbe.T LeanQbe.T.FC FC.Head LeanQbe.T.Frontend.C0
open Float.Model
open LeanQbe.T.Examples.NumOpt.Spec
open LeanQbe.T.Examples.NumOpt.Src.L0VerifiedSolver
open LeanQbe.T.Examples.NumOpt.Proofs
open LeanQbe.T.Examples.NumOpt.Proofs.CheckerSpecs
open LeanQbe.T.Examples.NumOpt.Proofs.CheckerHelpers
open LeanQbe.T.Examples.NumOpt.Proofs.L0VerifiedSolverSpecs
open LeanQbe.T.Examples.NumOpt.Proofs.L0Solver.MathHelpers
open LeanQbe.T.Examples.NumOpt.Proofs.L0Solver.LeafMath
open LeanQbe.T.Examples.GrindCheckers.Common
open scoped LeanQbe.T.FC LeanQbe.T.FC.Wnf
open LeanQbe.T.Examples.NumOpt.Proofs.L0Solver.MathHelpers.Kit (p2_32u_le p2_4e_le p2_4u_le
  p2_4u_le_half p2_8e_le p2_8u_le p2_add_3half_half p2_half_of_le p2_m p2_nat_le p2_s pow2Z_16u_le
  r_abs_of_band r_abs_of_nonneg r_abs_sub r_add_half r_add_le r_add_quarter r_al r_an r_ar r_ce_nn
  r_cu_nn r_eta_nn r_frac_add_frac r_frac_add_nat r_frac_eq_nat r_frac_le_frac r_frac_le_nat
  r_frac_mul_nat r_frac_nn r_half_mul_two r_le_add_l r_le_add_r r_ml r_mn r_mr r_mul_le_of_le_one
  r_nat_add r_nat_mul r_nat_mul_frac r_nn r_sub_le r_sub_le_self r_sub_mul r_tr r_two_mul r_u64_nn
  rat_abs_le_max_of_mem wp_blocks_get_here)

/-! ## 0. Private Pure-Kernel `Rat` & `pow2Z` Micro-Kit -/

private theorem r_add_swap (a b c : Rat) : a + b + c = a + c + b := by
  rw [Rat.add_assoc, Rat.add_comm b c, ← Rat.add_assoc]

private theorem r_add_l_comm (a b c : Rat) : a + (b + c) = b + (a + c) := by
  rw [← Rat.add_assoc, Rat.add_comm a b, Rat.add_assoc]

private theorem r_add_4 (a b c d : Rat) : (a + b) + (c + d) = (a + c) + (b + d) := by
  rw [Rat.add_assoc, r_add_l_comm b c d, ← Rat.add_assoc]

private theorem r_mul_swap (a b c : Rat) : a * b * c = a * c * b := by
  rw [Rat.mul_assoc, Rat.mul_comm b c, ← Rat.mul_assoc]

private theorem r_mul_l_comm (a b c : Rat) : a * (b * c) = b * (a * c) := by
  rw [← Rat.mul_assoc, Rat.mul_comm a b, Rat.mul_assoc]

private theorem r_mul_4 (a b c d : Rat) : (a * b) * (c * d) = (a * c) * (b * d) := by
  rw [Rat.mul_assoc, r_mul_l_comm b c d, ← Rat.mul_assoc]

private theorem r_add_le_3 {a1 a2 b1 b2 c1 c2 : Rat}
    (h1 : a1 ≤ a2) (h2 : b1 ≤ b2) (h3 : c1 ≤ c2) : a1 + b1 + c1 ≤ a2 + b2 + c2 :=
  r_add_le (r_add_le h1 h2) h3

private theorem r_scale_add {a b c : Rat} (h : a + b = c) (x : Rat) : a * x + b * x = c * x := by
  rw [← Rat.add_mul, h]

private theorem r_add_one_mul {a b : Nat} (h : a + 1 = b) (x : Rat) :
    OfNat.ofNat a * x + x = OfNat.ofNat b * x := by
  rw [← r_nat_add a 1 b h, Rat.add_mul, Rat.one_mul]

private theorem r_one_add_mul {a b : Nat} (h : 1 + a = b) (x : Rat) :
    x + OfNat.ofNat a * x = OfNat.ofNat b * x := by
  rw [← r_nat_add 1 a b h, Rat.add_mul, Rat.one_mul]

private theorem r_mul_u64_const {a b c : Nat} (h : a * b = c) (x : Rat) :
    OfNat.ofNat a * u64 * (OfNat.ofNat b * x) = OfNat.ofNat c * u64 * x := by
  rw [r_mul_4 (OfNat.ofNat a) u64 (OfNat.ofNat b) x, r_nat_mul a b c h, ← Rat.mul_assoc]

private theorem r_neg_nn {a : Rat} (h : a ≤ 0) : 0 ≤ -a := by
  have h1 := Rat.neg_le_neg h; rwa [Rat.neg_zero] at h1

private theorem r_neg_nonpos {a : Rat} (h : 0 ≤ a) : -a ≤ 0 := by
  have h1 := Rat.neg_le_neg h; rwa [Rat.neg_zero] at h1

private theorem r_nonpos_of_neg_nn {a : Rat} (h : 0 ≤ -a) : a ≤ 0 := by
  have h1 := Rat.neg_le_neg h; rwa [Rat.neg_neg, Rat.neg_zero] at h1

private theorem r_neg_one_mul (a : Rat) : (-1 : Rat) * a = -a := by
  rw [Rat.neg_mul, Rat.one_mul]

private theorem r_neg_mul_neg (a b : Rat) : (-a) * (-b) = a * b := by
  rw [Rat.neg_mul, Rat.mul_neg, Rat.neg_neg]

private theorem r_mul_sub (a b c : Rat) : a * (b - c) = a * b - a * c := by
  rw [Rat.sub_eq_add_neg, Rat.mul_add, Rat.mul_neg, ← Rat.sub_eq_add_neg]

private theorem r_div_two_eq (a : Rat) : a / 2 = (1 / 2) * a := by
  rw [Rat.div_def, Rat.div_def, Rat.one_mul, Rat.mul_comm]

private theorem r_half_mul_le {a b : Rat} (h : a ≤ b) (hb : 0 ≤ b) : (1 / 2) * a ≤ b :=
  r_tr (r_ml h (r_frac_nn 1 2)) (r_mul_le_of_le_one (r_frac_le_nat 1 2 1 rfl) hb)

private theorem r_sub_eq_of_add {a b c : Rat} (h : a + b = c) : c - b = a := by
  rw [← h, Rat.add_sub_cancel]

private theorem r_le_of_add_nn_r {a b c : Rat} (h : a + b ≤ c) (hb : 0 ≤ b) : a ≤ c :=
  r_tr (r_le_add_r hb) h

private theorem r_le_of_add_nn_l {a b c : Rat} (h : a + b ≤ c) (ha : 0 ≤ a) : b ≤ c :=
  r_tr (r_le_add_l ha) h

private theorem r_sq_add_expand (a b : Rat) : (a + b) * (a + b) = a * a + 2 * a * b + b * b := by
  rw [Rat.add_mul, Rat.mul_add, Rat.mul_add, Rat.mul_comm b a,
    ← Rat.add_assoc (a * a + a * b), Rat.add_assoc (a * a) (a * b) (a * b),
    ← r_two_mul, Rat.mul_assoc]

private theorem r_two_ab_le (a b : Rat) : 2 * a * b ≤ a * a + b * b := by
  have h : 0 ≤ (a - b) * (a - b) := ratSq_nonneg (a - b)
  rw [r_sub_mul, r_mul_sub, r_mul_sub, Rat.mul_comm b a,
    Rat.sub_eq_add_neg, Rat.sub_eq_add_neg, Rat.sub_eq_add_neg, Rat.neg_add, Rat.neg_neg,
    r_add_4 (a * a) (-(a * b)) (-(a * b)) (b * b), Rat.add_comm (-(a * b)) (b * b),
    ← Rat.add_assoc, r_add_swap (a * a) (-(a * b)) (b * b),
    Rat.add_assoc (a * a + b * b), ← Rat.neg_add, ← r_two_mul, ← Rat.mul_assoc 2 a b,
    ← Rat.sub_eq_add_neg] at h
  have h1 := r_ar (c := 2 * a * b) h
  rwa [Rat.zero_add, Rat.sub_add_cancel] at h1

private theorem r_sq_add_le_two_sq (a b : Rat) :
    (a + b) * (a + b) ≤ 2 * (a * a) + 2 * (b * b) := by
  rw [r_sq_add_expand, r_two_mul (a * a), r_two_mul (b * b),
    ← Rat.add_assoc (a * a + a * a), Rat.add_assoc (a * a) (a * a) (b * b)]
  exact r_ar (r_al (r_two_ab_le a b))

private theorem r_frac_eq_frac (a b c d : Nat)
    (h : (Nat.ble 1 b && Nat.ble 1 d && (a * d == c * b)) = true) :
    OfNat.ofNat (α := Rat) a / OfNat.ofNat b = OfNat.ofNat c / OfNat.ofNat d := by
  have h1 := Bool.and_eq_true_iff.mp h
  have h2 := Bool.and_eq_true_iff.mp h1.1
  have hbp : (0 : Rat) < (b : Rat) := Rat.natCast_pos.mpr (Nat.le_of_ble_eq_true h2.1)
  have hdp : (0 : Rat) < (d : Rat) := Rat.natCast_pos.mpr (Nat.le_of_ble_eq_true h2.2)
  change (a : Rat) / (b : Rat) = (c : Rat) / (d : Rat)
  have hm : (a : Rat) * (d : Rat) = (c : Rat) * (b : Rat) := by
    rw [← Rat.natCast_mul, ← Rat.natCast_mul, beq_iff_eq.mp h1.2]
  have hbd := congrArg (· * ((b : Rat)⁻¹ * (d : Rat)⁻¹)) hm
  rw [r_mul_4 (a : Rat) (d : Rat) (b : Rat)⁻¹ (d : Rat)⁻¹,
      Rat.mul_comm (b : Rat)⁻¹ (d : Rat)⁻¹,
      r_mul_4 (c : Rat) (b : Rat) (d : Rat)⁻¹ (b : Rat)⁻¹,
      Rat.mul_inv_cancel _ (Rat.ne_of_gt hdp), Rat.mul_inv_cancel _ (Rat.ne_of_gt hbp),
      Rat.mul_one, Rat.mul_one, ← Rat.div_def, ← Rat.div_def] at hbd
  exact hbd

private theorem r_frac_mul_frac (a b c d p q : Nat)
    (h : (Nat.ble 1 b && Nat.ble 1 d && Nat.ble 1 q && (a * c * q == p * (b * d))) = true) :
    OfNat.ofNat (α := Rat) a / OfNat.ofNat b * (OfNat.ofNat c / OfNat.ofNat d) =
      OfNat.ofNat p / OfNat.ofNat q := by
  have h1 := Bool.and_eq_true_iff.mp h
  have h2 := Bool.and_eq_true_iff.mp h1.1
  have h3 := Bool.and_eq_true_iff.mp h2.1
  change (a : Rat) / (b : Rat) * ((c : Rat) / (d : Rat)) = (p : Rat) / (q : Rat)
  have hbd := Nat.mul_pos (Nat.le_of_ble_eq_true h3.1) (Nat.le_of_ble_eq_true h3.2)
  rw [Rat.div_def, Rat.div_def, r_mul_4 (a : Rat) (b : Rat)⁻¹ (c : Rat) (d : Rat)⁻¹,
    ← Rat.natCast_mul, Rat.mul_comm (b : Rat)⁻¹ (d : Rat)⁻¹, ← Rat.inv_mul_rev,
    ← Rat.natCast_mul, ← Rat.div_def]
  exact r_frac_eq_frac (a * c) (b * d) p q
    (Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨Nat.ble_eq.mpr hbd, h2.2⟩, h1.2⟩)

private theorem r_frac_add_any (a b c d p q : Nat)
    (h : (Nat.ble 1 b && Nat.ble 1 d && Nat.ble 1 q &&
      ((a * d + c * b) * q == p * (b * d))) = true) :
    OfNat.ofNat (α := Rat) a / OfNat.ofNat b + OfNat.ofNat c / OfNat.ofNat d =
      OfNat.ofNat p / OfNat.ofNat q := by
  have h1 := Bool.and_eq_true_iff.mp h
  have h2 := Bool.and_eq_true_iff.mp h1.1
  have h3 := Bool.and_eq_true_iff.mp h2.1
  have hbd : Nat.ble 1 (b * d) = true :=
    Nat.ble_eq.mpr (Nat.mul_pos (Nat.le_of_ble_eq_true h3.1) (Nat.le_of_ble_eq_true h3.2))
  have ha := r_frac_eq_frac a b (a * d) (b * d) (Bool.and_eq_true_iff.mpr
    ⟨Bool.and_eq_true_iff.mpr ⟨h3.1, hbd⟩,
     beq_iff_eq.mpr (by rw [Nat.mul_assoc, Nat.mul_comm d b])⟩)
  have hc := r_frac_eq_frac c d (c * b) (b * d) (Bool.and_eq_true_iff.mpr
    ⟨Bool.and_eq_true_iff.mpr ⟨h3.2, hbd⟩,
     beq_iff_eq.mpr (by rw [Nat.mul_assoc, Nat.mul_comm b d, ← Nat.mul_assoc])⟩)
  rw [ha, hc, r_frac_add_frac (a * d) (c * b) (b * d) (a * d + c * b) rfl]
  exact r_frac_eq_frac (a * d + c * b) (b * d) p q
    (Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨hbd, h2.2⟩, h1.2⟩)

private theorem u64_1024_le_one : (1024 : Rat) * u64 ≤ 1 := by
  have h1 := p2_m (by decide : (0 : Rat) ≤ 1024) r_u64_nn (p2_nat_le 1024 10 rfl)
    u64_le_pow2Z 0 rfl
  rwa [pow2Z_zero] at h1

private theorem u64_scale_nat_le (c b : Nat) (h : Nat.ble c (1024 * b) = true) :
    OfNat.ofNat (α := Rat) c * u64 ≤ OfNat.ofNat b := by
  change (c : Rat) * u64 ≤ (b : Rat)
  have h1 := r_mr (Rat.natCast_le_natCast.mpr (Nat.le_of_ble_eq_true h)) r_u64_nn
  rw [Rat.natCast_mul, Rat.mul_assoc, Rat.mul_comm (b : Rat) u64, ← Rat.mul_assoc] at h1
  exact r_tr h1 (r_mul_le_of_le_one u64_1024_le_one r_nn)

private theorem u64_scale_frac_le (c num den : Nat)
    (h : (Nat.ble 1 den && Nat.ble (c * den) (1024 * num)) = true) :
    OfNat.ofNat (α := Rat) c * u64 ≤ OfNat.ofNat num / OfNat.ofNat den := by
  have h1 := Bool.and_eq_true_iff.mp h
  change (c : Rat) * u64 ≤ (num : Rat) / (den : Rat)
  rw [rat_le_div_iff (Rat.natCast_pos.mpr (Nat.le_of_ble_eq_true h1.1)),
    r_mul_swap (c : Rat) u64 (den : Rat), ← Rat.natCast_mul]
  exact u64_scale_nat_le (c * den) num h1.2

private theorem p2_quarter_of_le {x : Rat} {a b : Int} (hx : x ≤ pow2Z a)
    (h : decide (a + 2 ≤ b) = true) : x ≤ (1 / 4) * pow2Z b := by
  have h1 : pow2Z (a + 2) ≤ pow2Z b := pow2Z_le_of_le (of_decide_eq_true h)
  rw [show pow2Z (a + 2) = 4 * pow2Z a by rw [Int.add_comm, pow2Z_add, pow2Z_2_eq]] at h1
  have h2 := r_ml h1 (r_frac_nn 1 4)
  rw [← Rat.mul_assoc, r_frac_mul_nat 1 4 4 1 rfl, Rat.one_mul] at h2
  exact r_tr hx h2

private theorem p2_nextUp_step {x y : Rat} {k : Int} (hk : decide ((-1072 : Int) ≤ k) = true)
    (hy0 : 0 ≤ y) (hy : y ≤ pow2Z k) (hx : x ≤ y + 4 * u64 * y + 4 * eta64) :
    x ≤ pow2Z (k + 1) := by
  have h1 : y + 4 * u64 * y ≤ (3 / 2) * pow2Z k := by
    have h4 := r_mr p2_4u_le_half hy0
    have hs := r_add_le hy (r_tr h4 (r_ml hy (r_frac_nn 1 2)))
    rwa [r_add_half] at hs
  exact r_tr hx (p2_add_3half_half h1
    (p2_half_of_le p2_4e_le (b := k) (by
      have := of_decide_eq_true hk; exact decide_eq_true this))
    (decide_eq_true (Int.le_refl _)))

private theorem ratPosPart_nn (x : Rat) : 0 ≤ ratPosPart x := by
  unfold ratPosPart; by_cases h : 0 ≤ x
  · rw [ite_eq_left h]; exact h
  · rw [ite_eq_right h]; exact Rat.le_refl

private theorem ratNegPart_nn (x : Rat) : 0 ≤ ratNegPart x := by
  unfold ratNegPart; by_cases h : x ≤ 0
  · rw [ite_eq_left h]; exact r_neg_nn h
  · rw [ite_eq_right h]; exact Rat.le_refl

private theorem nextUp_fadd_nn_tight {a b r : BitVec 64} {k : Int}
    (ha : f64IsFinite a = true) (hb : f64IsFinite b = true)
    (hrel : floatResultRel .d (UnpackedFloat.add .binary64 (unpackFloat .d a) (unpackFloat .d b)) r)
    (hnn : 0 ≤ f64ValRat a + f64ValRat b) (hle : f64ValRat a + f64ValRat b ≤ pow2Z k)
    (hk : decide (k ≤ 1021) = true) :
    f64IsFinite (ivNextUp r) = true ∧
    f64ValRat a + f64ValRat b ≤ f64ValRat (ivNextUp r) ∧
    f64ValRat (ivNextUp r) ≤
      (f64ValRat a + f64ValRat b) + 4 * u64 * (f64ValRat a + f64ValRat b) + 4 * eta64 := by
  have hbd : (f64ValRat a + f64ValRat b).abs ≤ pow2Z 1021 := by
    rw [r_abs_of_nonneg hnn]; exact r_tr hle (pow2Z_le_of_le (of_decide_eq_true hk))
  have ht := ivNextUp_fadd_tight ha hb hrel hbd
  exact ⟨ht.1, ht.2.1, by have h := ht.2.2; rwa [r_abs_of_nonneg hnn] at h⟩

private theorem nextUp_fmul_nn_tight {a b r : BitVec 64} {k : Int}
    (ha : f64IsFinite a = true) (hb : f64IsFinite b = true)
    (hrel : floatResultRel .d (UnpackedFloat.mul .binary64 (unpackFloat .d a) (unpackFloat .d b)) r)
    (hnn : 0 ≤ f64ValRat a * f64ValRat b) (hle : f64ValRat a * f64ValRat b ≤ pow2Z k)
    (hk : decide (k ≤ 1021) = true) :
    f64IsFinite (ivNextUp r) = true ∧
    f64ValRat a * f64ValRat b ≤ f64ValRat (ivNextUp r) ∧
    f64ValRat (ivNextUp r) ≤
      (f64ValRat a * f64ValRat b) + 4 * u64 * (f64ValRat a * f64ValRat b) + 4 * eta64 := by
  have hbd : (f64ValRat a * f64ValRat b).abs ≤ pow2Z 1021 := by
    rw [r_abs_of_nonneg hnn]; exact r_tr hle (pow2Z_le_of_le (of_decide_eq_true hk))
  have ht := ivNextUp_fmul_tight ha hb hrel hbd
  exact ⟨ht.1, ht.2.1, by have h := ht.2.2; rwa [r_abs_of_nonneg hnn] at h⟩

private theorem r_mul_sq_le_two_of_pen {l1 rho sqB l0 M : Rat}
    (hl1 : 0 ≤ l1) (hl0 : 0 ≤ l0) (h : l1 + (rho / 2) * sqB + l0 ≤ M) :
    rho * sqB ≤ 2 * M := by
  have h2 := r_ml (r_le_of_add_nn_l (r_le_of_add_nn_r h hl0) hl1) (by decide : (0 : Rat) ≤ 2)
  rwa [r_div_two_eq, Rat.mul_assoc (1 / 2), ← Rat.mul_assoc 2 (1 / 2),
    r_nat_mul_frac 2 1 2 1 rfl, Rat.one_mul] at h2

/-! ## 1. Pure Sound-Rounding & Primal Tightness Helpers (`<= std3`) -/

public theorem sound_nextUp_fadd {a b r : BitVec 64}
    (ha : f64IsFinite a = true) (hb : f64IsFinite b = true)
    (hrel : floatResultRel .d (UnpackedFloat.add .binary64 (unpackFloat .d a) (unpackFloat .d b)) r)
    (hf : f64IsFinite (ivNextUp r) = true) :
    f64ValRat a + f64ValRat b ≤ f64ValRat (ivNextUp r) := by
  have h := fadd_nearestOrOverflow ha hb
  have hseq : r = f64Add a b := floatResultRel_eq_pack_of_res_not_nan hrel h.1
  exact hseq ▸ le_ivNextUp_of_nearestOrOverflow h.2 (hseq ▸ hf)

public theorem sound_nextDn_fadd {a b r : BitVec 64}
    (ha : f64IsFinite a = true) (hb : f64IsFinite b = true)
    (hrel : floatResultRel .d (UnpackedFloat.add .binary64 (unpackFloat .d a) (unpackFloat .d b)) r)
    (hf : f64IsFinite (ivNextDn r) = true) :
    f64ValRat (ivNextDn r) ≤ f64ValRat a + f64ValRat b := by
  have h := fadd_nearestOrOverflow ha hb
  have hseq : r = f64Add a b := floatResultRel_eq_pack_of_res_not_nan hrel h.1
  exact hseq ▸ ivNextDn_le_of_nearestOrOverflow h.2 (hseq ▸ hf)

public theorem sound_nextUp_fsub {a b r : BitVec 64}
    (ha : f64IsFinite a = true) (hb : f64IsFinite b = true)
    (hrel : floatResultRel .d (UnpackedFloat.sub .binary64 (unpackFloat .d a) (unpackFloat .d b)) r)
    (hf : f64IsFinite (ivNextUp r) = true) :
    f64ValRat a - f64ValRat b ≤ f64ValRat (ivNextUp r) := by
  have h := fsub_nearestOrOverflow ha hb
  have hseq : r = f64Sub a b := floatResultRel_eq_pack_of_res_not_nan hrel h.1
  exact hseq ▸ le_ivNextUp_of_nearestOrOverflow h.2 (hseq ▸ hf)

public theorem sound_nextDn_fsub {a b r : BitVec 64}
    (ha : f64IsFinite a = true) (hb : f64IsFinite b = true)
    (hrel : floatResultRel .d (UnpackedFloat.sub .binary64 (unpackFloat .d a) (unpackFloat .d b)) r)
    (hf : f64IsFinite (ivNextDn r) = true) :
    f64ValRat (ivNextDn r) ≤ f64ValRat a - f64ValRat b := by
  have h := fsub_nearestOrOverflow ha hb
  have hseq : r = f64Sub a b := floatResultRel_eq_pack_of_res_not_nan hrel h.1
  exact hseq ▸ ivNextDn_le_of_nearestOrOverflow h.2 (hseq ▸ hf)

public theorem sound_nextUp_fmul {a b r : BitVec 64}
    (ha : f64IsFinite a = true) (hb : f64IsFinite b = true)
    (hrel : floatResultRel .d (UnpackedFloat.mul .binary64 (unpackFloat .d a) (unpackFloat .d b)) r)
    (hf : f64IsFinite (ivNextUp r) = true) :
    f64ValRat a * f64ValRat b ≤ f64ValRat (ivNextUp r) := by
  have h := fmul_nearestOrOverflow ha hb
  have hseq : r = f64Mul a b := floatResultRel_eq_pack_of_res_not_nan hrel h.1
  exact hseq ▸ le_ivNextUp_of_nearestOrOverflow h.2 (hseq ▸ hf)

public theorem sound_nextDn_fmul {a b r : BitVec 64}
    (ha : f64IsFinite a = true) (hb : f64IsFinite b = true)
    (hrel : floatResultRel .d (UnpackedFloat.mul .binary64 (unpackFloat .d a) (unpackFloat .d b)) r)
    (hf : f64IsFinite (ivNextDn r) = true) :
    f64ValRat (ivNextDn r) ≤ f64ValRat a * f64ValRat b := by
  have h := fmul_nearestOrOverflow ha hb
  have hseq : r = f64Mul a b := floatResultRel_eq_pack_of_res_not_nan hrel h.1
  exact hseq ▸ ivNextDn_le_of_nearestOrOverflow h.2 (hseq ▸ hf)

public theorem sound_nextUp_fdiv {a b r : BitVec 64}
    (ha : f64IsFinite a = true) (hb : f64IsFinite b = true) (hb0 : f64ValRat b ≠ 0)
    (hrel : floatResultRel .d (UnpackedFloat.div .binary64 (unpackFloat .d a) (unpackFloat .d b)) r)
    (hf : f64IsFinite (ivNextUp r) = true) :
    f64ValRat a / f64ValRat b ≤ f64ValRat (ivNextUp r) := by
  have h := fdiv_nearestOrOverflow ha hb hb0
  have hseq : r = f64Div a b := floatResultRel_eq_pack_of_res_not_nan hrel h.1
  exact hseq ▸ le_ivNextUp_of_nearestOrOverflow h.2 (hseq ▸ hf)

private theorem ivNextDn_ne_pinf (x : BitVec 64) : ivNextDn x ≠ 0x7FF0000000000000#64 := by
  unfold ivNextDn; dsimp only
  split
  · decide
  · rename_i h1
    split
    · rename_i h2; rw [beq_iff_eq.mp h2]; decide
    · split
      · decide
      · split
        · intro heq
          have hx : x = 0x7FF0000000000001#64 := by
            have := congrArg (· + 1#64) heq; rwa [BitVec.sub_add_cancel] at this
          rw [hx] at h1; exact h1 (by decide)
        · rename_i h4
          intro heq
          have hx : x = 0x7FEFFFFFFFFFFFFF#64 := by
            have := congrArg (· - 1#64) heq; rwa [BitVec.add_sub_cancel] at this
          rw [hx] at h4; exact h4 rfl

private theorem ivNextUp_ne_ninf (x : BitVec 64) : ivNextUp x ≠ 0xFFF0000000000000#64 := by
  unfold ivNextUp; dsimp only
  split
  · decide
  · rename_i h1
    split
    · rename_i h2; rw [beq_iff_eq.mp h2]; decide
    · split
      · decide
      · split
        · split
          · decide
          · intro heq
            have hx : x = 0xFFF0000000000001#64 := by
              have := congrArg (· + 1#64) heq; rwa [BitVec.sub_add_cancel] at this
            rw [hx] at h1; exact h1 (by decide)
        · rename_i h4
          intro heq
          have hx : x = 0xFFEFFFFFFFFFFFFF#64 := by
            have := congrArg (· - 1#64) heq; rwa [BitVec.add_sub_cancel] at this
          rw [hx] at h4; exact h4 rfl

private theorem unpack_ne_pinf_of_ne {b : BitVec 64} (hne : b ≠ 0x7FF0000000000000#64) :
    unpackFloat .d b ≠ .infinity .positive := fun hu =>
  hne ((fcmpLeaf_eq_pinf_iff b).mp (by unfold fcmpLeaf; rw [hu, unpack_pinf]; rfl))

private theorem unpack_ne_ninf_of_ne {b : BitVec 64} (hne : b ≠ 0xFFF0000000000000#64) :
    unpackFloat .d b ≠ .infinity .negative := fun hu =>
  hne ((fcmpLeaf_eq_ninf_iff b).mp (by unfold fcmpLeaf; rw [hu, unpack_ninf]; rfl))

private theorem unpack_pos_of_valRat_pos {a : BitVec 64}
    (ha : f64IsFinite a = true) (hpos : 0 < f64ValRat a) :
    ∃ m e hm, unpackFloat .d a = .finite .positive m e hm := by
  have hfa : (unpackFloat .d a).isFinite = true := by rwa [← f64IsFinite_iff_isFinite]
  have hva := unpacked_finite_val_eq a (unpackFloat .d a) rfl hfa
  cases hu : unpackFloat .d a with
  | notANumber | infinity _ => rw [hu] at hfa; cases hfa
  | zero s =>
    rw [hu] at hva; change some (0 : Rat) = some _ at hva
    exact absurd ((Option.some.inj hva).symm ▸ hpos) (by decide)
  | finite s m e hm =>
    rw [hu] at hva
    cases s with
    | positive => exact ⟨m, e, hm, rfl⟩
    | negative =>
      exfalso
      change some (-1 * (m : Rat) * pow2Z e) = some _ at hva
      have heq := Option.some.inj hva
      rw [Rat.mul_assoc, r_neg_one_mul] at heq
      have hmPos : (0 : Rat) < (m : Rat) :=
        rat_lt_of_lt_of_le (by decide : (0 : Rat) < 1) (Rat.natCast_le_natCast.mpr hm)
      have hprod := rat_mul_pos hmPos (pow2Z_pos e)
      exact Rat.not_le.mpr hpos (heq ▸ r_neg_nonpos (Rat.le_of_lt hprod))

private theorem unpacked_sub_nan_right (ua : UnpackedFloat) :
    UnpackedFloat.sub .binary64 ua .notANumber = .notANumber := by
  cases ua <;> rfl

private theorem unpacked_sub_pinf_not_pinf {ub : UnpackedFloat} (hnb : ub ≠ .infinity .positive)
    (hnn : ub ≠ .notANumber) :
    UnpackedFloat.sub .binary64 (.infinity .positive) ub = .infinity .positive := by
  cases ub with
  | notANumber => exact absurd rfl hnn
  | infinity sb => cases sb with | positive => exact absurd rfl hnb | negative => rfl
  | zero _ => rfl
  | finite _ _ _ _ => rfl

private theorem unpacked_sub_ninf_right {ua : UnpackedFloat} (hna : ua ≠ .infinity .negative)
    (hnn : ua ≠ .notANumber) :
    UnpackedFloat.sub .binary64 ua (.infinity .negative) = .infinity .positive := by
  cases ua with
  | notANumber => exact absurd rfl hnn
  | infinity sa => cases sa with | negative => exact absurd rfl hna | positive => rfl
  | zero _ => rfl
  | finite _ _ _ _ => rfl

private theorem f64IsFinite_operands_of_nextUp_sub {a b r : BitVec 64}
    (hrel : floatResultRel .d (UnpackedFloat.sub .binary64 (unpackFloat .d a) (unpackFloat .d b)) r)
    (hf : f64IsFinite (ivNextUp r) = true)
    (haNe : a ≠ 0xFFF0000000000000#64) (hbNe : b ≠ 0x7FF0000000000000#64) :
    f64IsFinite a = true ∧ f64IsFinite b = true := by
  rw [f64IsFinite_iff_isFinite a, f64IsFinite_iff_isFinite b]
  have hna := unpack_ne_ninf_of_ne haNe
  have hnb := unpack_ne_pinf_of_ne hbNe
  have hBadNan : UnpackedFloat.sub .binary64 (unpackFloat .d a) (unpackFloat .d b) ≠ .notANumber :=
    fun h => by
      rw [h] at hrel; unfold floatResultRel at hrel
      rw [f64IsFinite_ivNextUp_false_of_nan hrel] at hf; cases hf
  have hBadPinf :
      UnpackedFloat.sub .binary64 (unpackFloat .d a) (unpackFloat .d b) ≠ .infinity .positive :=
    fun h => by
      rw [h] at hrel
      have hpi : r = 0x7FF0000000000000#64 := floatResultRel_eq_pack_of_res_not_nan hrel rfl
      rw [hpi] at hf; exact absurd hf (by decide)
  have haNotNan : unpackFloat .d a ≠ .notANumber := fun h => hBadNan (by rw [h]; rfl)
  have hbNotNan : unpackFloat .d b ≠ .notANumber :=
    fun h => hBadNan (by rw [h]; exact unpacked_sub_nan_right _)
  have haFin : (unpackFloat .d a).isFinite = true := by
    cases hua : unpackFloat .d a with
    | notANumber => exact absurd hua haNotNan
    | infinity sa =>
      cases sa with
      | negative => exact absurd hua hna
      | positive => exact absurd (hua ▸ unpacked_sub_pinf_not_pinf hnb hbNotNan) hBadPinf
    | zero _ => rfl
    | finite _ _ _ _ => rfl
  have hbFin : (unpackFloat .d b).isFinite = true := by
    cases hub : unpackFloat .d b with
    | notANumber => exact absurd hub hbNotNan
    | infinity sb =>
      cases sb with
      | positive => exact absurd hub hnb
      | negative => exact absurd (hub ▸ unpacked_sub_ninf_right hna haNotNan) hBadPinf
    | zero _ => rfl
    | finite _ _ _ _ => rfl
  exact ⟨haFin, hbFin⟩

private theorem f64IsFinite_rhs_of_nextDn_pos_mul {a b r : BitVec 64}
    (ha : f64IsFinite a = true) (haPos : 0 < f64ValRat a)
    (hrel : floatResultRel .d (UnpackedFloat.mul .binary64 (unpackFloat .d a) (unpackFloat .d b)) r)
    (hf : f64IsFinite (ivNextDn r) = true) (hbNe : b ≠ 0x7FF0000000000000#64) :
    f64IsFinite b = true := by
  obtain ⟨m, e, hm, hua⟩ := unpack_pos_of_valRat_pos ha haPos
  have hnb : unpackFloat .d b ≠ .infinity .positive := unpack_ne_pinf_of_ne hbNe
  rw [f64IsFinite_iff_isFinite b]
  cases hub : unpackFloat .d b with
  | notANumber =>
    rw [hua, hub] at hrel; unfold UnpackedFloat.mul floatResultRel at hrel
    rw [f64IsFinite_ivNextDn_false_of_nan hrel] at hf; cases hf
  | infinity sb =>
    cases sb with
    | positive => exact absurd hub hnb
    | negative =>
      rw [hua, hub] at hrel
      have hni : r = 0xFFF0000000000000#64 :=
        floatResultRel_eq_pack_of_res_not_nan hrel (by unfold UnpackedFloat.mul; rfl)
      rw [hni] at hf; exact absurd hf (by decide)
  | zero _ | finite _ _ _ _ => rfl

private theorem f64IsFinite_lhs_of_nextUp_pos_div {a b r : BitVec 64}
    (hb : f64IsFinite b = true) (hbPos : 0 < f64ValRat b)
    (hrel : floatResultRel .d (UnpackedFloat.div .binary64 (unpackFloat .d a) (unpackFloat .d b)) r)
    (hf : f64IsFinite (ivNextUp r) = true) (haNe : a ≠ 0xFFF0000000000000#64) :
    f64IsFinite a = true := by
  obtain ⟨m, e, hm, hub⟩ := unpack_pos_of_valRat_pos hb hbPos
  have hna : unpackFloat .d a ≠ .infinity .negative := unpack_ne_ninf_of_ne haNe
  rw [f64IsFinite_iff_isFinite a]
  cases hua : unpackFloat .d a with
  | notANumber =>
    rw [hua, hub] at hrel; unfold UnpackedFloat.div floatResultRel at hrel
    rw [f64IsFinite_ivNextUp_false_of_nan hrel] at hf; cases hf
  | infinity sa =>
    cases sa with
    | negative => exact absurd hua hna
    | positive =>
      rw [hua, hub] at hrel
      have hpi : r = 0x7FF0000000000000#64 :=
        floatResultRel_eq_pack_of_res_not_nan hrel (by unfold UnpackedFloat.div; rfl)
      rw [hpi] at hf; exact absurd hf (by decide)
  | zero _ | finite _ _ _ _ => rfl

private theorem decodeLoBound_cases {loBit : BitVec 64} {loOpt : Option Rat}
    (h : decodeLoBound loBit = some loOpt) :
    (f64IsFinite loBit = true ∧ loOpt = some (f64ValRat loBit)) ∨
    (loBit = 0xFFF0000000000000#64 ∧ loOpt = none) := by
  unfold decodeLoBound at h
  cases hf : f64IsFinite loBit <;> rw [hf] at h
  · simp only [Bool.false_eq_true, ↓reduceIte] at h
    cases hni : (loBit == 0xFFF0000000000000#64) <;> rw [hni] at h
    · cases h
    · exact Or.inr ⟨beq_iff_eq.mp hni, (Option.some.inj h).symm⟩
  · exact Or.inl ⟨rfl, (Option.some.inj h).symm⟩

private theorem decodeHiBound_cases {hiBit : BitVec 64} {hiOpt : Option Rat}
    (h : decodeHiBound hiBit = some hiOpt) :
    (f64IsFinite hiBit = true ∧ hiOpt = some (f64ValRat hiBit)) ∨
    (hiBit = 0x7FF0000000000000#64 ∧ hiOpt = none) := by
  unfold decodeHiBound at h
  cases hf : f64IsFinite hiBit <;> rw [hf] at h
  · simp only [Bool.false_eq_true, ↓reduceIte] at h
    cases hpi : (hiBit == 0x7FF0000000000000#64) <;> rw [hpi] at h
    · cases h
    · exact Or.inr ⟨beq_iff_eq.mp hpi, (Option.some.inj h).symm⟩
  · exact Or.inl ⟨rfl, (Option.some.inj h).symm⟩

public theorem loSat_of_fcmpLe {loBit bj : BitVec 64} {loOpt : Option Rat}
    (hdec : decodeLoBound loBit = some loOpt) (hbF : f64IsFinite bj = true)
    (hle : fcmpLeaf .le .d loBit bj = true) : loSat loOpt (f64ValRat bj) := by
  rcases decodeLoBound_cases hdec with ⟨hf, rfl⟩ | ⟨_, rfl⟩
  · exact (fcmpLeaf_eq_rat_le hf hbF).mp hle
  · trivial

public theorem hiSat_of_fcmpLe {hiBit bj : BitVec 64} {hiOpt : Option Rat}
    (hdec : decodeHiBound hiBit = some hiOpt) (hbF : f64IsFinite bj = true)
    (hle : fcmpLeaf .le .d bj hiBit = true) : hiSat hiOpt (f64ValRat bj) := by
  rcases decodeHiBound_cases hdec with ⟨hf, rfl⟩ | ⟨_, rfl⟩
  · exact (fcmpLeaf_eq_rat_le hbF hf).mp hle
  · trivial

public theorem fcmpLe_of_loSat {loBit bj : BitVec 64} {loOpt : Option Rat}
    (hdec : decodeLoBound loBit = some loOpt) (hbF : f64IsFinite bj = true)
    (hsat : loSat loOpt (f64ValRat bj)) : fcmpLeaf .le .d loBit bj = true := by
  rcases decodeLoBound_cases hdec with ⟨hf, rfl⟩ | ⟨rfl, rfl⟩
  · exact (fcmpLeaf_eq_rat_le hf hbF).mpr hsat
  · exact fcmpLeaf_ninf_le hbF

public theorem fcmpLe_of_hiSat {hiBit bj : BitVec 64} {hiOpt : Option Rat}
    (hdec : decodeHiBound hiBit = some hiOpt) (hbF : f64IsFinite bj = true)
    (hsat : hiSat hiOpt (f64ValRat bj)) : fcmpLeaf .le .d bj hiBit = true := by
  rcases decodeHiBound_cases hdec with ⟨hf, rfl⟩ | ⟨rfl, rfl⟩
  · exact (fcmpLeaf_eq_rat_le hbF hf).mpr hsat
  · exact fcmpLeaf_le_pinf hbF

public theorem f64IsFinite_pinf_false : f64IsFinite 0x7FF0000000000000#64 = false := by decide
public theorem f64IsFinite_half : f64IsFinite 0x3FE0000000000000#64 = true := by decide
public theorem f64IsFinite_two : f64IsFinite 0x4000000000000000#64 = true := by decide

public theorem pow2Z_12_eq : pow2Z 12 = 4096 := by
  change pow2Z ((12 : Nat) : Int) = _; rw [pow2Z_ofNat_eq 12]; decide
public theorem pow2Z_20_eq : pow2Z 20 = 1048576 := by
  change pow2Z ((20 : Nat) : Int) = _; rw [pow2Z_ofNat_eq 20]; decide
public theorem pow2Z_15_eq : pow2Z 15 = 32768 := by
  change pow2Z ((15 : Nat) : Int) = _; rw [pow2Z_ofNat_eq 15]; decide
public theorem pow2Z_neg4_eq : pow2Z (-4) = 1 / 16 := by
  have h1 : pow2Z (-4) * pow2Z 4 = 1 := by rw [← pow2Z_add]; rfl
  rw [pow2Z_4_eq] at h1; have h2 := congrArg (· * (1 / 16 : Rat)) h1
  rwa [Rat.mul_assoc, r_nat_mul_frac 16 1 16 1 rfl, Rat.mul_one, Rat.one_mul] at h2
public theorem pow2Z_neg5_eq : pow2Z (-5) = 1 / 32 := by
  have h1 : pow2Z (-5) * pow2Z 5 = 1 := by rw [← pow2Z_add]; rfl
  rw [pow2Z_5_eq] at h1; have h2 := congrArg (· * (1 / 32 : Rat)) h1
  rwa [Rat.mul_assoc, r_nat_mul_frac 32 1 32 1 rfl, Rat.mul_one, Rat.one_mul] at h2

private theorem pow2Z_nn (k : Int) : (0 : Rat) ≤ pow2Z k := Rat.le_of_lt (pow2Z_pos k)
private theorem rat_half_pos : (0 : Rat) < 1 / 2 := pow2Z_neg_one ▸ pow2Z_pos (-1)
private theorem rat_half_nn : (0 : Rat) ≤ 1 / 2 := Rat.le_of_lt rat_half_pos

private theorem ratSq_abs (x : Rat) : ratSq x.abs = ratSq x := by
  unfold ratSq; rw [rat_abs_eq]; by_cases h : 0 ≤ x
  · rw [ite_eq_left h]
  · rw [ite_eq_right h]; exact r_neg_mul_neg x x

private theorem ratSq_le_of_abs_le {x b : Rat} (h : x.abs ≤ b) : ratSq x ≤ ratSq b := by
  rw [← ratSq_abs]; exact rat_mul_le_mul (rat_abs_nonneg _) (rat_abs_nonneg _) h h

private theorem pow2Z_step_mul (k m : Int) (h : k + 1 = m) :
    pow2Z m = 2 * pow2Z k := h ▸ pow2Z_add_one k

private theorem pow2Z_4u_le : 4 * u64 ≤ 1 / 16 := u64_scale_frac_le 4 1 16 rfl

private theorem pow2Z_add_20e_le : pow2Z (-1056) + 20 * eta64 ≤ pow2Z (-1053) :=
  p2_s Rat.le_refl (p2_m (r_nn (n := 20)) r_eta_nn (p2_nat_le 20 5 rfl) eta64_le_pow2Z (-1070) rfl)
    (-1053) rfl

private theorem l1_mul_abs_eq (a b x : Rat) :
    (if 0 < x then a else b) * x.abs = a * ratPosPart x + b * ratNegPart x := by
  unfold ratPosPart ratNegPart; rw [rat_abs_eq]
  by_cases hpos : 0 < x
  · simp only [hpos, Rat.le_of_lt hpos, Rat.not_le.mpr hpos, ↓reduceIte, Rat.mul_zero, Rat.add_zero]
  · have hxle : x ≤ 0 := Rat.not_lt.mp hpos
    by_cases h0 : 0 ≤ x
    · have hx0 : x = 0 := Rat.le_antisymm hxle h0
      subst hx0
      simp only [hpos, h0, ↓reduceIte, show -(0 : Rat) = 0 from rfl, Rat.mul_zero, Rat.add_zero]
    · simp only [hpos, h0, hxle, ↓reduceIte, Rat.mul_zero, Rat.zero_add]

private theorem rat_abs_le_add_of_bounds {x y d : Rat} (h1 : x - d ≤ y) (h2 : y ≤ x + d) :
    y.abs ≤ x.abs + d := r_abs_of_band Rat.le_refl h1 h2

private theorem boxFeas_abs_le {P : UnifiedProb} {loVal hiVal : RVec P.p}
    {hlo : ∀ j, P.lo j = some (loVal j)} {hhi : ∀ j, P.hi j = some (hiVal j)}
    {hcurv : ∀ j : Fin P.p, 0 < finSum (fun i => ratSq (P.X i j)) + P.rho j}
    {R : BwenBoxRegime (P.toBwenProblem loVal hiVal hlo hhi hcurv)}
    {β : RVec P.p} (hβ : P.BoxFeas β) (q : Fin P.p) : (β q).abs ≤ R.M_β := by
  have hq := hβ q; rw [hlo q, hhi q] at hq
  have hloB := (R.hbox q).1; have hhiB := (R.hbox q).2
  rw [rat_abs_le_iff] at hloB hhiB ⊢
  exact ⟨Rat.le_trans hloB.1 hq.1, Rat.le_trans hq.2 hhiB.2⟩

public theorem finSum_abs_le {k : Nat} (f : Fin k → Rat) :
    (finSum f).abs ≤ finSum (fun i => (f i).abs) := by
  rw [rat_abs_le_iff]
  constructor
  · have hneg : -finSum (fun i => (f i).abs) = finSum (fun i => -(f i).abs) := by
      have h1 : finSum (fun i => -(f i).abs) = (-1) * finSum (fun i => (f i).abs) := by
        rw [← finSum_mul_left]; exact finSum_congr fun i => (r_neg_one_mul _).symm
      rw [h1, r_neg_one_mul]
    rw [hneg]
    exact finSum_le fun i => ((rat_abs_le_iff (x := f i) (b := (f i).abs)).mp Rat.le_refl).1
  · exact finSum_le fun i => ((rat_abs_le_iff (x := f i) (b := (f i).abs)).mp Rat.le_refl).2

public theorem leaf_primal_res_partial_abs {P : UnifiedProb} {loVal hiVal : RVec P.p}
    {hlo : ∀ j, P.lo j = some (loVal j)} {hhi : ∀ j, P.hi j = some (hiVal j)}
    {hcurv : ∀ j : Fin P.p, 0 < finSum (fun i => ratSq (P.X i j)) + P.rho j}
    {R : BwenBoxRegime (P.toBwenProblem loVal hiVal hlo hhi hcurv)}
    {β : RVec P.p} (hβ : P.BoxFeas β) (i : Fin P.n) (k : Nat) (hk : k ≤ P.p) :
    (P.y i - rangeSum 0 k (fun q => P.X i q * β q)).abs ≤ R.M_r := by
  let _ := hk
  have hsum : (rangeSum 0 k (fun q => P.X i q * β q)).abs ≤ (P.p : Rat) * R.M_X * R.M_β := by
    have h1 := finSum_abs_le (fun q : Fin P.p =>
      if 0 ≤ q.val ∧ q.val < k then P.X i q * β q else 0)
    have h2 : finSum (fun q : Fin P.p =>
        (if 0 ≤ q.val ∧ q.val < k then P.X i q * β q else 0).abs) ≤
        finSum (fun _ : Fin P.p => R.M_X * R.M_β) := by
      refine finSum_le fun q => ?_
      by_cases hqk : 0 ≤ q.val ∧ q.val < k
      · simp only [hqk.1, hqk.2, and_self, ↓reduceIte, rat_abs_mul]
        exact rat_mul_le_mul (rat_abs_nonneg _) (rat_abs_nonneg _) (R.hX i q) (boxFeas_abs_le hβ q)
      · simp only [hqk, ↓reduceIte]
        have : (0 : Rat).abs = 0 := by decide
        rw [this]; exact Rat.mul_nonneg R.hMX R.hMβ
    rw [finSum_const, ← Rat.mul_assoc] at h2
    exact Rat.le_trans h1 h2
  unfold BwenBoxRegime.M_r
  exact r_abs_sub (R.hy i) hsum

public theorem leaf_primal_prod_abs {P : UnifiedProb} {loVal hiVal : RVec P.p}
    {hlo : ∀ j, P.lo j = some (loVal j)} {hhi : ∀ j, P.hi j = some (hiVal j)}
    {hcurv : ∀ j : Fin P.p, 0 < finSum (fun i => ratSq (P.X i j)) + P.rho j}
    {R : BwenBoxRegime (P.toBwenProblem loVal hiVal hlo hhi hcurv)}
    {β : RVec P.p} (hβ : P.BoxFeas β) (i : Fin P.n) (j : Fin P.p) :
    (P.X i j * β j).abs ≤ R.M_r := by
  have h1 : (P.X i j * β j).abs ≤ R.M_X * R.M_β := by
    rw [rat_abs_mul]
    exact rat_mul_le_mul (rat_abs_nonneg _) (rat_abs_nonneg _) (R.hX i j) (boxFeas_abs_le hβ j)
  have hp1 : (1 : Rat) ≤ (P.p : Rat) := Rat.natCast_le_natCast.mpr R.hDims.2.2.1
  have h2 := Rat.mul_le_mul_of_nonneg_right hp1 (Rat.mul_nonneg R.hMX R.hMβ)
  rw [Rat.one_mul, ← Rat.mul_assoc] at h2
  unfold BwenBoxRegime.M_r
  exact r_tr (r_tr h1 h2) (r_le_add_l R.hMy)

private theorem res_abs_le_Mr {P : UnifiedProb} {loVal hiVal : RVec P.p}
    {hlo : ∀ j, P.lo j = some (loVal j)} {hhi : ∀ j, P.hi j = some (hiVal j)}
    {hcurv : ∀ j : Fin P.p, 0 < finSum (fun i => ratSq (P.X i j)) + P.rho j}
    {R : BwenBoxRegime (P.toBwenProblem loVal hiVal hlo hhi hcurv)}
    {β : RVec P.p} (hβ : P.BoxFeas β) (i : Fin P.n) : (P.res β i).abs ≤ R.M_r := by
  have h := leaf_primal_res_partial_abs (R := R) hβ i P.p (Nat.le_refl P.p)
  have heq : P.y i - rangeSum 0 P.p (fun q => P.X i q * β q) = P.res β i := by
    unfold UnifiedProb.res vecSub UnifiedProb.matVec rangeSum
    congr 1; exact finSum_congr fun q => by
      have : 0 ≤ q.val ∧ q.val < P.p := ⟨Nat.zero_le _, q.isLt⟩; simp [this]
  rwa [heq] at h

private theorem primal_res_err_bounds {P : UnifiedProb} {lam0 loVal hiVal : RVec P.p}
    {hlo : ∀ j, P.lo j = some (loVal j)} {hhi : ∀ j, P.hi j = some (hiVal j)}
    {hcurv : ∀ j : Fin P.p, 0 < finSum (fun i => ratSq (P.X i j)) + P.rho j}
    {R : BwenBoxRegime (P.toBwenProblem loVal hiVal hlo hhi hcurv)}
    (hL0 : L0ValidProb P lam0) :
    let Δr := l0LeafPrimalResErr R
    0 ≤ Δr ∧ Δr ≤ (1 / 16) * R.M_r + pow2Z (-1057) ∧
    R.M_r + Δr ≤ pow2Z 414 ∧ ratSq (R.M_r + Δr) ≤ pow2Z 828 := by
  intro Δr
  have hMr413 : R.M_r ≤ pow2Z 413 := (l0_regime_pow2_bounds R hL0.2.2.1).1
  have hpLe : (P.p : Rat) ≤ pow2Z 12 := pow2Z_12_eq ▸ Rat.natCast_le_natCast.mpr hL0.2.2.1
  have h20 : (20 : Rat) ≤ pow2Z 5 := p2_nat_le 20 5 rfl
  have h20pu : (P.p : Rat) * (20 * u64) ≤ 1 / 16 :=
    r_tr (p2_m r_nn (r_cu_nn 20) hpLe (p2_m (r_nn (n := 20)) r_u64_nn h20 u64_le_pow2Z (-48) rfl)
      (-36) rfl) (pow2Z_neg4_eq ▸ pow2Z_le_of_le (by decide))
  have h20pe : (P.p : Rat) * (20 * eta64) ≤ pow2Z (-1057) :=
    p2_m r_nn (r_ce_nn 20) hpLe (p2_m (r_nn (n := 20)) r_eta_nn h20 eta64_le_pow2Z (-1070) rfl)
      (-1057) rfl
  have hΔrNN : 0 ≤ Δr :=
    r_mn r_nn (r_an (r_mn (r_cu_nn 20) R.M_r_nonneg) (r_ce_nn 20))
  have hΔrLe : Δr ≤ (1 / 16) * R.M_r + pow2Z (-1057) := by
    dsimp only [Δr, l0LeafPrimalResErr]
    rw [Rat.mul_add, ← Rat.mul_assoc (P.p : Rat) (20 * u64) R.M_r]
    exact r_add_le (r_mr h20pu R.M_r_nonneg) h20pe
  have hMrΔ414 : R.M_r + Δr ≤ pow2Z 414 := by
    have h1 : R.M_r + (1 / 16) * R.M_r ≤ (3 / 2) * pow2Z 413 := by
      have h17 : R.M_r + (1 / 16) * R.M_r = (17 / 16) * R.M_r := by
        rw [← r_frac_add_nat 1 16 1 17 rfl, Rat.add_comm, Rat.add_mul, Rat.one_mul]
      rw [h17]
      exact rat_mul_le_mul (r_frac_nn 17 16) R.M_r_nonneg (r_frac_le_frac 17 16 3 2 rfl) hMr413
    have h2 := p2_add_3half_half h1
      (p2_half_of_le (a := -1057) Rat.le_refl (b := 413) rfl) (b := 414) rfl
    exact r_tr (r_al hΔrLe) (by rw [← Rat.add_assoc]; exact h2)
  have hMrΔNN : 0 ≤ R.M_r + Δr := r_an R.M_r_nonneg hΔrNN
  exact ⟨hΔrNN, hΔrLe, hMrΔ414, p2_m hMrΔNN hMrΔNN hMrΔ414 hMrΔ414 828 rfl⟩

private theorem fit_row_err_small_alg {Mr Δr : Rat} (hMr : 0 ≤ Mr) (hΔ : 0 ≤ Δr)
    (hΔLe : Δr ≤ (1 / 16) * Mr + pow2Z (-1057)) :
    2 * Mr * Δr + ratSq Δr + 4 * u64 * ratSq (Mr + Δr) + 4 * eta64 ≤
      (1 / 3) * ratSq (Mr + Δr) + 5 * eta64 := by
  let c := pow2Z (-1057)
  have hMrSqLe : ratSq Mr ≤ ratSq (Mr + Δr) :=
    rat_mul_le_mul hMr hMr (r_le_add_r hΔ) (r_le_add_r hΔ)
  have hamgm : 2 * Mr * c ≤ (1 / 8) * ratSq Mr + 8 * ratSq c := by
    have h0 := r_ml (r_two_ab_le ((1 / 2) * Mr) (4 * c)) (r_frac_nn 1 2)
    have hL : (1 / 2) * (2 * ((1 / 2) * Mr) * (4 * c)) = 2 * Mr * c := by
      rw [← Rat.mul_assoc (1 / 2) (2 * ((1 / 2) * Mr)) (4 * c),
        ← Rat.mul_assoc (1 / 2) 2 ((1 / 2) * Mr), r_frac_mul_nat 1 2 2 1 rfl, Rat.one_mul,
        r_mul_4 (1 / 2) Mr 4 c, r_frac_mul_nat 1 2 4 2 rfl, Rat.mul_assoc]
    have hR : (1 / 2) * (((1 / 2) * Mr) * ((1 / 2) * Mr) + (4 * c) * (4 * c)) =
        (1 / 8) * ratSq Mr + 8 * ratSq c := by
      unfold ratSq
      rw [Rat.mul_add, r_mul_4 (1 / 2) Mr (1 / 2) Mr, r_mul_4 4 c 4 c,
        r_frac_mul_frac 1 2 1 2 1 4 rfl, ← Rat.mul_assoc (1 / 2) (1 / 4),
        r_frac_mul_frac 1 2 1 4 1 8 rfl,
        r_nat_mul 4 4 16 rfl, ← Rat.mul_assoc (1 / 2) 16, r_frac_mul_nat 1 2 16 8 rfl]
    rwa [hL, hR] at h0
  have hΔsq : ratSq Δr ≤ (1 / 128) * ratSq Mr + 2 * ratSq c := by
    have h1 := r_tr (rat_mul_le_mul hΔ hΔ hΔLe hΔLe) (r_sq_add_le_two_sq ((1 / 16) * Mr) c)
    have hR : 2 * (((1 / 16) * Mr) * ((1 / 16) * Mr)) = (1 / 128) * ratSq Mr := by
      unfold ratSq
      rw [r_mul_4 (1 / 16) Mr (1 / 16) Mr, r_frac_mul_frac 1 16 1 16 1 256 rfl,
        ← Rat.mul_assoc 2 (1 / 256),
        show (2 : Rat) * (1 / 256) = 1 / 128 by
          rw [← r_frac_eq_nat 2 1 2 rfl, r_frac_mul_frac 2 1 1 256 1 128 rfl]]
    rwa [hR] at h1
  have hc2Eta : 10 * ratSq c ≤ eta64 := by
    have h1 : ratSq c = pow2Z (-2114) := by unfold ratSq c; rw [← pow2Z_add]; rfl
    rw [h1]; unfold eta64
    exact p2_m (r_nn (n := 10)) (pow2Z_nn (-2114)) (p2_nat_le 10 4 rfl) Rat.le_refl (-1075) rfl
  have h2MrΔ : 2 * Mr * Δr ≤ (1 / 4) * ratSq Mr + 8 * ratSq c := by
    have hm := r_ml hΔLe (r_mn (by decide : (0 : Rat) ≤ 2) hMr)
    rw [Rat.mul_add, r_mul_4 2 Mr (1 / 16) Mr,
      show (2 : Rat) * (1 / 16) = 1 / 8 by
        rw [← r_frac_eq_nat 2 1 2 rfl, r_frac_mul_frac 2 1 1 16 1 8 rfl]] at hm
    have h2 := r_tr hm (r_al hamgm)
    rw [← Rat.add_assoc] at h2
    change 2 * Mr * Δr ≤ (1 / 8) * ratSq Mr + (1 / 8) * ratSq Mr + 8 * ratSq c at h2
    rwa [r_scale_add (r_frac_add_any 1 8 1 8 1 4 rfl)] at h2
  have h4uR2 := r_mr pow2Z_4u_le (ratSq_nonneg (Mr + Δr))
  have hsqSum : ((1 / 4) * ratSq Mr + (1 / 128) * ratSq Mr) + (1 / 16) * ratSq (Mr + Δr) ≤
      (1 / 3) * ratSq (Mr + Δr) := by
    rw [r_scale_add (r_frac_add_any 1 4 1 128 33 128 rfl)]
    have h1 := r_ar (c := (1 / 16) * ratSq (Mr + Δr)) (r_ml hMrSqLe (r_frac_nn 33 128))
    rw [r_scale_add (r_frac_add_any 33 128 1 16 41 128 rfl)] at h1
    exact r_tr h1 (r_mr (r_frac_le_frac 41 128 1 3 rfl) (ratSq_nonneg (Mr + Δr)))
  have hetaSum : (8 * ratSq c + 2 * ratSq c) + 4 * eta64 ≤ 5 * eta64 := by
    rw [r_scale_add (r_nat_add 8 2 10 rfl)]
    have h1 := r_ar (c := 4 * eta64) hc2Eta
    rwa [r_one_add_mul (a := 4) (b := 5) rfl eta64] at h1
  have hcomb := r_add_le (r_add_le h2MrΔ hΔsq) (r_ar (c := 4 * eta64) h4uR2)
  rw [r_add_4 ((1 / 4) * ratSq Mr) (8 * ratSq c), r_add_4 _ (8 * ratSq c + 2 * ratSq c)] at hcomb
  rw [Rat.add_assoc (2 * Mr * Δr + ratSq Δr)]
  exact r_tr hcomb (r_add_le hsqSum hetaSum)

private theorem fit_sum_le_alg {n i : Nat} {r2Max fitRowErr fitHi r2Val prevSum curSq : Rat}
    (hi : i < n) (hMfNN : 0 ≤ (n : Rat) * r2Max) (hfrNN : 0 ≤ fitRowErr)
    (hPrevU : fitHi ≤
      prevSum + (i : Rat) * (fitRowErr + (8 * u64 * ((n : Rat) * r2Max) + 8 * eta64)))
    (hr2T : r2Val ≤ curSq + fitRowErr)
    (hExLe : prevSum + curSq ≤ (n : Rat) * r2Max)
    (hFRSmall : fitRowErr ≤ (1 / 3) * r2Max + 5 * eta64)
    (h8nu : (n : Rat) * (8 * u64) ≤ 1 / 16)
    (h13ne : (n : Rat) * (13 * eta64) ≤ pow2Z (-1050)) :
    fitHi + r2Val ≤ (3 / 2) * ((n : Rat) * r2Max) + pow2Z (-1050) := by
  let Mf := (n : Rat) * r2Max
  let addE := 8 * u64 * Mf + 8 * eta64
  have hi1 : (i : Rat) + 1 ≤ (n : Rat) := by
    have h := Rat.natCast_le_natCast.mpr (Nat.succ_le_of_lt hi)
    rwa [Nat.succ_eq_add_one, Rat.natCast_add] at h
  have hi0 : (i : Rat) ≤ (n : Rat) := Rat.natCast_le_natCast.mpr (Nat.le_of_lt hi)
  have haddNN : 0 ≤ addE := r_an (r_mn (r_cu_nn 8) hMfNN) (r_ce_nn 8)
  have hstep : fitHi + r2Val ≤
      (prevSum + curSq) + ((i : Rat) + 1) * fitRowErr + (i : Rat) * addE := by
    have h0 := r_add_le hPrevU hr2T
    rw [Rat.mul_add (i : Rat) fitRowErr addE, r_add_4 prevSum _ curSq fitRowErr,
      Rat.add_comm ((i : Rat) * fitRowErr) ((i : Rat) * addE),
      Rat.add_assoc ((i : Rat) * addE), ← Rat.add_assoc (prevSum + curSq),
      r_add_swap (prevSum + curSq)] at h0
    rwa [Rat.add_mul (i : Rat) 1 fitRowErr, Rat.one_mul]
  have h1 : ((i : Rat) + 1) * fitRowErr ≤ (1 / 3) * Mf + (n : Rat) * (5 * eta64) := by
    have ha := r_tr (r_mr hi1 hfrNN) (r_ml hFRSmall r_nn)
    rwa [Rat.mul_add, r_mul_l_comm (n : Rat) (1 / 3) r2Max] at ha
  have h2 : (i : Rat) * addE ≤ (1 / 16) * Mf + (n : Rat) * (8 * eta64) := by
    have ha := r_mr hi0 haddNN
    rw [Rat.mul_add (n : Rat) (8 * u64 * Mf), ← Rat.mul_assoc (n : Rat) (8 * u64) Mf] at ha
    exact r_tr ha (r_ar (r_mr h8nu hMfNN))
  have hcomb := r_tr hstep (r_add_le_3 hExLe h1 h2)
  change fitHi + r2Val ≤ Mf + ((1 / 3) * Mf + (n : Rat) * (5 * eta64)) +
    ((1 / 16) * Mf + (n : Rat) * (8 * eta64)) at hcomb
  rw [← Rat.add_assoc Mf ((1 / 3) * Mf) ((n : Rat) * (5 * eta64)),
    r_add_4 (Mf + (1 / 3) * Mf) ((n : Rat) * (5 * eta64)) ((1 / 16) * Mf) ((n : Rat) * (8 * eta64)),
    ← Rat.mul_add (n : Rat), r_scale_add (r_nat_add 5 8 13 rfl)] at hcomb
  have hMfSum : Mf + (1 / 3) * Mf + (1 / 16) * Mf ≤ (3 / 2) * Mf := by
    have heq : Mf + (1 / 3) * Mf + (1 / 16) * Mf = (1 + 1 / 3 + 1 / 16) * Mf := by
      rw [Rat.add_mul, Rat.add_mul, Rat.one_mul]
    rw [heq, Rat.add_comm (1 : Rat) (1 / 3), r_frac_add_nat 1 3 1 4 rfl,
      r_frac_add_any 4 3 1 16 67 48 rfl]
    exact r_mr (r_frac_le_frac 67 48 3 2 rfl) hMfNN
  exact r_tr hcomb (r_add_le hMfSum h13ne)

private theorem penCoord_bounds {P : UnifiedProb} {lam0 loVal hiVal : RVec P.p}
    {hlo : ∀ j, P.lo j = some (loVal j)} {hhi : ∀ j, P.hi j = some (hiVal j)}
    {hcurv : ∀ j : Fin P.p, 0 < finSum (fun i => ratSq (P.X i j)) + P.rho j}
    {R : BwenBoxRegime (P.toBwenProblem loVal hiVal hlo hhi hcurv)} {M_lam0 : Rat}
    (hL0 : L0ValidProb P lam0) (hReg : L0BoxBaseRegime P lam0 loVal hiVal hlo hhi hcurv R M_lam0)
    {β : RVec P.p} (hβ : P.BoxFeas β) (q : Fin P.p) :
    0 ≤ P.penCoord q (β q) + (if β q = 0 then 0 else lam0 q) ∧
    P.penCoord q (β q) + (if β q = 0 then 0 else lam0 q) ≤ l0LeafCoordPenMax R M_lam0 := by
  have hlamNN : 0 ≤ P.lamPos q ∧ 0 ≤ P.lamNeg q := R.hlamNN q
  have hlamHi : P.lamPos q ≤ R.M_lam ∧ P.lamNeg q ≤ R.M_lam := R.hlam q
  have hrhoHi : P.rho q ≤ R.M_ρ := R.hrhoHi q
  have hqa := boxFeas_abs_le (R := R) hβ q; have hqaB := rat_abs_le_iff.mp hqa
  have hl1NN : 0 ≤ P.lamPos q * ratPosPart (β q) + P.lamNeg q * ratNegPart (β q) :=
    r_an (r_mn hlamNN.1 (ratPosPart_nn _)) (r_mn hlamNN.2 (ratNegPart_nn _))
  have hl1Hi : P.lamPos q * ratPosPart (β q) + P.lamNeg q * ratNegPart (β q) ≤ R.M_lam * R.M_β := by
    unfold ratPosPart ratNegPart
    by_cases h0 : β q = 0
    · rw [h0]
      simp only [Rat.le_refl, ↓reduceIte, show -(0 : Rat) = 0 from rfl, Rat.mul_zero, Rat.add_zero]
      exact r_mn R.hMlam R.hMβ
    · by_cases hpos : 0 ≤ β q
      · have hnle : ¬(β q ≤ 0) := fun h => h0 (Rat.le_antisymm h hpos)
        simp only [hpos, hnle, ↓reduceIte, Rat.mul_zero, Rat.add_zero]
        exact rat_mul_le_mul hlamNN.1 hpos hlamHi.1 hqaB.2
      · have hle : β q ≤ 0 := Rat.le_of_lt (Rat.not_le.mp hpos)
        have hneg : 0 ≤ -β q := r_neg_nn hle
        have hnegLe : -β q ≤ R.M_β := by
          have := Rat.neg_le_neg hqaB.1; rwa [Rat.neg_neg] at this
        simp only [hpos, hle, ↓reduceIte, Rat.mul_zero, Rat.zero_add]
        exact rat_mul_le_mul hlamNN.2 hneg hlamHi.2 hnegLe
  have hqNN : 0 ≤ (P.rho q / 2) * ratSq (β q) :=
    Rat.mul_nonneg (rat_div_nonneg (P.hrho q) (by decide)) (ratSq_nonneg _)
  have hqLe : (P.rho q / 2) * ratSq (β q) ≤ (1 / 2) * R.M_ρ * ratSq R.M_β := by
    have h1 := rat_mul_le_mul (P.hrho q) (ratSq_nonneg (β q)) hrhoHi (ratSq_le_of_abs_le hqa)
    rw [r_div_two_eq, Rat.mul_assoc, Rat.mul_assoc]
    exact r_ml h1 rat_half_nn
  have hl0q := hReg.2.2 q; have hl0NN := (hL0.2.2.2 q).2.2; have hMlam0NN := hReg.1
  unfold UnifiedProb.penCoord l0LeafCoordPenMax
  by_cases hz : β q = 0
  · rw [ite_eq_left hz]
    exact ⟨r_an (r_an hl1NN hqNN) Rat.le_refl, r_add_le (r_add_le hl1Hi hqLe) hMlam0NN⟩
  · rw [ite_eq_right hz]
    exact ⟨r_an (r_an hl1NN hqNN) hl0NN, r_add_le (r_add_le hl1Hi hqLe) hl0q⟩

private theorem mPen1_bounds {P : UnifiedProb} {lam0 loVal hiVal : RVec P.p}
    {hlo : ∀ j, P.lo j = some (loVal j)} {hhi : ∀ j, P.hi j = some (hiVal j)}
    {hcurv : ∀ j : Fin P.p, 0 < finSum (fun i => ratSq (P.X i j)) + P.rho j}
    {R : BwenBoxRegime (P.toBwenProblem loVal hiVal hlo hhi hcurv)} {M_lam0 : Rat}
    (hReg : L0BoxBaseRegime P lam0 loVal hiVal hlo hhi hcurv R M_lam0) :
    0 ≤ l0LeafCoordPenMax R M_lam0 ∧ l0LeafCoordPenMax R M_lam0 ≤ pow2Z 602 := by
  unfold l0LeafCoordPenMax
  have h1 := p2_m R.hMlam R.hMβ R.hNoOverflow.2.2.2.1 R.hNoOverflow.2.2.1 400 rfl
  have h2a := p2_m R.hMβ R.hMβ R.hNoOverflow.2.2.1 R.hNoOverflow.2.2.1 400 rfl
  have h2b := p2_m R.hMρ (ratSq_nonneg _) R.hNoOverflow.2.2.2.2.1 h2a 600 rfl
  have h2 : (1 / 2) * R.M_ρ * ratSq R.M_β ≤ pow2Z 600 := by
    rw [Rat.mul_assoc]; exact r_half_mul_le h2b (pow2Z_nn 600)
  have h12 := p2_s h1 h2 601 rfl
  have hnn : 0 ≤ R.M_lam * R.M_β + (1 / 2) * R.M_ρ * ratSq R.M_β + M_lam0 :=
    r_an (r_an (r_mn R.hMlam R.hMβ) (r_mn (r_mn rat_half_nn R.hMρ) (ratSq_nonneg _))) hReg.1
  exact ⟨hnn, p2_s h12 hReg.2.1 602 rfl⟩

private theorem fit_r2_tight_alg {rAbs res Mr Δr rR2 : Rat}
    (hΔNN : 0 ≤ Δr) (hResAbs : res.abs ≤ Mr) (hrAbsNN : 0 ≤ rAbs)
    (hrAbsLe : rAbs ≤ res.abs + Δr) (hrAbsSqLe : ratSq rAbs ≤ ratSq (Mr + Δr))
    (hr2Hi : rR2 ≤ rAbs * rAbs + 4 * u64 * (rAbs * rAbs) + 4 * eta64) :
    rR2 ≤ ratSq res + (2 * Mr * Δr + ratSq Δr + 4 * u64 * ratSq (Mr + Δr) + 4 * eta64) := by
  have hsq : ratSq rAbs ≤ ratSq res + 2 * Mr * Δr + ratSq Δr := by
    have h1 := rat_mul_le_mul hrAbsNN hrAbsNN hrAbsLe hrAbsLe
    rw [r_sq_add_expand] at h1
    change ratSq rAbs ≤ ratSq res.abs + 2 * res.abs * Δr + ratSq Δr at h1
    rw [ratSq_abs res] at h1
    exact r_tr h1 (r_ar (r_al (r_mr (r_ml hResAbs (by decide : (0 : Rat) ≤ 2)) hΔNN)))
  have hcomb := r_tr hr2Hi (r_ar (c := 4 * eta64) (r_add_le hsq (r_ml hrAbsSqLe (r_cu_nn 4))))
  rwa [Rat.add_assoc (ratSq res) (2 * Mr * Δr), Rat.add_assoc (ratSq res),
    Rat.add_assoc (ratSq res)] at hcomb

private theorem fit_row_combine_alg {fitHi rR2 rFit prevSum curSq Mf fitRowErr iv : Rat}
    (hMfNN : 0 ≤ Mf)
    (hPrevU : fitHi ≤ prevSum + iv * (fitRowErr + (8 * u64 * Mf + 8 * eta64)))
    (hr2T : rR2 ≤ curSq + fitRowErr)
    (hSumLe : fitHi + rR2 ≤ (3 / 2) * Mf + pow2Z (-1050))
    (hupU : rFit ≤ (fitHi + rR2) + 4 * u64 * (fitHi + rR2) + 4 * eta64) :
    rFit ≤ prevSum + curSq + (iv + 1) * (fitRowErr + (8 * u64 * Mf + 8 * eta64)) := by
  have h4uSum : 4 * u64 * (fitHi + rR2) + 4 * eta64 ≤ 8 * u64 * Mf + 8 * eta64 := by
    have h1 := r_ml hSumLe (r_cu_nn 4)
    rw [Rat.mul_add (4 * u64) ((3 / 2) * Mf), r_mul_4 4 u64 (3 / 2) Mf,
      r_nat_mul_frac 4 3 2 6 rfl, ← Rat.mul_assoc 6 u64 Mf] at h1
    have h2 : 4 * u64 * pow2Z (-1050) ≤ eta64 := by
      rw [four_u64_eq, ← pow2Z_add]; unfold eta64; exact pow2Z_le_of_le (by decide)
    have h3 : 6 * u64 * Mf ≤ 8 * u64 * Mf :=
      r_mr (r_mr (by decide : (6 : Rat) ≤ 8) r_u64_nn) hMfNN
    have h4 : eta64 + 4 * eta64 ≤ 8 * eta64 := by
      rw [r_one_add_mul (a := 4) (b := 5) rfl eta64]
      exact r_mr (by decide) r_eta_nn
    exact r_tr (r_ar (c := 4 * eta64) (r_tr h1 (r_al h2))) (by
      rw [Rat.add_assoc]; exact r_add_le h3 h4)
  have h1 := r_tr hupU (by rw [Rat.add_assoc]; exact r_al h4uSum)
  have h2 := r_tr h1 (r_ar (r_add_le hPrevU hr2T))
  let addE := 8 * u64 * Mf + 8 * eta64
  rw [r_add_4 prevSum (iv * (fitRowErr + addE)) curSq fitRowErr,
    Rat.add_assoc (prevSum + curSq), Rat.add_assoc (iv * (fitRowErr + addE))] at h2
  rwa [Rat.add_mul iv 1 (fitRowErr + addE), Rat.one_mul]

private theorem fit_row_driver {n iv : Nat} {Mr Δr prevSum curRes : Rat}
    {fitHi rLo rHi rR2 rFit : BitVec 64}
    (hn : n ≤ bwenMaxDim) (hi : iv < n)
    (hMr0 : 0 ≤ Mr) (hΔNN : 0 ≤ Δr) (hΔLe : Δr ≤ (1 / 16) * Mr + pow2Z (-1057))
    (hr2Max828 : ratSq (Mr + Δr) ≤ pow2Z 828) (hResAbs : curRes.abs ≤ Mr)
    (hPrevNN : 0 ≤ prevSum) (hExactLe : prevSum + ratSq curRes ≤ (n : Rat) * ratSq (Mr + Δr))
    (hfitF : f64IsFinite fitHi = true) (hrLoF : f64IsFinite rLo = true)
    (hrHiF : f64IsFinite rHi = true)
    (hrLoLo : curRes - Δr ≤ f64ValRat rLo) (hrLoHi : f64ValRat rLo ≤ curRes)
    (hrHiLo : curRes ≤ f64ValRat rHi) (hrHiHi : f64ValRat rHi ≤ curRes + Δr)
    (hR2 : floatResultRel .d (UnpackedFloat.mul .binary64
      (unpackFloat .d (let aLo := rLo &&& 0x7FFFFFFFFFFFFFFF#64
                       let aHi := rHi &&& 0x7FFFFFFFFFFFFFFF#64
                       if fcmpLeaf .gt .d aLo aHi then aLo else aHi))
      (unpackFloat .d (let aLo := rLo &&& 0x7FFFFFFFFFFFFFFF#64
                       let aHi := rHi &&& 0x7FFFFFFFFFFFFFFF#64
                       if fcmpLeaf .gt .d aLo aHi then aLo else aHi))) rR2)
    (hFit : floatResultRel .d (UnpackedFloat.add .binary64 (unpackFloat .d fitHi)
      (unpackFloat .d (ivNextUp rR2))) rFit)
    (hPrevL : prevSum ≤ f64ValRat fitHi)
    (hPrevU :
      let r2Max := ratSq (Mr + Δr)
      let fitRowErr := 2 * Mr * Δr + ratSq Δr + 4 * u64 * r2Max + 4 * eta64
      f64ValRat fitHi ≤ prevSum +
        (iv : Rat) * (fitRowErr + (8 * u64 * ((n : Rat) * r2Max) + 8 * eta64))) :
    let r2Max := ratSq (Mr + Δr)
    let fitRowErr := 2 * Mr * Δr + ratSq Δr + 4 * u64 * r2Max + 4 * eta64
    f64IsFinite (ivNextUp rR2) = true ∧ f64IsFinite (ivNextUp rFit) = true ∧
    prevSum + ratSq curRes ≤ f64ValRat (ivNextUp rFit) ∧
    f64ValRat (ivNextUp rFit) ≤ prevSum + ratSq curRes +
      ((iv + 1 : Nat) : Rat) * (fitRowErr + (8 * u64 * ((n : Rat) * r2Max) + 8 * eta64)) := by
  intro r2Max fitRowErr
  have hnLe20 : (n : Rat) ≤ pow2Z 20 := pow2Z_20_eq ▸ Rat.natCast_le_natCast.mpr hn
  let aLo := rLo &&& 0x7FFFFFFFFFFFFFFF#64
  let aHi := rHi &&& 0x7FFFFFFFFFFFFFFF#64
  let rAbs := if fcmpLeaf .gt .d aLo aHi then aLo else aHi
  have haLoF : f64IsFinite aLo = true := by rw [f64IsFinite_fabs]; exact hrLoF
  have haHiF : f64IsFinite aHi = true := by rw [f64IsFinite_fabs]; exact hrHiF
  have hrAbsF : f64IsFinite rAbs = true := by dsimp only [rAbs]; split <;> assumption
  have hrAbsEq : f64ValRat rAbs =
      if (f64ValRat rLo).abs > (f64ValRat rHi).abs then (f64ValRat rLo).abs
      else (f64ValRat rHi).abs := by
    have hloV := f64ValRat_fabs rLo; have hhiV := f64ValRat_fabs rHi
    dsimp only [rAbs]; split
    · rename_i hgt
      have h := (fcmpLeaf_eq_rat_gt haLoF haHiF).mp hgt; rw [hloV, hhiV] at h
      rw [hloV, ite_eq_left h]
    · rename_i hngt
      have hle : ¬((f64ValRat rLo).abs > (f64ValRat rHi).abs) := fun hgt => by
        rw [← hloV, ← hhiV] at hgt
        exact hngt ((fcmpLeaf_eq_rat_gt haLoF haHiF).mpr hgt)
      rw [hhiV, ite_eq_right hle]
  have hrAbsGe : curRes.abs ≤ f64ValRat rAbs := by
    rw [hrAbsEq]; exact rat_abs_le_max_of_mem hrLoHi hrHiLo
  have hrAbsLe : f64ValRat rAbs ≤ curRes.abs + Δr := by
    rw [hrAbsEq]; split
    · exact rat_abs_le_add_of_bounds hrLoLo (r_tr hrLoHi (r_le_add_r hΔNN))
    · exact rat_abs_le_add_of_bounds (r_tr (r_sub_le_self hΔNN) hrHiLo) hrHiHi
  have hrAbsNN : 0 ≤ f64ValRat rAbs := r_tr (rat_abs_nonneg _) hrAbsGe
  have hrAbsSqLe : ratSq (f64ValRat rAbs) ≤ r2Max :=
    rat_mul_le_mul hrAbsNN hrAbsNN (r_tr hrAbsLe (r_ar hResAbs)) (r_tr hrAbsLe (r_ar hResAbs))
  have hr2T := nextUp_fmul_nn_tight hrAbsF hrAbsF hR2
    (r_mn hrAbsNN hrAbsNN) (r_tr hrAbsSqLe hr2Max828) rfl
  have hResSqLe : ratSq curRes ≤ f64ValRat (ivNextUp rR2) :=
    r_tr (ratSq_le_of_abs_le hrAbsGe) hr2T.2.1
  have hr2Tight : f64ValRat (ivNextUp rR2) ≤ ratSq curRes + fitRowErr :=
    fit_r2_tight_alg hΔNN hResAbs hrAbsNN hrAbsLe hrAbsSqLe hr2T.2.2
  have hFitRowSmall : fitRowErr ≤ (1 / 3) * r2Max + 5 * eta64 :=
    fit_row_err_small_alg hMr0 hΔNN hΔLe
  let Mf := (n : Rat) * r2Max
  have hMfNN : 0 ≤ Mf := r_mn r_nn (ratSq_nonneg _)
  have hMf848 : Mf ≤ pow2Z 848 := p2_m r_nn (ratSq_nonneg _) hnLe20 hr2Max828 848 rfl
  have h8nu : (n : Rat) * (8 * u64) ≤ 1 / 16 :=
    r_tr (p2_m r_nn (r_cu_nn 8) hnLe20 p2_8u_le (-30) rfl)
      (pow2Z_neg4_eq ▸ pow2Z_le_of_le (by decide))
  have h13ne : (n : Rat) * (13 * eta64) ≤ pow2Z (-1050) :=
    p2_m r_nn (r_ce_nn 13) hnLe20
      (p2_m (r_nn (n := 13)) r_eta_nn (p2_nat_le 13 4 rfl) eta64_le_pow2Z (-1070) rfl) (-1050) rfl
  have hfrNN : 0 ≤ fitRowErr := r_an (r_an (r_an
    (r_mn (r_mn (r_nn (n := 2)) hMr0) hΔNN) (ratSq_nonneg _))
    (r_mn (r_cu_nn 4) (ratSq_nonneg _))) (r_ce_nn 4)
  have hSumLe : f64ValRat fitHi + f64ValRat (ivNextUp rR2) ≤ (3 / 2) * Mf + pow2Z (-1050) :=
    fit_sum_le_alg hi hMfNN hfrNN hPrevU hr2Tight hExactLe hFitRowSmall h8nu h13ne
  have hSumNN : 0 ≤ f64ValRat fitHi + f64ValRat (ivNextUp rR2) :=
    r_an (r_tr hPrevNN hPrevL) (r_tr (ratSq_nonneg _) hResSqLe)
  have hSum849 : (3 / 2) * Mf + pow2Z (-1050) ≤ pow2Z 849 :=
    p2_add_3half_half (r_ml hMf848 (r_frac_nn 3 2)) (p2_half_of_le Rat.le_refl (b := 848) rfl) rfl
  have hup := nextUp_fadd_nn_tight hfitF hr2T.1 hFit hSumNN (r_tr hSumLe hSum849) rfl
  have hcast : ((iv + 1 : Nat) : Rat) = (iv : Rat) + 1 := by simp [Rat.natCast_add]
  refine ⟨hr2T.1, hup.1, r_tr (r_add_le hPrevL hResSqLe) hup.2.1, ?_⟩
  rw [hcast]
  exact fit_row_combine_alg hMfNN hPrevU hr2Tight hSumLe hup.2.2

/-- Pure step for row `i` of `bwen_l0_vsolv_leaf_primal_upper`: bounds `r2_i` and `fit_hi`
under `L0CompleteRegime` (even when `R.M_r = 0`, using AM-GM). -/
public theorem leaf_primal_fit_row_step {P : UnifiedProb} {lam0 : RVec P.p}
    {loVal hiVal : RVec P.p}
    {hlo : ∀ j, P.lo j = some (loVal j)} {hhi : ∀ j, P.hi j = some (hiVal j)}
    {hcurv : ∀ j : Fin P.p, 0 < finSum (fun i => ratSq (P.X i j)) + P.rho j}
    {R : BwenBoxRegime (P.toBwenProblem loVal hiVal hlo hhi hcurv)} {M_lam0 : Rat}
    (hL0 : L0ValidProb P lam0)
    (_hReg : L0BoxBaseRegime P lam0 loVal hiVal hlo hhi hcurv R M_lam0)
    {β : RVec P.p} (hβ : P.BoxFeas β) (i : Fin P.n)
    {fitHi rLo rHi rR2 rFit : BitVec 64}
    (hfitF : f64IsFinite fitHi = true)
    (hrLoF : f64IsFinite rLo = true) (hrHiF : f64IsFinite rHi = true)
    (hrLoLo : P.res β i - l0LeafPrimalResErr R ≤ f64ValRat rLo)
    (hrLoHi : f64ValRat rLo ≤ P.res β i)
    (hrHiLo : P.res β i ≤ f64ValRat rHi)
    (hrHiHi : f64ValRat rHi ≤ P.res β i + l0LeafPrimalResErr R)
    (hR2 : floatResultRel .d (UnpackedFloat.mul .binary64
      (unpackFloat .d (let aLo := rLo &&& 0x7FFFFFFFFFFFFFFF#64
                       let aHi := rHi &&& 0x7FFFFFFFFFFFFFFF#64
                       if fcmpLeaf .gt .d aLo aHi then aLo else aHi))
      (unpackFloat .d (let aLo := rLo &&& 0x7FFFFFFFFFFFFFFF#64
                       let aHi := rHi &&& 0x7FFFFFFFFFFFFFFF#64
                       if fcmpLeaf .gt .d aLo aHi then aLo else aHi))) rR2)
    (hFit : floatResultRel .d (UnpackedFloat.add .binary64 (unpackFloat .d fitHi)
      (unpackFloat .d (ivNextUp rR2))) rFit)
    (hPrevL : rangeSum 0 i.val (fun k => ratSq (P.res β k)) ≤ f64ValRat fitHi)
    (hPrevU :
      let Δr := l0LeafPrimalResErr R
      let r2Max := ratSq (R.M_r + Δr)
      let fitRowErr := 2 * R.M_r * Δr + ratSq Δr + 4 * u64 * r2Max + 4 * eta64
      f64ValRat fitHi ≤ rangeSum 0 i.val (fun k => ratSq (P.res β k)) +
        (i.val : Rat) * (fitRowErr + (8 * u64 * ((P.n : Rat) * r2Max) + 8 * eta64))) :
    let Δr := l0LeafPrimalResErr R
    let r2Max := ratSq (R.M_r + Δr)
    let fitRowErr := 2 * R.M_r * Δr + ratSq Δr + 4 * u64 * r2Max + 4 * eta64
    f64IsFinite (ivNextUp rR2) = true ∧ f64IsFinite (ivNextUp rFit) = true ∧
    rangeSum 0 (i.val + 1) (fun k => ratSq (P.res β k)) ≤ f64ValRat (ivNextUp rFit) ∧
    f64ValRat (ivNextUp rFit) ≤ rangeSum 0 (i.val + 1) (fun k => ratSq (P.res β k)) +
      ((i.val + 1 : Nat) : Rat) *
        (fitRowErr + (8 * u64 * ((P.n : Rat) * r2Max) + 8 * eta64)) := by
  have hResB := primal_res_err_bounds (R := R) hL0
  have hStepSplit := rangeSum_step (Nat.zero_le _) i.isLt (fun k => ratSq (P.res β k))
  have hPrevNN : 0 ≤ rangeSum 0 i.val (fun k => ratSq (P.res β k)) :=
    finSum_nonneg fun _ => by split; exact ratSq_nonneg _; exact Rat.le_refl
  have hExactLe : rangeSum 0 (i.val + 1) (fun k => ratSq (P.res β k)) ≤
      (P.n : Rat) * ratSq (R.M_r + l0LeafPrimalResErr R) := by
    have h1 : rangeSum 0 (i.val + 1) (fun k => ratSq (P.res β k)) ≤
        finSum (fun _ : Fin P.n => ratSq (R.M_r + l0LeafPrimalResErr R)) := by
      unfold rangeSum; refine finSum_le fun k => ?_
      split
      · exact ratSq_le_of_abs_le (r_tr (res_abs_le_Mr (R := R) hβ k) (r_le_add_r hResB.1))
      · exact ratSq_nonneg _
    rwa [finSum_const] at h1
  rw [hStepSplit]
  exact fit_row_driver R.hDims.2.1 i.isLt R.M_r_nonneg hResB.1 hResB.2.1 hResB.2.2.2
    (res_abs_le_Mr (R := R) hβ i) hPrevNN (hStepSplit ▸ hExactLe)
    hfitF hrLoF hrHiF hrLoLo hrLoHi hrHiLo hrHiHi hR2 hFit hPrevL hPrevU

private theorem quad_coord_tight_alg {ρ Mρ Mpen1 b2 rb2 q sqB : Rat}
    (hρ0 : 0 ≤ ρ) (hρHi : ρ ≤ Mρ) (hMρ0 : 0 ≤ Mρ) (hsq0 : 0 ≤ sqB) (hρb2Le : ρ * sqB ≤ 2 * Mpen1)
    (hb2Hi : b2 ≤ sqB + 4 * u64 * sqB + 4 * eta64)
    (hrb2Hi : rb2 ≤ ρ * b2 + 4 * u64 * (ρ * b2) + 4 * eta64)
    (hqHi : q ≤ (1 / 2) * rb2 + 4 * u64 * ((1 / 2) * rb2) + 4 * eta64) :
    q ≤ (ρ / 2) * sqB + 16 * u64 * Mpen1 + (3 * Mρ + 7) * eta64 := by
  let A := ρ * sqB; let B := u64 * A; let C := Mρ * eta64
  have hA0 : 0 ≤ A := r_mn hρ0 hsq0
  have hB0 : 0 ≤ B := r_mn r_u64_nn hA0
  have hC0 : 0 ≤ C := r_mn hMρ0 r_eta_nn
  have h2 : ρ * b2 ≤ A + 4 * B + 4 * C := by
    have h1 := r_ml hb2Hi hρ0
    rw [Rat.mul_add, Rat.mul_add, r_mul_l_comm ρ (4 * u64) sqB, Rat.mul_assoc 4 u64 A] at h1
    have hr : ρ * (4 * eta64) ≤ 4 * C := by
      rw [r_mul_l_comm ρ 4 eta64]; exact r_ml (r_mr hρHi r_eta_nn) (by decide)
    exact r_tr h1 (r_al hr)
  have h4uQ : 4 * u64 ≤ 1 / 4 := u64_scale_frac_le 4 1 4 rfl
  have hrb2T : rb2 ≤ A + 9 * B + (5 * C + 4 * eta64) := by
    have hm1 := r_ml h2 (r_cu_nn 4)
    rw [Rat.mul_add, Rat.mul_add, Rat.mul_assoc 4 u64 A] at hm1
    have ha1 : 4 * u64 * (4 * B) ≤ B := by
      have h := r_mr h4uQ (r_mn (by decide : (0 : Rat) ≤ 4) hB0)
      rwa [← Rat.mul_assoc (1 / 4) 4 B, r_frac_mul_nat 1 4 4 1 rfl, Rat.one_mul] at h
    have hb1 : 4 * u64 * (4 * C) ≤ C := by
      have h := r_mr h4uQ (r_mn (by decide : (0 : Rat) ≤ 4) hC0)
      rwa [← Rat.mul_assoc (1 / 4) 4 C, r_frac_mul_nat 1 4 4 1 rfl, Rat.one_mul] at h
    have hm1' := r_tr hm1 (r_add_le (r_al ha1) hb1)
    have hcomb := r_tr hrb2Hi (r_ar (c := 4 * eta64) (r_add_le h2 hm1'))
    rw [r_add_4 (A + 4 * B) (4 * C) (4 * B + B) C,
      Rat.add_assoc A (4 * B) (4 * B + B), ← Rat.add_assoc (4 * B) (4 * B) B,
      r_scale_add (r_nat_add 4 4 8 rfl) B, r_add_one_mul (a := 8) (b := 9) rfl B,
      r_add_one_mul (a := 4) (b := 5) rfl C, Rat.add_assoc (A + 9 * B)] at hcomb
    exact hcomb
  have hqHalf : (1 / 2) * rb2 ≤ (1 / 2) * A + (9 / 2) * B + ((5 / 2) * C + 2 * eta64) := by
    have h := r_ml hrb2T rat_half_nn
    rwa [Rat.mul_add, Rat.mul_add, Rat.mul_add (1 / 2) (5 * C),
      ← Rat.mul_assoc (1 / 2) 9 B, ← r_frac_eq_nat 9 1 9 rfl, r_frac_mul_frac 1 2 9 1 9 2 rfl,
      ← Rat.mul_assoc (1 / 2) 5 C, ← r_frac_eq_nat 5 1 5 rfl, r_frac_mul_frac 1 2 5 1 5 2 rfl,
      ← Rat.mul_assoc (1 / 2) 4 eta64, r_frac_mul_nat 1 2 4 2 rfl] at h
  have h4uHalf : 4 * u64 * ((1 / 2) * rb2) ≤ 3 * B + ((1 / 2) * C + eta64) := by
    rw [r_mul_4 4 u64 (1 / 2) rb2, r_nat_mul_frac 4 1 2 2 rfl, ← Rat.mul_assoc 2 u64 rb2]
    have hm2 := r_ml hrb2T (r_cu_nn 2)
    rw [Rat.mul_add, Rat.mul_add, Rat.mul_add (2 * u64) (5 * C), Rat.mul_assoc 2 u64 A] at hm2
    have ha2 : 2 * u64 * (9 * B) ≤ B := by
      rw [r_mul_u64_const (a := 2) (b := 9) (c := 18) rfl B]
      exact r_mul_le_of_le_one (u64_scale_nat_le 18 1 rfl) hB0
    have hb2 : 2 * u64 * (5 * C) ≤ (1 / 2) * C := by
      rw [r_mul_u64_const (a := 2) (b := 5) (c := 10) rfl C]
      exact r_mr (u64_scale_frac_le 10 1 2 rfl) hC0
    have hc2 : 2 * u64 * (4 * eta64) ≤ eta64 := by
      rw [r_mul_u64_const (a := 2) (b := 4) (c := 8) rfl eta64]
      exact r_mul_le_of_le_one (u64_scale_nat_le 8 1 rfl) r_eta_nn
    have hm2' := r_tr hm2 (r_add_le (r_al ha2) (r_add_le hb2 hc2))
    rwa [r_add_one_mul (a := 2) (b := 3) rfl B] at hm2'
  have htot := r_tr hqHi (r_ar (c := 4 * eta64) (r_add_le hqHalf h4uHalf))
  rw [r_add_4 ((1 / 2) * A + (9 / 2) * B) ((5 / 2) * C + 2 * eta64) (3 * B) ((1 / 2) * C + eta64),
    Rat.add_assoc ((1 / 2) * A) ((9 / 2) * B) (3 * B),
    r_add_4 ((5 / 2) * C) (2 * eta64) ((1 / 2) * C) eta64,
    r_scale_add (by rw [r_frac_add_frac 5 1 2 6 rfl, r_frac_eq_nat 6 2 3 rfl]) C,
    Rat.add_assoc ((1 / 2) * A + ((9 / 2) * B + 3 * B)),
    Rat.add_assoc (3 * C) (2 * eta64 + eta64) (4 * eta64),
    r_add_one_mul (a := 2) (b := 3) rfl eta64, r_scale_add (r_nat_add 3 4 7 rfl) eta64,
    ← Rat.mul_assoc 3 Mρ eta64, ← Rat.add_mul (3 * Mρ) 7 eta64] at htot
  have huBound : (9 / 2) * B + 3 * B ≤ 16 * u64 * Mpen1 := by
    rw [r_scale_add (r_frac_add_nat 9 2 3 15 rfl)]
    have hle8 := r_mr (r_frac_le_nat 15 2 8 rfl) hB0
    have h5 := r_ml hρb2Le (r_cu_nn 8)
    rw [r_mul_u64_const (a := 8) (b := 2) (c := 16) rfl Mpen1] at h5
    exact r_tr hle8 (by rw [← Rat.mul_assoc]; exact h5)
  rw [r_div_two_eq ρ, Rat.mul_assoc (1 / 2) ρ sqB]
  exact r_tr htot (r_ar (r_al huBound))

/-- Tight quadratic-term bound for `q_hi = ivNextUp(0.5 * ivNextUp(rho * ivNextUp(bj^2)))`. -/
private theorem quad_coord_driver {bj rho Mρ Mβ Mpen1 : Rat}
    {bjW rhoW rB2 rRb2 rQ : BitVec 64}
    (hMβ0 : 0 ≤ Mβ) (hMβb : Mβ ≤ pow2Z 200) (hρ0 : 0 ≤ rho) (hρHi : rho ≤ Mρ)
    (hMρ0 : 0 ≤ Mρ) (hMρb : Mρ ≤ pow2Z 200) (hbjAbs : bj.abs ≤ Mβ)
    (hρb2Le : rho * ratSq bj ≤ 2 * Mpen1)
    (hbjF : f64IsFinite bjW = true) (hbjEq : f64ValRat bjW = bj)
    (hrhoF : f64IsFinite rhoW = true) (hrhoEq : f64ValRat rhoW = rho)
    (hB2 : floatResultRel .d (UnpackedFloat.mul .binary64 (unpackFloat .d bjW)
      (unpackFloat .d bjW)) rB2)
    (hRb2 : floatResultRel .d (UnpackedFloat.mul .binary64 (unpackFloat .d rhoW)
      (unpackFloat .d (ivNextUp rB2))) rRb2)
    (hQ : floatResultRel .d (UnpackedFloat.mul .binary64
      (unpackFloat .d 0x3FE0000000000000#64) (unpackFloat .d (ivNextUp rRb2))) rQ) :
    f64IsFinite (ivNextUp rQ) = true ∧ 0 ≤ f64ValRat (ivNextUp rQ) ∧
    (rho / 2) * ratSq bj ≤ f64ValRat (ivNextUp rQ) ∧
    f64ValRat (ivNextUp rQ) ≤
      (rho / 2) * ratSq bj + 16 * u64 * Mpen1 + (3 * Mρ + 7) * eta64 := by
  have hbjSqNN : 0 ≤ bj * bj := ratSq_nonneg bj
  have hbjSq400 : ratSq bj ≤ pow2Z 400 :=
    r_tr (ratSq_le_of_abs_le hbjAbs) (p2_m hMβ0 hMβ0 hMβb hMβb 400 rfl)
  have hb2T := nextUp_fmul_nn_tight hbjF hbjF hB2 (hbjEq.symm ▸ hbjSqNN)
    (hbjEq.symm ▸ hbjSq400) rfl
  have hb2Lo : bj * bj ≤ f64ValRat (ivNextUp rB2) := hbjEq ▸ hb2T.2.1
  have hb2Hi : f64ValRat (ivNextUp rB2) ≤
      bj * bj + 4 * u64 * (bj * bj) + 4 * eta64 := hbjEq ▸ hb2T.2.2
  have hb2NN : 0 ≤ f64ValRat (ivNextUp rB2) := r_tr hbjSqNN hb2Lo
  have hb2Le401 := p2_nextUp_step (k := 400) rfl hbjSqNN hbjSq400 hb2Hi
  have hrb2NN : 0 ≤ rho * f64ValRat (ivNextUp rB2) := r_mn hρ0 hb2NN
  have hrb2Le601 : rho * f64ValRat (ivNextUp rB2) ≤ pow2Z 601 :=
    p2_m hρ0 hb2NN (r_tr hρHi hMρb) hb2Le401 601 rfl
  have hrb2T := nextUp_fmul_nn_tight hrhoF hb2T.1 hRb2 (hrhoEq.symm ▸ hrb2NN)
    (hrhoEq.symm ▸ hrb2Le601) rfl
  have hrb2Lo : rho * f64ValRat (ivNextUp rB2) ≤ f64ValRat (ivNextUp rRb2) := hrhoEq ▸ hrb2T.2.1
  have hrb2Hi : f64ValRat (ivNextUp rRb2) ≤ rho * f64ValRat (ivNextUp rB2) +
      4 * u64 * (rho * f64ValRat (ivNextUp rB2)) + 4 * eta64 := hrhoEq ▸ hrb2T.2.2
  have hrb2NN' : 0 ≤ f64ValRat (ivNextUp rRb2) := r_tr hrb2NN hrb2Lo
  have hrb2Le602 := p2_nextUp_step (k := 601) rfl hrb2NN hrb2Le601 hrb2Hi
  have hqNN : 0 ≤ (1 / 2) * f64ValRat (ivNextUp rRb2) := r_mn rat_half_nn hrb2NN'
  have hqT := nextUp_fmul_nn_tight f64IsFinite_half hrb2T.1 hQ (f64ValRat_half.symm ▸ hqNN)
    (f64ValRat_half.symm ▸ r_half_mul_le hrb2Le602 (pow2Z_nn 602)) rfl
  have hqLo : (1 / 2) * f64ValRat (ivNextUp rRb2) ≤ f64ValRat (ivNextUp rQ) :=
    f64ValRat_half ▸ hqT.2.1
  have hqHi : f64ValRat (ivNextUp rQ) ≤ (1 / 2) * f64ValRat (ivNextUp rRb2) +
      4 * u64 * ((1 / 2) * f64ValRat (ivNextUp rRb2)) + 4 * eta64 := f64ValRat_half ▸ hqT.2.2
  have hqExactLe : (rho / 2) * ratSq bj ≤ f64ValRat (ivNextUp rQ) := by
    rw [r_div_two_eq, Rat.mul_assoc]
    exact r_tr (r_ml (r_tr (r_ml hb2Lo hρ0) hrb2Lo) rat_half_nn) hqLo
  exact ⟨hqT.1, r_tr hqNN hqLo, hqExactLe,
    quad_coord_tight_alg hρ0 hρHi hMρ0 (ratSq_nonneg _) hρb2Le hb2Hi hrb2Hi hqHi⟩

private theorem pen_add_cap_err_alg {p : Nat} {pM Mρ s : Rat}
    (hp4096 : p ≤ 4096) (hpM614 : pM ≤ pow2Z 614) (hMρ0 : 0 ≤ Mρ) (hMρb : Mρ ≤ pow2Z 200)
    (hsLe : s ≤ (5 / 4) * pM + (4 * (p : Rat) + 4) * Mρ * eta64 + pow2Z (-1053)) :
    s ≤ pow2Z 616 ∧
    4 * u64 * s + 4 * eta64 ≤ 5 * u64 * pM + (1 / 3) * Mρ * eta64 + (13 / 3) * eta64 := by
  let rhoCap := (4 * (p : Rat) + 4) * Mρ * eta64
  have h15 : 4 * (p : Rat) + 4 ≤ pow2Z 15 := by
    rw [pow2Z_15_eq]
    have h1 := r_ar (c := (4 : Rat))
      (r_ml (Rat.natCast_le_natCast.mpr hp4096) (by decide : (0 : Rat) ≤ 4))
    have h2 : (4 : Rat) * (4096 : Nat) + 4 ≤ 32768 := by
      change (4 : Rat) * 4096 + 4 ≤ 32768
      rw [r_nat_mul 4 4096 16384 rfl, r_nat_add 16384 4 16388 rfl]; decide
    exact r_tr h1 h2
  have hp4NN : 0 ≤ 4 * (p : Rat) + 4 := r_an (r_mn (r_nn (n := 4)) r_nn) (r_nn (n := 4))
  have hrhoCapBd : rhoCap ≤ pow2Z (-858) :=
    p2_m (r_mn hp4NN hMρ0) r_eta_nn (p2_m hp4NN hMρ0 h15 hMρb 215 rfl) eta64_le_pow2Z (-858) rfl
  have h616 : (5 / 4) * pM + rhoCap + pow2Z (-1053) ≤ pow2Z 616 := by
    have h2 := p2_s hrhoCapBd (Rat.le_refl (a := pow2Z (-1053))) (-857) rfl
    have h1 : (5 / 4) * pM ≤ pow2Z 615 := by
      rw [pow2Z_step_mul 614 615 rfl]
      exact r_tr (r_ml hpM614 (r_frac_nn 5 4)) (r_mr (r_frac_le_nat 5 4 2 rfl) (pow2Z_nn 614))
    rw [Rat.add_assoc]
    exact p2_s h1 h2 616 rfl
  have h4uRho : 4 * u64 * rhoCap ≤ (1 / 3) * Mρ * eta64 := by
    have h2 := p2_m (r_cu_nn 4) hp4NN p2_4u_le h15 (-36) rfl
    have h1 : 4 * u64 * (4 * (p : Rat) + 4) ≤ 1 / 3 :=
      r_tr h2 (r_tr (pow2Z_le_of_le (by decide : (-36 : Int) ≤ -2))
        (by rw [pow2Z_neg2_eq]; exact r_frac_le_frac 1 4 1 3 rfl))
    have hm := r_mr h1 (r_mn hMρ0 r_eta_nn)
    rwa [Rat.mul_assoc (4 * u64), ← Rat.mul_assoc (4 * (p : Rat) + 4) Mρ eta64,
      ← Rat.mul_assoc (1 / 3) Mρ eta64] at hm
  have h4uE : 4 * u64 * pow2Z (-1053) ≤ (1 / 3) * eta64 := by
    rw [four_u64_eq, ← pow2Z_add]
    have hq := p2_quarter_of_le (Rat.le_refl (a := pow2Z (-51 + -1053))) (b := -1075) rfl
    exact r_tr hq (r_mr (r_frac_le_frac 1 4 1 3 rfl) (pow2Z_nn (-1075)))
  have hmul := r_ml hsLe (r_cu_nn 4)
  refine ⟨r_tr hsLe h616, ?_⟩
  rw [Rat.mul_add, Rat.mul_add, r_mul_4 4 u64 (5 / 4) pM,
    r_nat_mul_frac 4 5 4 5 rfl, ← Rat.mul_assoc 5 u64 pM] at hmul
  have hcomb := r_ar (c := 4 * eta64) (r_tr hmul (r_add_le (r_al h4uRho) h4uE))
  rwa [Rat.add_assoc, ← Rat.add_mul (1 / 3) 4 eta64, r_frac_add_nat 1 3 4 13 rfl] at hcomb

private theorem pen_step_err_alg {p : Nat} {jv Mpen1 Mρ : Rat}
    (hpLe : (p : Rat) ≤ pow2Z 12) (hMpen1NN : 0 ≤ Mpen1) (hMρ0 : 0 ≤ Mρ)
    (hjLe : jv ≤ (p : Rat)) :
    let pM := (p : Rat) * Mpen1
    let penStepErr := 32 * u64 * Mpen1 + (32 + 4 * Mρ) * eta64 + 16 * u64 * pM + 16 * eta64
    jv * penStepErr ≤ (1 / 8) * pM + 4 * (p : Rat) * Mρ * eta64 + pow2Z (-1056) := by
  intro pM penStepErr
  have hpMNN : 0 ≤ pM := r_mn r_nn hMpen1NN
  have hpsNN : 0 ≤ penStepErr := r_an (r_an (r_an (r_mn (r_cu_nn 32) hMpen1NN)
    (r_mn (r_an (by decide : (0 : Rat) ≤ 32) (r_mn (by decide : (0 : Rat) ≤ 4) hMρ0)) r_eta_nn))
    (r_mn (r_cu_nn 16) hpMNN)) (r_ce_nn 16)
  have h1 := r_mr hjLe hpsNN
  have h32 : 32 * u64 ≤ 1 / 16 := u64_scale_frac_le 32 1 16 rfl
  have h16pu : (p : Rat) * (16 * u64) ≤ 1 / 16 :=
    r_tr (p2_m r_nn (r_cu_nn 16) hpLe pow2Z_16u_le (-37) rfl)
      (pow2Z_neg4_eq ▸ pow2Z_le_of_le (by decide : (-37 : Int) ≤ -4))
  have h48pe : (p : Rat) * (48 * eta64) ≤ pow2Z (-1056) :=
    p2_m r_nn (r_ce_nn 48) hpLe
      (p2_m (r_nn (n := 48)) r_eta_nn (p2_nat_le 48 6 rfl) eta64_le_pow2Z (-1068) rfl) (-1056) rfl
  have hexp : (p : Rat) * penStepErr =
      ((32 * u64) * pM + (p : Rat) * (16 * u64) * pM) +
        4 * (p : Rat) * Mρ * eta64 + (p : Rat) * (48 * eta64) := by
    dsimp only [penStepErr, pM]
    rw [Rat.mul_add, Rat.mul_add, Rat.mul_add, Rat.add_mul 32 (4 * Mρ) eta64, Rat.mul_add,
      r_mul_l_comm (p : Rat) (32 * u64) Mpen1, ← Rat.mul_assoc (p : Rat) (16 * u64),
      ← Rat.mul_assoc (p : Rat) (4 * Mρ) eta64, r_mul_l_comm (p : Rat) 4 Mρ,
      Rat.add_comm ((p : Rat) * (32 * eta64)),
      ← Rat.add_assoc (32 * u64 * ((p : Rat) * Mpen1)),
      r_add_swap (32 * u64 * ((p : Rat) * Mpen1) + 4 * ((p : Rat) * Mρ) * eta64)
        ((p : Rat) * (32 * eta64)),
      r_add_swap (32 * u64 * ((p : Rat) * Mpen1)) (4 * ((p : Rat) * Mρ) * eta64),
      Rat.add_assoc (32 * u64 * ((p : Rat) * Mpen1) + _ + _),
      ← Rat.mul_add (p : Rat), r_scale_add (r_nat_add 32 16 48 rfl),
      ← Rat.mul_assoc 4 (p : Rat) Mρ]
  rw [hexp] at h1
  have hcomb := r_tr h1 (r_add_le (r_ar (r_add_le (r_mr h32 hpMNN) (r_mr h16pu hpMNN))) h48pe)
  rwa [r_scale_add (r_frac_add_any 1 16 1 16 1 8 rfl) pM] at hcomb

private theorem pen_err_bundle {pv pM Mpen1 Mρ : Rat}
    (hpMNN : 0 ≤ pM) (hMpen1NN : 0 ≤ Mpen1) (hMρ0 : 0 ≤ Mρ)
    (h20uM : 20 * u64 * Mpen1 ≤ (1 / 16) * pM) (h10u : 10 * u64 * pM ≤ (1 / 32) * pM) :
    let E0 := (1 / 8) * pM + 4 * pv * Mρ * eta64 + pow2Z (-1056)
    let El1 := 4 * u64 * Mpen1 + 4 * eta64
    let Eq := 16 * u64 * Mpen1 + (3 * Mρ + 7) * eta64
    let addE := 5 * u64 * pM + (1 / 3) * Mρ * eta64 + (13 / 3) * eta64
    0 ≤ Eq ∧ 0 ≤ addE ∧
    pM + (E0 + (El1 + Eq + (addE + addE))) ≤
      (5 / 4) * pM + (4 * pv + 4) * Mρ * eta64 + pow2Z (-1053) ∧
    (El1 + Eq + (addE + addE)) + addE ≤
      32 * u64 * Mpen1 + (32 + 4 * Mρ) * eta64 + 16 * u64 * pM + 16 * eta64 := by
  intro E0 El1 Eq addE
  have hρ0 := r_mn hMρ0 r_eta_nn
  have hEq0 : 0 ≤ Eq := r_an (r_mn (r_cu_nn 16) hMpen1NN)
    (r_mn (r_an (r_mn (r_nn (n := 3)) hMρ0) (r_nn (n := 7))) r_eta_nn)
  have hAdd0 : 0 ≤ addE := r_an (r_an (r_mn (r_cu_nn 5) hpMNN)
    (r_mn (r_mn (r_frac_nn 1 3) hMρ0) r_eta_nn)) (r_mn (r_frac_nn 13 3) r_eta_nn)
  have hS : El1 + Eq + (addE + addE) =
      (20 * u64 * Mpen1 + 10 * u64 * pM) + ((11 / 3) * (Mρ * eta64) + (59 / 3) * eta64) := by
    have h1 : El1 + Eq = 20 * u64 * Mpen1 + (3 * (Mρ * eta64) + 11 * eta64) := by
      dsimp only [El1, Eq]
      rw [r_add_4 (4 * u64 * Mpen1) (4 * eta64) (16 * u64 * Mpen1),
        Rat.mul_assoc 4 u64 Mpen1, Rat.mul_assoc 16 u64 Mpen1,
        r_scale_add (r_nat_add 4 16 20 rfl), ← Rat.mul_assoc 20 u64 Mpen1,
        Rat.add_mul (3 * Mρ) 7 eta64, Rat.add_comm (3 * Mρ * eta64) (7 * eta64),
        ← Rat.add_assoc (4 * eta64) (7 * eta64), r_scale_add (r_nat_add 4 7 11 rfl) eta64,
        Rat.add_comm (11 * eta64), Rat.mul_assoc 3 Mρ eta64]
    have h2 : addE + addE = 10 * u64 * pM + ((2 / 3) * (Mρ * eta64) + (26 / 3) * eta64) := by
      dsimp only [addE]
      rw [Rat.add_assoc (5 * u64 * pM), r_add_4 (5 * u64 * pM) _ (5 * u64 * pM),
        Rat.mul_assoc 5 u64 pM, r_scale_add (r_nat_add 5 5 10 rfl), ← Rat.mul_assoc 10 u64 pM,
        r_add_4 ((1 / 3) * Mρ * eta64) ((13 / 3) * eta64) ((1 / 3) * Mρ * eta64),
        Rat.mul_assoc (1 / 3) Mρ eta64, r_scale_add (r_frac_add_frac 1 1 3 2 rfl),
        r_scale_add (r_frac_add_frac 13 13 3 26 rfl)]
    rw [h1, h2, r_add_4 (20 * u64 * Mpen1) _ (10 * u64 * pM),
      r_add_4 (3 * (Mρ * eta64)) (11 * eta64) ((2 / 3) * (Mρ * eta64)) ((26 / 3) * eta64),
      Rat.add_comm (3 * (Mρ * eta64)), r_scale_add (r_frac_add_nat 2 3 3 11 rfl),
      Rat.add_comm (11 * eta64), r_scale_add (r_frac_add_nat 26 3 11 59 rfl)]
  refine ⟨hEq0, hAdd0, ?_, ?_⟩
  · rw [hS]
    have hpm : pM + (1 / 8) * pM + (20 * u64 * Mpen1 + 10 * u64 * pM) ≤ (5 / 4) * pM := by
      have h1 := r_al (c := pM + (1 / 8) * pM) (r_add_le h20uM h10u)
      have hsum : pM + (1 / 8) * pM + ((1 / 16) * pM + (1 / 32) * pM) =
          (1 + 1 / 8 + (1 / 16 + 1 / 32)) * pM := by
        rw [Rat.add_mul, Rat.add_mul, Rat.add_mul, Rat.one_mul]
      rw [hsum, Rat.add_comm (1 : Rat) (1 / 8), r_frac_add_nat 1 8 1 9 rfl,
        r_frac_add_any 1 16 1 32 3 32 rfl, r_frac_add_any 9 8 3 32 39 32 rfl] at h1
      exact r_tr h1 (r_mr (r_frac_le_frac 39 32 5 4 rfl) hpMNN)
    have hr : 4 * pv * Mρ * eta64 + (11 / 3) * (Mρ * eta64) ≤ (4 * pv + 4) * Mρ * eta64 := by
      rw [Rat.mul_assoc (4 * pv) Mρ eta64, Rat.mul_assoc (4 * pv + 4) Mρ eta64,
        Rat.add_mul (4 * pv) 4 (Mρ * eta64)]
      exact r_al (r_mr (r_frac_le_nat 11 3 4 rfl) hρ0)
    have he : pow2Z (-1056) + (59 / 3) * eta64 ≤ pow2Z (-1053) :=
      r_tr (r_al (r_mr (r_frac_le_nat 59 3 20 rfl) r_eta_nn)) pow2Z_add_20e_le
    dsimp only [E0]
    rw [Rat.add_assoc ((1 / 8) * pM) (4 * pv * Mρ * eta64),
      r_add_4 ((1 / 8) * pM) (4 * pv * Mρ * eta64 + pow2Z (-1056))
        (20 * u64 * Mpen1 + 10 * u64 * pM),
      ← Rat.add_assoc pM ((1 / 8) * pM + _),
      ← Rat.add_assoc pM ((1 / 8) * pM) (20 * u64 * Mpen1 + 10 * u64 * pM),
      r_add_4 (4 * pv * Mρ * eta64) (pow2Z (-1056)) ((11 / 3) * (Mρ * eta64)) ((59 / 3) * eta64),
      ← Rat.add_assoc (pM + (1 / 8) * pM + (20 * u64 * Mpen1 + 10 * u64 * pM))]
    exact r_add_le_3 hpm hr he
  · rw [hS]; dsimp only [addE]
    rw [Rat.add_assoc (5 * u64 * pM),
      r_add_4 (20 * u64 * Mpen1 + 10 * u64 * pM) _ (5 * u64 * pM),
      Rat.add_assoc (20 * u64 * Mpen1) (10 * u64 * pM) (5 * u64 * pM),
      Rat.mul_assoc 10 u64 pM, Rat.mul_assoc 5 u64 pM, r_scale_add (r_nat_add 10 5 15 rfl),
      ← Rat.mul_assoc 15 u64 pM,
      r_add_4 ((11 / 3) * (Mρ * eta64)) ((59 / 3) * eta64) ((1 / 3) * Mρ * eta64),
      Rat.mul_assoc (1 / 3) Mρ eta64,
      r_scale_add (by rw [r_frac_add_frac 11 1 3 12 rfl, r_frac_eq_nat 12 3 4 rfl]),
      ← Rat.mul_assoc 4 Mρ eta64,
      r_scale_add (by rw [r_frac_add_frac 59 13 3 72 rfl, r_frac_eq_nat 72 3 24 rfl]),
      Rat.add_comm (4 * Mρ * eta64) (24 * eta64),
      r_add_swap (20 * u64 * Mpen1) (15 * u64 * pM)]
    have ha : 20 * u64 * Mpen1 ≤ 32 * u64 * Mpen1 := r_mr (r_mr (by decide) r_u64_nn) hMpen1NN
    have hb : 24 * eta64 + 4 * Mρ * eta64 ≤ (32 + 4 * Mρ) * eta64 := by
      rw [Rat.add_mul 32 (4 * Mρ) eta64]; exact r_ar (r_mr (by decide) r_eta_nn)
    have hc : 15 * u64 * pM ≤ 16 * u64 * pM := r_mr (r_mr (by decide) r_u64_nn) hpMNN
    exact r_tr (r_add_le_3 ha hb hc) (r_le_add_r (r_ce_nn 16))

private theorem pen_3add_step1 {prevSum l1Ex penHi l1 E0 El1 : Rat}
    (hpen : penHi ≤ prevSum + E0) (hl1 : l1 ≤ l1Ex + El1) :
    penHi + l1 ≤ (prevSum + l1Ex) + (E0 + El1) := by
  have h := r_add_le hpen hl1; rwa [r_add_4 prevSum E0 l1Ex El1] at h

private theorem pen_3add_step2 {x qEx s1 pen1 q E0 El1 Eq addE : Rat}
    (hs1 : s1 ≤ x + (E0 + El1)) (hp1 : pen1 ≤ s1 + addE) (hq : q ≤ qEx + Eq) :
    pen1 + q ≤ (x + qEx) + (E0 + (El1 + Eq + addE)) := by
  have h := r_add_le (r_tr hp1 (r_ar hs1)) hq
  rwa [Rat.add_assoc x (E0 + El1) addE, r_add_4 x (E0 + El1 + addE) qEx Eq,
    Rat.add_assoc E0 El1 addE, Rat.add_assoc E0 (El1 + addE) Eq,
    r_add_swap El1 addE Eq] at h

private theorem pen_3add_step3 {x lam0 s2 pen2 E0 El1 Eq addE : Rat}
    (hs2 : s2 ≤ x + (E0 + (El1 + Eq + addE))) (hp2 : pen2 ≤ s2 + addE) :
    pen2 + lam0 ≤ (x + lam0) + (E0 + (El1 + Eq + (addE + addE))) := by
  have h := r_ar (c := lam0) (r_tr hp2 (r_ar hs2))
  rwa [Rat.add_assoc x (E0 + (El1 + Eq + addE)) addE, r_add_swap x _ lam0,
    Rat.add_assoc E0 (El1 + Eq + addE) addE, Rat.add_assoc (El1 + Eq) addE addE] at h

private theorem pen_3add_close
    {prevSum l1Ex qEx lam0 penHi l1 q pen1 pen2 pen3 jv El1 Eq addE stepE : Rat}
    (hPrevU : penHi ≤ prevSum + jv * stepE)
    (hl1 : l1 ≤ l1Ex + El1) (hq : q ≤ qEx + Eq)
    (hp1 : pen1 ≤ penHi + l1 + addE) (hp2 : pen2 ≤ pen1 + q + addE)
    (hp3 : pen3 ≤ pen2 + lam0 + addE)
    (herr : (El1 + Eq + (addE + addE)) + addE ≤ stepE) :
    pen3 ≤ prevSum + (l1Ex + qEx + lam0) + (jv + 1) * stepE := by
  have h1 := pen_3add_step1 hPrevU hl1
  have h2 := pen_3add_step2 h1 hp1 hq
  have h3 := r_tr hp3 (r_ar (pen_3add_step3 h2 hp2))
  rw [Rat.add_assoc (prevSum + l1Ex + qEx + lam0),
    Rat.add_assoc (jv * stepE) (El1 + Eq + (addE + addE)) addE,
    Rat.add_assoc prevSum l1Ex qEx, Rat.add_assoc prevSum (l1Ex + qEx) lam0] at h3
  rw [Rat.add_mul jv 1 stepE, Rat.one_mul]
  exact r_tr h3 (r_al (r_al herr))

private theorem pen_nextUp_add_step {p : Nat} {pM Mρ : Rat} {a b r : BitVec 64}
    (hp4096 : p ≤ 4096) (hpM614 : pM ≤ pow2Z 614) (hMρ0 : 0 ≤ Mρ) (hMρb : Mρ ≤ pow2Z 200)
    (ha : f64IsFinite a = true) (hb : f64IsFinite b = true)
    (hrel : floatResultRel .d (UnpackedFloat.add .binary64 (unpackFloat .d a) (unpackFloat .d b)) r)
    (hnn : 0 ≤ f64ValRat a + f64ValRat b)
    (hle : f64ValRat a + f64ValRat b ≤
      (5 / 4) * pM + (4 * (p : Rat) + 4) * Mρ * eta64 + pow2Z (-1053)) :
    f64IsFinite (ivNextUp r) = true ∧
    f64ValRat a + f64ValRat b ≤ f64ValRat (ivNextUp r) ∧
    f64ValRat (ivNextUp r) ≤ f64ValRat a + f64ValRat b +
      (5 * u64 * pM + (1 / 3) * Mρ * eta64 + (13 / 3) * eta64) := by
  have hcap := pen_add_cap_err_alg hp4096 hpM614 hMρ0 hMρb hle
  have ht := nextUp_fadd_nn_tight ha hb hrel hnn hcap.1 rfl
  exact ⟨ht.1, ht.2.1, r_tr ht.2.2 (by rw [Rat.add_assoc]; exact r_al hcap.2)⟩

private theorem pen_3add_driver {p jv : Nat} {prevSum l1Ex qEx lam0 Mpen1 Mρ : Rat}
    {penHi l1W qW lam0W rPen1 rPen2 rPen3 : BitVec 64}
    (hp1 : 1 ≤ p) (hp4096 : p ≤ 4096) (hjLt : jv < p)
    (hMpen1NN : 0 ≤ Mpen1) (hMpen1Bd : Mpen1 ≤ pow2Z 602)
    (hMρ0 : 0 ≤ Mρ) (hMρb : Mρ ≤ pow2Z 200)
    (hq0 : 0 ≤ qEx) (hl00 : 0 ≤ lam0)
    (hPrevRangeLe : prevSum + (l1Ex + qEx + lam0) ≤ (p : Rat) * Mpen1)
    (hpenF : f64IsFinite penHi = true) (hl1F : f64IsFinite l1W = true)
    (hqF : f64IsFinite qW = true) (hl0F : f64IsFinite lam0W = true)
    (hl0Eq : f64ValRat lam0W = lam0)
    (hPenNN : 0 ≤ f64ValRat penHi) (hl1NN : 0 ≤ f64ValRat l1W) (hqNN : 0 ≤ f64ValRat qW)
    (hl1Lo : l1Ex ≤ f64ValRat l1W) (hl1Hi : f64ValRat l1W ≤ l1Ex + 4 * u64 * Mpen1 + 4 * eta64)
    (hqLo : qEx ≤ f64ValRat qW)
    (hqHi : f64ValRat qW ≤ qEx + 16 * u64 * Mpen1 + (3 * Mρ + 7) * eta64)
    (hPen1 : floatResultRel .d (UnpackedFloat.add .binary64 (unpackFloat .d penHi)
      (unpackFloat .d l1W)) rPen1)
    (hPen2 : floatResultRel .d (UnpackedFloat.add .binary64 (unpackFloat .d (ivNextUp rPen1))
      (unpackFloat .d qW)) rPen2)
    (hPen3 : floatResultRel .d (UnpackedFloat.add .binary64 (unpackFloat .d (ivNextUp rPen2))
      (unpackFloat .d lam0W)) rPen3)
    (hPrevL : prevSum ≤ f64ValRat penHi)
    (hPrevU :
      let stepE := 32 * u64 * Mpen1 + (32 + 4 * Mρ) * eta64 +
        16 * u64 * ((p : Rat) * Mpen1) + 16 * eta64
      f64ValRat penHi ≤ prevSum + (jv : Rat) * stepE) :
    let stepE := 32 * u64 * Mpen1 + (32 + 4 * Mρ) * eta64 +
      16 * u64 * ((p : Rat) * Mpen1) + 16 * eta64
    f64IsFinite (ivNextUp rPen3) = true ∧
    prevSum + (l1Ex + qEx + lam0) ≤ f64ValRat (ivNextUp rPen3) ∧
    f64ValRat (ivNextUp rPen3) ≤
      prevSum + (l1Ex + qEx + lam0) + ((jv + 1 : Nat) : Rat) * stepE := by
  intro stepE
  let pM := (p : Rat) * Mpen1
  have hpLe4096 : (p : Rat) ≤ pow2Z 12 := pow2Z_12_eq ▸ Rat.natCast_le_natCast.mpr hp4096
  have hpMNN : 0 ≤ pM := r_mn r_nn hMpen1NN
  have hpMBd : pM ≤ pow2Z 614 := p2_m r_nn hMpen1NN hpLe4096 hMpen1Bd 614 rfl
  have hjStepBound :=
    pen_step_err_alg hpLe4096 hMpen1NN hMρ0 (Rat.natCast_le_natCast.mpr (Nat.le_of_lt hjLt))
  have h20uM : 20 * u64 * Mpen1 ≤ (1 / 16) * pM := by
    have hmp : Mpen1 ≤ pM := by
      have h := r_mr (Rat.natCast_le_natCast.mpr hp1) hMpen1NN
      change (1 : Rat) * Mpen1 ≤ pM at h; rwa [Rat.one_mul] at h
    exact r_tr (r_ml hmp (r_cu_nn 20)) (r_mr (u64_scale_frac_le 20 1 16 rfl) hpMNN)
  have h10u : 10 * u64 * pM ≤ (1 / 32) * pM := r_mr (u64_scale_frac_le 10 1 32 rfl) hpMNN
  have hB := pen_err_bundle (pv := (p : Rat)) hpMNN hMpen1NN hMρ0 h20uM h10u
  have hpenBd := r_tr hPrevU (r_al hjStepBound)
  have hEx3 : prevSum + l1Ex + qEx + lam0 ≤ pM := by
    rwa [← Rat.add_assoc prevSum (l1Ex + qEx) lam0,
      ← Rat.add_assoc prevSum l1Ex qEx] at hPrevRangeLe
  have hEx2 := r_le_of_add_nn_r hEx3 hl00
  have hEx1 := r_le_of_add_nn_r hEx2 hq0
  have hl1HiA := Rat.add_assoc l1Ex (4 * u64 * Mpen1) (4 * eta64) ▸ hl1Hi
  have hqHiA := Rat.add_assoc qEx (16 * u64 * Mpen1) ((3 * Mρ + 7) * eta64) ▸ hqHi
  have hS1NN := r_an hPenNN hl1NN
  have hS1 := pen_3add_step1 hpenBd hl1HiA
  have hp1 := pen_nextUp_add_step hp4096 hpMBd hMρ0 hMρb hpenF hl1F hPen1 hS1NN
    (r_tr hS1 (r_tr (r_add_le hEx1 (r_al (r_tr (r_le_add_r hB.1)
      (r_le_add_r (r_an hB.2.1 hB.2.1))))) hB.2.2.1))
  have hS2NN := r_an (r_tr hS1NN hp1.2.1) hqNN
  have hS2 := pen_3add_step2 hS1 hp1.2.2 hqHiA
  have hp2 := pen_nextUp_add_step hp4096 hpMBd hMρ0 hMρb hp1.1 hqF hPen2 hS2NN
    (r_tr hS2 (r_tr (r_add_le hEx2 (r_al (r_al (r_le_add_r hB.2.1)))) hB.2.2.1))
  have hS3NN := r_an (r_tr hS2NN hp2.2.1) (hl0Eq.symm ▸ hl00)
  have hS3 := pen_3add_step3 (lam0 := lam0) hS2 hp2.2.2
  have hp3 := pen_nextUp_add_step hp4096 hpMBd hMρ0 hMρb hp2.1 hl0F hPen3 hS3NN
    (hl0Eq.symm ▸ r_tr hS3 (r_tr (r_ar hEx3) hB.2.2.1))
  have hcast : ((jv + 1 : Nat) : Rat) = (jv : Rat) + 1 := by simp [Rat.natCast_add]
  refine ⟨hp3.1, ?_, ?_⟩
  · have h1 := r_tr (r_add_le hPrevL hl1Lo) hp1.2.1
    have h2 := r_tr (r_add_le h1 hqLo) hp2.2.1
    have h3 := r_tr (r_ar (c := lam0) h2) (hl0Eq ▸ hp3.2.1)
    rwa [Rat.add_assoc prevSum l1Ex qEx, Rat.add_assoc prevSum (l1Ex + qEx) lam0] at h3
  · rw [hcast]
    exact pen_3add_close hPrevU hl1HiA hqHiA hp1.2.2 hp2.2.2 (hl0Eq ▸ hp3.2.2) hB.2.2.2

/-- Pure step for a nonzero coordinate `j` in the penalty loop of
`bwen_l0_vsolv_leaf_primal_upper`. -/
public theorem leaf_primal_pen_coord_step {P : UnifiedProb} {lam0 : RVec P.p}
    {loVal hiVal : RVec P.p}
    {hlo : ∀ j, P.lo j = some (loVal j)} {hhi : ∀ j, P.hi j = some (hiVal j)}
    {hcurv : ∀ j : Fin P.p, 0 < finSum (fun i => ratSq (P.X i j)) + P.rho j}
    {R : BwenBoxRegime (P.toBwenProblem loVal hiVal hlo hhi hcurv)} {M_lam0 : Rat}
    (hL0 : L0ValidProb P lam0)
    (hReg : L0BoxBaseRegime P lam0 loVal hiVal hlo hhi hcurv R M_lam0)
    {β : RVec P.p} (hβ : P.BoxFeas β) (j : Fin P.p)
    {penHi bjW lamW rhoW lam0W rL1 rPen1 rB2 rRb2 rQ rPen2 rPen3 : BitVec 64}
    (hpenF : f64IsFinite penHi = true)
    (hbjF : f64IsFinite bjW = true) (hbjEq : f64ValRat bjW = β j) (hbjNe : β j ≠ 0)
    (hlamF : f64IsFinite lamW = true)
    (hlamEq : f64ValRat lamW = if 0 < β j then P.lamPos j else P.lamNeg j)
    (hrhoF : f64IsFinite rhoW = true) (hrhoEq : f64ValRat rhoW = P.rho j)
    (hl0F : f64IsFinite lam0W = true) (hl0Eq : f64ValRat lam0W = lam0 j)
    (hL1 : floatResultRel .d (UnpackedFloat.mul .binary64 (unpackFloat .d lamW)
      (unpackFloat .d (if 0 < β j then bjW else bjW ^^^ 0x8000000000000000#64))) rL1)
    (hPen1 : floatResultRel .d (UnpackedFloat.add .binary64 (unpackFloat .d penHi)
      (unpackFloat .d (ivNextUp rL1))) rPen1)
    (hB2 : floatResultRel .d (UnpackedFloat.mul .binary64 (unpackFloat .d bjW)
      (unpackFloat .d bjW)) rB2)
    (hRb2 : floatResultRel .d (UnpackedFloat.mul .binary64 (unpackFloat .d rhoW)
      (unpackFloat .d (ivNextUp rB2))) rRb2)
    (hQ : floatResultRel .d (UnpackedFloat.mul .binary64
      (unpackFloat .d 0x3FE0000000000000#64) (unpackFloat .d (ivNextUp rRb2))) rQ)
    (hPen2 : floatResultRel .d (UnpackedFloat.add .binary64
      (unpackFloat .d (ivNextUp rPen1)) (unpackFloat .d (ivNextUp rQ))) rPen2)
    (hPen3 : floatResultRel .d (UnpackedFloat.add .binary64
      (unpackFloat .d (ivNextUp rPen2)) (unpackFloat .d lam0W)) rPen3)
    (hPrevL : rangeSum 0 j.val (fun q => P.penCoord q (β q) + if β q = 0 then 0 else lam0 q) ≤
      f64ValRat penHi)
    (hPrevU :
      let M_pen1 := l0LeafCoordPenMax R M_lam0
      let penCoordErr := 32 * u64 * M_pen1 + (32 + 4 * R.M_ρ) * eta64
      let penStepErr := penCoordErr + 16 * u64 * ((P.p : Rat) * M_pen1) + 16 * eta64
      f64ValRat penHi ≤
        rangeSum 0 j.val (fun q => P.penCoord q (β q) + if β q = 0 then 0 else lam0 q) +
          (j.val : Rat) * penStepErr) :
    let M_pen1 := l0LeafCoordPenMax R M_lam0
    let penCoordErr := 32 * u64 * M_pen1 + (32 + 4 * R.M_ρ) * eta64
    let penStepErr := penCoordErr + 16 * u64 * ((P.p : Rat) * M_pen1) + 16 * eta64
    f64IsFinite (ivNextUp rPen3) = true ∧
    rangeSum 0 (j.val + 1) (fun q => P.penCoord q (β q) + if β q = 0 then 0 else lam0 q) ≤
      f64ValRat (ivNextUp rPen3) ∧
    f64ValRat (ivNextUp rPen3) ≤
      rangeSum 0 (j.val + 1) (fun q => P.penCoord q (β q) + if β q = 0 then 0 else lam0 q) +
        ((j.val + 1 : Nat) : Rat) * penStepErr := by
  intro M_pen1 _ _
  have hCoordLe := fun q => penCoord_bounds hL0 hReg hβ q
  have hMpen1 := mPen1_bounds hReg
  let abW := if 0 < β j then bjW else bjW ^^^ 0x8000000000000000#64
  have habF : f64IsFinite abW = true := by
    dsimp only [abW]; split; exact hbjF; rw [f64IsFinite_fneg]; exact hbjF
  have habEq : f64ValRat abW = (β j).abs := by
    dsimp only [abW]; split
    · rename_i hp; rw [hbjEq, rat_abs_eq, ite_eq_left (Rat.le_of_lt hp)]
    · rename_i hnp
      have hn0 : ¬(0 ≤ β j) := fun h0 => hbjNe (Rat.le_antisymm (Rat.not_lt.mp hnp) h0)
      rw [f64ValRat_neg, hbjEq, rat_abs_eq, ite_eq_right hn0]
  have hl1Exact : f64ValRat lamW * f64ValRat abW =
      P.lamPos j * ratPosPart (β j) + P.lamNeg j * ratNegPart (β j) := by
    rw [hlamEq, habEq]; exact l1_mul_abs_eq (P.lamPos j) (P.lamNeg j) (β j)
  have hl1NN : 0 ≤ f64ValRat lamW * f64ValRat abW := by
    rw [hlamEq, habEq]; split
    · exact r_mn (R.hlamNN j).1 (rat_abs_nonneg _)
    · exact r_mn (R.hlamNN j).2 (rat_abs_nonneg _)
  have hq0 : 0 ≤ (P.rho j / 2) * ratSq (β j) :=
    r_mn (rat_div_nonneg (P.hrho j) (by decide : (0 : Rat) < 2)) (ratSq_nonneg _)
  have hl0NN : 0 ≤ if β j = 0 then 0 else lam0 j := by
    rw [ite_eq_right hbjNe]; exact (hL0.2.2.2 j).2.2
  have hl1LeM : f64ValRat lamW * f64ValRat abW ≤ M_pen1 := by
    rw [hl1Exact]; exact r_le_of_add_nn_r (r_le_of_add_nn_r (hCoordLe j).2 hl0NN) hq0
  have hl1T := nextUp_fmul_nn_tight hlamF habF hL1 hl1NN (r_tr hl1LeM hMpen1.2) rfl
  have hl1HiM : f64ValRat (ivNextUp rL1) ≤
      (P.lamPos j * ratPosPart (β j) + P.lamNeg j * ratNegPart (β j)) +
        4 * u64 * M_pen1 + 4 * eta64 :=
    r_tr (hl1Exact ▸ hl1T.2.2) (r_ar (r_al (hl1Exact ▸ r_ml hl1LeM (r_cu_nn 4))))
  have hρb2Le : P.rho j * ratSq (β j) ≤ 2 * M_pen1 :=
    r_mul_sq_le_two_of_pen (hl1Exact ▸ hl1NN) hl0NN (hCoordLe j).2
  have hqRes := quad_coord_driver R.hMβ R.hNoOverflow.2.2.1 (P.hrho j) (R.hrhoHi j) R.hMρ
    R.hNoOverflow.2.2.2.2.1 (boxFeas_abs_le (R := R) hβ j) hρb2Le
    hbjF hbjEq hrhoF hrhoEq hB2 hRb2 hQ
  have hStep :
      rangeSum 0 (j.val + 1) (fun q => P.penCoord q (β q) + if β q = 0 then 0 else lam0 q) =
      rangeSum 0 j.val (fun q => P.penCoord q (β q) + if β q = 0 then 0 else lam0 q) +
      (P.penCoord j (β j) + lam0 j) := by
    rw [rangeSum_step (Nat.zero_le _) j.isLt]; simp [hbjNe]
  have hPrevRangeLe :
      rangeSum 0 j.val (fun q => P.penCoord q (β q) + if β q = 0 then 0 else lam0 q) +
      (P.penCoord j (β j) + lam0 j) ≤ (P.p : Rat) * M_pen1 := by
    rw [← hStep]
    have h1 : rangeSum 0 (j.val + 1) (fun q => P.penCoord q (β q) + if β q = 0 then 0 else lam0 q) ≤
        finSum (fun _ : Fin P.p => M_pen1) := by
      unfold rangeSum; refine finSum_le fun q => ?_; split; exact (hCoordLe q).2; exact hMpen1.1
    rwa [finSum_const] at h1
  have hPenNN : 0 ≤ f64ValRat penHi :=
    r_tr (finSum_nonneg fun q => by split; exact (hCoordLe q).1; exact Rat.le_refl) hPrevL
  rw [hStep]
  exact pen_3add_driver R.hDims.2.2.1 hL0.2.2.1 j.isLt hMpen1.1 hMpen1.2 R.hMρ
    R.hNoOverflow.2.2.2.2.1 hq0 (hL0.2.2.2 j).2.2 hPrevRangeLe
    hpenF hl1T.1 hqRes.1 hl0F hl0Eq hPenNN (r_tr hl1NN hl1T.2.1) hqRes.2.1
    (hl1Exact ▸ hl1T.2.1) hl1HiM hqRes.2.2.1 hqRes.2.2.2 hPen1 hPen2 hPen3 hPrevL hPrevU

private theorem final_bounds_alg {n p : Nat} {Mr Δr Mpen1 Mρ : Rat}
    (hnLe : (n : Rat) ≤ pow2Z 20) (hpLe : (p : Rat) ≤ pow2Z 12)
    (hMr0 : 0 ≤ Mr) (hΔ0 : 0 ≤ Δr) (hr2Max828 : ratSq (Mr + Δr) ≤ pow2Z 828)
    (hMpen1NN : 0 ≤ Mpen1) (hMpen1Bd : Mpen1 ≤ pow2Z 602)
    (hMρ0 : 0 ≤ Mρ) (hMρb : Mρ ≤ pow2Z 200) :
    let r2Max := ratSq (Mr + Δr)
    let fitRowErr := 2 * Mr * Δr + ratSq Δr + 4 * u64 * r2Max + 4 * eta64
    let fitSumErr := (n : Rat) * fitRowErr + (n : Rat) * (8 * u64 * ((n : Rat) * r2Max) + 8 * eta64)
    let M_fit := (n : Rat) * r2Max + fitSumErr
    let halfFitErr := (1 / 2) * fitSumErr + 4 * u64 * ((1 / 2) * M_fit) + 4 * eta64
    let penCoordErr := 32 * u64 * Mpen1 + (32 + 4 * Mρ) * eta64
    let penSumErr := (p : Rat) * (penCoordErr + 16 * u64 * ((p : Rat) * Mpen1) + 16 * eta64)
    0 ≤ fitSumErr ∧ M_fit ≤ pow2Z 850 ∧
    (1 / 2) * M_fit + (p : Rat) * Mpen1 + halfFitErr + penSumErr ≤ pow2Z 855 := by
  intro r2Max fitRowErr fitSumErr M_fit halfFitErr penCoordErr penSumErr
  have hn0 : (0 : Rat) ≤ (n : Rat) := r_nn
  have hp0 : (0 : Rat) ≤ (p : Rat) := r_nn
  have hnrNN : 0 ≤ (n : Rat) * r2Max := r_mn hn0 (ratSq_nonneg _)
  have hnr : (n : Rat) * r2Max ≤ pow2Z 848 := p2_m hn0 (ratSq_nonneg _) hnLe hr2Max828 848 rfl
  have hfrNN : 0 ≤ fitRowErr := r_an (r_an (r_an
    (r_mn (r_mn (r_nn (n := 2)) hMr0) hΔ0) (ratSq_nonneg _))
    (r_mn (r_cu_nn 4) (ratSq_nonneg _))) (r_ce_nn 4)
  have hfr829 : fitRowErr ≤ pow2Z 829 := by
    have h1 : 2 * Mr * Δr + ratSq Δr ≤ r2Max := by
      dsimp only [r2Max]; unfold ratSq; rw [r_sq_add_expand, Rat.add_assoc]
      exact r_le_add_l (ratSq_nonneg Mr)
    exact p2_nextUp_step (k := 828) rfl (ratSq_nonneg _) hr2Max828
      (r_ar (c := 4 * eta64) (r_ar (c := 4 * u64 * r2Max) h1))
  have hfs1 : (n : Rat) * fitRowErr ≤ pow2Z 849 := p2_m hn0 hfrNN hnLe hfr829 849 rfl
  have hfs2NN : 0 ≤ 8 * u64 * ((n : Rat) * r2Max) + 8 * eta64 :=
    r_an (r_mn (r_cu_nn 8) hnrNN) (r_ce_nn 8)
  have hfs2 : (n : Rat) * (8 * u64 * ((n : Rat) * r2Max) + 8 * eta64) ≤ pow2Z 848 :=
    p2_m hn0 hfs2NN hnLe (p2_s (p2_m (r_cu_nn 8) hnrNN p2_8u_le hnr 798 rfl) p2_8e_le 799 rfl)
      848 rfl
  have hfsNN : 0 ≤ fitSumErr := r_an (r_mn hn0 hfrNN) (r_mn hn0 hfs2NN)
  have hMfit850 : M_fit ≤ pow2Z 850 := by
    have h849 : pow2Z 849 = 2 * pow2Z 848 := pow2Z_step_mul 848 849 rfl
    have h850 : pow2Z 850 = 2 * pow2Z 849 := pow2Z_step_mul 849 850 rfl
    dsimp only [M_fit, fitSumErr]
    have h1 := r_add_le hnr (r_add_le hfs1 hfs2)
    rwa [Rat.add_comm (pow2Z 849) (pow2Z 848), ← Rat.add_assoc (pow2Z 848) (pow2Z 848),
      ← r_two_mul, ← h849, ← r_two_mul, ← h850] at h1
  have hpM614 : (p : Rat) * Mpen1 ≤ pow2Z 614 := p2_m hp0 hMpen1NN hpLe hMpen1Bd 614 rfl
  have hhh851 : halfFitErr ≤ pow2Z 851 := by
    have hMfitNN : 0 ≤ M_fit := r_an hnrNN hfsNN
    have h1 : (1 / 2) * fitSumErr ≤ M_fit := r_half_mul_le (r_le_add_l hnrNN) hMfitNN
    have h2 : 4 * u64 * ((1 / 2) * M_fit) ≤ 4 * u64 * M_fit :=
      r_ml (r_half_mul_le Rat.le_refl hMfitNN) (r_cu_nn 4)
    exact p2_nextUp_step (k := 850) rfl hMfitNN hMfit850 (r_ar (c := 4 * eta64) (r_add_le h1 h2))
  have hps620 : penSumErr ≤ pow2Z 620 := by
    have ha := p2_m (r_cu_nn 32) hMpen1NN p2_32u_le hMpen1Bd 554 rfl
    have h32ρNN : 0 ≤ 32 + 4 * Mρ := r_an (r_nn (n := 32)) (r_mn (r_nn (n := 4)) hMρ0)
    have hρ : 32 + 4 * Mρ ≤ pow2Z 203 :=
      p2_s (p2_nat_le 32 5 rfl) (p2_m (r_nn (n := 4)) hMρ0 (p2_nat_le 4 2 rfl) hMρb 202 rfl) 203 rfl
    have hb := p2_m h32ρNN r_eta_nn hρ eta64_le_pow2Z (-870) rfl
    have h1 : penCoordErr ≤ pow2Z 603 := p2_s ha hb 603 rfl
    have h16e : 16 * eta64 ≤ pow2Z (-1070) :=
      p2_m (r_nn (n := 16)) r_eta_nn (p2_nat_le 16 4 rfl) eta64_le_pow2Z (-1070) rfl
    have h2 : 16 * u64 * ((p : Rat) * Mpen1) + 16 * eta64 ≤ pow2Z 603 :=
      p2_s (p2_m (r_cu_nn 16) (r_mn hp0 hMpen1NN) pow2Z_16u_le hpM614 565 rfl) h16e 603 rfl
    have h12 : penCoordErr + 16 * u64 * ((p : Rat) * Mpen1) + 16 * eta64 ≤ pow2Z 604 := by
      rw [Rat.add_assoc penCoordErr]; exact p2_s h1 h2 604 rfl
    have hpcNN : 0 ≤ penCoordErr + 16 * u64 * ((p : Rat) * Mpen1) + 16 * eta64 :=
      r_an (r_an (r_an (r_mn (r_cu_nn 32) hMpen1NN) (r_mn h32ρNN r_eta_nn))
        (r_mn (r_cu_nn 16) (r_mn hp0 hMpen1NN))) (r_ce_nn 16)
    exact p2_m hp0 hpcNN hpLe h12 620 rfl
  have hc := p2_s (p2_s (r_half_mul_le hMfit850 (pow2Z_nn 850)) hpM614 851 rfl)
    (p2_s hhh851 hps620 852 rfl) 855 rfl
  exact ⟨hfsNN, hMfit850, by rwa [← Rat.add_assoc ((1 / 2) * M_fit + (p : Rat) * Mpen1)] at hc⟩

private theorem leaf_primal_half_tight_alg {ns fitHi rHalf fitSumErr M_fit : Rat}
    (hFitU : fitHi ≤ ns + fitSumErr) (hFitLeMfit : fitHi ≤ M_fit)
    (hhHi : rHalf ≤ (1 / 2) * fitHi + 4 * u64 * ((1 / 2) * fitHi) + 4 * eta64) :
    rHalf ≤ (1 / 2) * ns + ((1 / 2) * fitSumErr + 4 * u64 * ((1 / 2) * M_fit) + 4 * eta64) := by
  have hm := r_ml (r_ml hFitLeMfit rat_half_nn) (r_cu_nn 4)
  have h1 := r_ml hFitU rat_half_nn
  rw [Rat.mul_add] at h1
  have h2 := r_tr hhHi (r_ar (c := 4 * eta64) (r_add_le h1 hm))
  rwa [Rat.add_assoc ((1 / 2) * ns) ((1 / 2) * fitSumErr), Rat.add_assoc ((1 / 2) * ns)] at h2

private theorem leaf_primal_tot_alg {ns penEx rHalf penHi rTot halfFitErr penSumErr M_tot : Rat}
    (hhTight : rHalf ≤ (1 / 2) * ns + halfFitErr) (hPenU : penHi ≤ penEx + penSumErr)
    (hTotLe : rHalf + penHi ≤ M_tot)
    (htHi : rTot ≤ (rHalf + penHi) + 4 * u64 * (rHalf + penHi) + 4 * eta64) :
    rTot ≤ (1 / 2) * ns + penEx + (halfFitErr + penSumErr + 4 * u64 * M_tot + 4 * eta64) := by
  have h1 := r_tr htHi (r_ar (c := 4 * eta64)
    (r_add_le (r_add_le hhTight hPenU) (r_ml hTotLe (r_cu_nn 4))))
  rwa [r_add_4 ((1 / 2) * ns) halfFitErr penEx penSumErr,
    Rat.add_assoc ((1 / 2) * ns + penEx) (halfFitErr + penSumErr),
    Rat.add_assoc ((1 / 2) * ns + penEx)] at h1

private theorem final_step_driver {n p : Nat} {Mr Δr Mpen1 Mρ ns penEx : Rat}
    {fitHi penHi rHalf rTot : BitVec 64}
    (hnLe : (n : Rat) ≤ pow2Z 20) (hpLe : (p : Rat) ≤ pow2Z 12)
    (hMr0 : 0 ≤ Mr) (hΔ0 : 0 ≤ Δr) (hr2Max828 : ratSq (Mr + Δr) ≤ pow2Z 828)
    (hMpen1NN : 0 ≤ Mpen1) (hMpen1Bd : Mpen1 ≤ pow2Z 602)
    (hMρ0 : 0 ≤ Mρ) (hMρb : Mρ ≤ pow2Z 200)
    (hns0 : 0 ≤ ns) (hnsLe : ns ≤ (n : Rat) * ratSq (Mr + Δr))
    (hpenEx0 : 0 ≤ penEx) (hpenExLe : penEx ≤ (p : Rat) * Mpen1)
    (hfitF : f64IsFinite fitHi = true) (hpenF : f64IsFinite penHi = true)
    (hHalf : floatResultRel .d (UnpackedFloat.mul .binary64
      (unpackFloat .d 0x3FE0000000000000#64) (unpackFloat .d fitHi)) rHalf)
    (hTot : floatResultRel .d (UnpackedFloat.add .binary64
      (unpackFloat .d (ivNextUp rHalf)) (unpackFloat .d penHi)) rTot)
    (hFitL : ns ≤ f64ValRat fitHi)
    (hFitU :
      let r2Max := ratSq (Mr + Δr)
      let fitRowErr := 2 * Mr * Δr + ratSq Δr + 4 * u64 * r2Max + 4 * eta64
      let fitSumErr := (n : Rat) * fitRowErr +
        (n : Rat) * (8 * u64 * ((n : Rat) * r2Max) + 8 * eta64)
      f64ValRat fitHi ≤ ns + fitSumErr)
    (hPenL : penEx ≤ f64ValRat penHi)
    (hPenU :
      let penCoordErr := 32 * u64 * Mpen1 + (32 + 4 * Mρ) * eta64
      let penSumErr := (p : Rat) * (penCoordErr + 16 * u64 * ((p : Rat) * Mpen1) + 16 * eta64)
      f64ValRat penHi ≤ penEx + penSumErr) :
    let r2Max := ratSq (Mr + Δr)
    let fitRowErr := 2 * Mr * Δr + ratSq Δr + 4 * u64 * r2Max + 4 * eta64
    let fitSumErr := (n : Rat) * fitRowErr + (n : Rat) * (8 * u64 * ((n : Rat) * r2Max) + 8 * eta64)
    let M_fit := (n : Rat) * r2Max + fitSumErr
    let halfFitErr := (1 / 2) * fitSumErr + 4 * u64 * ((1 / 2) * M_fit) + 4 * eta64
    let penCoordErr := 32 * u64 * Mpen1 + (32 + 4 * Mρ) * eta64
    let penSumErr := (p : Rat) * (penCoordErr + 16 * u64 * ((p : Rat) * Mpen1) + 16 * eta64)
    let M_tot := (1 / 2) * M_fit + (p : Rat) * Mpen1 + halfFitErr + penSumErr
    f64IsFinite (ivNextUp rHalf) = true ∧ f64IsFinite (ivNextUp rTot) = true ∧
    (1 / 2) * ns + penEx ≤ f64ValRat (ivNextUp rTot) ∧
    f64ValRat (ivNextUp rTot) ≤
      (1 / 2) * ns + penEx + (halfFitErr + penSumErr + 4 * u64 * M_tot + 4 * eta64) := by
  intro r2Max fitRowErr fitSumErr M_fit halfFitErr penCoordErr penSumErr M_tot
  have hFinB := final_bounds_alg hnLe hpLe hMr0 hΔ0 hr2Max828 hMpen1NN hMpen1Bd hMρ0 hMρb
  have hFitLeMfit : f64ValRat fitHi ≤ M_fit := r_tr hFitU (r_ar hnsLe)
  have hHalfNN : 0 ≤ (1 / 2) * f64ValRat fitHi := r_mn rat_half_nn (r_tr hns0 hFitL)
  have hhT := nextUp_fmul_nn_tight f64IsFinite_half hfitF hHalf
    (f64ValRat_half.symm ▸ hHalfNN)
    (f64ValRat_half.symm ▸ r_half_mul_le (r_tr hFitLeMfit hFinB.2.1) (pow2Z_nn 850)) rfl
  have hhLo : (1 / 2) * f64ValRat fitHi ≤ f64ValRat (ivNextUp rHalf) := f64ValRat_half ▸ hhT.2.1
  have hhTight : f64ValRat (ivNextUp rHalf) ≤ (1 / 2) * ns + halfFitErr :=
    leaf_primal_half_tight_alg hFitU hFitLeMfit (f64ValRat_half ▸ hhT.2.2)
  have hTotNN : 0 ≤ f64ValRat (ivNextUp rHalf) + f64ValRat penHi :=
    r_an (r_tr hHalfNN hhLo) (r_tr hpenEx0 hPenL)
  have hTotLeMtot : f64ValRat (ivNextUp rHalf) + f64ValRat penHi ≤ M_tot := by
    have h1 := r_tr hhTight (r_ar (r_ml (r_tr hnsLe (r_le_add_r hFinB.1)) rat_half_nn))
    have h2 := r_tr hPenU (r_ar hpenExLe)
    have h3 := r_add_le h1 h2
    rwa [r_add_4 ((1 / 2) * M_fit) halfFitErr ((p : Rat) * Mpen1) penSumErr,
      ← Rat.add_assoc ((1 / 2) * M_fit + (p : Rat) * Mpen1)] at h3
  have htT := nextUp_fadd_nn_tight hhT.1 hpenF hTot hTotNN (r_tr hTotLeMtot hFinB.2.2) rfl
  exact ⟨hhT.1, htT.1, r_tr (r_add_le (r_tr (r_ml hFitL rat_half_nn) hhLo) hPenL) htT.2.1,
    leaf_primal_tot_alg hhTight hPenU hTotLeMtot htT.2.2⟩

/-- Final combination step for `half_fit_hi` and `p_hi = ivNextUp(half_fit_hi + pen_hi)`
under `L0CompleteRegime`. -/
public theorem leaf_primal_final_step {P : UnifiedProb} {lam0 : RVec P.p}
    {loVal hiVal : RVec P.p}
    {hlo : ∀ j, P.lo j = some (loVal j)} {hhi : ∀ j, P.hi j = some (hiVal j)}
    {hcurv : ∀ j : Fin P.p, 0 < finSum (fun i => ratSq (P.X i j)) + P.rho j}
    {R : BwenBoxRegime (P.toBwenProblem loVal hiVal hlo hhi hcurv)} {M_lam0 : Rat}
    (hL0 : L0ValidProb P lam0)
    (hReg : L0BoxBaseRegime P lam0 loVal hiVal hlo hhi hcurv R M_lam0)
    {β : RVec P.p} (hβ : P.BoxFeas β)
    {fitHi penHi rHalf rTot : BitVec 64}
    (hfitF : f64IsFinite fitHi = true) (hpenF : f64IsFinite penHi = true)
    (hHalf : floatResultRel .d (UnpackedFloat.mul .binary64
      (unpackFloat .d 0x3FE0000000000000#64) (unpackFloat .d fitHi)) rHalf)
    (hTot : floatResultRel .d (UnpackedFloat.add .binary64
      (unpackFloat .d (ivNextUp rHalf)) (unpackFloat .d penHi)) rTot)
    (hFitL : normSq (P.res β) ≤ f64ValRat fitHi)
    (hFitU :
      let Δr := l0LeafPrimalResErr R
      let r2Max := ratSq (R.M_r + Δr)
      let fitRowErr := 2 * R.M_r * Δr + ratSq Δr + 4 * u64 * r2Max + 4 * eta64
      let fitSumErr := (P.n : Rat) * fitRowErr +
        (P.n : Rat) * (8 * u64 * ((P.n : Rat) * r2Max) + 8 * eta64)
      f64ValRat fitHi ≤ normSq (P.res β) + fitSumErr)
    (hPenL : finSum (fun q => P.penCoord q (β q) + if β q = 0 then 0 else lam0 q) ≤
      f64ValRat penHi)
    (hPenU :
      let M_pen1 := l0LeafCoordPenMax R M_lam0
      let penCoordErr := 32 * u64 * M_pen1 + (32 + 4 * R.M_ρ) * eta64
      let penSumErr := (P.p : Rat) * (penCoordErr + 16 * u64 * ((P.p : Rat) * M_pen1) + 16 * eta64)
      f64ValRat penHi ≤
        finSum (fun q => P.penCoord q (β q) + if β q = 0 then 0 else lam0 q) + penSumErr) :
    f64IsFinite (ivNextUp rHalf) = true ∧ f64IsFinite (ivNextUp rTot) = true ∧
    unifiedL0Obj P lam0 β ≤ f64ValRat (ivNextUp rTot) ∧
    f64ValRat (ivNextUp rTot) ≤ unifiedL0Obj P lam0 β + l0LeafPrimalFpErr R M_lam0 := by
  have hpLe : (P.p : Rat) ≤ pow2Z 12 := pow2Z_12_eq ▸ Rat.natCast_le_natCast.mpr hL0.2.2.1
  have hnLe : (P.n : Rat) ≤ pow2Z 20 := pow2Z_20_eq ▸ Rat.natCast_le_natCast.mpr R.hDims.2.1
  have hResB := primal_res_err_bounds (R := R) hL0
  have hMpen1 := mPen1_bounds hReg
  have hNormSqLe : normSq (P.res β) ≤ (P.n : Rat) * ratSq (R.M_r + l0LeafPrimalResErr R) := by
    have h1 : normSq (P.res β) ≤ finSum (fun _ : Fin P.n => ratSq (R.M_r + l0LeafPrimalResErr R)) :=
      finSum_le fun i =>
        ratSq_le_of_abs_le (r_tr (res_abs_le_Mr (R := R) hβ i) (r_le_add_r hResB.1))
    rwa [finSum_const] at h1
  have hPenEx0 : 0 ≤ finSum (fun q => P.penCoord q (β q) + if β q = 0 then 0 else lam0 q) :=
    finSum_nonneg fun q => (penCoord_bounds hL0 hReg hβ q).1
  have hPenExactLe : finSum (fun q => P.penCoord q (β q) + if β q = 0 then 0 else lam0 q) ≤
      (P.p : Rat) * l0LeafCoordPenMax R M_lam0 := by
    have h1 := finSum_le (f := fun q => P.penCoord q (β q) + if β q = 0 then 0 else lam0 q)
      (g := fun _ : Fin P.p => l0LeafCoordPenMax R M_lam0)
      fun q => (penCoord_bounds hL0 hReg hβ q).2
    rwa [finSum_const] at h1
  have hObjEq : unifiedL0Obj P lam0 β = (1 / 2) * normSq (P.res β) +
      finSum (fun q => P.penCoord q (β q) + if β q = 0 then 0 else lam0 q) := by
    unfold unifiedL0Obj; congr 1; exact finSum_congr fun q => Rat.add_comm _ _
  rw [hObjEq]; unfold l0LeafPrimalFpErr
  exact final_step_driver hnLe hpLe R.M_r_nonneg hResB.1 hResB.2.2.2 hMpen1.1 hMpen1.2
    R.hMρ R.hNoOverflow.2.2.2.2.1 (normSq_nonneg _) hNormSqLe hPenEx0 hPenExactLe
    hfitF hpenF hHalf hTot hFitL hFitU hPenL hPenU

/-! ## 2. `bwen_l0_vsolv_half_conj_hi_wp` -/

private theorem half_conj_err_nonneg {ρMin M_ρ M_β M_bar : Rat}
    (hρMinPos : 0 < ρMin) (hMρ : 0 ≤ M_ρ) (hMβ : 0 ≤ M_β) (hMbar : 0 ≤ M_bar) :
    0 ≤ ratSq (4 * u64 * (M_ρ * M_β) + 4 * eta64) / (2 * ρMin) ∧
    0 ≤ 32 * u64 * (M_bar * M_β + (1 / 2) * M_ρ * ratSq M_β) + (32 + 4 * M_ρ) * eta64 ∧
    0 ≤ 32 * u64 * (ratSq (M_ρ * M_β + 4 * u64 * (M_ρ * M_β) + 4 * eta64) / ρMin) +
        (32 + 4 / ρMin) * eta64 := by
  have hbdy := rat_div_nonneg (ratSq_nonneg (4 * u64 * (M_ρ * M_β) + 4 * eta64))
    (rat_mul_pos (by decide : (0 : Rat) < 2) hρMinPos)
  have hlin : 0 ≤ M_bar * M_β + (1 / 2) * M_ρ * ratSq M_β :=
    Rat.add_nonneg (Rat.mul_nonneg hMbar hMβ)
      (Rat.mul_nonneg (Rat.mul_nonneg rat_half_nn hMρ) (ratSq_nonneg M_β))
  have hend := r_an (r_mn (r_cu_nn 32) hlin)
    (r_mn (r_an (r_nn (n := 32)) (r_mn (r_nn (n := 4)) hMρ)) r_eta_nn)
  have hint := r_an
    (r_mn (r_cu_nn 32)
      (rat_div_nonneg (ratSq_nonneg (M_ρ * M_β + 4 * u64 * (M_ρ * M_β) + 4 * eta64)) hρMinPos))
    (r_mn (r_an (r_nn (n := 32)) (rat_div_nonneg (r_nn (n := 4)) hρMinPos)) r_eta_nn)
  exact ⟨hbdy, hend, hint⟩

private theorem half_conj_zero_ret {barC rhoJ b : BitVec 64} {mem : Mem 64}
    {Q : Post [f64]} {X : XPost}
    (hQ : bwenL0VsolvHalfConjHiSpec (barC, rhoJ, b, ()) mem Q X)
    (hbarF : f64IsFinite barC = true) (hrhoF : f64IsFinite rhoJ = true)
    (hbF : f64IsFinite b = true) (hrhoPos : 0 < f64ValRat rhoJ) (hbNN : 0 ≤ f64ValRat b)
    (hZero : f64ValRat barC ≤ 0 ∨ f64ValRat b = 0) :
    Q (0#64, ()) mem := by
  refine hQ 0#64 (fun _ => ⟨hbarF, hrhoF, hrhoPos, hbF, hbNN, fun c x hc hx0 hxb => ?_⟩)
    (fun ρMin M_ρ M_β M_bar _ _ _ hρMinPos _ hrhoLo hrhoHi _ _ hbHi _ hbarAbs _ => ?_)
  · rw [f64ValRat_zero]
    rcases hZero with hbarLe | hbEq0
    · have h1 : c * x ≤ 0 := by
        have hneg := r_mn (r_neg_nn (r_tr hc hbarLe)) hx0
        rw [Rat.neg_mul] at hneg; exact r_nonpos_of_neg_nn hneg
      have h2 : 0 ≤ (f64ValRat rhoJ / 2) * ratSq x :=
        Rat.mul_nonneg (rat_div_nonneg (Rat.le_of_lt hrhoPos) (by decide)) (ratSq_nonneg x)
      have hsub := r_sub_le h1 h2; rwa [Rat.sub_self] at hsub
    · have hx0' : x = 0 := Rat.le_antisymm (hbEq0 ▸ hxb) hx0
      rw [hx0']; unfold ratSq; simp only [Rat.mul_zero, Rat.sub_self]; exact Rat.le_refl
  · have hMρNN : 0 ≤ M_ρ := Rat.le_trans (Rat.le_of_lt hρMinPos) (Rat.le_trans hrhoLo hrhoHi)
    have hMβNN : 0 ≤ M_β := Rat.le_trans hbNN hbHi
    have hMbarNN : 0 ≤ M_bar := Rat.le_trans (rat_abs_nonneg _) hbarAbs
    refine ⟨f64IsFinite_zero, by rw [f64ValRat_zero]; exact Rat.le_refl, ?_⟩
    rw [f64ValRat_zero]; unfold l0HalfConjExact; simp only [hZero, ↓reduceIte]
    have herr := half_conj_err_nonneg hρMinPos hMρNN hMβNN hMbarNN
    rw [Rat.zero_add]; exact r_an (r_an herr.1 herr.2.1) herr.2.2

private theorem half_conj_two_rho_tight {rhoJ r2r : BitVec 64} {ρMin M_ρ : Rat}
    (hrhoF : f64IsFinite rhoJ = true) (hρMinPos : 0 < ρMin) (hρMin200 : pow2Z (-200) ≤ ρMin)
    (hrhoLo : ρMin ≤ f64ValRat rhoJ) (hrhoHi : f64ValRat rhoJ ≤ M_ρ) (hMρB : M_ρ ≤ pow2Z 200)
    (hRel : floatResultRel .d (UnpackedFloat.mul .binary64
      (unpackFloat .d 0x4000000000000000#64) (unpackFloat .d rhoJ)) r2r) :
    f64IsFinite (ivNextDn r2r) = true ∧ 0 < f64ValRat (ivNextDn r2r) := by
  have hrhoPos : 0 < f64ValRat rhoJ := rat_lt_of_lt_of_le hρMinPos hrhoLo
  have h2rPos : 0 < 2 * f64ValRat rhoJ := rat_mul_pos (by decide : (0 : Rat) < 2) hrhoPos
  have h2rNN : 0 ≤ 2 * f64ValRat rhoJ := Rat.le_of_lt h2rPos
  have h2rBd : (f64ValRat 0x4000000000000000#64 * f64ValRat rhoJ).abs ≤ pow2Z 201 := by
    rw [f64ValRat_two, rat_abs_eq, ite_eq_left h2rNN]
    exact pow2Z_two_mul_le (Rat.le_trans hrhoHi hMρB) (c := 201) (by decide)
  have h2rT := ivNextDn_fmul_tight f64IsFinite_two hrhoF hRel
    (Rat.le_trans h2rBd (pow2Z_le_of_le (by decide)))
  have h2rLo := h2rT.2.2
  rw [f64ValRat_two, rat_abs_eq, ite_eq_left h2rNN] at h2rLo
  have h4e : 4 * eta64 ≤ u64 * (2 * f64ValRat rhoJ) := by
    rw [four_eta64_eq]
    have h1 : pow2Z (-253) = u64 * pow2Z (-200) := by unfold u64; rw [← pow2Z_add]; rfl
    have hge : pow2Z (-200) ≤ 2 * f64ValRat rhoJ :=
      r_tr (r_tr hρMin200 hrhoLo) (by rw [r_two_mul]; exact r_le_add_r (Rat.le_of_lt hrhoPos))
    have hb : pow2Z (-253) ≤ u64 * (2 * f64ValRat rhoJ) :=
      h1 ▸ r_ml hge r_u64_nn
    exact Rat.le_trans (pow2Z_le_of_le (by decide : (-1073 : Int) ≤ -253)) hb
  have h5u : 5 * u64 ≤ 1 / 2 := u64_scale_frac_le 5 1 2 rfl
  have h1m5u : (1 / 2 : Rat) ≤ 1 - 5 * u64 := by
    have hsub := r_sub_le (Rat.le_refl (a := (1 : Rat))) h5u
    have h12 : (1 : Rat) - 1 / 2 = 1 / 2 :=
      r_sub_eq_of_add (by rw [r_frac_add_frac 1 1 2 2 rfl, r_frac_eq_nat 2 2 1 rfl])
    rwa [h12] at hsub
  have herr : 4 * u64 * (2 * f64ValRat rhoJ) + 4 * eta64 ≤ 5 * u64 * (2 * f64ValRat rhoJ) := by
    have h := r_al (c := 4 * u64 * (2 * f64ValRat rhoJ)) h4e
    rwa [Rat.mul_assoc 4 u64 (2 * f64ValRat rhoJ),
      r_add_one_mul (a := 4) (b := 5) rfl (u64 * (2 * f64ValRat rhoJ)),
      ← Rat.mul_assoc 4 u64 (2 * f64ValRat rhoJ),
      ← Rat.mul_assoc 5 u64 (2 * f64ValRat rhoJ)] at h
  have hlo : (1 / 2) * (2 * f64ValRat rhoJ) ≤ f64ValRat (ivNextDn r2r) := by
    have hm := r_mr h1m5u h2rNN
    rw [r_sub_mul, Rat.one_mul] at hm
    exact r_tr hm (r_tr (r_sub_le Rat.le_refl herr) h2rLo)
  exact ⟨h2rT.1, rat_lt_of_lt_of_le (rat_mul_pos rat_half_pos h2rPos) hlo⟩

private theorem half_conj_end_post {barC rhoJ b rRb rLin rB2 rRb2 rQ rOut : BitVec 64}
    {mem : Mem 64} {Q : Post [f64]} {X : XPost}
    (hQ : bwenL0VsolvHalfConjHiSpec (barC, rhoJ, b, ()) mem Q X)
    (hbarF : f64IsFinite barC = true) (hrhoF : f64IsFinite rhoJ = true)
    (hbF : f64IsFinite b = true) (hbarPos : 0 < f64ValRat barC)
    (hrhoPos : 0 < f64ValRat rhoJ) (hbPos : 0 < f64ValRat b)
    (hrbF : f64IsFinite (ivNextUp rRb) = true)
    (hbarGeRb : f64ValRat (ivNextUp rRb) ≤ f64ValRat barC)
    (hRb : floatResultRel .d
      (UnpackedFloat.mul .binary64 (unpackFloat .d rhoJ) (unpackFloat .d b)) rRb)
    (hLin : floatResultRel .d
      (UnpackedFloat.mul .binary64 (unpackFloat .d barC) (unpackFloat .d b)) rLin)
    (hB2 : floatResultRel .d
      (UnpackedFloat.mul .binary64 (unpackFloat .d b) (unpackFloat .d b)) rB2)
    (hRb2 : floatResultRel .d (UnpackedFloat.mul .binary64 (unpackFloat .d rhoJ)
      (unpackFloat .d (ivNextDn rB2))) rRb2)
    (hQr : floatResultRel .d (UnpackedFloat.mul .binary64
      (unpackFloat .d 0x3FE0000000000000#64) (unpackFloat .d (ivNextDn rRb2))) rQ)
    (hOut : floatResultRel .d (UnpackedFloat.sub .binary64
      (unpackFloat .d (ivNextUp rLin)) (unpackFloat .d (ivNextDn rQ))) rOut) :
    Q (ivNextUp rOut, ()) mem := by
  have hbNN : 0 ≤ f64ValRat b := Rat.le_of_lt hbPos
  have hrbGe : f64ValRat rhoJ * f64ValRat b ≤ f64ValRat (ivNextUp rRb) :=
    sound_nextUp_fmul hrhoF hbF hRb hrbF
  refine hQ (ivNextUp rOut)
    (fun hOutF => ⟨hbarF, hrhoF, hrhoPos, hbF, hbNN, fun c x hc hx0 hxb => ?_⟩)
    (fun ρMin M_ρ M_β M_bar _ _ _ hρMinPos _ hrhoLo hrhoHi hMρB _ hbHi hMβB hbarAbs hMbarB => ?_)
  · have hOps :=
      f64IsFinite_operands_of_nextUp_sub hOut hOutF (ivNextUp_ne_ninf _) (ivNextDn_ne_pinf _)
    have hrb2F := f64IsFinite_rhs_of_nextDn_pos_mul f64IsFinite_half
      (by rw [f64ValRat_half]; exact rat_half_pos) hQr hOps.2 (ivNextDn_ne_pinf _)
    have hb2F := f64IsFinite_rhs_of_nextDn_pos_mul hrhoF hrhoPos hRb2 hrb2F (ivNextDn_ne_pinf _)
    have hlinGe := sound_nextUp_fmul hbarF hbF hLin hOps.1
    have hb2Le := sound_nextDn_fmul hbF hbF hB2 hb2F
    have hrb2Le := sound_nextDn_fmul hrhoF hb2F hRb2 hrb2F
    have hqLe := sound_nextDn_fmul f64IsFinite_half hrb2F hQr hOps.2
    rw [f64ValRat_half] at hqLe
    have houtGe := sound_nextUp_fsub hOps.1 hOps.2 hOut hOutF
    have hqLeExact : f64ValRat (ivNextDn rQ) ≤ (f64ValRat rhoJ / 2) * ratSq (f64ValRat b) := by
      rw [r_div_two_eq, Rat.mul_assoc]
      exact r_tr hqLe (r_ml (r_tr hrb2Le (r_ml hb2Le (Rat.le_of_lt hrhoPos))) rat_half_nn)
    have hEnd := half_conj_end_ineq hrhoPos hc (Rat.le_trans hrbGe hbarGeRb) hx0 hxb
    exact r_tr hEnd (r_tr (r_sub_le hlinGe hqLeExact) houtGe)
  · have hT := half_conj_end_tight hbarF hrhoF hbF hbarPos hrhoPos hrhoHi hMρB hbPos
      hbHi hMβB hbarAbs hMbarB (Rat.le_trans hrbGe hbarGeRb) hLin hB2 hRb2 hQr hOut
    have herr := half_conj_err_nonneg hρMinPos
      (Rat.le_trans (Rat.le_of_lt hrhoPos) hrhoHi) (Rat.le_trans hbNN hbHi)
      (Rat.le_trans (rat_abs_nonneg _) hbarAbs)
    refine ⟨hT.1, hT.2.1, r_tr hT.2.2 ?_⟩
    rw [r_add_swap (l0HalfConjExact (f64ValRat barC) (f64ValRat rhoJ) (f64ValRat b))]
    exact r_tr (r_le_add_r herr.1) (r_le_add_r herr.2.2)

private theorem half_conj_int_post {barC rhoJ b rRb r2r rC2 rOut : BitVec 64}
    {mem : Mem 64} {Q : Post [f64]} {X : XPost}
    (hQ : bwenL0VsolvHalfConjHiSpec (barC, rhoJ, b, ()) mem Q X)
    (hbarF : f64IsFinite barC = true) (hrhoF : f64IsFinite rhoJ = true)
    (hbF : f64IsFinite b = true) (hbarPos : 0 < f64ValRat barC)
    (hrhoPos : 0 < f64ValRat rhoJ) (hbPos : 0 < f64ValRat b)
    (h2rF : f64IsFinite (ivNextDn r2r) = true) (h2rPos : 0 < f64ValRat (ivNextDn r2r))
    (hNotEnd : f64IsFinite (ivNextUp rRb) = true → fcmpLeaf .ge .d barC (ivNextUp rRb) = false)
    (hRb : floatResultRel .d
      (UnpackedFloat.mul .binary64 (unpackFloat .d rhoJ) (unpackFloat .d b)) rRb)
    (h2r : floatResultRel .d (UnpackedFloat.mul .binary64
      (unpackFloat .d 0x4000000000000000#64) (unpackFloat .d rhoJ)) r2r)
    (hC2 : floatResultRel .d
      (UnpackedFloat.mul .binary64 (unpackFloat .d barC) (unpackFloat .d barC)) rC2)
    (hOut : floatResultRel .d (UnpackedFloat.div .binary64
      (unpackFloat .d (ivNextUp rC2)) (unpackFloat .d (ivNextDn r2r))) rOut) :
    Q (ivNextUp rOut, ()) mem := by
  have hbNN : 0 ≤ f64ValRat b := Rat.le_of_lt hbPos
  refine hQ (ivNextUp rOut)
    (fun hOutF => ⟨hbarF, hrhoF, hrhoPos, hbF, hbNN, fun c x hc hx0 _ => ?_⟩)
    (fun ρMin M_ρ M_β M_bar _ _ _ hρMinPos hρMin200 hrhoLo hrhoHi hMρB _ hbHi hMβB hbarAbs _ => ?_)
  · have hc2F := f64IsFinite_lhs_of_nextUp_pos_div h2rF h2rPos hOut hOutF (ivNextUp_ne_ninf _)
    have hc2Ge := sound_nextUp_fmul hbarF hbarF hC2 hc2F
    have h2rLe := sound_nextDn_fmul f64IsFinite_two hrhoF h2r h2rF
    rw [f64ValRat_two] at h2rLe
    have houtGe := sound_nextUp_fdiv hc2F h2rF (Rat.ne_of_gt h2rPos) hOut hOutF
    have h1 := rat_div_le_div_of_nonneg_right hc2Ge
      (rat_mul_pos (by decide : (0 : Rat) < 2) hrhoPos)
    have hinv := rat_one_div_le_one_div h2rPos h2rLe
    have hc2NN := Rat.le_trans (Rat.mul_nonneg (Rat.le_of_lt hbarPos) (Rat.le_of_lt hbarPos)) hc2Ge
    have h2 := Rat.mul_le_mul_of_nonneg_left hinv hc2NN
    have hqGe : ratSq (f64ValRat barC) / (2 * f64ValRat rhoJ) ≤ _ :=
      Rat.le_trans h1 (by
        have heq : ∀ u v : Rat, u * (1 / v) = u / v := fun u v => by
          rw [Rat.div_def, Rat.div_def, Rat.one_mul]
        rw [heq, heq] at h2; exact h2)
    exact Rat.le_trans (half_conj_quad_ineq hrhoPos hc hx0) (Rat.le_trans hqGe houtGe)
  · have hrbT := nextUp_fmul_nn_tight hrhoF hbF hRb
      (Rat.mul_nonneg (Rat.le_of_lt hrhoPos) hbNN)
      (p2_m (Rat.le_of_lt hrhoPos) hbNN
        (Rat.le_trans hrhoHi hMρB) (Rat.le_trans hbHi hMβB) 400 rfl) rfl
    have hbarLtRbHi : f64ValRat barC ≤
        f64ValRat rhoJ * f64ValRat b + 4 * u64 * (f64ValRat rhoJ * f64ValRat b) + 4 * eta64 :=
      Classical.byContradiction fun hgt => by
        have htrue :=
          (fcmpLeaf_eq_rat_ge hbarF hrbT.1).mpr (r_tr hrbT.2.2 (Rat.le_of_lt (Rat.not_le.mp hgt)))
        exact Bool.noConfusion (htrue.symm.trans (hNotEnd hrbT.1) : true = false)
    have hT := half_conj_int_tight hbarF hrhoF hbarPos hbPos hρMinPos hρMin200
      hrhoLo hrhoHi hMρB hbHi hMβB hbarLtRbHi h2r hC2 hOut
    have herr := half_conj_err_nonneg hρMinPos
      (Rat.le_trans (Rat.le_of_lt hrhoPos) hrhoHi) (Rat.le_trans hbNN hbHi)
      (Rat.le_trans (rat_abs_nonneg _) hbarAbs)
    exact ⟨hT.2.2.1, hT.2.2.2.1, r_tr hT.2.2.2.2 (r_ar (r_le_add_r herr.2.1))⟩

private theorem half_conj_pinf_ret {barC rhoJ b : BitVec 64} {mem : Mem 64}
    {Q : Post [f64]} {X : XPost}
    (hQ : bwenL0VsolvHalfConjHiSpec (barC, rhoJ, b, ()) mem Q X)
    (hno : ∀ (ρMin M_ρ M_β M_bar : Rat),
      f64IsFinite barC = true → f64IsFinite rhoJ = true → f64IsFinite b = true →
      0 < ρMin → pow2Z (-200) ≤ ρMin → ρMin ≤ f64ValRat rhoJ →
      f64ValRat rhoJ ≤ M_ρ → M_ρ ≤ pow2Z 200 →
      0 ≤ f64ValRat b → f64ValRat b ≤ M_β → M_β ≤ pow2Z 200 →
      (f64ValRat barC).abs ≤ M_bar → M_bar ≤ pow2Z 645 → False) :
    Q (0x7FF0000000000000#64, ()) mem :=
  hQ 0x7FF0000000000000#64
    (fun hf => by rw [f64IsFinite_pinf_false] at hf; cases hf)
    (fun ρMin M_ρ M_β M_bar h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 =>
      False.elim (hno ρMin M_ρ M_β M_bar h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13))

public theorem bwen_l0_vsolv_half_conj_hi_wp (Γ : Env)
    (hUp : Γ.Has "f64_next_up" f64NextUpSpec)
    (hDn : Γ.Has "f64_next_dn" f64NextDnSpec) :
    ∀ xs m Q X, bwenL0VsolvHalfConjHiSpec xs m Q X →
      Func.wp Γ bwen_l0_vsolv_half_conj_hi_body xs m Q X := by
  rintro ⟨barC, rhoJ, b, ⟨⟩⟩ mem Q X hQ
  dsimp only [Func.wp, bwen_l0_vsolv_half_conj_hi_body]
  c0_hstep; fsteps_straight
  fguard => hbarFin hbarInf
  · fsteps_straight; fguard => hrhoFin hrhoInf
    · fsteps_straight; fguard => hrhoGt hrhoNgt
      · fsteps_straight; fguard => hbFin hbInf
        · fsteps_straight; fguard => hbGe hbNge
          · have hbarF := (f64IsFinite_iff_expMask barC).mpr hbarFin
            have hrhoF := (f64IsFinite_iff_expMask rhoJ).mpr hrhoFin
            have hbF := (f64IsFinite_iff_expMask b).mpr hbFin
            have hrhoPos := (fcmpLeaf_gt_zero_iff hrhoF).mp hrhoGt
            have hbNN := (fcmpLeaf_ge_zero_iff hbF).mp hbGe
            fsteps_straight; fguard => hbarLe hbarNle
            · fsteps_straight
              exact half_conj_zero_ret (X := X) hQ hbarF hrhoF hbF hrhoPos hbNN
                (Or.inl ((fcmpLeaf_le_zero_iff hbarF).mp hbarLe))
            fsteps_straight; fguard => hbEq hbNe
            · fsteps_straight
              exact half_conj_zero_ret (X := X) hQ hbarF hrhoF hbF hrhoPos hbNN
                (Or.inr ((fcmpLeaf_eq_zero_iff hbF).mp hbEq))
            have hbarPos : 0 < f64ValRat barC := Classical.byContradiction fun h => by
              exact Bool.noConfusion
                (((fcmpLeaf_le_zero_iff hbarF).mpr (Rat.not_lt.mp h)).symm.trans hbarNle)
            have hbPos : 0 < f64ValRat b := Classical.byContradiction fun h => by
              have h0 : f64ValRat b = 0 := Rat.le_antisymm (Rat.not_lt.mp h) hbNN
              exact Bool.noConfusion (((fcmpLeaf_eq_zero_iff hbF).mpr h0).symm.trans hbNe)
            fsteps_straight; rename_i hRb; c0_hcall hUp; dsimp only [f64NextUpSpec]
            c0_hstep; fsteps_straight
            have hIntGoal :
                (f64IsFinite (ivNextUp _) = true → fcmpLeaf .ge .d barC (ivNextUp _) = false) →
                J () mem := fun hNotEnd => by
              apply hJ; apply wp_blocks_get_here; fsteps_straight
              rename_i h2r; c0_hcall hDn; dsimp only [f64NextDnSpec]
              c0_hstep; fsteps_straight
              fguard => h2rFin h2rInf
              · fsteps_straight; fguard => h2rGt h2rLe
                · fsteps_straight; rename_i hC2; c0_hcall hUp; dsimp only [f64NextUpSpec]
                  fsteps_straight; rename_i hOut; c0_hcall hUp; dsimp only [f64NextUpSpec]
                  fsteps_straight
                  have h2rF := (f64IsFinite_iff_expMask _).mpr h2rFin
                  exact half_conj_int_post (X := X) hQ hbarF hrhoF hbF hbarPos hrhoPos hbPos h2rF
                    ((fcmpLeaf_gt_zero_iff h2rF).mp h2rGt) hNotEnd hRb h2r hC2 hOut
                · fsteps_straight
                  exact half_conj_pinf_ret hQ fun _ _ _ _ _ hrhoF' _ hρP hρ2 hLo hHi hM _ _ _ _ =>
                    fun _ => by
                      have h2rT := half_conj_two_rho_tight hrhoF' hρP hρ2 hLo hHi hM h2r
                      exact Bool.noConfusion
                        (((fcmpLeaf_gt_zero_iff h2rT.1).mpr h2rT.2).symm.trans h2rLe)
              · fsteps_straight
                exact half_conj_pinf_ret hQ fun _ _ _ _ _ hrhoF' _ hρP hρ2 hLo hHi hM _ _ _ _ _ =>
                  ((f64IsFinite_iff_expMask _).mp
                    (half_conj_two_rho_tight hrhoF' hρP hρ2 hLo hHi hM h2r).1) h2rInf
            fguard => hrbFin hrbInf
            · fsteps_straight; fguard => hbarGe hbarNge
              · fsteps_straight; rename_i hLin; c0_hcall hUp; dsimp only [f64NextUpSpec]
                fsteps_straight; rename_i hB2; c0_hcall hDn; dsimp only [f64NextDnSpec]
                fsteps_straight; rename_i hRb2; c0_hcall hDn; dsimp only [f64NextDnSpec]
                fsteps_straight; rename_i hQr; c0_hcall hDn; dsimp only [f64NextDnSpec]
                fsteps_straight; rename_i hOut; c0_hcall hUp; dsimp only [f64NextUpSpec]
                fsteps_straight
                have hrbF := (f64IsFinite_iff_expMask _).mpr hrbFin
                exact half_conj_end_post (X := X) hQ hbarF hrhoF hbF hbarPos hrhoPos hbPos hrbF
                  ((fcmpLeaf_eq_rat_ge hbarF hrbF).mp hbarGe) hRb hLin hB2 hRb2 hQr hOut
              · exact hIntGoal fun _ => hbarNge
            · exact hIntGoal fun hf => False.elim (((f64IsFinite_iff_expMask _).mp hf) hrbInf)
          · fsteps_straight
            exact half_conj_pinf_ret hQ fun _ _ _ _ _ _ hbF _ _ _ _ _ hbNN _ _ _ _ =>
              Bool.noConfusion (((fcmpLeaf_ge_zero_iff hbF).mpr hbNN).symm.trans hbNge)
        · fsteps_straight
          exact half_conj_pinf_ret hQ fun _ _ _ _ _ _ hbF _ _ _ _ _ _ _ _ _ _ =>
            ((f64IsFinite_iff_expMask b).mp hbF) hbInf
      · fsteps_straight
        exact half_conj_pinf_ret hQ fun _ _ _ _ _ hrhoF _ hρP _ hLo _ _ _ _ _ _ _ =>
          Bool.noConfusion
            (((fcmpLeaf_gt_zero_iff hrhoF).mpr (rat_lt_of_lt_of_le hρP hLo)).symm.trans hrhoNgt)
    · fsteps_straight
      exact half_conj_pinf_ret hQ fun _ _ _ _ _ hrhoF _ _ _ _ _ _ _ _ _ _ _ =>
        ((f64IsFinite_iff_expMask rhoJ).mp hrhoF) hrhoInf
  · fsteps_straight
    exact half_conj_pinf_ret hQ fun _ _ _ _ hbarF _ _ _ _ _ _ _ _ _ _ _ _ =>
      ((f64IsFinite_iff_expMask barC).mp hbarF) hbarInf

/-! ## 3. `bwen_l0_vsolv_leaf_primal_upper_wp` -/

@[expose] public def LpuExpMem (probPtr lam0Ptr betaPtr outPtr : BitVec 64)
    (ps : BwenProbStruct) (pb : ProbBufs) (lam0Ws betaWs : List (BitVec 64))
    (outS : BwenCertOutStruct) (Rrest : Mem 64 → Prop) : Mem 64 → Prop :=
  array64 probPtr [ps.n, ps.p, ps.nGroups, ps.pX, ps.pY, ps.pLamPos, ps.pLamNeg,
      ps.pRho, ps.pLo, ps.pHi, ps.pGroupPtr, ps.pGroupKind, ps.pGroupW] ⋆
    array64 ps.pX pb.xWs ⋆ array64 ps.pY pb.yWs ⋆
    array64 ps.pLamPos pb.lpWs ⋆ array64 ps.pLamNeg pb.lnWs ⋆
    array64 ps.pRho pb.rhoWs ⋆ array64 ps.pLo pb.loWs ⋆ array64 ps.pHi pb.hiWs ⋆
    array64 lam0Ptr lam0Ws ⋆ array64 betaPtr betaWs ⋆
    array64 outPtr [outS.D_lo, outS.P_hi, outS.gap_hi, outS.rad_hi,
      outS.tmp_lo, outS.tmp_hi, outS.certified, outS.screenedCount, outS.errCode] ⋆
    Rrest

private theorem sep_move_g (B g b1 b2 b3 r : Mem 64 → Prop) :
    B ⋆ g ⋆ b1 ⋆ b2 ⋆ b3 ⋆ r = B ⋆ b1 ⋆ b2 ⋆ b3 ⋆ (g ⋆ r) := by
  rw [sep_assoc B g b1, sep_comm g b1, ← sep_assoc B b1 g,
      sep_assoc (B ⋆ b1) g b2, sep_comm g b2, ← sep_assoc (B ⋆ b1) b2 g,
      sep_assoc (B ⋆ b1 ⋆ b2) g b3, sep_comm g b3, ← sep_assoc (B ⋆ b1 ⋆ b2) b3 g,
      sep_assoc (B ⋆ b1 ⋆ b2 ⋆ b3) g r]

public theorem lpu_mem_equiv (probPtr lam0Ptr betaPtr outPtr : BitVec 64)
    (ps : BwenProbStruct) (pb : ProbBufs) (lam0Ws betaWs : List (BitVec 64))
    (R : Mem 64 → Prop) :
    ∃ Rrest : Mem 64 → Prop, ∀ (outS : BwenCertOutStruct) (m0 : Mem 64),
      (ProbMem probPtr ps pb ⋆ array64 lam0Ptr lam0Ws ⋆ array64 betaPtr betaWs ⋆
        BwenCertOutMem outPtr outS ⋆ R) m0 ↔
      LpuExpMem probPtr lam0Ptr betaPtr outPtr ps pb lam0Ws betaWs outS Rrest m0 := by
  refine ⟨(if ps.nGroups = 0#64 then emp
           else array (t := i32) ps.pGroupPtr pb.gPtrWs ⋆
                array (t := i32) ps.pGroupKind pb.gKindWs ⋆
                array64 ps.pGroupW pb.gWws) ⋆ R, fun outS m0 => ?_⟩
  exact (congrFun (sep_move_g _ _ (array64 lam0Ptr lam0Ws) (array64 betaPtr betaWs)
    (BwenCertOutMem outPtr outS) R) m0).to_iff

#assert_std3 leaf_primal_fit_row_step
#assert_std3 leaf_primal_pen_coord_step
#assert_std3 leaf_primal_final_step
#assert_std3 bwen_l0_vsolv_half_conj_hi_wp

end LeanQbe.T.Examples.NumOpt.Proofs.L0Solver.LeafPrimalBound
