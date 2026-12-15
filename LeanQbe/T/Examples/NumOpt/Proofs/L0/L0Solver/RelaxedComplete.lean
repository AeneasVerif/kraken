/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.NumOpt.Proofs.L0.L0VerifiedSolverSpecs
public import LeanQbe.T.Examples.NumOpt.Spec.ArchimedeanLifts
import LeanQbe.T.Examples.NumOpt.Proofs.L0.L0Solver.LeafMath
import LeanQbe.T.Examples.NumOpt.Proofs.L0.L0Solver.LeafCcdMath
import LeanQbe.T.Examples.NumOpt.Proofs.Convex.DualGap.DualLowerCompMath
import LeanQbe.T.Examples.GrindCheckers.Common.ProofPrelude
meta import LeanQbe.T.Native.Std3Guard

/-!
# `NumOpt.Proofs.L0Solver.RelaxedComplete`: Relaxed `ℓ₀` Completeness & Coercive Lifts (`<= std3`)

Pure (`<= std3`, zero FrameCalc, zero `maxHeartbeats`, zero `sorry`) mathematical bridge powering
all three relaxed completeness regimes of `bwen_l0_verified_solver`:
1. **`ρ = 0` Finite-Box `O(1/K)` Regime**: `leaf_ccd_cycle_rho0_step`, `l0_leaf_gap_closes_rho0_box`
   via `DualGapTermination.dualGap_le_of_primal_err_box` / `l0_rsc_leaf_dual_gap_closes`.
2. **`ρ = 0` Pure BSS RSC (`RestrictedStrongConvex P K μK`) `O(log(1/tol))` Regime & Support-`K`
   FP Floor (`l0LeafFpFloorK`)**: `leaf_ccd_cycle_rsc_step`, `leaf_ccd_rsc_geom_step`,
   `l0_leaf_gap_closes_rsc`, `l0LeafFpFloorK_eq_l0LeafFpFloor`.
3. **Empty-Support Leaf Dual Step & `node_dual_lower` Tightness Math** (`ρ = 0` safe):
   `l0_empty_leaf_dual_final_step`, `l0_node_dual_lam0_step`, `l0_node_dual_final_bounds`.
4. **Coercive Unbounded-Box (`[-∞, +∞]^p`) Archimedean Lift (`l0_coercive_unbounded_opt_R`)**:
   lifts finite sublevel-box optimality (`L2`, `L1` at `ρ = 0`, or `RSC` at `ρ = 0`) to global
   unconstrained optimality over ALL `β' : Fin p → R` in ANY `[ArchimedeanField R]`!
-/

set_option autoImplicit false

universe u

namespace LeanQbe.T.Examples.NumOpt.Proofs.L0Solver.RelaxedComplete

open LeanQbe.T LeanQbe.T.FC FC.Head Float.Model
open LeanQbe.T.Examples.NumOpt.Spec
open LeanQbe.T.Examples.NumOpt.Spec.ArchimedeanField
open LeanQbe.T.Examples.NumOpt.Proofs
open LeanQbe.T.Examples.NumOpt.Proofs.CheckerSpecs
open LeanQbe.T.Examples.NumOpt.Proofs.L0VerifiedSolverSpecs
open LeanQbe.T.Examples.NumOpt.Proofs.L0Solver.LeafMath
open LeanQbe.T.Examples.NumOpt.Proofs.L0Solver.LeafCcdMath
open LeanQbe.T.Examples.NumOpt.Proofs.DualGap.DualLowerCompMath

/-! ## 0. Private Pure-Kernel `Rat` & `pow2Z` Micro-Kit -/

private local instance : Std.Associative (α := Rat) (· + ·) := ⟨Rat.add_assoc⟩
private local instance : Std.Commutative (α := Rat) (· + ·) := ⟨Rat.add_comm⟩
private local instance : Std.Associative (α := Rat) (· * ·) := ⟨Rat.mul_assoc⟩
private local instance : Std.Commutative (α := Rat) (· * ·) := ⟨Rat.mul_comm⟩
private theorem r_tr {a b c : Rat} (h1 : a ≤ b) (h2 : b ≤ c) : a ≤ c := Rat.le_trans h1 h2
private theorem r_nn {n : Nat} : (0 : Rat) ≤ (n : Rat) := Rat.natCast_nonneg
private theorem r_ml {a b c : Rat} (h : a ≤ b) (hc : 0 ≤ c) : c * a ≤ c * b :=
  Rat.mul_le_mul_of_nonneg_left h hc
private theorem r_mr {a b c : Rat} (h : a ≤ b) (hc : 0 ≤ c) : a * c ≤ b * c :=
  Rat.mul_le_mul_of_nonneg_right h hc
private theorem r_al {a b c : Rat} (h : a ≤ b) : c + a ≤ c + b := Rat.add_le_add_left.mpr h
private theorem r_ar {a b c : Rat} (h : a ≤ b) : a + c ≤ b + c := Rat.add_le_add_right.mpr h
private theorem r_add_le {a b c d : Rat} (h1 : a ≤ b) (h2 : c ≤ d) : a + c ≤ b + d :=
  r_tr (r_ar h1) (r_al h2)
private theorem r_sub_le {a b c d : Rat} (h1 : a ≤ b) (h2 : d ≤ c) : a - c ≤ b - d := by
  rw [Rat.sub_eq_add_neg, Rat.sub_eq_add_neg]; exact r_add_le h1 (Rat.neg_le_neg h2)
private theorem r_le_add_r {a b : Rat} (hb : 0 ≤ b) : a ≤ a + b := by
  have := Rat.add_le_add_left (c := a).mpr hb; rwa [Rat.add_zero] at this
private theorem r_le_add_l {a b : Rat} (ha : 0 ≤ a) : b ≤ a + b := by
  have := Rat.add_le_add_right (c := b).mpr ha; rwa [Rat.zero_add] at this
private theorem r_sub_le_self {a b : Rat} (hb : 0 ≤ b) : a - b ≤ a := by
  rw [Rat.sub_right_le_iff_le_add]; exact r_le_add_r hb
private theorem r_sub_add_eq (a b c : Rat) : a - b - c = a - (b + c) := by
  rw [Rat.sub_eq_add_neg, Rat.sub_eq_add_neg, Rat.sub_eq_add_neg, Rat.neg_add, Rat.add_assoc]
private theorem r_nat_add (a b c : Nat) (h : a + b = c) :
    OfNat.ofNat (α := Rat) a + OfNat.ofNat b = OfNat.ofNat c := by
  change (a : Rat) + (b : Rat) = (c : Rat); rw [← Rat.natCast_add, h]
private theorem r_nat_mul (a b c : Nat) (h : a * b = c) :
    OfNat.ofNat (α := Rat) a * OfNat.ofNat b = OfNat.ofNat c := by
  change (a : Rat) * (b : Rat) = (c : Rat); rw [← Rat.natCast_mul, h]
private theorem r_frac_nn (a b : Nat) : (0 : Rat) ≤ OfNat.ofNat a / OfNat.ofNat b := by
  change (0 : Rat) ≤ (a : Rat) / (b : Rat)
  rcases Nat.eq_zero_or_pos b with rfl | hb
  · rw [Rat.div_def, show ((0 : Nat) : Rat) = 0 from rfl, Rat.inv_zero, Rat.mul_zero]
    exact Rat.le_refl
  · exact rat_div_nonneg (@r_nn a) (Rat.natCast_pos.mpr hb)
private theorem r_frac_le_frac (a b c d : Nat)
    (h : (Nat.ble 1 b && Nat.ble 1 d && Nat.ble (a * d) (c * b)) = true) :
    OfNat.ofNat (α := Rat) a / OfNat.ofNat b ≤ OfNat.ofNat c / OfNat.ofNat d := by
  have ⟨h1, h3⟩ := Bool.and_eq_true_iff.mp h; have ⟨hb, hd⟩ := Bool.and_eq_true_iff.mp h1
  change (a : Rat) / (b : Rat) ≤ (c : Rat) / (d : Rat)
  rw [rat_div_le_iff (Rat.natCast_pos.mpr (Nat.le_of_ble_eq_true hb)), Rat.div_def, Rat.mul_assoc,
    Rat.mul_comm ((d : Rat)⁻¹), ← Rat.mul_assoc, ← Rat.div_def,
    rat_le_div_iff (Rat.natCast_pos.mpr (Nat.le_of_ble_eq_true hd)),
    ← Rat.natCast_mul, ← Rat.natCast_mul]
  exact Rat.natCast_le_natCast.mpr (Nat.le_of_ble_eq_true h3)
private theorem r_frac_le_nat (a b c : Nat) (h : (Nat.ble 1 b && Nat.ble a (c * b)) = true) :
    OfNat.ofNat (α := Rat) a / OfNat.ofNat b ≤ OfNat.ofNat c := by
  have ⟨hb, hle⟩ := Bool.and_eq_true_iff.mp h; change (a : Rat) / (b : Rat) ≤ (c : Rat)
  rw [rat_div_le_iff (Rat.natCast_pos.mpr (Nat.le_of_ble_eq_true hb)), ← Rat.natCast_mul]
  exact Rat.natCast_le_natCast.mpr (Nat.le_of_ble_eq_true hle)
private theorem r_frac_eq_nat (a b c : Nat) (h : (Nat.ble 1 b && (a == c * b)) = true) :
    OfNat.ofNat (α := Rat) a / OfNat.ofNat b = OfNat.ofNat c := by
  have ⟨hb, heq⟩ := Bool.and_eq_true_iff.mp h; change (a : Rat) / (b : Rat) = (c : Rat)
  have h1 : (a : Rat) = (c : Rat) * (b : Rat) := by rw [← Rat.natCast_mul, beq_iff_eq.mp heq]
  rw [h1, Rat.mul_div_cancel (Rat.ne_of_gt (Rat.natCast_pos.mpr (Nat.le_of_ble_eq_true hb)))]
private theorem r_frac_mul_nat (a b c d : Nat) (h : (Nat.ble 1 b && (a * c == d * b)) = true) :
    OfNat.ofNat (α := Rat) a / OfNat.ofNat b * OfNat.ofNat c = OfNat.ofNat d := by
  change (a : Rat) / (b : Rat) * (c : Rat) = (d : Rat)
  rw [Rat.div_def, Rat.mul_assoc, Rat.mul_comm ((b : Rat)⁻¹), ← Rat.mul_assoc, ← Rat.div_def,
    ← Rat.natCast_mul]
  exact r_frac_eq_nat (a * c) b d h
private theorem r_nat_mul_frac (c a b d : Nat) (h : (Nat.ble 1 b && (a * c == d * b)) = true) :
    OfNat.ofNat (α := Rat) c * (OfNat.ofNat a / OfNat.ofNat b) = OfNat.ofNat d := by
  rw [Rat.mul_comm]; exact r_frac_mul_nat a b c d h
private theorem r_frac_add_frac (a b d c : Nat) (h : a + b = c) :
    OfNat.ofNat (α := Rat) a / OfNat.ofNat d + OfNat.ofNat b / OfNat.ofNat d =
      OfNat.ofNat c / OfNat.ofNat d := by
  change (a : Rat) / (d : Rat) + (b : Rat) / (d : Rat) = (c : Rat) / (d : Rat)
  rw [Rat.div_def, Rat.div_def, Rat.div_def, ← Rat.add_mul, ← Rat.natCast_add, h]
private theorem r_frac_add_nat (a d b c : Nat) (h : (Nat.ble 1 d && (a + b * d == c)) = true) :
    OfNat.ofNat (α := Rat) a / OfNat.ofNat d + OfNat.ofNat b = OfNat.ofNat c / OfNat.ofNat d := by
  have ⟨hd, heq⟩ := Bool.and_eq_true_iff.mp h
  change (a : Rat) / (d : Rat) + (b : Rat) = (c : Rat) / (d : Rat)
  have hb : (b : Rat) = ((b * d : Nat) : Rat) / (d : Rat) :=
    (r_frac_eq_nat (b * d) d b (Bool.and_eq_true_iff.mpr ⟨hd, beq_iff_eq.mpr rfl⟩)).symm
  rw [hb]; exact r_frac_add_frac a (b * d) d c (beq_iff_eq.mp heq)
private theorem r_two_mul (a : Rat) : 2 * a = a + a := by
  rw [← r_nat_add 1 1 2 rfl, Rat.add_mul, Rat.one_mul]
private theorem r_half_mul_two (a : Rat) : (1 / 2) * (2 * a) = a := by
  rw [← Rat.mul_assoc, r_frac_mul_nat 1 2 2 1 rfl, Rat.one_mul]
private theorem r_add_half (a : Rat) : a + (1 / 2) * a = (3 / 2) * a := by
  have h : (1 : Rat) + 1 / 2 = 3 / 2 := by rw [Rat.add_comm]; exact r_frac_add_nat 1 2 1 3 rfl
  rw [← h, Rat.add_mul, Rat.one_mul]
private theorem r_add_quarter (a : Rat) : a + (1 / 4) * a = (5 / 4) * a := by
  have h : (1 : Rat) + 1 / 4 = 5 / 4 := by rw [Rat.add_comm]; exact r_frac_add_nat 1 4 1 5 rfl
  rw [← h, Rat.add_mul, Rat.one_mul]
private theorem r_mul_le_of_le_one {c x : Rat} (hc : c ≤ 1) (hx : 0 ≤ x) : c * x ≤ x := by
  have := r_mr hc hx; rwa [Rat.one_mul] at this
private theorem r_u64_nn : 0 ≤ u64 := Rat.le_of_lt u64_pos
private theorem r_eta_nn : 0 ≤ eta64 := Rat.le_of_lt eta64_pos
private theorem r_cu_nn (c : Nat) : 0 ≤ OfNat.ofNat c * u64 :=
  Rat.mul_nonneg (@r_nn c) r_u64_nn
private theorem r_ce_nn (c : Nat) : 0 ≤ OfNat.ofNat c * eta64 :=
  Rat.mul_nonneg (@r_nn c) r_eta_nn
private theorem r_abs_of_nonneg {x : Rat} (hx : 0 ≤ x) : x.abs = x := by
  rw [rat_abs_eq, ite_eq_left hx]
private theorem r_abs_of_band {x e M d : Rat} (he : e.abs ≤ M)
    (hlo : e - d ≤ x) (hhi : x ≤ e + d) : x.abs ≤ M + d := by
  have ⟨he1, he2⟩ := rat_abs_le_iff.mp he; refine rat_abs_le_iff.mpr ⟨?_, r_tr hhi (r_ar he2)⟩
  rw [Rat.neg_add, ← Rat.sub_eq_add_neg]; exact r_tr (r_sub_le he1 Rat.le_refl) hlo
private theorem r_abs_sub {x y a b : Rat} (hx : x.abs ≤ a) (hy : y.abs ≤ b) :
    (x - y).abs ≤ a + b := by
  rw [Rat.sub_eq_add_neg]; exact r_tr (rat_abs_add_le x (-y)) (r_add_le hx (by rwa [rat_abs_neg]))
private theorem r_abs_add {x y a b : Rat} (hx : x.abs ≤ a) (hy : y.abs ≤ b) :
    (x + y).abs ≤ a + b := r_tr (rat_abs_add_le x y) (r_add_le hx hy)
private theorem p2_nat_le (m k : Nat) (h : Nat.ble m (2 ^ k) = true) :
    OfNat.ofNat (α := Rat) m ≤ pow2Z (k : Int) := by
  change (m : Rat) ≤ pow2Z (k : Int)
  rw [pow2Z_ofNat_eq k]; exact Rat.natCast_le_natCast.mpr (Nat.le_of_ble_eq_true h)
private theorem p2_half_of_le {x : Rat} {a b : Int} (hx : x ≤ pow2Z a)
    (h : decide (a + 1 ≤ b) = true) : x ≤ (1 / 2) * pow2Z b := by
  have h1 : pow2Z (a + 1) ≤ pow2Z b := pow2Z_le_of_le (of_decide_eq_true h)
  rw [pow2Z_add_one] at h1; have h2 := r_ml h1 (r_frac_nn 1 2)
  rw [r_half_mul_two] at h2; exact r_tr hx h2
private theorem p2_add_3half_half {x y : Rat} {a b : Int} (hx : x ≤ (3 / 2) * pow2Z a)
    (hy : y ≤ (1 / 2) * pow2Z a) (hab : decide (a + 1 ≤ b) = true) : x + y ≤ pow2Z b := by
  refine r_tr ?_ (pow2Z_le_of_le (of_decide_eq_true hab)); rw [pow2Z_add_one]
  exact r_tr (r_add_le hx hy) (by
    rw [← Rat.add_mul, r_frac_add_frac 3 1 2 4 rfl, r_frac_eq_nat 4 2 2 rfl]; exact Rat.le_refl)
private theorem r_mn {a b : Rat} (ha : 0 ≤ a) (hb : 0 ≤ b) : 0 ≤ a * b := Rat.mul_nonneg ha hb
private theorem r_an {a b : Rat} (ha : 0 ≤ a) (hb : 0 ≤ b) : 0 ≤ a + b := Rat.add_nonneg ha hb
private theorem p2_m {x y : Rat} {a b : Int} (hx0 : 0 ≤ x) (hy0 : 0 ≤ y) (hx : x ≤ pow2Z a)
    (hy : y ≤ pow2Z b) (c : Int) (h : decide (a + b ≤ c) = true) : x * y ≤ pow2Z c :=
  pow2Z_mul_le hx0 hy0 hx hy (c := c) (of_decide_eq_true h)
private theorem p2_s {x y : Rat} {a b : Int} (hx : x ≤ pow2Z a) (hy : y ≤ pow2Z b) (c : Int)
    (h : decide (a ≤ c - 1 ∧ b ≤ c - 1 ∧ (c - 1) + 1 ≤ c) = true) : x + y ≤ pow2Z c :=
  have ⟨h1, h2, h3⟩ := of_decide_eq_true h; pow2Z_sum_le hx hy (k := c - 1) (c := c) h1 h2 h3
private theorem p2_4e_le : 4 * eta64 ≤ pow2Z (-1073) := by rw [four_eta64_eq]; exact Rat.le_refl
private theorem p2_4u_le_half : 4 * u64 ≤ 1 / 2 := by
  rw [four_u64_eq, ← pow2Z_neg_one]; exact pow2Z_le_of_le (by decide)
private theorem p2_4u_le_eighth : 4 * u64 ≤ 1 / 8 := by
  rw [four_u64_eq]
  have h8 : (1 : Rat) / 8 = pow2Z (-3) := by
    have h1 : pow2Z (-3) * pow2Z 3 = 1 := by rw [← pow2Z_add]; rfl
    rw [pow2Z_3_eq] at h1; have h2 := congrArg (· * (1 / 8 : Rat)) h1
    rw [Rat.mul_assoc, r_nat_mul_frac 8 1 8 1 rfl, Rat.mul_one, Rat.one_mul] at h2; exact h2.symm
  rw [h8]; exact pow2Z_le_of_le (by decide)
private theorem p2_8u_le : 8 * u64 ≤ pow2Z (-50) := by
  unfold u64; rw [← pow2Z_3_eq, ← pow2Z_add]; exact Rat.le_refl
private theorem p2_8e_le : 8 * eta64 ≤ pow2Z (-1072) := by
  unfold eta64; rw [← pow2Z_3_eq, ← pow2Z_add]; exact Rat.le_refl
private theorem p2_16u_le : 16 * u64 ≤ pow2Z (-49) := by
  unfold u64; rw [← pow2Z_4_eq, ← pow2Z_add]; exact Rat.le_refl
private theorem p2_64u_le : 64 * u64 ≤ pow2Z (-47) := by
  unfold u64; rw [← pow2Z_6_eq, ← pow2Z_add]; exact Rat.le_refl
private theorem p2_128u_le : 128 * u64 ≤ pow2Z (-46) := by
  unfold u64
  rw [← show pow2Z 7 = 128 by change pow2Z ((7 : Nat) : Int) = _; rw [pow2Z_ofNat_eq 7]; decide,
    ← pow2Z_add]; exact Rat.le_refl
private theorem p2_128e_le : 128 * eta64 ≤ pow2Z (-1068) := by
  unfold eta64
  rw [← show pow2Z 7 = 128 by change pow2Z ((7 : Nat) : Int) = _; rw [pow2Z_ofNat_eq 7]; decide,
    ← pow2Z_add]; exact Rat.le_refl
private theorem n_mul_20u_le {n : Nat} (hn : n ≤ bwenMaxDim) : (n : Rat) * (20 * u64) ≤ 1 / 4 := by
  have h1 := p2_m (by decide : (0 : Rat) ≤ 20) r_u64_nn (p2_nat_le 20 5 rfl) u64_le_pow2Z (-48) rfl
  have h2 := p2_m r_nn (r_cu_nn 20) (maxDim_le_pow2Z20 hn) h1 (-28) rfl
  exact r_tr h2 (pow2Z_neg2_eq ▸ pow2Z_le_of_le (by decide))
private theorem n_mul_20e_le {n : Nat} (hn : n ≤ bwenMaxDim) :
    (n : Rat) * (20 * eta64) ≤ pow2Z (-1050) := by
  have h1 := p2_m (by decide : (0 : Rat) ≤ 20) r_eta_nn
    (p2_nat_le 20 5 rfl) eta64_le_pow2Z (-1070) rfl
  exact p2_m r_nn (r_ce_nn 20) (maxDim_le_pow2Z20 hn) h1 (-1050) rfl
private theorem r_add_err_pow2 {M : Rat} {n : Nat} {a b : Int}
    (hn : n ≤ bwenMaxDim) (hM0 : 0 ≤ M) (hM : M ≤ pow2Z a)
    (ha : decide ((-1050 : Int) + 1 ≤ a) = true) (hab : decide (a + 1 ≤ b) = true) :
    M + (n : Rat) * (20 * u64 * M + 20 * eta64) ≤ pow2Z b := by
  rw [Rat.mul_add, ← Rat.mul_assoc (n : Rat) (20 * u64), ← Rat.add_assoc]
  have h1 : M + (n : Rat) * (20 * u64) * M ≤ (3 / 2) * pow2Z a := by
    have hm := r_mr (n_mul_20u_le hn) hM0
    have h2 := Rat.add_le_add_left (c := M).mpr hm; rw [r_add_quarter] at h2
    exact r_tr h2 (r_tr (r_mr (r_frac_le_frac 5 4 3 2 rfl) hM0) (r_ml hM (r_frac_nn 3 2)))
  exact p2_add_3half_half h1 (p2_half_of_le (n_mul_20e_le hn) ha) hab

public section

/-! ## 1. Nonnegativity & Basic Monotonicity of Relaxed Error Constants -/

theorem l0LeafEpsCoordCMin_nonneg {n p : Nat} {B : BwenProblem n p} (R : BwenBoxRegime B) :
    0 ≤ l0LeafEpsCoordCMin R := by
  have hpNN : (0 : Rat) ≤ (p : Rat) := r_nn; have hnNN : (0 : Rat) ≤ (n : Rat) := r_nn
  have h1uNN : 0 ≤ 1 + u64 := r_an (by decide) r_u64_nn
  have hδrmNN : 0 ≤ l0LeafDeltaRMax R := r_an
    (r_mn (r_mn (r_mn (by decide) hpNN) r_u64_nn) R.M_r_nonneg)
    (r_mn (r_mn (by decide : (0 : Rat) ≤ 8) hpNN) r_eta_nn)
  have hddNN : 0 ≤ l0LeafDeltaDot R := r_an (r_mn (r_mn (r_mn (r_mn
      (r_mn (by decide) hnNN) hnNN) r_u64_nn) R.hMX) (l0LeafMrHat_nonneg R))
    (r_mn (r_mn (by decide) hnNN) r_eta_nn)
  have hdrNN : 0 ≤ l0LeafDeltaDrift R := r_mn (r_mn hnNN R.hMX) hδrmNN
  have hδdgNN : 0 ≤ R.δ_diag := r_an (r_an (r_mn (r_mn h1uNN R.δ_col_nonneg) R.hMβ)
    (r_mn (r_mn (r_mn r_u64_nn hnNN) (ratSq_nonneg R.M_X)) R.hMβ))
    r_eta_nn
  have hdcNN : 0 ≤ l0LeafDeltaC R := r_an (r_mn h1uNN (r_an (r_an hddNN hdrNN) hδdgNN))
    (r_mn r_u64_nn R.M_g_nonneg)
  unfold l0LeafEpsCoordCMin; have hc4 : 0 < R.cMin / 4 := rat_div_pos R.hcMinPos (by decide)
  have h1 := r_mn (r_mn (r_an (by decide : (0 : Rat) ≤ 2) r_u64_nn) r_u64_nn)
    (r_an R.M_g_nonneg hdcNN)
  exact r_an (r_an (rat_div_nonneg (r_an h1 hdcNN) hc4)
    (rat_div_nonneg (r_mn R.M_g_nonneg R.δ_a_nonneg) (rat_mul_pos hc4 R.hcMinPos)))
    r_eta_nn

theorem l0LeafEStepCMin_nonneg {n p : Nat} {B : BwenProblem n p} (R : BwenBoxRegime B) :
    0 ≤ l0LeafEStepCMin R := r_an
    (r_mn (rat_div_nonneg R.c_max_nonneg (by decide : (0 : Rat) < 2))
      (ratSq_nonneg (l0LeafEpsCoordCMin R)))
    (r_mn R.G_1_nonneg (l0LeafEpsCoordCMin_nonneg R))

theorem l0LeafDelta2CMin_nonneg {n p : Nat} {B : BwenProblem n p} (R : BwenBoxRegime B) :
    0 ≤ l0LeafDelta2CMin R := r_mn r_nn (ratSq_nonneg _)

theorem l0LeafEwCMin_nonneg {n p : Nat} {B : BwenProblem n p} (R : BwenBoxRegime B) :
    0 ≤ l0LeafEwCMin R := by
  unfold l0LeafEwCMin
  have h1 : 0 ≤ (n : Rat) * (p : Rat) * ratSq R.M_X + R.M_ρ :=
    r_an (r_mn (r_mn r_nn r_nn) (ratSq_nonneg R.M_X)) R.hMρ
  exact r_an (r_mn (rat_div_nonneg (r_mn r_nn h1)
      (by decide : (0 : Rat) < 2)) (ratSq_nonneg (l0LeafEpsCoordCMin R)))
    (r_mn (r_mn r_nn R.G_1_nonneg) (l0LeafEpsCoordCMin_nonneg R))

theorem l0LeafEPathRsc_nonneg {n p : Nat} {B : BwenProblem n p} (R : BwenBoxRegime B)
    {μK : Rat} (hμ : 0 < μK) : 0 ≤ l0LeafEPathRsc R μK := r_mn r_nn (r_an
    (r_mn (rat_div_nonneg (by decide : (0 : Rat) ≤ 4) hμ) (l0LeafEStepCMin_nonneg R))
    (r_mn (by decide : (0 : Rat) ≤ 2) (ratSq_nonneg (l0LeafEpsCoordCMin R))))

theorem l0LeafECycRsc_nonneg {n p K : Nat} {B : BwenProblem n p} (R : BwenBoxRegime B)
    {μK L_max : Rat} (hμ : 0 < μK) : 0 ≤ l0LeafECycRsc R K μK L_max := by
  unfold l0LeafECycRsc rscCycleRatioC
  have hcNN : 0 ≤ 4 * (K : Rat) * (K : Rat) * ratSq L_max / ratSq μK :=
    rat_div_nonneg (r_mn (r_mn (r_mn (by decide) r_nn)
      r_nn) (ratSq_nonneg L_max)) (rat_mul_pos hμ hμ)
  have hcoef : 0 ≤ (K : Rat) * (K : Rat) * ratSq L_max / μK :=
    rat_div_nonneg (r_mn (r_mn r_nn r_nn) (ratSq_nonneg L_max)) hμ
  have hnum := r_an (l0LeafEwCMin_nonneg R) (r_mn hcoef (r_an (l0LeafEPathRsc_nonneg R hμ)
      (r_mn (by decide : (0 : Rat) ≤ 4) (l0LeafDelta2CMin_nonneg R))))
  exact rat_div_nonneg hnum (rat_lt_of_lt_of_le (by decide : (0 : Rat) < 1) (r_le_add_r hcNN))

private theorem rc_empty_fit_nn {n p : Nat} {B : BwenProblem n p} (R : BwenBoxRegime B) :
    let M_rh := l0LeafMrHat R; let M_yt := (n : Rat) * R.M_y * M_rh
    let ytErr := (n : Rat) * (20 * u64 * M_yt + 20 * eta64); let M_tt := (n : Rat) * ratSq M_rh
    let ttErr := (n : Rat) * (20 * u64 * M_tt + 20 * eta64)
    let halfTtErr := (1 / 2) * ttErr + 4 * u64 * ((1 / 2) * (M_tt + ttErr)) + 4 * eta64
    let M_df := M_yt + ytErr + (1 / 2) * (M_tt + ttErr) + halfTtErr
    let dualFitErr := ytErr + halfTtErr + 4 * u64 * M_df + 4 * eta64
    0 ≤ M_yt ∧ 0 ≤ M_tt ∧ 0 ≤ ytErr ∧ 0 ≤ ttErr ∧ 0 ≤ halfTtErr ∧ 0 ≤ M_df ∧ 0 ≤ dualFitErr := by
  intro M_rh M_yt ytErr M_tt ttErr halfTtErr M_df dualFitErr
  have h1 : 0 ≤ M_yt := r_mn (r_mn r_nn R.hMy) (l0LeafMrHat_nonneg R)
  have h2 : 0 ≤ M_tt := r_mn r_nn (ratSq_nonneg _)
  have h3 : 0 ≤ ytErr := r_mn r_nn (r_an (r_mn (r_cu_nn 20) h1) (r_ce_nn 20))
  have h4 : 0 ≤ ttErr := r_mn r_nn (r_an (r_mn (r_cu_nn 20) h2) (r_ce_nn 20))
  have h5 : 0 ≤ halfTtErr := r_an (r_an (r_mn (r_frac_nn 1 2) h4)
    (r_mn (r_cu_nn 4) (r_mn (r_frac_nn 1 2) (r_an h2 h4)))) (r_ce_nn 4)
  have h6 : 0 ≤ M_df := r_an (r_an (r_an h1 h3) (r_mn (r_frac_nn 1 2) (r_an h2 h4))) h5
  exact ⟨h1, h2, h3, h4, h5, h6, r_an (r_an (r_an h3 h5) (r_mn (r_cu_nn 4) h6)) (r_ce_nn 4)⟩

private theorem rc_4u4e_p2 {M : Rat} {a b : Int} (hM0 : 0 ≤ M) (hM : M ≤ pow2Z a)
    (hb : decide (b + 1 = a) = true)
    (hbe : decide (b ≤ a - 1 ∧ -1073 ≤ a - 1 ∧ (a - 1) + 1 ≤ a) = true) :
    4 * u64 * M + 4 * eta64 ≤ pow2Z a := by
  have ha : 4 * u64 * M ≤ pow2Z b := by
    have hm := r_tr (r_mr p2_4u_le_half hM0) (r_ml hM (r_frac_nn 1 2))
    rwa [show pow2Z a = 2 * pow2Z b by rw [← of_decide_eq_true hb, pow2Z_add_one],
      r_half_mul_two] at hm
  exact p2_s ha p2_4e_le a hbe

theorem l0EmptyLeafDualFpErr_nonneg {n p : Nat} {B : BwenProblem n p} (R : BwenBoxRegime B) :
    0 ≤ l0EmptyLeafDualFpErr R := by
  unfold l0EmptyLeafDualFpErr; have ⟨_, _, _, _, _, hMdf, hdfE⟩ := rc_empty_fit_nn R
  have hMb := r_an hMdf hdfE; have hbE := r_an (r_an hdfE (r_mn (r_cu_nn 4) hMb)) (r_ce_nn 4)
  exact r_an (r_an hbE (r_mn (r_cu_nn 4) (r_an hMb hbE))) (r_ce_nn 4)

theorem l0NodeDualFpErr_ge_empty {n p : Nat} {B : BwenProblem n p} (R : BwenBoxRegime B)
    {M_lam0 : Rat} (hMl : 0 ≤ M_lam0) :
    l0EmptyLeafDualFpErr R ≤ l0NodeDualFpErr R M_lam0 := by
  unfold l0NodeDualFpErr
  have h32p : (0 : Rat) ≤ 32 * ((p : Rat) + 1) := r_mn (by decide) (r_an r_nn (by decide))
  have h1 := r_mn (r_mn h32p r_u64_nn) (r_mn (@r_nn p) hMl); have h2 := r_mn h32p r_eta_nn
  exact r_tr (r_le_add_l R.E_dual_lo_nonneg) (r_tr (r_le_add_r h1) (r_le_add_r h2))

theorem l0LeafPrimalFpErr_nonneg {n p : Nat} {B : BwenProblem n p} (R : BwenBoxRegime B)
    {M_lam0 : Rat} (hMl : 0 ≤ M_lam0) : 0 ≤ l0LeafPrimalFpErr R M_lam0 := by
  unfold l0LeafPrimalFpErr l0LeafPrimalResErr l0LeafCoordPenMax
  let Δr := (p : Rat) * (20 * u64 * R.M_r + 20 * eta64); let r2Max := ratSq (R.M_r + Δr)
  let fitRowErr := 2 * R.M_r * Δr + ratSq Δr + 4 * u64 * r2Max + 4 * eta64
  let fitSumErr := (n : Rat) * fitRowErr + (n : Rat) * (8 * u64 * ((n : Rat) * r2Max) + 8 * eta64)
  let M_fit := (n : Rat) * r2Max + fitSumErr
  let halfFitErr := (1 / 2) * fitSumErr + 4 * u64 * ((1 / 2) * M_fit) + 4 * eta64
  let M_pen1 := R.M_lam * R.M_β + (1 / 2) * R.M_ρ * ratSq R.M_β + M_lam0
  let penCoordErr := 32 * u64 * M_pen1 + (32 + 4 * R.M_ρ) * eta64
  let penSumErr := (p : Rat) * (penCoordErr + 16 * u64 * ((p : Rat) * M_pen1) + 16 * eta64)
  let M_tot := (1 / 2) * M_fit + (p : Rat) * M_pen1 + halfFitErr + penSumErr
  change 0 ≤ halfFitErr + penSumErr + 4 * u64 * M_tot + 4 * eta64
  have hnNN : (0 : Rat) ≤ (n : Rat) := r_nn; have hpNN : (0 : Rat) ≤ (p : Rat) := r_nn
  have hΔr : 0 ≤ Δr := r_mn hpNN (r_an (r_mn (r_cu_nn 20) R.M_r_nonneg) (r_ce_nn 20))
  have hr2 : 0 ≤ r2Max := ratSq_nonneg _
  have hrow : 0 ≤ fitRowErr := r_an (r_an (r_an
    (r_mn (r_mn (by decide) R.M_r_nonneg) hΔr) (ratSq_nonneg Δr))
    (r_mn (r_cu_nn 4) hr2)) (r_ce_nn 4)
  have hfs : 0 ≤ fitSumErr := r_an (r_mn hnNN hrow) (r_mn hnNN (r_an
      (r_mn (r_cu_nn 8) (r_mn hnNN hr2)) (r_ce_nn 8)))
  have hMfit : 0 ≤ M_fit := r_an (r_mn hnNN hr2) hfs
  have hhf : 0 ≤ halfFitErr := r_an (r_an (r_mn (r_frac_nn 1 2) hfs)
    (r_mn (r_cu_nn 4) (r_mn (r_frac_nn 1 2) hMfit))) (r_ce_nn 4)
  have hMpen : 0 ≤ M_pen1 := r_an (r_an (r_mn R.hMlam R.hMβ)
    (r_mn (r_mn (r_frac_nn 1 2) R.hMρ) (ratSq_nonneg R.M_β))) hMl
  have hpce : 0 ≤ penCoordErr := r_an (r_mn (r_cu_nn 32) hMpen)
    (r_mn (r_an (by decide) (r_mn (by decide) R.hMρ)) r_eta_nn)
  have hpse : 0 ≤ penSumErr := r_mn hpNN (r_an (r_an hpce
    (r_mn (r_cu_nn 16) (r_mn hpNN hMpen))) (r_ce_nn 16))
  have hMtot : 0 ≤ M_tot := r_an (r_an (r_an
    (r_mn (r_frac_nn 1 2) hMfit) (r_mn hpNN hMpen)) hhf) hpse
  exact r_an (r_an (r_an hhf hpse) (r_mn (r_cu_nn 4) hMtot)) (r_ce_nn 4)

theorem l0_leaf_mrHat_of_res_err {P : UnifiedProb} {lam0 loVal hiVal : RVec P.p}
    {hl0 : L0ValidProb P lam0}
    {hlo : ∀ j, P.lo j = some (loVal j)} {hhi : ∀ j, P.hi j = some (hiVal j)}
    {hcurv : ∀ j : Fin P.p, 0 < finSum (fun i => ratSq (P.X i j)) + P.rho j}
    {Rg : BwenBoxRegime (P.toBwenProblem loVal hiVal hlo hhi hcurv)}
    {a : Fin P.p → NodeState} {β : RVec P.p} {θ : RVec P.n}
    (hβ : (leafBwenProb (toL0BwenProb P lam0 hl0 loVal hiVal hlo hhi hcurv) a).BoxFeas β)
    (hθErr : ∀ i : Fin P.n,
      (θ i - (leafBwenProb (toL0BwenProb P lam0 hl0 loVal hiVal hlo hhi hcurv) a).res β i).abs ≤
        l0LeafDeltaR0 Rg) :
    (∀ i : Fin P.n, (θ i).abs ≤ Rg.M_rHat) ∧ (∀ i : Fin P.n, (θ i).abs ≤ l0LeafMrHat Rg) := by
  let Pl0 := toL0BwenProb P lam0 hl0 loVal hiVal hlo hhi hcurv; let B_a := leafBwenProb Pl0 a
  let R_a := leafRegimeOf Pl0 Rg a
  have hres : ∀ i : Fin P.n, (B_a.res β i).abs ≤ Rg.M_r := fun i =>
    (regime_res_abs_le_Mr R_a hβ i).2
  have hpuM := r_mn (r_mn (@r_nn P.p) r_u64_nn) Rg.M_r_nonneg
  have hpe := r_mn (@r_nn P.p) r_eta_nn
  have hδLe1 : l0LeafDeltaR0 Rg ≤ Rg.δ_rMax := by
    unfold l0LeafDeltaR0 BwenBoxRegime.δ_rMax
    rw [Rat.mul_assoc 4, Rat.mul_assoc 4, Rat.mul_assoc 4 (P.p : Rat) eta64]
    rw [show 12 * (P.p : Rat) * u64 * Rg.M_r = 12 * ((P.p : Rat) * u64 * Rg.M_r) by ac_rfl,
      show 6 * (P.p : Rat) * eta64 = 6 * ((P.p : Rat) * eta64) by ac_rfl]
    exact r_add_le (r_mr (by decide) hpuM) (r_mr (by decide) hpe)
  have hδLe2 : l0LeafDeltaR0 Rg ≤ l0LeafDeltaRMax Rg := by
    unfold l0LeafDeltaR0 l0LeafDeltaRMax
    rw [Rat.mul_assoc 4, Rat.mul_assoc 4, Rat.mul_assoc 4 (P.p : Rat) eta64]
    rw [show 24 * (P.p : Rat) * u64 * Rg.M_r = 24 * ((P.p : Rat) * u64 * Rg.M_r) by ac_rfl,
      show 12 * (P.p : Rat) * eta64 = 12 * ((P.p : Rat) * eta64) by ac_rfl]
    exact r_add_le (r_mr (by decide) hpuM) (r_mr (by decide) hpe)
  have htri : ∀ i : Fin P.n, (θ i).abs ≤ Rg.M_r + l0LeafDeltaR0 Rg := fun i => by
    have ht := rat_abs_add_le (θ i - B_a.res β i) (B_a.res β i); rw [Rat.sub_add_cancel] at ht
    exact r_tr ht (by rw [Rat.add_comm Rg.M_r]; exact r_add_le (hθErr i) (hres i))
  exact ⟨fun i => r_tr (htri i) (r_al hδLe1), fun i => r_tr (htri i) (r_al hδLe2)⟩

/-! ## 2. Leaf CCD Cycle Progress for `ρ = 0` Finite-Box (`O(1/K)`) & Pure BSS RSC (`O(log)`) -/

private theorem leaf_cycle_common {n p : Nat} {B : BwenProblem n p} (R : BwenBoxRegime B)
    {steps : List (ApproxStep p)} (hcoords : steps.map ApproxStep.coord = List.finRange p)
    (hacc : ∀ st ∈ steps, st.accepted = true)
    {β0 : RVec p} (hβ0 : B.BoxFeas β0)
    (hstepBox : ∀ st ∈ steps, B.lo st.coord ≤ st.value ∧ st.value ≤ B.hi st.coord)
    (hstepErr : ∀ pre st suf, steps = pre ++ st :: suf →
      (st.value - B.coordTarget (approxCycle pre β0) st.coord).abs ≤ l0LeafEpsCoordCMin R) :
    let β' := approxCycle steps β0
    let before : Fin p → RVec p := fun j => approxCycle (steps.take j.val) β0
    let w : RVec p := fun j => B.coordTarget (before j) j
    steps.length = p ∧ (steps.map ApproxStep.coord).Nodup ∧ B.BoxFeas β' ∧
    (∀ j : Fin p, B.BoxFeas (before j)) ∧
    (∀ j : Fin p, ∃ pre suf st, steps = pre ++ st :: suf ∧ st.coord = j ∧
      before j = approxCycle pre β0) ∧
    normSq (vecSub β' w) ≤ l0LeafDelta2CMin R ∧
    B.obj β' - B.obj w ≤ l0LeafEwCMin R ∧
    (∀ pre st suf, steps = pre ++ st :: suf → st.accepted = true →
      B.obj (setCoord (approxCycle pre β0) st.coord st.value) -
      B.obj (setCoord (approxCycle pre β0) st.coord
        (B.coordTarget (approxCycle pre β0) st.coord)) ≤ l0LeafEStepCMin R) := by
  intro β' before w
  have hlen : steps.length = p := by
    have := congrArg List.length hcoords; simp at this; exact this
  have hnodup : (steps.map ApproxStep.coord).Nodup := by
    rw [hcoords]; exact List.nodup_finRange p
  have hfinalBox : B.BoxFeas β' :=
    leaf_approxCycle_boxFeas steps hβ0 (fun st hst _ => hstepBox st hst)
  have hsplit_j : ∀ j : Fin p,
      steps = steps.take j.val ++ steps[j.val]'(hlen.symm ▸ j.isLt) :: steps.drop (j.val + 1) ∧
      (steps[j.val]'(hlen.symm ▸ j.isLt)).coord = j := fun j => by
    have hj : j.val < steps.length := hlen.symm ▸ j.isLt
    refine ⟨by rw [← List.drop_eq_getElem_cons hj, List.take_append_drop], ?_⟩
    have hmap := congrArg (fun l => l[j.val]?) hcoords
    rw [List.getElem?_map, List.getElem?_eq_getElem hj, Option.map_some,
      List.getElem?_eq_getElem (by simp [j.isLt]), List.getElem_finRange] at hmap
    exact Option.some.inj hmap
  have hbefore : ∀ j : Fin p, ∃ pre suf st, steps = pre ++ st :: suf ∧ st.coord = j ∧
      before j = approxCycle pre β0 := fun j =>
    ⟨steps.take j.val, steps.drop (j.val + 1), steps[j.val]'(hlen.symm ▸ j.isLt),
      (hsplit_j j).1, (hsplit_j j).2, rfl⟩
  have hbeforeBox : ∀ j : Fin p, B.BoxFeas (before j) := fun j =>
    leaf_approxCycle_boxFeas (steps.take j.val) hβ0
      (fun s hs _ => hstepBox s (List.mem_of_mem_take hs))
  have hwBox : B.BoxFeas w := fun j => B.coordTarget_boxFeas (before j) j
  have hepsNN := l0LeafEpsCoordCMin_nonneg R
  have hfinal_sub_w : ∀ j : Fin p, (β' j - w j).abs ≤ l0LeafEpsCoordCMin R := fun j => by
    have ⟨hsp, hcj⟩ := hsplit_j j; let pre := steps.take j.val
    let st := steps[j.val]'(hlen.symm ▸ j.isLt); let suf := steps.drop (j.val + 1)
    have htail_nodup : ((st :: suf).map ApproxStep.coord).Nodup := by
      rw [hsp, List.map_append] at hnodup; exact (List.nodup_append.mp hnodup).2.1
    simp only [List.map_cons, List.nodup_cons] at htail_nodup
    have hstAcc : st.accepted = true := hacc st (List.getElem_mem (hlen.symm ▸ j.isLt))
    have hβ'j : β' j = st.value := by
      dsimp only [β']; rw [hsp, approxCycle_append]
      change approxCycle suf (applyApproxStep (before j) st) j = st.value
      rw [approxCycle_apply_of_not_mem (hcj ▸ htail_nodup.1)]
      unfold applyApproxStep; rw [ite_eq_left hstAcc]; unfold setCoord; rw [hcj, ite_eq_left rfl]
    rw [hβ'j]; have herr := hstepErr pre st suf hsp; rwa [hcj] at herr
  have hΔ2 : normSq (vecSub β' w) ≤ l0LeafDelta2CMin R := by
    unfold normSq vecSub l0LeafDelta2CMin; rw [← finSum_const (n := p)]
    refine finSum_le fun j => rat_sq_le_sq_of_abs_le ?_
    rw [r_abs_of_nonneg hepsNN]; exact hfinal_sub_w j
  have hEw : B.obj β' - B.obj w ≤ l0LeafEwCMin R :=
    B.obj_sub_le_of_coord_err R.hMX R.hMy R.hMβ R.hMlam R.hMρ hepsNN
      R.hX R.hy R.hlamNN R.hlam R.hrhoHi (fun j => R.boxFeas_abs_le hwBox j) hfinal_sub_w
  have hstepObj : ∀ pre st suf, steps = pre ++ st :: suf → st.accepted = true →
      B.obj (setCoord (approxCycle pre β0) st.coord st.value) -
      B.obj (setCoord (approxCycle pre β0) st.coord
        (B.coordTarget (approxCycle pre β0) st.coord)) ≤ l0LeafEStepCMin R := by
    intro pre st suf hsp _
    have hpreBox : B.BoxFeas (approxCycle pre β0) :=
      leaf_approxCycle_boxFeas pre hβ0 (fun s hs _ => hstepBox s (by rw [hsp]; simp [hs]))
    have htBox : (B.coordTarget (approxCycle pre β0) st.coord).abs ≤ R.M_β :=
      R.boxFeas_abs_le (fun k => B.coordTarget_boxFeas (approxCycle pre β0) k) st.coord
    exact B.coord_obj_lipschitz_excess R.hMX R.hMy R.hMβ R.hMρ hepsNN
      R.hX R.hy R.hlamNN R.hlam R.hrhoHi (fun k => R.boxFeas_abs_le hpreBox k)
      st.coord htBox (hstepErr pre st suf hsp)
  exact ⟨hlen, hnodup, hfinalBox, hbeforeBox, hbefore, hΔ2, hEw, hstepObj⟩

private theorem leaf_boxDiamSq_le {n p : Nat} (Pl0 : L0BwenProb n p)
    (Rg : BwenBoxRegime Pl0.toBwenProblem) (a : Fin p → NodeState) :
    (leafBwenProb Pl0 a).boxDiamSq ≤ Rg.D_box2 := by
  unfold BwenProblem.boxDiamSq BwenBoxRegime.D_box2; refine finSum_le fun j => ?_
  dsimp only [leafBwenProb]; by_cases h0a : a j = .fixed0
  · simp only [h0a, ↓reduceIte, Rat.sub_self]
    rw [show ratSq (0 : Rat) = 0 by unfold ratSq; exact Rat.mul_zero 0]
    exact ratSq_nonneg (Pl0.hi j - Pl0.lo j)
  · simp only [h0a, ↓reduceIte]; exact Rat.le_refl

/-- **Full-Cycle Leaf Reciprocal Step at `ρ = 0` (`<= std3`):**
Works uniformly for EVERY leaf `a` (including degenerate/empty leaves with `B_a.boxDiamSq = 0`!). -/
theorem leaf_ccd_cycle_rho0_step {n p : Nat} (Pl0 : L0BwenProb n p)
    (Rg : BwenBoxRegime Pl0.toBwenProblem) (a : Fin p → NodeState)
    {steps : List (ApproxStep p)} (hcoords : steps.map ApproxStep.coord = List.finRange p)
    (hacc : ∀ st ∈ steps, st.accepted = true)
    {β0 βstar : RVec p} (hβ0 : (leafBwenProb Pl0 a).BoxFeas β0)
    (hstar : (leafBwenProb Pl0 a).BoxFeas βstar)
    (hstepBox : ∀ st ∈ steps,
      (leafBwenProb Pl0 a).lo st.coord ≤ st.value ∧ st.value ≤ (leafBwenProb Pl0 a).hi st.coord)
    (hstepErr : ∀ pre st suf, steps = pre ++ st :: suf →
      (st.value - (leafBwenProb Pl0 a).coordTarget (approxCycle pre β0) st.coord).abs ≤
        l0LeafEpsCoordCMin (leafRegimeOf Pl0 Rg a))
    (_hDboxPos : 0 < Rg.D_box2) (hLpos : 0 < Rg.L) :
    let B_a := leafBwenProb Pl0 a
    let β' := approxCycle steps β0
    let h0 := B_a.obj β0 - B_a.obj βstar
    let h1 := B_a.obj β' - B_a.obj βstar
    B_a.BoxFeas β' ∧
    (l0LeafEwCMin Rg < h1 →
      h1 ≤ h0 - Rg.a_ccd * ratSq (h1 - l0LeafEwCMin Rg) + l0LeafEFloorRho0 Rg) := by
  intro B_a β' h0 h1; let R_a := leafRegimeOf Pl0 Rg a
  obtain ⟨hlen, hnodup, hfinalBox, _, hbefore, hΔ2, hEw, hstepObj⟩ :=
    leaf_cycle_common R_a hcoords hacc hβ0 hstepBox hstepErr
  refine ⟨hfinalBox, fun hgt => ?_⟩
  have hD_le : finSum (fun j : Fin p => ratSq (B_a.hi j - B_a.lo j)) ≤ Rg.D_box2 :=
    leaf_boxDiamSq_le Pl0 Rg a
  by_cases hDa0 : finSum (fun j : Fin p => ratSq (B_a.hi j - B_a.lo j)) = 0
  · exfalso
    have heq : β' = βstar := funext fun j => by
      have hsq0 : ratSq (B_a.hi j - B_a.lo j) = 0 := Rat.le_antisymm
        (hDa0 ▸ finSum_le_of_nonneg_single (fun k => ratSq_nonneg (B_a.hi k - B_a.lo k)) j)
        (ratSq_nonneg _)
      have hhl : B_a.hi j = B_a.lo j := by
        have h0 := (ratSq_eq_zero_iff _).mp hsq0; have := congrArg (· + B_a.lo j) h0
        rwa [Rat.sub_add_cancel, Rat.zero_add] at this
      have hb1 := hfinalBox j; have hb2 := hstar j; rw [hhl] at hb1 hb2
      exact (Rat.le_antisymm hb1.2 hb1.1).trans (Rat.le_antisymm hb2.2 hb2.1).symm
    have h1z : h1 = 0 := by dsimp only [h1]; rw [heq, Rat.sub_self]
    exact Rat.not_le.mpr (h1z ▸ hgt) (l0LeafEwCMin_nonneg Rg)
  · have hDaPos : 0 < finSum (fun j : Fin p => ratSq (B_a.hi j - B_a.lo j)) :=
      Rat.lt_of_le_of_ne (finSum_nonneg fun j => ratSq_nonneg _) (Ne.symm hDa0)
    have hPath : actualStepSq steps β0 ≤
        (4 / R_a.cMin) * (B_a.obj β0 - B_a.obj β') + l0LeafEPathCMin R_a := by
      have hp := B_a.actualStepSq_le_of_step_slack R_a.hcMinPos R_a.hcurvLo
        (l0LeafEStepCMin_nonneg R_a) steps β0 hβ0
        (fun st hst _ => hstepBox st hst) (fun pre st suf hsp _ => hstepErr pre st suf hsp) hstepObj
      rwa [hlen] at hp
    have hrec := (B_a.perturbed_ccd_cycle_reciprocal R_a.hcMinPos hLpos R_a.hLip hnodup hstar
      hDaPos (fun j => approxCycle (steps.take j.val) β0) hbefore hEw hPath).1 hgt
    have haLe : Rg.a_ccd ≤ R_a.cMin / (8 * (p : Rat) * ratSq R_a.L *
          finSum (fun j : Fin p => ratSq (B_a.hi j - B_a.lo j))) := by
      unfold BwenBoxRegime.a_ccd
      have h8pL : 0 < 8 * (p : Rat) * ratSq Rg.L :=
        rat_mul_pos (rat_mul_pos (by decide) (Rat.natCast_pos.mpr Rg.hDims.2.2.1))
          (rat_mul_pos hLpos hLpos)
      have hdenLe := r_ml hD_le (Rat.le_of_lt h8pL)
      have hm := r_ml
        (rat_one_div_le_one_div (rat_mul_pos h8pL hDaPos) hdenLe) (Rat.le_of_lt Rg.hcMinPos)
      rw [Rat.div_def 1, Rat.div_def 1, Rat.one_mul, Rat.one_mul,
        ← Rat.div_def, ← Rat.div_def] at hm
      exact hm
    have hflLe : (R_a.cMin / 4) * (l0LeafEPathCMin R_a + 2 * normSq (vecSub β'
          (fun j => B_a.coordTarget (approxCycle (steps.take j.val) β0) j))) ≤
        l0LeafEFloorRho0 Rg := by
      change (Rg.cMin / 4) * (l0LeafEPathCMin Rg + 2 * _) ≤
        (Rg.cMin / 4) * (l0LeafEPathCMin Rg + 2 * l0LeafDelta2CMin Rg)
      exact r_ml (r_al (r_ml hΔ2 (by decide)))
        (rat_div_nonneg (Rat.le_of_lt Rg.hcMinPos) (by decide : (0 : Rat) < 4))
    have hsqMul := r_mr haLe (ratSq_nonneg (h1 - l0LeafEwCMin Rg))
    exact r_tr hrec (r_add_le (r_sub_le Rat.le_refl hsqMul) hflLe)

/-- **Full-Cycle Leaf Geometric Contraction at `ρ = 0` under Pure-BSS RSC (`<= std3`):** -/
theorem leaf_ccd_cycle_rsc_step {n p K : Nat} (Pl0 : L0BwenProb n p)
    (Rg : BwenBoxRegime Pl0.toBwenProblem) (a : Fin p → NodeState)
    (hleaf : ∀ j : Fin p, a j ≠ .undec) (hK1 : 1 ≤ K) (hcard : nodeFixed1Count a ≤ K)
    {μK L_max : Rat} (hrsc : RestrictedStrongConvex Pl0 K μK)
    (hLnn : 0 ≤ L_max) (hL : ∀ j : Fin p, a j = .fixed1 → Pl0.colSq j ≤ L_max)
    {steps : List (ApproxStep p)} (hcoords : steps.map ApproxStep.coord = List.finRange p)
    (hacc : ∀ st ∈ steps, st.accepted = true)
    {β0 βstar : RVec p} (hβ0 : (leafBwenProb Pl0 a).BoxFeas β0)
    (hstar : (leafBwenProb Pl0 a).BoxFeas βstar)
    (hstepBox : ∀ st ∈ steps,
      (leafBwenProb Pl0 a).lo st.coord ≤ st.value ∧ st.value ≤ (leafBwenProb Pl0 a).hi st.coord)
    (hstepErr : ∀ pre st suf, steps = pre ++ st :: suf →
      (st.value - (leafBwenProb Pl0 a).coordTarget (approxCycle pre β0) st.coord).abs ≤
        l0LeafEpsCoordCMin (leafRegimeOf Pl0 Rg a)) :
    let B_a := leafBwenProb Pl0 a
    let β' := approxCycle steps β0
    B_a.BoxFeas β' ∧
    B_a.obj β' - B_a.obj βstar ≤ rscCycleFactorQ K μK L_max * (B_a.obj β0 - B_a.obj βstar) +
        l0LeafECycRsc Rg K μK L_max := by
  intro B_a β'; let R_a := leafRegimeOf Pl0 Rg a
  obtain ⟨hlen, hnodup, hfinalBox, hbeforeBox, hbefore, hΔ2, hEw, hstepObj⟩ :=
    leaf_cycle_common R_a hcoords hacc hβ0 hstepBox hstepErr
  refine ⟨hfinalBox, ?_⟩
  have hcurvGeμ : ∀ j : Fin p, μK ≤ B_a.curv j := fun j => by
    let Sj : Fin p → Bool := fun k => k == j
    have hSjCnt : finCount Sj ≤ K := by
      have h1 : finCount Sj = 1 := by
        unfold finCount Sj
        have hfl := finSum_ite_bool_const (f := fun k : Fin p => k == j) (c := (1 : Rat))
        have heq : (fun k : Fin p => if (k == j) = true then (1 : Rat) else 0) =
            (fun k : Fin p => if k = j then (1 : Rat) else 0) :=
          funext fun k => by by_cases h : k = j <;> simp [h]
        rw [heq, finSum_ite_eq, Rat.mul_one] at hfl; exact Rat.natCast_inj.mp hfl.symm
      exact h1 ▸ hK1
    exact (rsc_colSq_ge_mu hrsc hSjCnt (beq_self_eq_true j)).2
  have hPath : actualStepSq steps β0 ≤
      (4 / μK) * (B_a.obj β0 - B_a.obj β') + l0LeafEPathRsc R_a μK := by
    have hp := B_a.actualStepSq_le_of_step_slack hrsc.1 hcurvGeμ
      (l0LeafEStepCMin_nonneg R_a) steps β0 hβ0
      (fun st hst _ => hstepBox st hst) (fun pre st suf hsp _ => hstepErr pre st suf hsp) hstepObj
    rwa [hlen] at hp
  have hcon := l0_rsc_ccd_cycle_contraction Pl0 hrsc hLnn a hleaf hcard
    (fun j hj => hL j (by unfold leafSupportMask at hj; simpa using hj))
    hnodup hstar (fun j => approxCycle (steps.take j.val) β0)
    (fun j _ => leafBoxFeas_supportedOn Pl0 a hleaf (hbeforeBox j))
    (fun j _ => hbefore j) hEw hPath
  dsimp only at hcon; let c := rscCycleRatioC K μK L_max
  have hcNN : 0 ≤ c := rat_div_nonneg (r_mn (r_mn (r_mn (by decide) r_nn)
      r_nn) (ratSq_nonneg L_max)) (rat_mul_pos hrsc.1 hrsc.1)
  have hcoefNN : 0 ≤ (K : Rat) * (K : Rat) * ratSq L_max / μK :=
    rat_div_nonneg (r_mn (r_mn r_nn r_nn) (ratSq_nonneg L_max)) hrsc.1
  have hnumLe := r_ml (Rat.add_le_add_left (c := l0LeafEPathRsc Rg μK).mpr
      (r_ml hΔ2 (by decide : (0 : Rat) ≤ 4))) hcoefNN
  have hEcycLe := rat_div_le_div_of_nonneg_right
    (Rat.add_le_add_left (c := l0LeafEwCMin Rg).mpr hnumLe)
    (rat_lt_of_lt_of_le (by decide : (0 : Rat) < 1) (r_le_add_r hcNN))
  exact r_tr hcon (r_al hEcycLe)

/-- Geometric sweep induction step for `rscCycleFactorQ K μK L_max`. -/
theorem leaf_ccd_rsc_geom_step {K k : Nat} {μK L_max H0 E d0 d1 : Rat}
    (hμ : 0 < μK)
    (hPrev : d0 ≤ ratPow (rscCycleFactorQ K μK L_max) k * H0 +
      E / (1 - rscCycleFactorQ K μK L_max))
    (hStep : d1 ≤ rscCycleFactorQ K μK L_max * d0 + E) :
    d1 ≤ ratPow (rscCycleFactorQ K μK L_max) (k + 1) * H0 +
      E / (1 - rscCycleFactorQ K μK L_max) := by
  have ⟨hqNN, hqLt1⟩ := rscCycleFactorQ_bounds (K := K) (L_max := L_max) hμ
  let q := rscCycleFactorQ K μK L_max; have hm := r_ml hPrev hqNN
  rw [Rat.mul_add, ← Rat.mul_assoc] at hm
  have h1qNe : 1 - q ≠ 0 := Rat.ne_of_gt ((Rat.lt_iff_sub_pos q 1).mp hqLt1)
  have hident : q * (E / (1 - q)) + E = E / (1 - q) := by
    have hE : E = E * (1 - q) / (1 - q) := (Rat.mul_div_cancel h1qNe).symm
    conv => lhs; rhs; rw [hE]
    rw [Rat.div_def, Rat.div_def, ← Rat.mul_assoc, Rat.mul_comm q E, ← Rat.add_mul,
      ← Rat.mul_add, Rat.sub_eq_add_neg, ← Rat.add_assoc, Rat.add_comm q 1, Rat.add_assoc,
      Rat.add_neg_cancel, Rat.add_zero, Rat.mul_one, ← Rat.div_def]
  rw [ratPow_succ]; have h1 := r_tr hStep (r_ar hm); rwa [Rat.add_assoc, hident] at h1

/-! ## 3. Empty-Support Leaf Dual Step & `node_dual_lower` Tightness Math (`ρ = 0` Safe) -/

/-- Empty-support leaf (`∀ j, a j = .fixed0`) final dual step in `leaf_dual_lower` (zero `ρMin`). -/
theorem l0_empty_leaf_dual_final_step {P : UnifiedProb} {lam0 loVal hiVal : RVec P.p}
    {hlo : ∀ j, P.lo j = some (loVal j)} {hhi : ∀ j, P.hi j = some (hiVal j)}
    {hcurv : ∀ j : Fin P.p, 0 < finSum (fun i => ratSq (P.X i j)) + P.rho j}
    {R : BwenBoxRegime (P.toBwenProblem loVal hiVal hlo hhi hcurv)}
    (hL0 : L0ValidProb P lam0)
    {a : Fin P.p → NodeState} (ha0 : ∀ j : Fin P.p, a j = .fixed0)
    {θ : RVec P.n}
    {dfLo rBase rD : BitVec 64}
    (hdfF : f64IsFinite dfLo = true)
    (hBase : floatResultRel .d (UnpackedFloat.add .binary64
      (unpackFloat .d dfLo) (unpackFloat .d 0#64)) rBase)
    (hD : floatResultRel .d (UnpackedFloat.sub .binary64
      (unpackFloat .d (ivNextDn rBase)) (unpackFloat .d 0#64)) rD)
    (hdfLo :
      let M_rh := l0LeafMrHat R
      let M_yt := (P.n : Rat) * R.M_y * M_rh
      let ytErr := (P.n : Rat) * (20 * u64 * M_yt + 20 * eta64)
      let M_tt := (P.n : Rat) * ratSq M_rh
      let ttErr := (P.n : Rat) * (20 * u64 * M_tt + 20 * eta64)
      let halfTtErr := (1 / 2) * ttErr + 4 * u64 * ((1 / 2) * (M_tt + ttErr)) + 4 * eta64
      let M_df := M_yt + ytErr + (1 / 2) * (M_tt + ttErr) + halfTtErr
      let dualFitErr := ytErr + halfTtErr + 4 * u64 * M_df + 4 * eta64
      dot P.y θ - (1 / 2) * normSq θ - dualFitErr ≤ f64ValRat dfLo ∧
      (f64ValRat dfLo).abs ≤ M_df + dualFitErr) :
    let Pl0 := toL0BwenProb P lam0 hL0 loVal hiVal hlo hhi hcurv
    f64IsFinite (ivNextDn rBase) = true ∧ f64IsFinite (ivNextDn rD) = true ∧
    (f64ValRat (ivNextDn rD)).abs ≤ pow2Z 1018 ∧
    Pl0.nodeDualObj a θ - l0EmptyLeafDualFpErr R ≤ f64ValRat (ivNextDn rD) := by
  intro Pl0; let M_rh := l0LeafMrHat R
  let M_yt := (P.n : Rat) * R.M_y * M_rh; let ytErr := (P.n : Rat) * (20 * u64 * M_yt + 20 * eta64)
  let M_tt := (P.n : Rat) * ratSq M_rh; let ttErr := (P.n : Rat) * (20 * u64 * M_tt + 20 * eta64)
  let halfTtErr := (1 / 2) * ttErr + 4 * u64 * ((1 / 2) * (M_tt + ttErr)) + 4 * eta64
  let M_df := M_yt + ytErr + (1 / 2) * (M_tt + ttErr) + halfTtErr
  let dualFitErr := ytErr + halfTtErr + 4 * u64 * M_df + 4 * eta64; let M_base := M_df + dualFitErr
  let baseErr := dualFitErr + 4 * u64 * M_base + 4 * eta64; let M_D := M_base + baseErr
  have hBds := l0_regime_pow2_bounds R hL0.2.2.1; have hmrhNN := l0LeafMrHat_nonneg R
  have hmrh414 : M_rh ≤ pow2Z 414 := hBds.2.2.2.1
  have hnLe20 : (P.n : Rat) ≤ pow2Z 20 := maxDim_le_pow2Z20 R.hDims.2.1
  have ⟨hMytNN, hMttNN, _, httENN, _, hMdfNN, hdfENN⟩ := rc_empty_fit_nn R
  have hMbaseNN : 0 ≤ M_base := r_an hMdfNN hdfENN
  have hMyt634 : M_yt ≤ pow2Z 634 := p2_m (r_mn r_nn R.hMy) hmrhNN
      (p2_m r_nn R.hMy hnLe20 R.hNoOverflow.2.1 220 rfl) hmrh414 634 rfl
  have hMtt848 : M_tt ≤ pow2Z 848 := p2_m r_nn (ratSq_nonneg _) hnLe20
      (p2_m hmrhNN hmrhNN hmrh414 hmrh414 828 rfl) 848 rfl
  have hyt635 : M_yt + ytErr ≤ pow2Z 635 := r_add_err_pow2 R.hDims.2.1 hMytNN hMyt634 rfl rfl
  have htt849 : M_tt + ttErr ≤ pow2Z 849 := r_add_err_pow2 R.hDims.2.1 hMttNN hMtt848 rfl rfl
  have hht850 : halfTtErr ≤ pow2Z 850 := by
    have h1 : (1 / 2) * ttErr ≤ (1 / 2) * (M_tt + ttErr) :=
      r_ml (r_le_add_l hMttNN) (r_frac_nn 1 2)
    have h2 := r_mul_le_of_le_one (r_tr p2_4u_le_half (r_frac_le_nat 1 2 1 rfl))
      (r_mn (r_frac_nn 1 2) (r_an hMttNN httENN))
    have ha := r_add_le h1 h2
    rw [← Rat.add_mul, r_frac_add_frac 1 1 2 2 rfl, r_frac_eq_nat 2 2 1 rfl, Rat.one_mul] at ha
    exact p2_s (r_tr ha htt849) p2_4e_le 850 rfl
  have hMdf851 : M_df ≤ pow2Z 851 := p2_s (p2_s hyt635
      (r_tr (r_mul_le_of_le_one (r_frac_le_nat 1 2 1 rfl) (r_an hMttNN httENN)) htt849)
      850 rfl) hht850 851 rfl
  have hDfErr852 : dualFitErr ≤ pow2Z 852 := by
    dsimp only [dualFitErr]; rw [Rat.add_assoc]
    exact p2_s (p2_s (r_tr (r_le_add_l hMytNN) hyt635) hht850 851 rfl)
      (rc_4u4e_p2 hMdfNN hMdf851 (b := 850) rfl rfl) 852 rfl
  have hMbase853 : M_base ≤ pow2Z 853 := p2_s hMdf851 hDfErr852 853 rfl
  have hBaseAbs : (f64ValRat dfLo + f64ValRat 0#64).abs ≤ M_base := by
    rw [f64ValRat_zero, Rat.add_zero]; exact hdfLo.2
  have ⟨hbF, hbU, hbL⟩ := ivNextDn_fadd_tight hdfF f64IsFinite_zero hBase
    (r_tr hBaseAbs (r_tr hMbase853 (pow2Z_le_of_le (by decide))))
  rw [f64ValRat_zero, Rat.add_zero] at hbU hbL; have h4uBase := r_ml hdfLo.2 (r_cu_nn 4)
  have hBaseValAbs : (f64ValRat (ivNextDn rBase)).abs ≤ M_D := by
    have herr : 4 * u64 * (f64ValRat dfLo).abs + 4 * eta64 ≤ baseErr := r_tr (r_ar h4uBase)
        (by dsimp only [baseErr]; rw [Rat.add_assoc dualFitErr]; exact r_le_add_l hdfENN)
    have hbENN : 0 ≤ baseErr := r_tr (r_an (r_mn (r_cu_nn 4) (rat_abs_nonneg _)) (r_ce_nn 4)) herr
    exact r_abs_of_band hdfLo.2 (r_tr (r_sub_le Rat.le_refl herr) hbL)
      (r_tr hbU (r_le_add_r hbENN))
  have hMD855 : M_D ≤ pow2Z 855 := p2_s hMbase853 (by
    dsimp only [baseErr]; rw [Rat.add_assoc]
    exact p2_s hDfErr852 (rc_4u4e_p2 hMbaseNN hMbase853 (b := 852) rfl rfl) 854 rfl) 855 rfl
  have hSubAbs : (f64ValRat (ivNextDn rBase) - f64ValRat 0#64).abs ≤ M_D := by
    rw [f64ValRat_zero, Rat.sub_eq_add_neg, show -(0 : Rat) = 0 from rfl, Rat.add_zero]
    exact hBaseValAbs
  have ⟨hdF, hdU, hdL⟩ := ivNextDn_fsub_tight hbF f64IsFinite_zero hD
    (r_tr hSubAbs (r_tr hMD855 (pow2Z_le_of_le (by decide))))
  rw [f64ValRat_zero, show ∀ x : Rat, x - 0 = x by
    intro x; rw [Rat.sub_eq_add_neg, show -(0 : Rat) = 0 from rfl, Rat.add_zero]] at hdU hdL
  have h4uMD := r_ml hBaseValAbs (r_cu_nn 4)
  have hDAbs1018 : (f64ValRat (ivNextDn rD)).abs ≤ pow2Z 1018 := by
    have hMDNN : 0 ≤ M_D := r_tr (rat_abs_nonneg _) hBaseValAbs
    have herr : 4 * u64 * (f64ValRat (ivNextDn rBase)).abs + 4 * eta64 ≤
        (1 / 2) * M_D + 4 * eta64 :=
      r_ar (r_tr h4uMD (r_mr p2_4u_le_half hMDNN))
    have herrNN : 0 ≤ (1 / 2) * M_D + 4 * eta64 := r_an (r_mn (r_frac_nn 1 2) hMDNN) (r_ce_nn 4)
    have hband := r_abs_of_band hBaseValAbs (r_tr (r_sub_le Rat.le_refl herr) hdL)
      (r_tr hdU (r_le_add_r herrNN))
    have h3h : M_D + (1 / 2) * M_D ≤ (3 / 2) * pow2Z 855 := by
      rw [r_add_half]; exact r_ml hMD855 (r_frac_nn 3 2)
    exact r_tr hband (r_tr (by
      rw [← Rat.add_assoc]
      exact p2_add_3half_half h3h (p2_half_of_le p2_4e_le (b := 855) rfl) (b := 856) rfl)
      (pow2Z_le_of_le (by decide)))
  have hNodeEq : Pl0.nodeDualObj a θ = dot P.y θ - (1 / 2) * normSq θ := by
    unfold L0BwenProb.nodeDualObj
    have h0 : finSum (fun j : Fin P.p => Pl0.nodeConjCoord j (a j) (Pl0.xtVec θ j)) = 0 := by
      rw [finSum_congr (g := fun _ => (0 : Rat)) (fun j => by
        unfold L0BwenProb.nodeConjCoord; rw [ha0 j]), finSum_zero]
    change dot P.y θ - (1 / 2) * normSq θ - _ = _
    rw [h0, Rat.sub_eq_add_neg, show -(0 : Rat) = 0 from rfl, Rat.add_zero]
  refine ⟨hbF, hdF, hDAbs1018, ?_⟩
  rw [hNodeEq]
  have hBaseLo : dot P.y θ - (1 / 2) * normSq θ - baseErr ≤ f64ValRat (ivNextDn rBase) := by
    have h1 := r_tr (r_sub_le hdfLo.1 (r_ar h4uBase)) hbL
    rwa [r_sub_add_eq, ← Rat.add_assoc] at h1
  have hDLo := r_tr (r_sub_le hBaseLo (r_ar h4uMD)) hdL
  rwa [r_sub_add_eq, ← Rat.add_assoc] at hDLo

/-- Single `fixed_lam0_lo = f64_add_lo(fixed_lam0_lo, lam0[j])` step bound for
`bwen_l0_vsolv_node_dual_lower_comp_wp`. -/
theorem l0_node_dual_lam0_step {p j : Nat} {lam0 : RVec p} {a : Fin p → NodeState} {M_lam0 : Rat}
    (hpM : p ≤ l0VsolvMaxP) (hjLt : j < p)
    (hMl0 : 0 ≤ M_lam0) (hMl200 : M_lam0 ≤ pow2Z 200)
    (hlamNN : ∀ q : Fin p, 0 ≤ lam0 q) (hlamLe : ∀ q : Fin p, lam0 q ≤ M_lam0)
    (ha1 : a ⟨j, hjLt⟩ = .fixed1)
    {flLo : BitVec 64}
    (hflLo : rangeSum 0 j (fun q => if a q = .fixed1 then lam0 q else 0) -
      (j : Rat) * (8 * u64 * ((p : Rat) * M_lam0) + 8 * eta64) ≤ f64ValRat flLo)
    (hflHi : f64ValRat flLo ≤ rangeSum 0 j (fun q => if a q = .fixed1 then lam0 q else 0)) :
    (f64ValRat flLo + lam0 ⟨j, hjLt⟩).abs ≤ pow2Z 950 ∧
    ∀ flN : BitVec 64,
      f64ValRat flLo + lam0 ⟨j, hjLt⟩ - 4 * u64 * (f64ValRat flLo + lam0 ⟨j, hjLt⟩).abs -
        4 * eta64 ≤ f64ValRat flN →
      f64ValRat flN ≤ f64ValRat flLo + lam0 ⟨j, hjLt⟩ →
      rangeSum 0 (j + 1) (fun q => if a q = .fixed1 then lam0 q else 0) -
        ((j + 1 : Nat) : Rat) * (8 * u64 * ((p : Rat) * M_lam0) + 8 * eta64) ≤ f64ValRat flN ∧
      f64ValRat flN ≤ rangeSum 0 (j + 1) (fun q => if a q = .fixed1 then lam0 q else 0) := by
  let M_l0s := (p : Rat) * M_lam0; have hp12 : (p : Rat) ≤ pow2Z 12 := maxP_le_pow2Z12 hpM
  have hMlNN : 0 ≤ M_l0s := r_mn r_nn hMl0
  have hMl212 : M_l0s ≤ pow2Z 212 := p2_m r_nn hMl0 hp12 hMl200 212 rfl
  have hstep := rangeSum_step (Nat.zero_le _) hjLt (fun q => if a q = .fixed1 then lam0 q else 0)
  simp only [ha1, ↓reduceIte] at hstep
  have hsumLe : rangeSum 0 (j + 1) (fun q => if a q = .fixed1 then lam0 q else 0) ≤ M_l0s := by
    unfold rangeSum M_l0s; rw [← finSum_const (n := p)]; refine finSum_le fun q => ?_
    by_cases h1 : q.val < j + 1
    · simp only [Nat.zero_le, h1, and_self, ↓reduceIte]; split; exact hlamLe q; exact hMl0
    · simp only [Nat.zero_le, h1, and_false, ↓reduceIte]; exact hMl0
  have hsumNN : 0 ≤ rangeSum 0 (j + 1) (fun q => if a q = .fixed1 then lam0 q else 0) := by
    unfold rangeSum; refine finSum_nonneg fun q => ?_
    by_cases h1 : q.val < j + 1
    · simp only [Nat.zero_le, h1, and_self, ↓reduceIte]; split; exact hlamNN q; exact Rat.le_refl
    · simp only [Nat.zero_le, h1, and_false, ↓reduceIte]; exact Rat.le_refl
  have h8pu : (p : Rat) * (8 * u64) ≤ 1 / 2 := r_tr (p2_m r_nn (r_cu_nn 8) hp12 p2_8u_le (-38) rfl)
      (pow2Z_neg_one ▸ pow2Z_le_of_le (by decide))
  have h8pe : (p : Rat) * (8 * eta64) ≤ pow2Z (-1060) :=
    p2_m r_nn (r_ce_nn 8) hp12 p2_8e_le (-1060) rfl
  have hjLe : (j : Rat) ≤ (p : Rat) := Rat.natCast_le_natCast.mpr (Nat.le_of_lt hjLt)
  have herrNN : 0 ≤ 8 * u64 * M_l0s + 8 * eta64 := r_an (r_mn (r_cu_nn 8) hMlNN) (r_ce_nn 8)
  have hjErrLe : (j : Rat) * (8 * u64 * M_l0s + 8 * eta64) ≤ (1 / 2) * M_l0s + pow2Z (-1060) := by
    have h1 := r_mr hjLe herrNN
    rw [Rat.mul_add (p : Rat), ← Rat.mul_assoc (p : Rat) (8 * u64)] at h1
    exact r_tr h1 (r_add_le (r_mr h8pu hMlNN) h8pe)
  have hSumU : f64ValRat flLo + lam0 ⟨j, hjLt⟩ ≤
      rangeSum 0 (j + 1) (fun q => if a q = .fixed1 then lam0 q else 0) := hstep ▸ r_ar hflHi
  have hSumL : rangeSum 0 (j + 1) (fun q => if a q = .fixed1 then lam0 q else 0) -
      (j : Rat) * (8 * u64 * M_l0s + 8 * eta64) ≤ f64ValRat flLo + lam0 ⟨j, hjLt⟩ := by
    rw [hstep]; have h1 := Rat.add_le_add_right (c := lam0 ⟨j, hjLt⟩).mpr hflLo
    rwa [show rangeSum 0 j (fun q => if a q = .fixed1 then lam0 q else 0) -
      (j : Rat) * (8 * u64 * M_l0s + 8 * eta64) + lam0 ⟨j, hjLt⟩ =
      rangeSum 0 j (fun q => if a q = .fixed1 then lam0 q else 0) + lam0 ⟨j, hjLt⟩ -
      (j : Rat) * (8 * u64 * M_l0s + 8 * eta64) by
      rw [Rat.sub_eq_add_neg, Rat.sub_eq_add_neg]; ac_rfl] at h1
  have hAbs : (f64ValRat flLo + lam0 ⟨j, hjLt⟩).abs ≤ (3 / 2) * M_l0s + pow2Z (-1060) := by
    have h3h : M_l0s + ((1 / 2) * M_l0s + pow2Z (-1060)) = (3 / 2) * M_l0s + pow2Z (-1060) := by
      rw [← Rat.add_assoc, r_add_half]
    have henn : 0 ≤ (1 / 2) * M_l0s + pow2Z (-1060) :=
      r_an (r_mn (r_frac_nn 1 2) hMlNN) (Rat.le_of_lt (pow2Z_pos _))
    exact h3h ▸ r_abs_of_band (by rw [r_abs_of_nonneg hsumNN]; exact hsumLe)
      (r_tr (r_sub_le Rat.le_refl hjErrLe) hSumL)
      (r_tr hSumU (r_le_add_r henn))
  have h950 : (f64ValRat flLo + lam0 ⟨j, hjLt⟩).abs ≤ pow2Z 950 := r_tr hAbs (r_tr
      (p2_add_3half_half (r_ml hMl212 (r_frac_nn 3 2))
        (p2_half_of_le Rat.le_refl (b := 212) rfl) (b := 213) rfl)
      (pow2Z_le_of_le (by decide)))
  refine ⟨h950, fun flN hGe hLe => ?_⟩
  have h4uAbs : 4 * u64 * (f64ValRat flLo + lam0 ⟨j, hjLt⟩).abs ≤ 6 * u64 * M_l0s + eta64 := by
    have h1 := r_ml hAbs (r_cu_nn 4); rw [Rat.mul_add] at h1
    have ha : 4 * u64 * ((3 / 2) * M_l0s) = 6 * u64 * M_l0s := by
      rw [show 4 * u64 * ((3 / 2) * M_l0s) = (4 * (3 / 2)) * (u64 * M_l0s) by ac_rfl,
        r_nat_mul_frac 4 3 2 6 rfl, Rat.mul_assoc]
    have hb : 4 * u64 * pow2Z (-1060) ≤ eta64 := by
      rw [four_u64_eq, ← pow2Z_add]; unfold eta64; exact pow2Z_le_of_le (by decide)
    rw [ha] at h1; exact r_tr h1 (r_al hb)
  refine ⟨?_, r_tr hLe hSumU⟩
  have h1 := r_tr (r_sub_le (r_sub_le hSumL h4uAbs) (Rat.le_refl (a := 4 * eta64))) hGe
  rw [r_sub_add_eq, r_sub_add_eq, Rat.add_assoc] at h1; refine r_tr ?_ h1
  rw [Rat.natCast_add, show ((1 : Nat) : Rat) = 1 from rfl, Rat.add_mul, Rat.one_mul]
  refine r_sub_le Rat.le_refl (r_al ?_)
  exact r_add_le (r_mr (r_mr (by decide) r_u64_nn) hMlNN)
    (by rw [show eta64 + 4 * eta64 = 5 * eta64 by
          rw [← r_nat_add 1 4 5 rfl, Rat.add_mul, Rat.one_mul]]
        exact r_mr (by decide) r_eta_nn)

private theorem rc_node_dual_envelopes {n p : Nat} {B : BwenProblem n p}
    (R : BwenBoxRegime B) (hpL0 : p ≤ l0VsolvMaxP) :
    R.M_dfit ≤ pow2Z 866 ∧ R.M_conj ≤ pow2Z 868 ∧ (p : Rat) * R.δ_conj ≤ pow2Z 860 := by
  have hn20 : (n : Rat) ≤ pow2Z 20 := maxDim_le_pow2Z20 R.hDims.2.1
  have hp12 : (p : Rat) ≤ pow2Z 12 := maxP_le_pow2Z12 hpL0
  have hnNN : (0 : Rat) ≤ (n : Rat) := r_nn
  have hpNN : (0 : Rat) ≤ (p : Rat) := r_nn; have hMr422 := regime_M_rHat_le_422 R
  have hMdfit866 : R.M_dfit ≤ pow2Z 866 := by
    unfold BwenBoxRegime.M_dfit
    have h1 := p2_m R.hMy R.M_rHat_nonneg R.hNoOverflow.2.1 hMr422 622 rfl
    have h2 : ratSq R.M_rHat ≤ pow2Z 844 :=
      p2_m R.M_rHat_nonneg R.M_rHat_nonneg hMr422 hMr422 844 rfl
    have h3 := p2_s h1 h2 845 rfl
    exact p2_m hnNN (r_an (r_mn R.hMy R.M_rHat_nonneg) (ratSq_nonneg _)) hn20 h3 866 rfl
  have hnMX : (n : Rat) * R.M_X ≤ pow2Z 220 := p2_m hnNN R.hMX hn20 R.hNoOverflow.1 220 rfl
  have hMdv642 : R.M_dual_v ≤ pow2Z 642 :=
    p2_m (r_mn hnNN R.hMX) R.M_rHat_nonneg hnMX hMr422 642 rfl
  have hB2 : ratSq R.M_β ≤ pow2Z 400 :=
    p2_m R.hMβ R.hMβ R.hNoOverflow.2.2.1 R.hNoOverflow.2.2.1 400 rfl
  have hMdvLamNN : 0 ≤ R.M_dual_v + R.M_lam := r_an R.M_dual_v_nonneg R.hMlam
  have hMdvLam643 := p2_s hMdv642 R.hNoOverflow.2.2.2.1 643 rfl
  have hTerm1 := p2_m R.hMβ hMdvLamNN R.hNoOverflow.2.2.1 hMdvLam643 843 rfl
  have hTerm2 := p2_m R.hMρ (ratSq_nonneg R.M_β) R.hNoOverflow.2.2.2.2.1 hB2 600 rfl
  have hConjInNN : 0 ≤ R.M_β * (R.M_dual_v + R.M_lam) + R.M_ρ * ratSq R.M_β :=
    r_an (r_mn R.hMβ hMdvLamNN) (r_mn R.hMρ (ratSq_nonneg _))
  have hConjIn844 := p2_s hTerm1 hTerm2 844 rfl
  have hMconj868 : R.M_conj ≤ pow2Z 868 := p2_m hpNN hConjInNN hp12 hConjIn844 868 rfl
  have hδdv : R.δ_dual_v ≤ pow2Z 617 := by
    unfold BwenBoxRegime.δ_dual_v; have ha1 := p2_m hnNN (r_mn hnNN R.hMX) hn20 hnMX 240 rfl
    have ha2 := p2_m (r_mn hnNN (r_mn hnNN R.hMX)) R.M_rHat_nonneg ha1 hMr422 662 rfl
    have hT1 := p2_m (r_cu_nn 64) (r_mn (r_mn hnNN (r_mn hnNN R.hMX)) R.M_rHat_nonneg)
      p2_64u_le ha2 615 rfl
    have hb1 := p2_s R.hNoOverflow.1 hMr422 423 rfl
    have hb2 := p2_s hb1 (pow2Z_zero ▸ pow2Z_le_of_le (show (0 : Int) ≤ 423 by decide)) 424 rfl
    have hXmrNN : 0 ≤ R.M_X + R.M_rHat + 1 := r_an (r_an R.hMX R.M_rHat_nonneg) (by decide)
    have hb3 := p2_m hXmrNN (Rat.le_of_lt (pow2Z_pos (-537))) hb2 Rat.le_refl (-113) rfl
    have hn2 := p2_m hnNN hnNN hn20 hn20 40 rfl
    have hb5 := p2_m (r_cu_nn 128) (r_mn hnNN hnNN) p2_128u_le hn2 (-6) rfl
    have hT2 := p2_m (r_mn (r_cu_nn 128) (r_mn hnNN hnNN))
      (r_mn hXmrNN (Rat.le_of_lt (pow2Z_pos (-537)))) hb5 hb3 (-119) rfl
    have hT3 := p2_m (by decide : (0 : Rat) ≤ 64) (r_mn hnNN r_eta_nn)
      (p2_nat_le 64 6 rfl) (p2_m hnNN r_eta_nn hn20 eta64_le_pow2Z (-1055) rfl) (-1049) rfl
    have h123 := p2_s (p2_s hT1 hT2 616 rfl) hT3 617 rfl
    have hE1 : 64 * (n : Rat) * (n : Rat) * u64 * R.M_X * R.M_rHat =
        64 * u64 * ((n : Rat) * ((n : Rat) * R.M_X) * R.M_rHat) := by ac_rfl
    have hE2 : 128 * (n : Rat) * (n : Rat) * u64 * (R.M_X + R.M_rHat + 1) * pow2Z (-537) =
        128 * u64 * ((n : Rat) * (n : Rat)) * ((R.M_X + R.M_rHat + 1) * pow2Z (-537)) := by ac_rfl
    have hE3 : 64 * (n : Rat) * eta64 = 64 * ((n : Rat) * eta64) := by ac_rfl
    rwa [hE1, hE2, hE3]
  have hδc840 : R.δ_conj ≤ pow2Z 840 := by
    unfold BwenBoxRegime.δ_conj
    have hT1 := p2_m (r_mn (by decide) R.hMβ) R.δ_dual_v_nonneg
      (p2_m (by decide : (0 : Rat) ≤ 4) R.hMβ
        (p2_nat_le 4 2 rfl) R.hNoOverflow.2.2.1 202 rfl) hδdv 819 rfl
    have hT2 := p2_m (r_cu_nn 128) hConjInNN p2_128u_le hConjIn844 798 rfl
    have h3b := p2_s (p2_s R.hNoOverflow.2.2.1 R.hNoOverflow.2.2.2.2.1 201 rfl)
      (pow2Z_zero ▸ pow2Z_le_of_le (show (0 : Int) ≤ 201 by decide)) 202 rfl
    have hT3 := p2_m (r_an (r_an R.hMβ R.hMρ) (by decide)) (r_ce_nn 128) h3b p2_128e_le (-866) rfl
    have hT4 := p2_m (by decide : (0 : Rat) ≤ 128) (Rat.le_of_lt (pow2Z_pos (-870)))
      (p2_nat_le 128 7 rfl) Rat.le_refl (-863) rfl
    have hc := p2_s (p2_s hT1 hT2 820 rfl) (p2_s hT3 hT4 (-862) rfl) 821 rfl
    rw [show 128 * (R.M_β + R.M_ρ + 1) * eta64 = (R.M_β + R.M_ρ + 1) * (128 * eta64) by ac_rfl,
      Rat.add_assoc (4 * R.M_β * R.δ_dual_v + _)]
    exact r_tr hc (pow2Z_le_of_le (by decide))
  exact ⟨hMdfit866, hMconj868, p2_m hpNN R.δ_conj_nonneg hp12 hδc840 860 rfl⟩

/-- Final `base_lo = f64_add_lo(dual_fit_lo, fixed_lam0_lo)` and
`D_lo = f64_sub_lo(base_lo, conj_hi)` bounds for `bwen_l0_vsolv_node_dual_lower_comp_wp`! -/
private theorem rc_node_dual_err_le_fp {n p : Nat} {B : BwenProblem n p}
    (R : BwenBoxRegime B) {M_lam0 : Rat} (hMl0 : 0 ≤ M_lam0) :
    let M_l0s := (p : Rat) * M_lam0
    ((80 * ((n : Rat) + 1) * u64 * R.M_dfit + 16 * u64 * R.M_dfit + 20 * u64 * R.M_dfit) +
     ((p : Rat) * ((3 / 2) * R.δ_conj) + (1 / 2) * (p : Rat) * R.δ_conj) +
     ((p : Rat) * (16 * u64 * R.M_conj) + 8 * u64 * R.M_conj) +
     ((p : Rat) * (8 * u64 * M_l0s) + 6 * u64 * M_l0s + 8 * u64 * M_l0s) +
     (80 * ((n : Rat) + 1) * eta64 + (p : Rat) * (8 * eta64) + (p : Rat) * (16 * eta64) +
      10 * ((n : Rat) + (p : Rat) + 1) * eta64 + 14 * ((n : Rat) + (p : Rat) + 1) * eta64 +
      4 * eta64 + 4 * eta64)) ≤ l0NodeDualFpErr R M_lam0 := by
  intro M_l0s; have hnNN : (0 : Rat) ≤ (n : Rat) := r_nn
  have hpNN : (0 : Rat) ≤ (p : Rat) := r_nn; have hMdfitNN := R.M_dfit_nonneg
  have hMconjNN := R.M_conj_nonneg; have hMlNN : 0 ≤ M_l0s := r_mn hpNN hMl0
  have hnpGe1 : (1 : Rat) ≤ (n : Rat) + (p : Rat) + 1 := r_le_add_l (r_an hnNN hpNN)
  unfold l0NodeDualFpErr BwenBoxRegime.E_dual_lo; dsimp only [M_l0s]
  have hC1 : 80 * ((n : Rat) + 1) * u64 * R.M_dfit + 16 * u64 * R.M_dfit + 20 * u64 * R.M_dfit ≤
      128 * ((n : Rat) + 1) * u64 * R.M_dfit := by
    have h36 : 16 * u64 * R.M_dfit + 20 * u64 * R.M_dfit ≤
        48 * ((n : Rat) + 1) * u64 * R.M_dfit := by
      rw [← Rat.add_mul, ← Rat.add_mul, r_nat_add 16 20 36 rfl]
      have h1 : (36 : Rat) ≤ 48 * ((n : Rat) + 1) := by
        rw [Rat.mul_add, Rat.mul_one]
        exact r_tr (by decide : (36 : Rat) ≤ 48) (r_le_add_l (r_mn (by decide) hnNN))
      exact r_mr (r_mr h1 r_u64_nn) hMdfitNN
    rw [Rat.add_assoc]
    have ha := Rat.add_le_add_left (c := 80 * ((n : Rat) + 1) * u64 * R.M_dfit).mpr h36
    have heq : 80 * ((n : Rat) + 1) * u64 * R.M_dfit + 48 * ((n : Rat) + 1) * u64 * R.M_dfit =
        128 * ((n : Rat) + 1) * u64 * R.M_dfit := by
      rw [← Rat.add_mul, ← Rat.add_mul, ← Rat.add_mul, r_nat_add 80 48 128 rfl]
    rwa [heq] at ha
  have hC2 : (p : Rat) * ((3 / 2) * R.δ_conj) + (1 / 2) * (p : Rat) * R.δ_conj =
      2 * (p : Rat) * R.δ_conj := by
    rw [show (p : Rat) * ((3 / 2) * R.δ_conj) = (3 / 2) * ((p : Rat) * R.δ_conj) by ac_rfl,
      Rat.mul_assoc (1 / 2), ← Rat.add_mul, r_frac_add_frac 3 1 2 4 rfl, r_frac_eq_nat 4 2 2 rfl,
      Rat.mul_assoc]
  have hC3 : (p : Rat) * (16 * u64 * R.M_conj) + 8 * u64 * R.M_conj ≤
      64 * ((p : Rat) + 1) * u64 * R.M_conj := by
    rw [show (p : Rat) * (16 * u64 * R.M_conj) + 8 * u64 * R.M_conj =
      (16 * (p : Rat) + 8) * u64 * R.M_conj by rw [Rat.add_mul, Rat.add_mul]; ac_rfl]
    refine r_mr (r_mr ?_ r_u64_nn) hMconjNN
    rw [Rat.mul_add, Rat.mul_one]; exact r_add_le (r_mr (by decide) hpNN) (by decide)
  have hC4 : (p : Rat) * (8 * u64 * M_l0s) + 6 * u64 * M_l0s + 8 * u64 * M_l0s ≤
      32 * ((p : Rat) + 1) * u64 * M_l0s := by
    rw [show (p : Rat) * (8 * u64 * M_l0s) + 6 * u64 * M_l0s + 8 * u64 * M_l0s =
      (8 * (p : Rat) + (6 + 8)) * u64 * M_l0s by
      rw [Rat.add_mul, Rat.add_mul, Rat.add_mul, Rat.add_mul]; ac_rfl, r_nat_add 6 8 14 rfl]
    refine r_mr (r_mr ?_ r_u64_nn) hMlNN
    rw [Rat.mul_add, Rat.mul_one]; exact r_add_le (r_mr (by decide) hpNN) (by decide)
  have hC5 : 80 * ((n : Rat) + 1) * eta64 + (p : Rat) * (8 * eta64) + (p : Rat) * (16 * eta64) +
      10 * ((n : Rat) + (p : Rat) + 1) * eta64 + 14 * ((n : Rat) + (p : Rat) + 1) * eta64 +
      4 * eta64 + 4 * eta64 ≤
      128 * ((n : Rat) + (p : Rat) + 1) * eta64 + 32 * ((p : Rat) + 1) * eta64 := by
    have hA : 80 * ((n : Rat) + 1) * eta64 ≤ 80 * ((n : Rat) + (p : Rat) + 1) * eta64 := r_mr (r_ml
        (by rw [show (n : Rat) + (p : Rat) + 1 = ((n : Rat) + 1) + (p : Rat) by ac_rfl]
            exact r_le_add_r hpNN) (by decide)) r_eta_nn
    have hB : 4 * eta64 + 4 * eta64 ≤ 24 * ((n : Rat) + (p : Rat) + 1) * eta64 := by
      rw [← Rat.add_mul, r_nat_add 4 4 8 rfl]
      exact r_mr (r_tr (by decide : (8 : Rat) ≤ 24)
          (by have := r_ml hnpGe1 (by decide : (0 : Rat) ≤ 24)
              rwa [Rat.mul_one] at this)) r_eta_nn
    have hC : (p : Rat) * (8 * eta64) + (p : Rat) * (16 * eta64) ≤
        32 * ((p : Rat) + 1) * eta64 := by
      rw [show (p : Rat) * (8 * eta64) + (p : Rat) * (16 * eta64) =
        24 * (p : Rat) * eta64 by rw [← r_nat_add 8 16 24 rfl, Rat.add_mul, Rat.add_mul]; ac_rfl]
      exact r_mr (by
        rw [Rat.mul_add, Rat.mul_one]
        exact r_tr (r_mr (by decide : (24 : Rat) ≤ 32) hpNN) (r_le_add_r (by decide))) r_eta_nn
    have hSum : 80 * ((n : Rat) + (p : Rat) + 1) * eta64 +
        10 * ((n : Rat) + (p : Rat) + 1) * eta64 +
        14 * ((n : Rat) + (p : Rat) + 1) * eta64 +
        24 * ((n : Rat) + (p : Rat) + 1) * eta64 =
        128 * ((n : Rat) + (p : Rat) + 1) * eta64 := by
      rw [← Rat.add_mul, ← Rat.add_mul, ← Rat.add_mul, ← Rat.add_mul, ← Rat.add_mul, ← Rat.add_mul,
        r_nat_add 80 10 90 rfl, r_nat_add 90 14 104 rfl, r_nat_add 104 24 128 rfl]
    rw [show 80 * ((n : Rat) + 1) * eta64 + (p : Rat) * (8 * eta64) + (p : Rat) * (16 * eta64) +
      10 * ((n : Rat) + (p : Rat) + 1) * eta64 + 14 * ((n : Rat) + (p : Rat) + 1) * eta64 +
      4 * eta64 + 4 * eta64 =
      (80 * ((n : Rat) + 1) * eta64 + 10 * ((n : Rat) + (p : Rat) + 1) * eta64 +
       14 * ((n : Rat) + (p : Rat) + 1) * eta64 + (4 * eta64 + 4 * eta64)) +
      ((p : Rat) * (8 * eta64) + (p : Rat) * (16 * eta64)) by ac_rfl]
    exact r_add_le (by
      rw [← hSum]
      exact r_add_le (r_ar (r_ar hA)) hB) hC
  have hC2le : (p : Rat) * ((3 / 2) * R.δ_conj) + (1 / 2) * (p : Rat) * R.δ_conj ≤
      2 * (p : Rat) * R.δ_conj := by rw [hC2]; exact Rat.le_refl
  have hAll := r_add_le (r_add_le (r_add_le (r_add_le hC1 hC2le) hC3) hC4) hC5; refine r_tr hAll ?_
  have hE : 128 * ((n : Rat) + 1) * u64 * R.M_dfit + 2 * (p : Rat) * R.δ_conj +
      64 * ((p : Rat) + 1) * u64 * R.M_conj + 32 * ((p : Rat) + 1) * u64 * M_l0s +
      (128 * ((n : Rat) + (p : Rat) + 1) * eta64 + 32 * ((p : Rat) + 1) * eta64) ≤
      128 * ((n : Rat) + 1) * u64 * R.M_dfit + 2 * (p : Rat) * R.δ_conj +
      64 * ((p : Rat) + 1) * u64 * R.M_conj + 128 * ((n : Rat) + (p : Rat) + 1) * eta64 +
      l0EmptyLeafDualFpErr R + 32 * ((p : Rat) + 1) * u64 * M_l0s +
      32 * ((p : Rat) + 1) * eta64 := by
    have h0 := r_le_add_r (a := 128 * ((n : Rat) + 1) * u64 * R.M_dfit + 2 * (p : Rat) * R.δ_conj +
      64 * ((p : Rat) + 1) * u64 * R.M_conj + 32 * ((p : Rat) + 1) * u64 * M_l0s +
      (128 * ((n : Rat) + (p : Rat) + 1) * eta64 + 32 * ((p : Rat) + 1) * eta64))
      (l0EmptyLeafDualFpErr_nonneg R)
    rwa [show 128 * ((n : Rat) + 1) * u64 * R.M_dfit + 2 * (p : Rat) * R.δ_conj +
      64 * ((p : Rat) + 1) * u64 * R.M_conj + 32 * ((p : Rat) + 1) * u64 * M_l0s +
      (128 * ((n : Rat) + (p : Rat) + 1) * eta64 + 32 * ((p : Rat) + 1) * eta64) +
      l0EmptyLeafDualFpErr R =
      128 * ((n : Rat) + 1) * u64 * R.M_dfit + 2 * (p : Rat) * R.δ_conj +
      64 * ((p : Rat) + 1) * u64 * R.M_conj + 128 * ((n : Rat) + (p : Rat) + 1) * eta64 +
      l0EmptyLeafDualFpErr R + 32 * ((p : Rat) + 1) * u64 * M_l0s +
      32 * ((p : Rat) + 1) * eta64 by ac_rfl] at h0
  exact hE

theorem l0_node_dual_final_bounds {P : UnifiedProb} {lam0 loVal hiVal : RVec P.p}
    {hlo : ∀ j, P.lo j = some (loVal j)} {hhi : ∀ j, P.hi j = some (hiVal j)}
    {hcurv : ∀ j : Fin P.p, 0 < finSum (fun i => ratSq (P.X i j)) + P.rho j}
    {R : BwenBoxRegime (P.toBwenProblem loVal hiVal hlo hhi hcurv)} {M_lam0 : Rat}
    (hL0 : L0ValidProb P lam0)
    (hBaseReg : L0BoxBaseRegime P lam0 loVal hiVal hlo hhi hcurv R M_lam0)
    {a : Fin P.p → NodeState} (hleaf : ∀ j : Fin P.p, a j ≠ .undec)
    {θ : RVec P.n} (hθBd : ∀ i : Fin P.n, (θ i).abs ≤ R.M_rHat)
    {dualFitLo flLo cjHi : BitVec 64}
    (hdfUb : f64ValRat dualFitLo ≤ dot P.y θ - (1 / 2) * normSq θ)
    (hdfLo : dot P.y θ - (1 / 2) * normSq θ - 80 * ((P.n : Rat) + 1) * u64 * R.M_dfit -
      80 * ((P.n : Rat) + 1) * eta64 ≤ f64ValRat dualFitLo)
    (hdfAbs : (f64ValRat dualFitLo).abs ≤ 4 * R.M_dfit + 80 * ((P.n : Rat) + 1) * eta64)
    (hflLo : finSum (fun q => if a q = .fixed1 then lam0 q else 0) -
      (P.p : Rat) * (8 * u64 * ((P.p : Rat) * M_lam0) + 8 * eta64) ≤ f64ValRat flLo)
    (hflHi : f64ValRat flLo ≤ finSum (fun q => if a q = .fixed1 then lam0 q else 0))
    (hcjLo :
      let B_a := leafBwenProb (toL0BwenProb P lam0 hL0 loVal hiVal hlo hhi hcurv) a
      finSum (fun q => B_a.conjCoord q (B_a.xtVec θ q)) ≤ f64ValRat cjHi)
    (hcjUb :
      let B_a := leafBwenProb (toL0BwenProb P lam0 hL0 loVal hiVal hlo hhi hcurv) a
      f64ValRat cjHi ≤ finSum (fun q => B_a.conjCoord q (B_a.xtVec θ q)) +
        (P.p : Rat) * ((3 / 2) * R.δ_conj + 16 * u64 * R.M_conj + 16 * eta64)) :
    let Pl0 := toL0BwenProb P lam0 hL0 loVal hiVal hlo hhi hcurv
    (f64ValRat dualFitLo + f64ValRat flLo).abs ≤ pow2Z 950 ∧
    ∀ baseLo : BitVec 64, f64ValRat dualFitLo + f64ValRat flLo -
        4 * u64 * (f64ValRat dualFitLo + f64ValRat flLo).abs - 4 * eta64 ≤ f64ValRat baseLo →
      f64ValRat baseLo ≤ f64ValRat dualFitLo + f64ValRat flLo →
      (f64ValRat baseLo - f64ValRat cjHi).abs ≤ pow2Z 950 ∧
      ∀ dLo : BitVec 64, f64ValRat baseLo - f64ValRat cjHi -
          4 * u64 * (f64ValRat baseLo - f64ValRat cjHi).abs - 4 * eta64 ≤ f64ValRat dLo →
        f64ValRat dLo ≤ f64ValRat baseLo - f64ValRat cjHi →
        (f64ValRat dLo).abs ≤ pow2Z 1018 ∧
        Pl0.nodeDualObj a θ - l0NodeDualFpErr R M_lam0 ≤ f64ValRat dLo := by
  intro Pl0; have _ := hdfUb; let B_a := leafBwenProb Pl0 a; let R_a := leafRegimeOf Pl0 R a
  let M_l0s := (P.p : Rat) * M_lam0
  have hn20 : (P.n : Rat) ≤ pow2Z 20 := maxDim_le_pow2Z20 R.hDims.2.1
  have hp12 : (P.p : Rat) ≤ pow2Z 12 := maxP_le_pow2Z12 hL0.2.2.1
  have hnNN : (0 : Rat) ≤ (P.n : Rat) := r_nn
  have hpNN : (0 : Rat) ≤ (P.p : Rat) := r_nn; have hMdfitNN := R.M_dfit_nonneg
  have hMconjNN := R.M_conj_nonneg; have hδcNN := R.δ_conj_nonneg
  have hMlNN : 0 ≤ M_l0s := r_mn hpNN hBaseReg.1
  have ⟨hMdfit866, hMconj868, hpδc860⟩ := rc_node_dual_envelopes R hL0.2.2.1
  have hMl212 : M_l0s ≤ pow2Z 212 := p2_m hpNN hBaseReg.1 hp12 hBaseReg.2.1 212 rfl
  have hSumFlLe : finSum (fun q => if a q = .fixed1 then lam0 q else 0) ≤ M_l0s := by
    unfold M_l0s; rw [← finSum_const (n := P.p)]
    exact finSum_le fun q => by split; exact hBaseReg.2.2 q; exact hBaseReg.1
  have hSumFlNN : 0 ≤ finSum (fun q => if a q = .fixed1 then lam0 q else 0) :=
    finSum_nonneg fun q => by split; exact (hL0.2.2.2 q).2.2; exact Rat.le_refl
  have h8pu : (P.p : Rat) * (8 * u64) ≤ 1 / 2 :=
    r_tr (p2_m hpNN (r_cu_nn 8) hp12 p2_8u_le (-38) rfl)
      (pow2Z_neg_one ▸ pow2Z_le_of_le (by decide))
  have hflErrLe : (P.p : Rat) * (8 * u64 * M_l0s + 8 * eta64) ≤
      (1 / 2) * M_l0s + 8 * (P.p : Rat) * eta64 := by
    rw [Rat.mul_add, ← Rat.mul_assoc (P.p : Rat) (8 * u64),
      show (P.p : Rat) * (8 * eta64) = 8 * (P.p : Rat) * eta64 by ac_rfl]
    exact r_ar (r_mr h8pu hMlNN)
  have hflAbs : (f64ValRat flLo).abs ≤ (3 / 2) * M_l0s + 8 * (P.p : Rat) * eta64 := by
    have h3h : M_l0s + ((1 / 2) * M_l0s + 8 * (P.p : Rat) * eta64) =
        (3 / 2) * M_l0s + 8 * (P.p : Rat) * eta64 := by rw [← Rat.add_assoc, r_add_half]
    have hnn := r_an (r_mn (r_frac_nn 1 2) hMlNN)
      (r_mn (r_mn (by decide : (0 : Rat) ≤ 8) hpNN) r_eta_nn)
    exact h3h ▸ r_abs_of_band (by rw [r_abs_of_nonneg hSumFlNN]; exact hSumFlLe)
      (r_tr (r_sub_le Rat.le_refl hflErrLe) hflLo)
      (r_tr hflHi (r_le_add_r hnn))
  have hBaseSumAbs : (f64ValRat dualFitLo + f64ValRat flLo).abs ≤
      4 * R.M_dfit + (3 / 2) * M_l0s + 80 * ((P.n : Rat) + (P.p : Rat) + 1) * eta64 := by
    have h1 := r_abs_add hdfAbs hflAbs
    have he : 80 * ((P.n : Rat) + 1) * eta64 + 8 * (P.p : Rat) * eta64 ≤
        80 * ((P.n : Rat) + (P.p : Rat) + 1) * eta64 := by
      rw [Rat.mul_add 80, Rat.mul_add 80, Rat.mul_add 80, Rat.add_mul, Rat.add_mul, Rat.add_mul,
        show 80 * (P.n : Rat) * eta64 + 80 * 1 * eta64 + 8 * (P.p : Rat) * eta64 =
          (80 * (P.n : Rat) * eta64 + 80 * 1 * eta64) + 8 * (P.p : Rat) * eta64 by ac_rfl,
        show 80 * (P.n : Rat) * eta64 + 80 * (P.p : Rat) * eta64 + 80 * 1 * eta64 =
          (80 * (P.n : Rat) * eta64 + 80 * 1 * eta64) + 80 * (P.p : Rat) * eta64 by ac_rfl]
      exact r_al (r_mr (r_mr (by decide) hpNN) r_eta_nn)
    exact r_tr h1 (by
      rw [show 4 * R.M_dfit + 80 * ((P.n : Rat) + 1) * eta64 +
        ((3 / 2) * M_l0s + 8 * (P.p : Rat) * eta64) =
        (4 * R.M_dfit + (3 / 2) * M_l0s) +
        (80 * ((P.n : Rat) + 1) * eta64 + 8 * (P.p : Rat) * eta64) by ac_rfl]
      exact r_al he)
  have hnpNN : 0 ≤ (P.n : Rat) + (P.p : Rat) + 1 := r_an (r_an hnNN hpNN) (by decide)
  have h80e : 80 * ((P.n : Rat) + (P.p : Rat) + 1) * eta64 ≤ pow2Z 860 := by
    have hnp : (P.n : Rat) + (P.p : Rat) + 1 ≤ pow2Z 22 := p2_s (p2_s hn20 hp12 21 rfl)
        (by rw [pow2Z_zero]; exact Rat.le_refl : (1 : Rat) ≤ pow2Z 0) 22 rfl
    have h1 := p2_m (by decide : (0 : Rat) ≤ 80) hnpNN (p2_nat_le 80 7 rfl) hnp 29 rfl
    exact r_tr (p2_m (r_mn (by decide) hnpNN) r_eta_nn h1 eta64_le_pow2Z (-1046) rfl)
      (pow2Z_le_of_le (by decide))
  have hBase950 : (f64ValRat dualFitLo + f64ValRat flLo).abs ≤ pow2Z 950 := by
    have h1 := p2_m (by decide : (0 : Rat) ≤ 4) hMdfitNN (p2_nat_le 4 2 rfl) hMdfit866 868 rfl
    have h2 : (3 / 2) * M_l0s ≤ pow2Z 213 := r_tr (r_mr (r_frac_le_nat 3 2 2 rfl) hMlNN)
        (pow2Z_two_mul_le hMl212 (c := 213) (by decide))
    have h3 := p2_s h1 h2 869 rfl; have h4 := p2_s h3 h80e 870 rfl
    exact r_tr hBaseSumAbs (r_tr h4 (pow2Z_le_of_le (by decide)))
  refine ⟨hBase950, fun baseLo hbGe hbLe => ?_⟩
  have h4uB := r_ml hBaseSumAbs (r_cu_nn 4)
  have hBsumNN :
      0 ≤ 4 * R.M_dfit + (3 / 2) * M_l0s + 80 * ((P.n : Rat) + (P.p : Rat) + 1) * eta64 :=
    r_an (r_an (r_mn (by decide) hMdfitNN) (r_mn (r_frac_nn 3 2) hMlNN))
      (r_mn (r_mn (by decide) hnpNN) r_eta_nn)
  have h4uBound : 4 * u64 * (f64ValRat dualFitLo + f64ValRat flLo).abs ≤
      (1 / 2) * R.M_dfit + (1 / 2) * M_l0s + 10 * ((P.n : Rat) + (P.p : Rat) + 1) * eta64 := by
    have h1 := r_tr h4uB (r_mr p2_4u_le_eighth hBsumNN); rw [Rat.mul_add, Rat.mul_add] at h1
    have ha : (1 / 8) * (4 * R.M_dfit) = (1 / 2) * R.M_dfit := by
      rw [← Rat.mul_assoc]
      have h184 : (1 : Rat) / 8 * 4 = 1 / 2 := by
        rw [Rat.div_def, Rat.div_def, Rat.one_mul, Rat.one_mul, ← r_nat_mul 2 4 8 rfl,
          Rat.inv_mul_rev, Rat.mul_assoc, Rat.mul_comm (2 : Rat)⁻¹, ← Rat.mul_assoc,
          Rat.inv_mul_cancel 4 (by decide), Rat.one_mul]
      rw [h184]
    have hb : (1 / 8) * ((3 / 2) * M_l0s) ≤ (1 / 2) * M_l0s := by
      rw [← Rat.mul_assoc]
      exact r_mr (by
        rw [Rat.div_def, Rat.div_def, Rat.one_mul, Rat.mul_comm (8 : Rat)⁻¹, Rat.mul_assoc,
          ← Rat.inv_mul_rev, r_nat_mul 8 2 16 rfl, ← Rat.div_def]
        exact r_frac_le_frac 3 16 1 2 rfl) hMlNN
    have hc : (1 / 8) * (80 * ((P.n : Rat) + (P.p : Rat) + 1) * eta64) =
        10 * ((P.n : Rat) + (P.p : Rat) + 1) * eta64 := by
      rw [← Rat.mul_assoc, ← Rat.mul_assoc, r_frac_mul_nat 1 8 80 10 rfl]
    rw [ha, hc] at h1; exact r_tr h1 (r_ar (r_al hb))
  have hnpGe1 : (1 : Rat) ≤ (P.n : Rat) + (P.p : Rat) + 1 := r_le_add_l (r_an hnNN hpNN)
  have h4eLe6 : 4 * eta64 ≤ 6 * ((P.n : Rat) + (P.p : Rat) + 1) * eta64 := by
    have h1 := r_mr hnpGe1 r_eta_nn; rw [Rat.one_mul] at h1
    exact r_tr (r_mr (by decide : (4 : Rat) ≤ 6) r_eta_nn)
      (by rw [Rat.mul_assoc]; exact r_ml h1 (by decide))
  have hbaseAbs : (f64ValRat baseLo).abs ≤
      5 * R.M_dfit + 2 * M_l0s + 96 * ((P.n : Rat) + (P.p : Rat) + 1) * eta64 := by
    have herr := r_add_le h4uBound h4eLe6
    have herrNN : 0 ≤ (1 / 2) * R.M_dfit + (1 / 2) * M_l0s +
        10 * ((P.n : Rat) + (P.p : Rat) + 1) * eta64 +
        6 * ((P.n : Rat) + (P.p : Rat) + 1) * eta64 :=
      r_an (r_an (r_an (r_mn (r_frac_nn 1 2) hMdfitNN) (r_mn (r_frac_nn 1 2) hMlNN))
        (r_mn (r_mn (by decide) hnpNN) r_eta_nn))
        (r_mn (r_mn (by decide) hnpNN) r_eta_nn)
    have hband := r_abs_of_band hBaseSumAbs
      (r_tr (r_sub_le Rat.le_refl herr) (by rwa [r_sub_add_eq] at hbGe))
      (r_tr hbLe (r_le_add_r herrNN))
    refine r_tr hband ?_
    have h1 : 4 * R.M_dfit + (1 / 2) * R.M_dfit ≤ 5 * R.M_dfit := by
      rw [← Rat.add_mul]
      exact r_mr (by
        rw [Rat.add_comm, r_frac_add_nat 1 2 4 9 rfl]; exact r_frac_le_nat 9 2 5 rfl) hMdfitNN
    have h2 : (3 / 2) * M_l0s + (1 / 2) * M_l0s = 2 * M_l0s := by
      rw [← Rat.add_mul, r_frac_add_frac 3 1 2 4 rfl, r_frac_eq_nat 4 2 2 rfl]
    have h3 : 80 * ((P.n : Rat) + (P.p : Rat) + 1) * eta64 +
        10 * ((P.n : Rat) + (P.p : Rat) + 1) * eta64 +
        6 * ((P.n : Rat) + (P.p : Rat) + 1) * eta64 =
        96 * ((P.n : Rat) + (P.p : Rat) + 1) * eta64 := by
      rw [← Rat.add_mul, ← Rat.add_mul, ← Rat.add_mul, ← Rat.add_mul,
        r_nat_add 80 10 90 rfl, r_nat_add 90 6 96 rfl]
    rw [show 4 * R.M_dfit + (3 / 2) * M_l0s + 80 * ((P.n : Rat) + (P.p : Rat) + 1) * eta64 +
      ((1 / 2) * R.M_dfit + (1 / 2) * M_l0s + 10 * ((P.n : Rat) + (P.p : Rat) + 1) * eta64 +
        6 * ((P.n : Rat) + (P.p : Rat) + 1) * eta64) =
      (4 * R.M_dfit + (1 / 2) * R.M_dfit) + ((3 / 2) * M_l0s + (1 / 2) * M_l0s) +
      (80 * ((P.n : Rat) + (P.p : Rat) + 1) * eta64 + 10 * ((P.n : Rat) + (P.p : Rat) + 1) * eta64 +
        6 * ((P.n : Rat) + (P.p : Rat) + 1) * eta64) by ac_rfl, h2, h3]
    exact r_ar (r_ar h1)
  have hConjAbs : (finSum fun q => B_a.conjCoord q (B_a.xtVec θ q)).abs ≤ R.M_conj := by
    have h1 := finSum_abs_le_l1 (fun q => B_a.conjCoord q (B_a.xtVec θ q)); unfold l1Norm at h1
    have h2 : finSum (fun q => (B_a.conjCoord q (B_a.xtVec θ q)).abs) ≤
        finSum (fun _ : Fin P.p => R.M_β * (R.M_dual_v + R.M_lam) + R.M_ρ * ratSq R.M_β) := by
      refine finSum_le fun q => ?_
      obtain ⟨z, ⟨hz1, hz2⟩, hv⟩ := B_a.conjCoord_attained q (B_a.xtVec θ q)
      have hzAbs : z.abs ≤ R.M_β := by
        have ⟨hloq, hhiq⟩ := R_a.hbox q
        change (B_a.lo q).abs ≤ R.M_β at hloq; change (B_a.hi q).abs ≤ R.M_β at hhiq
        exact rat_abs_le_iff.mpr
          ⟨r_tr (rat_abs_le_iff.mp hloq).1 hz1, r_tr hz2 (rat_abs_le_iff.mp hhiq).2⟩
      have hxtAbs : (B_a.xtVec θ q).abs ≤ R.M_dual_v := by
        unfold BwenProblem.xtVec dot BwenProblem.col BwenBoxRegime.M_dual_v
        have hfl1 := finSum_abs_le_l1 (fun i : Fin P.n => B_a.X i q * θ i); unfold l1Norm at hfl1
        refine r_tr hfl1 ?_
        rw [Rat.mul_assoc (P.n : Rat), ← finSum_const (n := P.n)]
        refine finSum_le fun i => ?_; rw [rat_abs_mul]
        exact rat_mul_le_mul (rat_abs_nonneg _) (rat_abs_nonneg _) (R_a.hX i q) (hθBd i)
      have hpenAbs : (B_a.penCoord q z).abs ≤ R.M_lam * R.M_β + R.M_ρ * ratSq R.M_β := by
        unfold BwenProblem.penCoord ratPosPart ratNegPart
        have hpNN : 0 ≤ B_a.lamPos q * (if 0 ≤ z then z else 0) +
            B_a.lamNeg q * (if z ≤ 0 then -z else 0) + (B_a.rho q / 2) * ratSq z := r_an (r_an
            (r_mn (R_a.hlamNN q).1 (by split; assumption; exact Rat.le_refl))
            (r_mn (R_a.hlamNN q).2 (by
              split
              · rename_i h; have := Rat.neg_le_neg h; rwa [show -(0 : Rat) = 0 from rfl] at this
              · exact Rat.le_refl)))
            (r_mn (rat_div_nonneg (B_a.hrho q) (by decide : (0 : Rat) < 2)) (ratSq_nonneg z))
        rw [r_abs_of_nonneg hpNN]; have hlamQ := R_a.hlam q
        have hlin : B_a.lamPos q * (if 0 ≤ z then z else 0) +
            B_a.lamNeg q * (if z ≤ 0 then -z else 0) ≤ R.M_lam * R.M_β := by
          have ⟨hzL, hzR⟩ := rat_abs_le_iff.mp hzAbs
          by_cases hz0 : 0 ≤ z
          · rw [ite_eq_left hz0, show (if z ≤ 0 then -z else 0) = 0 by
                split
                · rename_i h; rw [Rat.le_antisymm h hz0]; rfl
                · rfl,
              Rat.mul_zero, Rat.add_zero]
            exact rat_mul_le_mul (R_a.hlamNN q).1 hz0 hlamQ.1 hzR
          · have hzp : z ≤ 0 := Rat.le_of_lt (Rat.not_le.mp hz0)
            have hnz0 : 0 ≤ -z := by
              have := Rat.neg_le_neg hzp; rwa [show -(0 : Rat) = 0 from rfl] at this
            rw [ite_eq_right hz0, ite_eq_left hzp, Rat.mul_zero, Rat.zero_add]
            exact rat_mul_le_mul (R_a.hlamNN q).2 hnz0 hlamQ.2 (Rat.neg_le_iff.mpr hzL)
        have hq : (B_a.rho q / 2) * ratSq z ≤ R.M_ρ * ratSq R.M_β := by
          have hsq : ratSq z ≤ ratSq R.M_β :=
            rat_sq_le_sq_of_abs_le (by rw [r_abs_of_nonneg R.hMβ]; exact hzAbs)
          have h1 := rat_mul_le_mul (B_a.hrho q) (ratSq_nonneg z) (R_a.hrhoHi q) hsq
          rw [show (B_a.rho q / 2) * ratSq z = (1 / 2) * (B_a.rho q * ratSq z) by
            rw [Rat.div_def, Rat.div_def, Rat.one_mul]; ac_rfl]
          exact r_tr (r_mul_le_of_le_one (r_frac_le_nat 1 2 1 rfl)
            (r_mn (B_a.hrho q) (ratSq_nonneg z))) h1
        exact r_add_le hlin hq
      have hvzAbs : (B_a.xtVec θ q * z).abs ≤ R.M_dual_v * R.M_β := by
        rw [rat_abs_mul]; exact rat_mul_le_mul (rat_abs_nonneg _) (rat_abs_nonneg _) hxtAbs hzAbs
      rw [hv]; have h1 := r_abs_sub hvzAbs hpenAbs
      rwa [show R.M_dual_v * R.M_β + (R.M_lam * R.M_β + R.M_ρ * ratSq R.M_β) =
        R.M_β * (R.M_dual_v + R.M_lam) + R.M_ρ * ratSq R.M_β by
        rw [Rat.mul_add]; ac_rfl] at h1
    rw [finSum_const] at h2; exact r_tr h1 h2
  have h16pu : (P.p : Rat) * (16 * u64) ≤ 1 :=
    r_tr (p2_m hpNN (r_cu_nn 16) hp12 p2_16u_le (-37) rfl)
      (pow2Z_zero ▸ pow2Z_le_of_le (by decide))
  have hcjErrLe : (P.p : Rat) * ((3 / 2) * R.δ_conj + 16 * u64 * R.M_conj + 16 * eta64) ≤
      R.M_conj + (3 / 2) * (P.p : Rat) * R.δ_conj + 16 * (P.p : Rat) * eta64 := by
    rw [Rat.mul_add, Rat.mul_add, ← Rat.mul_assoc (P.p : Rat) (16 * u64)]
    have hm := r_mul_le_of_le_one h16pu hMconjNN
    have h1 := r_add_le (r_add_le (Rat.le_refl (a := (P.p : Rat) * ((3 / 2) * R.δ_conj))) hm)
      (Rat.le_refl (a := (P.p : Rat) * (16 * eta64)))
    rwa [show (P.p : Rat) * ((3 / 2) * R.δ_conj) + R.M_conj + (P.p : Rat) * (16 * eta64) =
      R.M_conj + (3 / 2) * (P.p : Rat) * R.δ_conj + 16 * (P.p : Rat) * eta64 by ac_rfl] at h1
  have hcjAbs : (f64ValRat cjHi).abs ≤
      2 * R.M_conj + (3 / 2) * (P.p : Rat) * R.δ_conj + 16 * (P.p : Rat) * eta64 := by
    have herrNN : 0 ≤ R.M_conj + (3 / 2) * (P.p : Rat) * R.δ_conj + 16 * (P.p : Rat) * eta64 :=
      r_an (r_an hMconjNN (r_mn (r_mn (r_frac_nn 3 2) hpNN) hδcNN))
        (r_mn (r_mn (by decide : (0 : Rat) ≤ 8) hpNN) r_eta_nn)
    have hband := r_abs_of_band hConjAbs (r_tr (r_sub_le_self herrNN) hcjLo)
      (r_tr hcjUb (r_al hcjErrLe))
    rwa [show R.M_conj + (R.M_conj + (3 / 2) * (P.p : Rat) * R.δ_conj + 16 * (P.p : Rat) * eta64) =
      2 * R.M_conj + (3 / 2) * (P.p : Rat) * R.δ_conj + 16 * (P.p : Rat) * eta64 by
      rw [r_two_mul]; ac_rfl] at hband
  have hSubAbs : (f64ValRat baseLo - f64ValRat cjHi).abs ≤
      5 * R.M_dfit + 2 * M_l0s + 2 * R.M_conj + (3 / 2) * (P.p : Rat) * R.δ_conj +
      112 * ((P.n : Rat) + (P.p : Rat) + 1) * eta64 := by
    have h1 := r_abs_sub hbaseAbs hcjAbs
    have he : 96 * ((P.n : Rat) + (P.p : Rat) + 1) * eta64 + 16 * (P.p : Rat) * eta64 ≤
        112 * ((P.n : Rat) + (P.p : Rat) + 1) * eta64 := by
      have hpLeNp : (P.p : Rat) ≤ (P.n : Rat) + (P.p : Rat) + 1 :=
        r_tr (r_le_add_l hnNN) (r_le_add_r (by decide))
      have h16 := r_mr (r_ml hpLeNp (by decide : (0 : Rat) ≤ 16)) r_eta_nn
      have ha := Rat.add_le_add_left (c := 96 * ((P.n : Rat) + (P.p : Rat) + 1) * eta64).mpr h16
      have heq : 96 * ((P.n : Rat) + (P.p : Rat) + 1) * eta64 +
          16 * ((P.n : Rat) + (P.p : Rat) + 1) * eta64 =
          112 * ((P.n : Rat) + (P.p : Rat) + 1) * eta64 := by
        rw [← Rat.add_mul, ← Rat.add_mul, r_nat_add 96 16 112 rfl]
      rwa [heq] at ha
    exact r_tr h1 (by
      rw [show 5 * R.M_dfit + 2 * M_l0s + 96 * ((P.n : Rat) + (P.p : Rat) + 1) * eta64 +
        (2 * R.M_conj + (3 / 2) * (P.p : Rat) * R.δ_conj + 16 * (P.p : Rat) * eta64) =
        (5 * R.M_dfit + 2 * M_l0s + 2 * R.M_conj + (3 / 2) * (P.p : Rat) * R.δ_conj) +
        (96 * ((P.n : Rat) + (P.p : Rat) + 1) * eta64 + 16 * (P.p : Rat) * eta64) by ac_rfl]
      exact r_al he)
  have hSub950 : (f64ValRat baseLo - f64ValRat cjHi).abs ≤ pow2Z 950 := by
    have ha := p2_m (by decide : (0 : Rat) ≤ 5) hMdfitNN (p2_nat_le 5 3 rfl) hMdfit866 869 rfl
    have hb := pow2Z_two_mul_le hMl212 (c := 213) (by decide)
    have hc := pow2Z_two_mul_le hMconj868 (c := 869) (by decide)
    have hd : (3 / 2) * (P.p : Rat) * R.δ_conj ≤ pow2Z 861 := by
      rw [Rat.mul_assoc]
      exact r_tr (r_mr (r_frac_le_nat 3 2 2 rfl)
        (r_mn hpNN hδcNN)) (pow2Z_two_mul_le hpδc860 (c := 861) (by decide))
    have he : 112 * ((P.n : Rat) + (P.p : Rat) + 1) * eta64 ≤ pow2Z 861 := by
      have h1 : 112 * ((P.n : Rat) + (P.p : Rat) + 1) * eta64 ≤
          2 * (80 * ((P.n : Rat) + (P.p : Rat) + 1) * eta64) := by
        rw [← Rat.mul_assoc, ← Rat.mul_assoc, r_nat_mul 2 80 160 rfl]
        exact r_mr (r_mr (by decide) hnpNN) r_eta_nn
      exact r_tr h1 (pow2Z_two_mul_le h80e (c := 861) (by decide))
    have h1 := p2_s (p2_s (p2_s (p2_s ha hb 870 rfl) hc 871 rfl) hd 872 rfl) he 873 rfl
    exact r_tr hSubAbs (r_tr h1 (pow2Z_le_of_le (by decide)))
  refine ⟨hSub950, fun dLo hdGe hdLe => ?_⟩
  have hDAbs1018 : (f64ValRat dLo).abs ≤ pow2Z 1018 := by
    have herr : 4 * u64 * (f64ValRat baseLo - f64ValRat cjHi).abs + 4 * eta64 ≤
        (1 / 2) * pow2Z 950 + 4 * eta64 := r_ar (r_tr (r_ml hSub950 (r_cu_nn 4))
        (r_mr p2_4u_le_half (Rat.le_of_lt (pow2Z_pos 950))))
    have herrNN := r_an (r_mn (r_frac_nn 1 2) (Rat.le_of_lt (pow2Z_pos 950))) (r_ce_nn 4)
    have hband := r_abs_of_band hSub950
      (r_tr (r_sub_le Rat.le_refl herr) (by rwa [r_sub_add_eq] at hdGe))
      (r_tr hdLe (r_le_add_r herrNN))
    rw [← Rat.add_assoc, r_add_half] at hband
    exact r_tr hband (r_tr (p2_add_3half_half Rat.le_refl
      (p2_half_of_le p2_4e_le (b := 950) rfl) (b := 951) rfl) (pow2Z_le_of_le (by decide)))
  have hNodeEq : Pl0.nodeDualObj a θ = dot P.y θ - (1 / 2) * normSq θ +
      finSum (fun q => if a q = .fixed1 then lam0 q else 0) -
      finSum (fun q => B_a.conjCoord q (B_a.xtVec θ q)) := by
    unfold L0BwenProb.nodeDualObj
    have hc : finSum (fun q : Fin P.p => Pl0.nodeConjCoord q (a q) (Pl0.xtVec θ q)) =
        finSum (fun q : Fin P.p => B_a.conjCoord q (B_a.xtVec θ q)) -
        finSum (fun q : Fin P.p => if a q = .fixed1 then lam0 q else 0) := by
      rw [← finSum_sub]; refine finSum_congr fun q => ?_
      unfold L0BwenProb.nodeConjCoord
      cases ha : a q with
      | undec => exact absurd ha (hleaf q)
      | fixed1 =>
        have hxt : B_a.xtVec θ q = Pl0.xtVec θ q := rfl
        have hcc : B_a.conjCoord q (Pl0.xtVec θ q) = Pl0.conjCoord q (Pl0.xtVec θ q) := by
          unfold BwenProblem.conjCoord BwenProblem.penCoord; dsimp only [B_a, leafBwenProb]
          simp only [ha, reduceCtorEq, ↓reduceIte]
        rw [hxt, hcc]; simp only [↓reduceIte]; rfl
      | fixed0 =>
        have hcc0 : B_a.conjCoord q (B_a.xtVec θ q) = 0 := by
          obtain ⟨z, hz, hv⟩ := B_a.conjCoord_attained q (B_a.xtVec θ q)
          dsimp only [B_a, leafBwenProb] at hz; simp only [ha, ↓reduceIte] at hz
          rw [hv, Rat.le_antisymm hz.2 hz.1]
          unfold BwenProblem.penCoord ratPosPart ratNegPart ratSq
          simp [Rat.mul_zero, Rat.add_zero, Rat.sub_self]
        rw [hcc0]; simp [Rat.sub_self]
    change dot P.y θ - (1 / 2) * normSq θ - _ = _
    rw [hc]; simp only [Rat.sub_eq_add_neg, Rat.neg_add, Rat.neg_neg]; ac_rfl
  refine ⟨hDAbs1018, ?_⟩
  rw [hNodeEq]
  -- Combine lower bounds into `Pl0.nodeDualObj a θ - E_total ≤ dLo`, then bound `E_total`:
  have h4uS := r_ml hSubAbs (r_cu_nn 4)
  have hS1 : 4 * u64 * (5 * R.M_dfit + 2 * M_l0s + 2 * R.M_conj +
      (3 / 2) * (P.p : Rat) * R.δ_conj + 112 * ((P.n : Rat) + (P.p : Rat) + 1) * eta64) ≤
      20 * u64 * R.M_dfit + 8 * u64 * M_l0s + 8 * u64 * R.M_conj +
      (1 / 2) * (P.p : Rat) * R.δ_conj + 14 * ((P.n : Rat) + (P.p : Rat) + 1) * eta64 := by
    rw [Rat.mul_add, Rat.mul_add, Rat.mul_add, Rat.mul_add]
    have hA : 4 * u64 * (5 * R.M_dfit) = 20 * u64 * R.M_dfit := by
      rw [← r_nat_mul 4 5 20 rfl]; ac_rfl
    have hB : 4 * u64 * (2 * M_l0s) = 8 * u64 * M_l0s := by rw [← r_nat_mul 4 2 8 rfl]; ac_rfl
    have hC : 4 * u64 * (2 * R.M_conj) = 8 * u64 * R.M_conj := by rw [← r_nat_mul 4 2 8 rfl]; ac_rfl
    have hD : 4 * u64 * ((3 / 2) * (P.p : Rat) * R.δ_conj) ≤ (1 / 2) * (P.p : Rat) * R.δ_conj := by
      have h1 := r_mr p2_4u_le_eighth (r_mn (r_mn (r_frac_nn 3 2) hpNN) hδcNN)
      rw [← Rat.mul_assoc (1 / 8), ← Rat.mul_assoc (1 / 8)] at h1
      have h316 : (1 : Rat) / 8 * (3 / 2) ≤ 1 / 2 := by
        rw [Rat.div_def, Rat.div_def, Rat.one_mul, Rat.mul_comm (8 : Rat)⁻¹, Rat.mul_assoc,
          ← Rat.inv_mul_rev, r_nat_mul 8 2 16 rfl, ← Rat.div_def]
        exact r_frac_le_frac 3 16 1 2 rfl
      exact r_tr h1 (r_mr (r_mr h316 hpNN) hδcNN)
    have hE : 4 * u64 * (112 * ((P.n : Rat) + (P.p : Rat) + 1) * eta64) ≤
        14 * ((P.n : Rat) + (P.p : Rat) + 1) * eta64 := by
      have h1 := r_mr p2_4u_le_eighth (r_mn (r_mn (by decide : (0 : Rat) ≤ 112) hnpNN) r_eta_nn)
      rw [← Rat.mul_assoc (1 / 8), ← Rat.mul_assoc (1 / 8), r_frac_mul_nat 1 8 112 14 rfl] at h1
      exact h1
    rw [hA, hB, hC]
    exact r_add_le (r_add_le (r_add_le (r_add_le Rat.le_refl Rat.le_refl) Rat.le_refl) hD) hE
  have hB1 : 4 * u64 * (4 * R.M_dfit + (3 / 2) * M_l0s +
      80 * ((P.n : Rat) + (P.p : Rat) + 1) * eta64) ≤
      16 * u64 * R.M_dfit + 6 * u64 * M_l0s + 10 * ((P.n : Rat) + (P.p : Rat) + 1) * eta64 := by
    rw [Rat.mul_add, Rat.mul_add]
    have hA : 4 * u64 * (4 * R.M_dfit) = 16 * u64 * R.M_dfit := by
      rw [← r_nat_mul 4 4 16 rfl]; ac_rfl
    have hB : 4 * u64 * ((3 / 2) * M_l0s) = 6 * u64 * M_l0s := by
      rw [show 4 * u64 * ((3 / 2) * M_l0s) = (4 * (3 / 2)) * (u64 * M_l0s) by ac_rfl,
        r_nat_mul_frac 4 3 2 6 rfl, Rat.mul_assoc]
    have hC : 4 * u64 * (80 * ((P.n : Rat) + (P.p : Rat) + 1) * eta64) ≤
        10 * ((P.n : Rat) + (P.p : Rat) + 1) * eta64 := by
      have h1 := r_mr p2_4u_le_eighth (r_mn (r_mn (by decide : (0 : Rat) ≤ 80) hnpNN) r_eta_nn)
      rw [← Rat.mul_assoc (1 / 8), ← Rat.mul_assoc (1 / 8), r_frac_mul_nat 1 8 80 10 rfl] at h1
      exact h1
    rw [hA, hB]; exact r_al hC
  have hBaseLo : dot P.y θ - (1 / 2) * normSq θ +
      finSum (fun q => if a q = .fixed1 then lam0 q else 0) -
      (80 * ((P.n : Rat) + 1) * u64 * R.M_dfit + 80 * ((P.n : Rat) + 1) * eta64 +
        (P.p : Rat) * (8 * u64 * M_l0s + 8 * eta64) +
        (16 * u64 * R.M_dfit + 6 * u64 * M_l0s + 10 * ((P.n : Rat) + (P.p : Rat) + 1) * eta64) +
        4 * eta64) ≤ f64ValRat baseLo := by
    have h1 := r_add_le hdfLo hflLo
    have h2 := r_tr (r_sub_le (r_sub_le h1 (r_tr h4uB hB1)) (Rat.le_refl (a := 4 * eta64))) hbGe
    rwa [show dot P.y θ - (1 / 2) * normSq θ - 80 * ((P.n : Rat) + 1) * u64 * R.M_dfit -
      80 * ((P.n : Rat) + 1) * eta64 +
      (finSum (fun q => if a q = .fixed1 then lam0 q else 0) -
        (P.p : Rat) * (8 * u64 * M_l0s + 8 * eta64)) -
      (16 * u64 * R.M_dfit + 6 * u64 * M_l0s + 10 * ((P.n : Rat) + (P.p : Rat) + 1) * eta64) -
      4 * eta64 =
      dot P.y θ - (1 / 2) * normSq θ + finSum (fun q => if a q = .fixed1 then lam0 q else 0) -
      (80 * ((P.n : Rat) + 1) * u64 * R.M_dfit + 80 * ((P.n : Rat) + 1) * eta64 +
        (P.p : Rat) * (8 * u64 * M_l0s + 8 * eta64) +
        (16 * u64 * R.M_dfit + 6 * u64 * M_l0s + 10 * ((P.n : Rat) + (P.p : Rat) + 1) * eta64) +
        4 * eta64) by simp only [Rat.sub_eq_add_neg, Rat.neg_add]; ac_rfl] at h2
  have hDLo1 := r_tr (r_sub_le (r_sub_le (r_sub_le hBaseLo hcjUb)
    (r_tr h4uS hS1)) (Rat.le_refl (a := 4 * eta64))) hdGe
  rw [show dot P.y θ - (1 / 2) * normSq θ + finSum (fun q => if a q = .fixed1 then lam0 q else 0) -
    (80 * ((P.n : Rat) + 1) * u64 * R.M_dfit + 80 * ((P.n : Rat) + 1) * eta64 +
      (P.p : Rat) * (8 * u64 * M_l0s + 8 * eta64) +
      (16 * u64 * R.M_dfit + 6 * u64 * M_l0s + 10 * ((P.n : Rat) + (P.p : Rat) + 1) * eta64) +
      4 * eta64) -
    (finSum (fun q => B_a.conjCoord q (B_a.xtVec θ q)) +
      (P.p : Rat) * ((3 / 2) * R.δ_conj + 16 * u64 * R.M_conj + 16 * eta64)) -
    (20 * u64 * R.M_dfit + 8 * u64 * M_l0s + 8 * u64 * R.M_conj +
      (1 / 2) * (P.p : Rat) * R.δ_conj + 14 * ((P.n : Rat) + (P.p : Rat) + 1) * eta64) -
    4 * eta64 =
    dot P.y θ - (1 / 2) * normSq θ + finSum (fun q => if a q = .fixed1 then lam0 q else 0) -
    finSum (fun q => B_a.conjCoord q (B_a.xtVec θ q)) -
    ((80 * ((P.n : Rat) + 1) * u64 * R.M_dfit + 16 * u64 * R.M_dfit + 20 * u64 * R.M_dfit) +
     ((P.p : Rat) * ((3 / 2) * R.δ_conj) + (1 / 2) * (P.p : Rat) * R.δ_conj) +
     ((P.p : Rat) * (16 * u64 * R.M_conj) + 8 * u64 * R.M_conj) +
     ((P.p : Rat) * (8 * u64 * M_l0s) + 6 * u64 * M_l0s + 8 * u64 * M_l0s) +
     (80 * ((P.n : Rat) + 1) * eta64 + (P.p : Rat) * (8 * eta64) + (P.p : Rat) * (16 * eta64) +
      10 * ((P.n : Rat) + (P.p : Rat) + 1) * eta64 + 14 * ((P.n : Rat) + (P.p : Rat) + 1) * eta64 +
      4 * eta64 + 4 * eta64)) by
    simp only [Rat.mul_add, Rat.sub_eq_add_neg, Rat.neg_add]; ac_rfl] at hDLo1
  refine r_tr (r_sub_le Rat.le_refl ?_) hDLo1
  exact rc_node_dual_err_le_fp R hBaseReg.1

/-! ## 4. Outward-Rounded Leaf Gap Closure (`ρ = 0` Box, `ρ = 0` RSC, & `K`-FP Floor Bridge) -/

private theorem l0_outward_gap_of_exact_margin {n p : Nat} {B : BwenProblem n p}
    (R : BwenBoxRegime B) {M_lam0 tol P_ex D_ex P_hi bestPHi D_lo gap_hi : Rat}
    (hMl : 0 ≤ M_lam0) (hBase : l0RelaxedCertBase R M_lam0 < tol)
    (hExact : P_ex - D_ex ≤ l0RelaxedDualMargin R M_lam0 tol)
    (hPHi : P_hi ≤ P_ex + l0LeafPrimalFpErr R M_lam0)
    (hDLo : D_ex - l0NodeDualFpErr R M_lam0 ≤ D_lo)
    (hBest : bestPHi ≤ P_hi)
    (hGap : (bestPHi ≤ D_lo → gap_hi ≤ 4 * eta64) ∧
      (D_lo < bestPHi → gap_hi ≤ (1 + 4 * u64) * (bestPHi - D_lo) + 4 * eta64)) :
    gap_hi ≤ tol := by
  have h1u : 0 < 1 + 4 * u64 :=
    rat_lt_of_lt_of_le (by decide : (0 : Rat) < 1) (r_le_add_r (r_cu_nn 4))
  have hPrNN := l0LeafPrimalFpErr_nonneg R hMl
  have hDuNN : 0 ≤ l0NodeDualFpErr R M_lam0 :=
    r_tr (l0EmptyLeafDualFpErr_nonneg R) (l0NodeDualFpErr_ge_empty R hMl)
  by_cases hle : bestPHi ≤ D_lo
  · have hmul := r_mn (Rat.le_of_lt h1u) (r_an hPrNN hDuNN)
    have h4e : 4 * eta64 ≤ l0RelaxedCertBase R M_lam0 := by
      unfold l0RelaxedCertBase; exact r_le_add_l hmul
    exact r_tr (hGap.1 hle) (r_tr h4e (Rat.le_of_lt hBase))
  · have hg := hGap.2 (Rat.not_le.mp hle)
    have hdiff : bestPHi - D_lo ≤ l0RelaxedDualMargin R M_lam0 tol +
        (l0LeafPrimalFpErr R M_lam0 + l0NodeDualFpErr R M_lam0) := by
      have h1 := r_sub_le (r_tr hBest hPHi) hDLo
      rw [show P_ex + l0LeafPrimalFpErr R M_lam0 - (D_ex - l0NodeDualFpErr R M_lam0) =
        (P_ex - D_ex) + (l0LeafPrimalFpErr R M_lam0 + l0NodeDualFpErr R M_lam0) by
        simp only [Rat.sub_eq_add_neg, Rat.neg_add, Rat.neg_neg]; ac_rfl] at h1
      exact r_tr h1 (r_ar hExact)
    have hm := r_ml hdiff (Rat.le_of_lt h1u); rw [Rat.mul_add] at hm
    have hcancel : (1 + 4 * u64) * l0RelaxedDualMargin R M_lam0 tol =
        tol - l0RelaxedCertBase R M_lam0 := by
      unfold l0RelaxedDualMargin; rw [Rat.mul_comm, Rat.div_mul_cancel (Rat.ne_of_gt h1u)]
    rw [hcancel] at hm; have hfin := r_tr hg (r_ar hm)
    rwa [show tol - l0RelaxedCertBase R M_lam0 +
      (1 + 4 * u64) * (l0LeafPrimalFpErr R M_lam0 + l0NodeDualFpErr R M_lam0) + 4 * eta64 =
      tol by
      unfold l0RelaxedCertBase
      rw [Rat.add_assoc (tol - _), Rat.sub_add_cancel]] at hfin

private theorem rc_leaf_res_err_sq {n p : Nat} (Pl0 : L0BwenProb n p)
    (Rg : BwenBoxRegime Pl0.toBwenProblem) (a : Fin p → NodeState) {β : RVec p} {θ : RVec n}
    (hθErr : ∀ i : Fin n, (θ i - (leafBwenProb Pl0 a).res β i).abs ≤ l0LeafDeltaR0 Rg) :
    normSq (vecSub θ ((leafBwenProb Pl0 a).res β)) ≤ l0LeafResErrSq Rg := by
  unfold normSq vecSub l0LeafResErrSq; rw [← finSum_const (n := n)]
  refine finSum_le fun i => rat_sq_le_sq_of_abs_le ?_
  have hδNN : 0 ≤ l0LeafDeltaR0 Rg := r_an
    (r_mn (r_mn (r_mn (by decide) r_nn) r_u64_nn) Rg.M_r_nonneg)
    (r_mn (r_mn (by decide) r_nn) r_eta_nn)
  rw [r_abs_of_nonneg hδNN]; exact hθErr i

private theorem rc_leaf_colSq_nn {n p : Nat} (Pl0 : L0BwenProb n p) (a : Fin p → NodeState) :
    0 ≤ finSum (fun j : Fin p => if a j = .fixed1 then Pl0.colSq j else 0) :=
  finSum_nonneg fun j => by
    by_cases h1 : a j = .fixed1
    · simp only [h1, ↓reduceIte]; exact normSq_nonneg _
    · simp only [h1, ↓reduceIte]; exact Rat.le_refl

private theorem rc_gap_close_aux {D1 D2 η P1 R1 : Rat}
    (hη : 0 < η) (hD1 : 0 ≤ D1) (hDle : D1 ≤ D2) (hP1 : 0 ≤ P1) (hR1 : 0 ≤ R1)
    (hEq : (3 + 4 * D2 / η) * P1 = (3 / 4) * η - (1 + 2 * D2 / η) * R1) :
    (3 + 4 * D1 / η) * P1 + (1 + 2 * D1 / η) * R1 ≤ (3 / 4) * η := by
  have hdiv := rat_div_le_div_of_nonneg_right hDle hη
  have h4 : 3 + 4 * D1 / η ≤ 3 + 4 * D2 / η := by
    rw [show 4 * D1 / η = 4 * (D1 / η) by rw [Rat.div_def, Rat.div_def, Rat.mul_assoc],
      show 4 * D2 / η = 4 * (D2 / η) by rw [Rat.div_def, Rat.div_def, Rat.mul_assoc]]
    exact r_al (r_ml hdiv (by decide))
  have h2 : 1 + 2 * D1 / η ≤ 1 + 2 * D2 / η := by
    rw [show 2 * D1 / η = 2 * (D1 / η) by rw [Rat.div_def, Rat.div_def, Rat.mul_assoc],
      show 2 * D2 / η = 2 * (D2 / η) by rw [Rat.div_def, Rat.div_def, Rat.mul_assoc]]
    exact r_al (r_ml hdiv (by decide))
  have _ := hD1; have hsum := r_add_le (r_mr h4 hP1) (r_mr h2 hR1)
  rwa [hEq, Rat.sub_add_cancel] at hsum

/-- **Regime (a): `ρ = 0` Finite-Box `O(1/K)` Outward-Rounded Leaf Gap Closure (`<= std3`):** -/
theorem l0_leaf_gap_closes_rho0_box {n p : Nat} (Pl0 : L0BwenProb n p)
    (Rg : BwenBoxRegime Pl0.toBwenProblem) (a : Fin p → NodeState)
    (hleaf : ∀ j : Fin p, a j ≠ .undec)
    {M_lam0 tol P_hi bestPHi D_lo gap_hi : Rat}
    (hMl : 0 ≤ M_lam0)
    {βstar β : RVec p} {θ : RVec n}
    (hstar : (leafBwenProb Pl0 a).BoxFeas βstar)
    (hmin : ∀ γ, (leafBwenProb Pl0 a).BoxFeas γ →
      (leafBwenProb Pl0 a).obj βstar ≤ (leafBwenProb Pl0 a).obj γ)
    (hβ : (leafBwenProb Pl0 a).BoxFeas β)
    (hBase : l0RelaxedCertBase Rg M_lam0 < tol)
    (hPrim : (leafBwenProb Pl0 a).obj β - (leafBwenProb Pl0 a).obj βstar ≤
      l0BoxPrimalTarget Rg M_lam0 tol)
    (hθErr : ∀ i : Fin n, (θ i - (leafBwenProb Pl0 a).res β i).abs ≤ l0LeafDeltaR0 Rg)
    (hPHi : P_hi ≤ Pl0.primalL0Obj β + l0LeafPrimalFpErr Rg M_lam0)
    (hDLo : Pl0.nodeDualObj a θ - l0NodeDualFpErr Rg M_lam0 ≤ D_lo)
    (hBest : bestPHi ≤ P_hi)
    (hGap : (bestPHi ≤ D_lo → gap_hi ≤ 4 * eta64) ∧
      (D_lo < bestPHi → gap_hi ≤ (1 + 4 * u64) * (bestPHi - D_lo) + 4 * eta64)) :
    gap_hi ≤ tol := by
  let η := l0RelaxedDualMargin Rg M_lam0 tol
  have h1u : 0 < 1 + 4 * u64 :=
    rat_lt_of_lt_of_le (by decide : (0 : Rat) < 1) (r_le_add_r (r_cu_nn 4))
  have hηPos : 0 < η := rat_div_pos ((Rat.lt_iff_sub_pos _ _).mp hBase) h1u
  have hresSq := rc_leaf_res_err_sq Pl0 Rg a hθErr
  have hFS_le : finSum (fun j : Fin p => if a j = .fixed1 then Pl0.colSq j else 0) ≤ Rg.F_X2 := by
    have h1 : finSum (fun j : Fin p => if a j = .fixed1 then Pl0.colSq j else 0) ≤
        Pl0.toBwenProblem.frobSq := by
      unfold BwenProblem.frobSq; refine finSum_le fun j => ?_
      by_cases h1 : a j = .fixed1
      · simp [h1]
      · simp [h1, BwenProblem.colSq, normSq_nonneg]
    exact r_tr h1 Rg.frobSq_le_F_X2
  have hFS_nn := rc_leaf_colSq_nn Pl0 a
  have hDF_le := rat_mul_le_mul (leafBwenProb Pl0 a).boxDiamSq_nonneg hFS_nn
    (leaf_boxDiamSq_le Pl0 Rg a) hFS_le
  have hDF_nn := r_mn (leafBwenProb Pl0 a).boxDiamSq_nonneg hFS_nn
  have hdenPos : 0 < 3 + 4 * (Rg.D_box2 * Rg.F_X2) / η :=
    rat_lt_of_lt_of_le (by decide : (0 : Rat) < 3)
      (r_le_add_r (rat_div_nonneg (r_mn (by decide) (r_tr hDF_nn hDF_le)) hηPos))
  have hPrimNN : 0 ≤ l0BoxPrimalTarget Rg M_lam0 tol :=
    r_tr ((Rat.le_iff_sub_nonneg _ _).mp (hmin β hβ)) hPrim
  have hResNN : 0 ≤ l0LeafResErrSq Rg := r_mn r_nn (ratSq_nonneg _)
  have hExact := l0_rsc_leaf_dual_gap_closes Pl0 a hleaf hstar hmin hβ θ hηPos hPrim hresSq (by
    dsimp only
    rw [Rat.mul_assoc 4 (leafBwenProb Pl0 a).boxDiamSq,
      Rat.mul_assoc 2 (leafBwenProb Pl0 a).boxDiamSq]
    refine rc_gap_close_aux hηPos hDF_nn hDF_le hPrimNN hResNN ?_
    unfold l0BoxPrimalTarget; dsimp only [η]
    rw [← Rat.mul_assoc 4 Rg.D_box2, Rat.mul_comm,
      Rat.div_mul_cancel (Rat.ne_of_gt (by rwa [Rat.mul_assoc 4 Rg.D_box2]))]
    rw [Rat.mul_assoc 2 Rg.D_box2])
  exact l0_outward_gap_of_exact_margin Rg hMl hBase hExact hPHi hDLo hBest hGap

/-- **Regime (b): `ρ = 0` Pure BSS RSC (`O(log(1/tol))`) Outward-Rounded Leaf Gap Closure
(`<= std3`):** -/
theorem l0_leaf_gap_closes_rsc {n p K T : Nat} (Pl0 : L0BwenProb n p)
    (Rg : BwenBoxRegime Pl0.toBwenProblem) (a : Fin p → NodeState)
    (hleaf : ∀ j : Fin p, a j ≠ .undec) (hcard : nodeFixed1Count a ≤ K)
    {μK L_max M_lam0 tol P_hi bestPHi D_lo gap_hi : Rat}
    (hμ : 0 < μK) (hLnn : 0 ≤ L_max) (hL : ∀ j : Fin p, a j = .fixed1 → Pl0.colSq j ≤ L_max)
    (hMl : 0 ≤ M_lam0)
    {βstar β : RVec p} {θ : RVec n}
    (hstar : (leafBwenProb Pl0 a).BoxFeas βstar)
    (hmin : ∀ γ, (leafBwenProb Pl0 a).BoxFeas γ →
      (leafBwenProb Pl0 a).obj βstar ≤ (leafBwenProb Pl0 a).obj γ)
    (hβ : (leafBwenProb Pl0 a).BoxFeas β)
    (hBase : l0RelaxedCertBase Rg M_lam0 < tol)
    (hFl : l0LeafECycRsc Rg K μK L_max / (1 - rscCycleFactorQ K μK L_max) <
      l0RscPrimalTarget Rg K L_max M_lam0 tol)
    (hT : l0RscIterBound Rg K μK L_max M_lam0 tol ≤ T)
    (hSub : (leafBwenProb Pl0 a).obj β - (leafBwenProb Pl0 a).obj βstar ≤
      ratPow (rscCycleFactorQ K μK L_max) T * l0LeafH0 Rg +
        l0LeafECycRsc Rg K μK L_max / (1 - rscCycleFactorQ K μK L_max))
    (hθErr : ∀ i : Fin n, (θ i - (leafBwenProb Pl0 a).res β i).abs ≤ l0LeafDeltaR0 Rg)
    (hPHi : P_hi ≤ Pl0.primalL0Obj β + l0LeafPrimalFpErr Rg M_lam0)
    (hDLo : Pl0.nodeDualObj a θ - l0NodeDualFpErr Rg M_lam0 ≤ D_lo)
    (hBest : bestPHi ≤ P_hi)
    (hGap : (bestPHi ≤ D_lo → gap_hi ≤ 4 * eta64) ∧
      (D_lo < bestPHi → gap_hi ≤ (1 + 4 * u64) * (bestPHi - D_lo) + 4 * eta64)) :
    gap_hi ≤ tol := by
  let η := l0RelaxedDualMargin Rg M_lam0 tol
  have h1u : 0 < 1 + 4 * u64 :=
    rat_lt_of_lt_of_le (by decide : (0 : Rat) < 1) (r_le_add_r (r_cu_nn 4))
  have hηPos : 0 < η := rat_div_pos ((Rat.lt_iff_sub_pos _ _).mp hBase) h1u
  let fl := l0LeafECycRsc Rg K μK L_max / (1 - rscCycleFactorQ K μK L_max)
  have hhit := l0_rsc_ccd_log_iters_hit hμ (l0LeafH0_nonneg Rg)
    ((Rat.lt_iff_sub_pos _ _).mp hFl) hT
  have hPrim : (leafBwenProb Pl0 a).obj β - (leafBwenProb Pl0 a).obj βstar ≤
      l0RscPrimalTarget Rg K L_max M_lam0 tol := by
    have h1 := Rat.add_le_add_right (c := fl).mpr hhit
    rw [Rat.sub_add_cancel] at h1; exact r_tr hSub h1
  have hresSq := rc_leaf_res_err_sq Pl0 Rg a hθErr
  have hFS_le : finSum (fun j : Fin p => if a j = .fixed1 then Pl0.colSq j else 0) ≤
      (K : Rat) * L_max := by
    have h1 := finSum_le (f := fun j : Fin p => if a j = .fixed1 then Pl0.colSq j else 0)
      (g := fun j : Fin p => if a j == .fixed1 then L_max else 0) fun j => by
        by_cases h1 : a j = .fixed1
        · simp [h1, hL j h1]
        · simp [h1]
    rw [finSum_ite_bool_const] at h1; exact r_tr h1 (r_mr (Rat.natCast_le_natCast.mpr hcard) hLnn)
  have hFS_nn := rc_leaf_colSq_nn Pl0 a
  have hDF_le := rat_mul_le_mul (leafBwenProb Pl0 a).boxDiamSq_nonneg hFS_nn
    (leaf_boxDiamSq_le Pl0 Rg a) hFS_le
  have hDF_nn := r_mn (leafBwenProb Pl0 a).boxDiamSq_nonneg hFS_nn
  have hdenPos : 0 < 3 + 4 * (Rg.D_box2 * ((K : Rat) * L_max)) / η :=
    rat_lt_of_lt_of_le (by decide : (0 : Rat) < 3)
      (r_le_add_r (rat_div_nonneg (r_mn (by decide) (r_tr hDF_nn hDF_le)) hηPos))
  have hPrimNN : 0 ≤ l0RscPrimalTarget Rg K L_max M_lam0 tol :=
    r_tr ((Rat.le_iff_sub_nonneg _ _).mp (hmin β hβ)) hPrim
  have hResNN : 0 ≤ l0LeafResErrSq Rg := r_mn r_nn (ratSq_nonneg _)
  have hExact := l0_rsc_leaf_dual_gap_closes Pl0 a hleaf hstar hmin hβ θ hηPos hPrim hresSq (by
    dsimp only
    rw [Rat.mul_assoc 4 (leafBwenProb Pl0 a).boxDiamSq,
      Rat.mul_assoc 2 (leafBwenProb Pl0 a).boxDiamSq]
    refine rc_gap_close_aux hηPos hDF_nn hDF_le hPrimNN hResNN ?_
    unfold l0RscPrimalTarget; dsimp only [η]
    rw [← Rat.mul_assoc 4 Rg.D_box2, Rat.mul_comm,
      Rat.div_mul_cancel (Rat.ne_of_gt (by rwa [Rat.mul_assoc 4 Rg.D_box2]))]
    rw [Rat.mul_assoc 2 Rg.D_box2])
  exact l0_outward_gap_of_exact_margin Rg hMl hBase hExact hPHi hDLo hBest hGap

/-- Exact identification of `CR-1`'s `l0LeafFpFloorK` at `K = p` with `l0LeafFpFloor`
when `R.L = l0LeafLipK n p R.M_X`. -/
theorem l0LeafFpFloorK_eq_l0LeafFpFloor {n p : Nat} {B : BwenProblem n p}
    (R : BwenBoxRegime B) (M_lam0 : Rat) (hL : R.L = l0LeafLipK n p R.M_X) :
    l0LeafFpFloorK n p R.M_X R.M_y R.M_β R.M_lam R.M_ρ R.ρMin M_lam0 = l0LeafFpFloor R M_lam0 := by
  have h1 : l0LeafCcdDualFloorK n p R.M_X R.M_y R.M_β R.M_lam R.M_ρ R.ρMin =
      l0LeafCcdDualFloor R := by
    have hec : l0LeafECycK n p R.M_X R.M_y R.M_β R.M_lam R.M_ρ R.ρMin = l0LeafECyc R := by
      have h4p : ∀ x : Rat, 4 * (p : Rat) * x = 4 * ((p : Rat) * x) := fun _ => Rat.mul_assoc _ _ _
      unfold l0LeafECycK l0LeafECyc l0LeafDelta2; dsimp only; rw [hL, h4p]; rfl
    unfold l0LeafCcdDualFloorK l0LeafCcdDualFloor; dsimp only; rw [hL, hec]; rfl
  have h2 : l0LeafDualThetaErrK n p R.M_X R.M_y R.M_β = l0LeafDualThetaErr R := rfl
  have h3 : l0LeafPrimalFpErrK n p R.M_X R.M_y R.M_β R.M_lam R.M_ρ M_lam0 =
      l0LeafPrimalFpErr R M_lam0 := rfl
  have h4 : l0LeafDualFpErrK n p R.M_X R.M_y R.M_β R.M_lam R.M_ρ R.ρMin M_lam0 =
      l0LeafDualFpErr R M_lam0 := by
    have hrb : 4 * u64 * (R.M_ρ * R.M_β) = 4 * u64 * R.M_ρ * R.M_β := (Rat.mul_assoc _ _ _).symm
    simp only [l0LeafDualFpErrK, l0LeafDualFpErr, l0LeafHalfConjErr, l0LeafDualDotErr,
      l0LeafMrHatK, l0LeafMrHat, l0LeafDeltaRMaxK, l0LeafDeltaRMax, l0LeafMrK, BwenBoxRegime.M_r]
    rw [hrb]
  unfold l0LeafFpFloorK l0LeafFpFloor; rw [h1, h2, h3, h4]

/-! ## 5. Coercive Unbounded-Box (`[-∞, +∞]^p`) Global Exact `ℓ₀` Optimality Lift (`<= std3`) -/

private theorem posPartR_nonneg_rc {R : Type u} [ArchimedeanField R] (x : R) :
    (0 : R) ≤ posPartR x := by
  unfold posPartR; by_cases h : (0 : R) ≤ x
  · simp only [h, ↓reduceIte]
  · simp only [h, ↓reduceIte]; exact le_refl 0

private theorem negPartR_nonneg_rc {R : Type u} [ArchimedeanField R] (x : R) :
    (0 : R) ≤ negPartR x := by
  unfold negPartR; by_cases h : x ≤ 0
  · simp only [h, ↓reduceIte]
    have h1 := add_le_add_right h (-x); rwa [add_neg_cancel, zero_add] at h1
  · simp only [h, ↓reduceIte]; exact le_refl 0

/-- **Coercive Unbounded-Box (`[-∞, +∞]^p`) Archimedean Global Exact `ℓ₀`-Optimality Lift
(`l0_coercive_unbounded_opt_R`, `<= std3`):**
Composes `CR-1`'s `l0_leaf_coercive_{l2,rsc}_sublevel_R` + L1 coercive sublevel bound to lift
box-constrained `tol`-optimality on a coercive finite box `[-B, B]^p` directly to **UNCONSTRAINED
`[-∞, +∞]^p` global exact `ℓ₀`-optimality over EVERY `β' : Fin p → R`** in ANY
`[ArchimedeanField R]` (`ℝ`, `CReal`, `ℚ`) — ZERO minimizer existence needed! -/
theorem l0_coercive_unbounded_opt_R {R : Type u} [ArchimedeanField R]
    {m p : Nat} (Pl0 : L0BwenProb m p) {B tol : Rat}
    (hlamNN : ∀ j : Fin p, 0 ≤ Pl0.lamPos j ∧ 0 ≤ Pl0.lamNeg j)
    (hCoerc : L0CoerciveBox Pl0 B)
    {βOut : Fin p → R}
    (hBoxOpt : ∀ β' : Fin p → R, Pl0.toBwenProblem.BoxFeasR β' →
      Pl0.objR βOut - Pl0.objR β' ≤ ofRat tol) :
    ∀ β' : Fin p → R, Pl0.objR βOut - Pl0.objR β' ≤ ofRat tol := by
  intro β'
  have h0Feas : Pl0.toBwenProblem.BoxFeasR (fun _ : Fin p => (0 : R)) := fun j =>
    ⟨by rw [← ofRat_zero (R := R)]; exact ofRat_le (Pl0.hzero j).1,
     by rw [← ofRat_zero (R := R)]; exact ofRat_le (Pl0.hzero j).2⟩
  have h0Obj : Pl0.objR (fun _ : Fin p => (0 : R)) = ofRat ((1 / 2) * normSq Pl0.y) := by
    have h := Pl0.objR_ofRat (R := R) (fun _ : Fin p => (0 : Rat))
    have h0eq : (fun _ : Fin p => ofRat (R := R) (0 : Rat)) = fun _ => (0 : R) :=
      funext fun _ => ofRat_zero
    rw [h0eq] at h; rw [h]; congr 1
    unfold L0BwenProb.primalL0Obj L0BwenProb.primalL0Coord BwenProblem.res vecSub
      BwenProblem.matVec BwenProblem.penCoord ratPosPart ratNegPart ratSq
    have hmv : ∀ i : Fin m, Pl0.y i - finSum (fun j : Fin p => Pl0.X i j * 0) = Pl0.y i :=
      fun i => by
        rw [finSum_congr (g := fun _ => (0 : Rat)) (fun _ => Rat.mul_zero _), finSum_zero,
          Rat.sub_eq_add_neg, show -(0 : Rat) = 0 from rfl, Rat.add_zero]
    have hfit : normSq (fun i : Fin m => Pl0.y i - finSum (fun j => Pl0.X i j * 0)) =
        normSq Pl0.y := congrArg normSq (funext hmv)
    have hpen : finSum (fun j : Fin p => (if (0 : Rat) = 0 then 0 else Pl0.lam0 j) +
        (Pl0.lamPos j * (if (0 : Rat) ≤ 0 then 0 else 0) +
         Pl0.lamNeg j * (if (0 : Rat) ≤ 0 then -0 else 0) +
         Pl0.rho j / 2 * (0 * 0))) = 0 := by
      rw [finSum_congr (g := fun _ => (0 : Rat)) (fun _ => by
        simp [Rat.mul_zero, Rat.add_zero]), finSum_zero]
    change (1 / 2) * normSq (fun i : Fin m => Pl0.y i - finSum (fun j => Pl0.X i j * 0)) + _ = _
    rw [hfit, hpen, Rat.add_zero]
  by_cases hsub : Pl0.objR β' ≤ ofRat ((1 / 2) * normSq Pl0.y)
  · have hBwenSub : Pl0.toBwenProblem.objR β' ≤ ofRat ((1 / 2) * normSq Pl0.y) := by
      have hge : Pl0.toBwenProblem.objR β' ≤ Pl0.objR β' := by
        rw [Pl0.objR_eq_bwen_add_l0]
        have hl0NN : (0 : R) ≤ finSumR (fun j =>
            open Classical in if β' j = 0 then (0 : R) else ofRat (Pl0.lam0 j)) :=
          finSumR_nonneg fun j => by
            by_cases hj : β' j = 0
            · simp only [hj, ↓reduceIte]; exact le_refl 0
            · simp only [hj, ↓reduceIte]; exact ofRat_nonneg (Pl0.hlam0 j)
        have hadd := add_le_add_left hl0NN (Pl0.toBwenProblem.objR β'); rwa [add_zero] at hadd
      exact le_trans hge hsub
    have hAbsB : ∀ j : Fin p, absR (β' j) ≤ ofRat B := by
      rcases hCoerc with ⟨hB0, _, hCase⟩
      let Sall : Fin p → Bool := fun _ => true
      have hsuppAll : SupportedOnR Sall β' := fun _ h => by cases h
      have hcntAll : finCount Sall = p := by
        unfold finCount Sall
        have hfl := finSum_ite_bool_const (f := fun _ : Fin p => true) (c := (1 : Rat))
        simp only [↓reduceIte, finSum_const, Rat.mul_one] at hfl; exact Rat.natCast_inj.mp hfl.symm
      rcases hCase with ⟨ρMin, hρPos, hρLo, hBsq⟩ | ⟨lamMin, hlamPos, hlamLo, hBl1⟩ |
        ⟨K, μK, hpK, hrsc, hBrsc⟩
      · intro j
        have hsq := le_trans ((l0_leaf_coercive_l2_sublevel_R Pl0 Sall hρPos hlamNN
          (fun k _ => hρLo k) hsuppAll hBwenSub).2 j) (ofRat_le hBsq)
        exact le_of_sqR_le (ofRat_nonneg hB0) (by rw [absR_sq, ← ofRat_sq]; exact hsq)
      · have hfit : (0 : R) ≤ ofRat (1 / 2) * normSqR (Pl0.toBwenProblem.resR β') :=
          mul_nonneg (le_of_lt ofRat_half_pos) (normSqR_nonneg _)
        have hl1 : ofRat (R := R) lamMin * finSumR (fun k => absR (β' k)) ≤
            finSumR (fun k => Pl0.toBwenProblem.penCoordR k (β' k)) := by
          rw [← finSumR_mul_left]; refine finSumR_le fun k => ?_
          unfold BwenProblem.penCoordR
          have h1 := mul_le_mul_of_nonneg_right (ofRat_le (R := R) (hlamLo k).1)
            (posPartR_nonneg_rc (β' k))
          have h2 := mul_le_mul_of_nonneg_right (ofRat_le (R := R) (hlamLo k).2)
            (negPartR_nonneg_rc (β' k))
          have h3 := mul_nonneg (ofRat_nonneg (R := R) (rat_div_nonneg (Pl0.hrho k)
            (by decide : (0 : Rat) < 2))) (sq_nonneg (β' k))
          have h12 : ofRat (R := R) lamMin * absR (β' k) ≤
              ofRat (Pl0.lamPos k) * posPartR (β' k) + ofRat (Pl0.lamNeg k) * negPartR (β' k) := by
            rw [← posPartR_add_negPartR (β' k), left_distrib]
            exact le_trans (add_le_add_right h1 _) (add_le_add_left h2 _)
          have hadd := add_le_add_left h3 (ofRat (R := R) (Pl0.lamPos k) * posPartR (β' k) +
              ofRat (Pl0.lamNeg k) * negPartR (β' k))
          rw [add_zero] at hadd; exact le_trans h12 hadd
        have hpenLe : finSumR (fun k => Pl0.toBwenProblem.penCoordR k (β' k)) ≤
            ofRat ((1 / 2) * normSq Pl0.y) := by
          have h0 := add_le_add_right hfit (finSumR (fun k => Pl0.toBwenProblem.penCoordR k (β' k)))
          rw [zero_add] at h0; exact le_trans h0 hBwenSub
        have hmul2 := mul_le_mul_of_nonneg_left (le_trans hl1 hpenLe)
          (le_of_lt (ofRat_two_pos (R := R)))
        rw [← mul_assoc, ← ofRat_mul, ← ofRat_mul,
          show (2 : Rat) * ((1 / 2) * normSq Pl0.y) = normSq Pl0.y by
            rw [← Rat.mul_assoc, r_nat_mul_frac 2 1 2 1 rfl, Rat.one_mul]] at hmul2
        have h2lamPos : 0 < 2 * lamMin := rat_mul_pos (by decide) hlamPos; intro j
        have hle1 : absR (β' j) ≤ ofRat (normSq Pl0.y / (2 * lamMin)) := by
          rw [ofRat_div (normSq Pl0.y) (2 * lamMin) (Rat.ne_of_gt h2lamPos),
            le_div_iff (ofRat_pos h2lamPos)]
          have hsingle := finSumR_le_of_nonneg_single (fun k => absR_nonneg (β' k)) j
          have hm := mul_le_mul_of_nonneg_left hsingle (le_of_lt (ofRat_pos (R := R) h2lamPos))
          rw [mul_comm (absR (β' j))]; exact le_trans hm hmul2
        exact le_trans hle1 (ofRat_le hBl1)
      · intro j
        have hsq := le_trans ((l0_leaf_coercive_rsc_sublevel_R Pl0 hrsc hlamNN
          (hcntAll.symm ▸ hpK) hsuppAll hBwenSub).2.2 j) (ofRat_le hBrsc)
        exact le_of_sqR_le (ofRat_nonneg hB0) (by rw [absR_sq, ← ofRat_sq]; exact hsq)
    have hβ'Feas : Pl0.toBwenProblem.BoxFeasR β' := fun j => by
      have ha := absR_le_iff.mp (hAbsB j); have ⟨hloB, hhiB⟩ := hCoerc.2.1 j
      have h1 : ofRat (R := R) (Pl0.lo j) ≤ -ofRat B := by rw [← ofRat_neg]; exact ofRat_le hloB
      have h2 : ofRat (R := R) B ≤ ofRat (Pl0.hi j) := ofRat_le hhiB
      exact ⟨le_trans h1 ha.1, le_trans ha.2 h2⟩
    exact hBoxOpt β' hβ'Feas
  · have h0opt := hBoxOpt (fun _ => 0) h0Feas; rw [h0Obj] at h0opt
    have hge : ofRat (R := R) ((1 / 2) * normSq Pl0.y) ≤ Pl0.objR β' :=
      (le_total _ _).resolve_left hsub
    have hneg : -Pl0.objR β' ≤ -ofRat (R := R) ((1 / 2) * normSq Pl0.y) := by
      have h1 := add_le_add_right hge (-Pl0.objR β' + -ofRat (R := R) ((1 / 2) * normSq Pl0.y))
      rw [← add_assoc, add_comm (ofRat _) (-Pl0.objR β'), add_assoc, add_neg_cancel, add_zero,
        ← add_assoc, add_neg_cancel, zero_add] at h1
      exact h1
    have hsubLe : Pl0.objR βOut - Pl0.objR β' ≤
        Pl0.objR βOut - ofRat ((1 / 2) * normSq Pl0.y) := by
      rw [sub_eq_add_neg, sub_eq_add_neg]; exact add_le_add_left hneg _
    exact le_trans hsubLe h0opt

end

#assert_std3 l0LeafEpsCoordCMin_nonneg
#assert_std3 l0LeafECycRsc_nonneg
#assert_std3 l0EmptyLeafDualFpErr_nonneg
#assert_std3 l0NodeDualFpErr_ge_empty
#assert_std3 l0LeafPrimalFpErr_nonneg
#assert_std3 l0_leaf_mrHat_of_res_err
#assert_std3 leaf_ccd_cycle_rho0_step
#assert_std3 leaf_ccd_cycle_rsc_step
#assert_std3 leaf_ccd_rsc_geom_step
#assert_std3 l0_empty_leaf_dual_final_step
#assert_std3 l0_node_dual_lam0_step
#assert_std3 l0_node_dual_final_bounds
#assert_std3 l0_leaf_gap_closes_rho0_box
#assert_std3 l0_leaf_gap_closes_rsc
#assert_std3 l0LeafFpFloorK_eq_l0LeafFpFloor
#assert_std3 l0_coercive_unbounded_opt_R

end LeanQbe.T.Examples.NumOpt.Proofs.L0Solver.RelaxedComplete
