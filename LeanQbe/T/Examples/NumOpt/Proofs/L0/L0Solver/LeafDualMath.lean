/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.NumOpt.Proofs.L0.L0VerifiedSolverSpecs
import LeanQbe.T.Examples.NumOpt.Proofs.L0.L0Solver.MathHelpers
import LeanQbe.T.Examples.NumOpt.Proofs.L0.L0Solver.LeafMath
import LeanQbe.T.Examples.NumOpt.Proofs.L0.L0Solver.LeafPrimalBound
import LeanQbe.T.Examples.NumOpt.Proofs.Convex.CheckerHelpers
meta import LeanQbe.T.Native.Std3Guard

/-!
# `NumOpt.Proofs.L0Solver.LeafDualMath`: Pure Tightness Math for `leaf_dual_lower` (`<= std3`)

Pure (`<= std3`, zero FrameCalc) soundness, tightness, and no-overflow step lemmas for
`bwen_l0_vsolv_leaf_dual_lower` (`bwen_l0_verified_solver.h:443-544`):
1. `l0HalfConjExact_max_eq_conjCoord` & `l0HalfConjExact_mono_lip`.
2. `iv_signed_dn_step` & `iv_signed_up_step` for `yt_lo` and `tt_hi`.
3. `leaf_dual_fit_final_step` for `half_tt_hi` and `dual_fit_lo`.
4. `leaf_dual_barc_prep` & `leaf_dual_conj_sum_step` for `bar_cp`, `bar_cn`, `cj`, `conj_hi`.
5. `leaf_dual_final_step` for `base_lo` and `D_lo` (including `|D_lo| ≤ pow2Z 1018`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.NumOpt.Proofs.L0Solver.LeafDualMath

open LeanQbe.T LeanQbe.T.FC FC.Head Float.Model
open LeanQbe.T.Examples.NumOpt.Spec
open LeanQbe.T.Examples.NumOpt.Proofs
open LeanQbe.T.Examples.NumOpt.Proofs.CheckerSpecs
open LeanQbe.T.Examples.NumOpt.Proofs.CheckerHelpers
open LeanQbe.T.Examples.NumOpt.Proofs.L0VerifiedSolverSpecs
open LeanQbe.T.Examples.NumOpt.Proofs.L0Solver.MathHelpers
open LeanQbe.T.Examples.NumOpt.Proofs.L0Solver.LeafMath
open LeanQbe.T.Examples.NumOpt.Proofs.L0Solver.LeafPrimalBound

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
private theorem r_sub_mul (a b c : Rat) : (a - b) * c = a * c - b * c := by
  rw [Rat.sub_eq_add_neg, Rat.add_mul, Rat.neg_mul, ← Rat.sub_eq_add_neg]
private theorem r_nat_add (a b c : Nat) (h : a + b = c) :
    OfNat.ofNat (α := Rat) a + OfNat.ofNat b = OfNat.ofNat c := by
  change (a : Rat) + (b : Rat) = (c : Rat); rw [← Rat.natCast_add, h]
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
private theorem r_sub_half (a : Rat) : a - (1 / 2) * a = (1 / 2) * a := by
  have h : a = (1 / 2) * a + (1 / 2) * a := by
    rw [← Rat.add_mul, r_frac_add_frac 1 1 2 2 rfl, r_frac_eq_nat 2 2 1 rfl, Rat.one_mul]
  conv => lhs; lhs; rw [h]
  exact Rat.add_sub_cancel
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
private theorem r_abs_add {a b Ma Mb : Rat} (ha : a.abs ≤ Ma) (hb : b.abs ≤ Mb) :
    (a + b).abs ≤ Ma + Mb := r_tr (rat_abs_add_le a b) (r_add_le ha hb)
private theorem r_abs_sub {a b Ma Mb : Rat} (ha : a.abs ≤ Ma) (hb : b.abs ≤ Mb) :
    (a - b).abs ≤ Ma + Mb := by
  rw [Rat.sub_eq_add_neg]; exact r_abs_add ha (by rwa [rat_abs_neg])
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
private theorem p2_4u_le : 4 * u64 ≤ pow2Z (-51) := by rw [four_u64_eq]; exact Rat.le_refl
private theorem p2_8u_le : 8 * u64 ≤ pow2Z (-50) := by
  have h : (8 : Rat) * u64 = pow2Z (-50) := by
    unfold u64
    rw [show (8 : Rat) = pow2Z ((3 : Nat) : Int) by rw [pow2Z_ofNat_eq 3]; decide, ← pow2Z_add]; rfl
  rw [h]; exact Rat.le_refl
private theorem p2_20u_le : 20 * u64 ≤ pow2Z (-48) :=
  p2_m (by decide) r_u64_nn (p2_nat_le 20 5 rfl) u64_le_pow2Z (-48) rfl
private theorem p2_32u_le : 32 * u64 ≤ pow2Z (-48) :=
  p2_m (by decide) r_u64_nn (p2_nat_le 32 5 rfl) u64_le_pow2Z (-48) rfl
private theorem p2_4e_le : 4 * eta64 ≤ pow2Z (-1073) := by rw [four_eta64_eq]; exact Rat.le_refl
private theorem p2_8e_le : 8 * eta64 ≤ pow2Z (-1072) :=
  p2_m (by decide) r_eta_nn (p2_nat_le 8 3 rfl) eta64_le_pow2Z (-1072) rfl
private theorem p2_20e_le : 20 * eta64 ≤ pow2Z (-1070) :=
  p2_m (by decide) r_eta_nn (p2_nat_le 20 5 rfl) eta64_le_pow2Z (-1070) rfl
private theorem p2_4u_le_quarter : 4 * u64 ≤ 1 / 4 := by
  rw [four_u64_eq, ← pow2Z_neg2_eq]; exact pow2Z_le_of_le (by decide)
private theorem p2_4u_le_half : 4 * u64 ≤ 1 / 2 :=
  r_tr p2_4u_le_quarter (r_frac_le_frac 1 4 1 2 rfl)
private theorem p2_4u_le_one : 4 * u64 ≤ 1 :=
  r_tr p2_4u_le_half (r_frac_le_nat 1 2 1 rfl)
private theorem n_mul_20u_le {k : Nat} (hk : k ≤ bwenMaxDim) : (k : Rat) * (20 * u64) ≤ 1 / 4 := by
  have h1 := p2_m r_nn (r_cu_nn 20) (maxDim_le_pow2Z20 hk) p2_20u_le (-28) rfl
  rw [← pow2Z_neg2_eq]; exact r_tr h1 (pow2Z_le_of_le (by decide))
private theorem n_mul_20e_le {k : Nat} (hk : k ≤ bwenMaxDim) :
    (k : Rat) * (20 * eta64) ≤ pow2Z (-1050) :=
  p2_m r_nn (r_ce_nn 20) (maxDim_le_pow2Z20 hk) p2_20e_le (-1050) rfl
private theorem p_mul_8u_le {p : Nat} (hp : p ≤ l0VsolvMaxP) : (p : Rat) * (8 * u64) ≤ 1 / 4 := by
  have h1 := p2_m r_nn (r_cu_nn 8) (maxP_le_pow2Z12 hp) p2_8u_le (-38) rfl
  rw [← pow2Z_neg2_eq]; exact r_tr h1 (pow2Z_le_of_le (by decide))
private theorem p_mul_8e_le {p : Nat} (hp : p ≤ l0VsolvMaxP) :
    (p : Rat) * (8 * eta64) ≤ pow2Z (-1058) :=
  p2_m r_nn (r_ce_nn 8) (maxP_le_pow2Z12 hp) p2_8e_le (-1058) rfl
private theorem pow2Z_2_eq : pow2Z 2 = 4 := by
  change pow2Z ((2 : Nat) : Int) = _; rw [pow2Z_ofNat_eq 2]; decide
private theorem r_add_err_pow2 {n : Nat} {M : Rat} {a b : Int}
    (hn : n ≤ bwenMaxDim) (hM0 : 0 ≤ M) (hM : M ≤ pow2Z a)
    (ha : decide ((-1050 : Int) + 1 ≤ a) = true) (hab : decide (a + 1 ≤ b) = true) :
    M + (n : Rat) * (20 * u64 * M + 20 * eta64) ≤ pow2Z b := by
  rw [Rat.mul_add, ← Rat.mul_assoc (n : Rat) (20 * u64), ← Rat.add_assoc]
  have h1 : M + (n : Rat) * (20 * u64) * M ≤ (3 / 2) * pow2Z a := by
    have hq : (n : Rat) * (20 * u64) * M ≤ (1 / 2) * M :=
      r_mr (r_tr (n_mul_20u_le hn) (r_frac_le_frac 1 4 1 2 rfl)) hM0
    have ha' := Rat.add_le_add_left (c := M).mpr hq; rw [r_add_half] at ha'
    exact r_tr ha' (r_ml hM (r_frac_nn 3 2))
  exact p2_add_3half_half h1 (p2_half_of_le (n_mul_20e_le hn) ha) hab
private theorem r_xt_abs_le {P : UnifiedProb} {loVal hiVal : RVec P.p}
    {hlo : ∀ j, P.lo j = some (loVal j)} {hhi : ∀ j, P.hi j = some (hiVal j)}
    {hcurv : ∀ j : Fin P.p, 0 < finSum (fun i => ratSq (P.X i j)) + P.rho j}
    {R : BwenBoxRegime (P.toBwenProblem loVal hiVal hlo hhi hcurv)} {θ : RVec P.n}
    (hθ : ∀ i : Fin P.n, (θ i).abs ≤ l0LeafMrHat R) (j : Fin P.p) :
    (P.xtVec θ j).abs ≤ (P.n : Rat) * R.M_X * l0LeafMrHat R := by
  unfold UnifiedProb.xtVec dot UnifiedProb.col
  have h1 := finSum_abs_le_l1 (fun i : Fin P.n => P.X i j * θ i); unfold l1Norm at h1
  refine r_tr h1 ?_
  rw [Rat.mul_assoc (P.n : Rat), ← finSum_const (n := P.n)]
  refine finSum_le fun i => ?_; rw [rat_abs_mul]
  exact rat_mul_le_mul (rat_abs_nonneg _) (rat_abs_nonneg _) (R.hX i j) (hθ i)

public section

/-! ## 1. Exact Equivalence & Lipschitzness of `l0HalfConjExact` -/

theorem l0HalfConjExact_nonneg {c rho b : Rat} (hρ : 0 < rho) (hb : 0 ≤ b) :
    0 ≤ l0HalfConjExact c rho b := by
  unfold l0HalfConjExact
  by_cases h0 : c ≤ 0 ∨ b = 0
  · simp only [h0, ↓reduceIte]; exact Rat.le_refl
  · simp only [h0, ↓reduceIte]
    by_cases hge : rho * b ≤ c
    · simp only [hge, ↓reduceIte]; have h1 := r_mr hge hb
      have h2 : (rho / 2) * ratSq b ≤ rho * b * b := by
        unfold ratSq
        rw [show (rho / 2) * (b * b) = (1 / 2) * (rho * b * b) by
          rw [Rat.div_def, Rat.div_def, Rat.one_mul]; ac_rfl]
        exact r_mul_le_of_le_one (r_frac_le_nat 1 2 1 rfl) (r_mn (r_mn (Rat.le_of_lt hρ) hb) hb)
      exact (Rat.le_iff_sub_nonneg _ _).mp (r_tr h2 h1)
    · simp only [hge, ↓reduceIte]
      exact rat_div_nonneg (ratSq_nonneg c) (rat_mul_pos (by decide) hρ)

theorem l0HalfConjExact_ge_eval {c rho b x : Rat}
    (hρ : 0 < rho) (hx0 : 0 ≤ x) (hxb : x ≤ b) :
    c * x - (rho / 2) * ratSq x ≤ l0HalfConjExact c rho b := by
  unfold l0HalfConjExact
  by_cases h0 : c ≤ 0 ∨ b = 0
  · simp only [h0, ↓reduceIte]
    rcases h0 with hc | hb0
    · have h1 : c * x ≤ 0 := by
        have hnc : 0 ≤ -c := by
          have := Rat.neg_le_neg hc; rwa [show -(0 : Rat) = 0 from rfl] at this
        have := Rat.neg_le_neg (r_mn hnc hx0)
        rwa [Rat.neg_mul, Rat.neg_neg, show -(0 : Rat) = 0 from rfl] at this
      have h2 : 0 ≤ (rho / 2) * ratSq x :=
        r_mn (rat_div_nonneg (Rat.le_of_lt hρ) (by decide : (0 : Rat) < 2)) (ratSq_nonneg x)
      exact r_tr (r_sub_le_self h2) h1
    · have hx : x = 0 := Rat.le_antisymm (hb0 ▸ hxb) hx0
      rw [hx]; unfold ratSq; rw [Rat.mul_zero, Rat.mul_zero, Rat.mul_zero, Rat.sub_self]
      exact Rat.le_refl
  · simp only [h0, ↓reduceIte]
    by_cases hge : rho * b ≤ c
    · simp only [hge, ↓reduceIte]; exact half_conj_end_ineq hρ Rat.le_refl hge hx0 hxb
    · simp only [hge, ↓reduceIte]; exact half_conj_quad_ineq hρ Rat.le_refl hx0

theorem l0HalfConjExact_mono_lip {c c' rho b δ : Rat}
    (hρ : 0 < rho) (hb : 0 ≤ b) (hδ : 0 ≤ δ) (hle : c' ≤ c + δ) :
    l0HalfConjExact c' rho b ≤ l0HalfConjExact c rho b + b * δ := by
  have h0nn := l0HalfConjExact_nonneg (c := c) hρ hb; have hbδ : 0 ≤ b * δ := r_mn hb hδ
  conv => lhs; unfold l0HalfConjExact
  by_cases h0 : c' ≤ 0 ∨ b = 0
  · simp only [h0, ↓reduceIte]; exact r_an h0nn hbδ
  · simp only [h0, ↓reduceIte]; have hc'Pos : 0 < c' := Rat.not_le.mp fun h => h0 (Or.inl h)
    by_cases hge : rho * b ≤ c'
    · simp only [hge, ↓reduceIte]
      have hev := l0HalfConjExact_ge_eval (c := c) (rho := rho) (b := b) (x := b) hρ hb Rat.le_refl
      have hm := r_mr hle hb; rw [Rat.add_mul, Rat.mul_comm δ b] at hm
      have h1 := r_sub_le hm (Rat.le_refl (a := (rho / 2) * ratSq b))
      rw [show c * b + b * δ - (rho / 2) * ratSq b = (c * b - (rho / 2) * ratSq b) + b * δ by
        rw [Rat.sub_eq_add_neg, Rat.sub_eq_add_neg]; ac_rfl] at h1
      exact r_tr h1 (r_ar hev)
    · simp only [hge, ↓reduceIte]
      let x := c' / rho; have hx0 : 0 ≤ x := rat_div_nonneg (Rat.le_of_lt hc'Pos) hρ
      have hxb : x ≤ b := by
        dsimp only [x]; rw [rat_div_le_iff hρ, Rat.mul_comm]
        exact Rat.le_of_lt (Rat.not_le.mp hge)
      have hev := l0HalfConjExact_ge_eval (c := c) (rho := rho) (b := b) (x := x) hρ hx0 hxb
      have hid : ratSq c' / (2 * rho) = c' * x - (rho / 2) * ratSq x := by
        dsimp only [x]; unfold ratSq; have hne := Rat.ne_of_gt hρ
        have h1 : c' * (c' / rho) = c' * c' / rho := by rw [Rat.div_def, Rat.div_def, Rat.mul_assoc]
        have h2 : (rho / 2) * ((c' / rho) * (c' / rho)) = (1 / 2) * (c' * c' / rho) := by
          rw [Rat.div_def, Rat.div_def, Rat.div_def, Rat.div_def, Rat.one_mul]
          calc rho * 2⁻¹ * (c' * rho⁻¹ * (c' * rho⁻¹))
              = (rho * rho⁻¹) * (2⁻¹ * (c' * c' * rho⁻¹)) := by ac_rfl
            _ = 2⁻¹ * (c' * c' * rho⁻¹) := by rw [Rat.mul_inv_cancel rho hne, Rat.one_mul]
        rw [h1, h2, r_sub_half, Rat.div_def, Rat.div_def, Rat.div_def, Rat.one_mul, Rat.inv_mul_rev]
        ac_rfl
      have hm1 := r_mr hle hx0; rw [Rat.add_mul] at hm1
      have hm2 := r_mr hxb hδ; rw [Rat.mul_comm x δ] at hm2
      rw [hid]; have h1 := r_sub_le hm1 (Rat.le_refl (a := (rho / 2) * ratSq x))
      rw [show c * x + δ * x - (rho / 2) * ratSq x = (c * x - (rho / 2) * ratSq x) + δ * x by
        rw [Rat.sub_eq_add_neg, Rat.sub_eq_add_neg]; ac_rfl] at h1
      exact r_tr h1 (r_add_le hev (Rat.mul_comm b δ ▸ hm2))

private theorem l0HalfConjExact_pos_branch {v lp rho hi : Rat}
    (hρ : 0 < rho) (hp : lp < v) :
    l0HalfConjExact (v - lp) rho hi =
      let x := if hi < (v - lp) / rho then hi else (v - lp) / rho
      v * x - (lp * x + (rho / 2) * ratSq x) := by
  have hvp : 0 < v - lp := (Rat.lt_iff_sub_pos lp v).mp hp
  have hxPos : 0 < (v - lp) / rho := rat_div_pos hvp hρ; have hρNe := Rat.ne_of_gt hρ
  unfold l0HalfConjExact
  by_cases hhiZ : hi = 0
  · simp only [hhiZ, or_true, ↓reduceIte, hxPos]
    unfold ratSq
    rw [Rat.mul_zero, Rat.mul_zero, Rat.mul_zero, Rat.mul_zero, Rat.add_zero, Rat.sub_self]
  · have hnot0 : ¬(v - lp ≤ 0 ∨ hi = 0) := fun h => h.elim (Rat.not_le.mpr hvp) hhiZ
    simp only [hnot0, ↓reduceIte]
    by_cases hge : rho * hi ≤ v - lp
    · simp only [hge, ↓reduceIte]
      have hle : hi ≤ (v - lp) / rho := by rw [rat_le_div_iff hρ, Rat.mul_comm]; exact hge
      have hEq : (if hi < (v - lp) / rho then hi else (v - lp) / rho) = hi := by
        by_cases hlt : hi < (v - lp) / rho
        · rw [ite_eq_left hlt]
        · rw [ite_eq_right hlt]; exact Rat.le_antisymm (Rat.not_lt.mp hlt) hle
      rw [hEq, r_sub_mul, r_sub_add_eq]
    · simp only [hge, ↓reduceIte]
      have hlt : ¬(hi < (v - lp) / rho) := by
        rw [Rat.lt_div_iff hρ, Rat.mul_comm]; exact fun h => hge (Rat.le_of_lt h)
      rw [ite_eq_right hlt]; unfold ratSq
      have h1 : v * ((v - lp) / rho) - (lp * ((v - lp) / rho) +
          rho / 2 * (((v - lp) / rho) * ((v - lp) / rho))) =
          (v - lp) * ((v - lp) / rho) - (rho / 2) * (((v - lp) / rho) * ((v - lp) / rho)) := by
        rw [r_sub_mul, r_sub_add_eq]
      rw [h1]
      have h2 : (v - lp) * ((v - lp) / rho) = (v - lp) * (v - lp) / rho := by
        rw [Rat.div_def, Rat.div_def, Rat.mul_assoc]
      have h3 : (rho / 2) * (((v - lp) / rho) * ((v - lp) / rho)) =
          (1 / 2) * ((v - lp) * (v - lp) / rho) := by
        rw [Rat.div_def, Rat.div_def, Rat.div_def, Rat.div_def, Rat.one_mul]
        calc rho * 2⁻¹ * ((v - lp) * rho⁻¹ * ((v - lp) * rho⁻¹))
            = (rho * rho⁻¹) * (2⁻¹ * ((v - lp) * (v - lp) * rho⁻¹)) := by ac_rfl
          _ = 2⁻¹ * ((v - lp) * (v - lp) * rho⁻¹) := by
                rw [Rat.mul_inv_cancel rho hρNe, Rat.one_mul]
      rw [h2, h3, r_sub_half, Rat.div_def, Rat.div_def, Rat.div_def, Rat.one_mul, Rat.inv_mul_rev]
      ac_rfl

private theorem ratPosPart_of_nonneg {x : Rat} (h : 0 ≤ x) : ratPosPart x = x := by
  unfold ratPosPart; exact ite_eq_left h

private theorem ratPosPart_of_nonpos {x : Rat} (h : x ≤ 0) : ratPosPart x = 0 := by
  unfold ratPosPart; by_cases h0 : 0 ≤ x
  · rw [ite_eq_left h0]; exact Rat.le_antisymm h h0
  · exact ite_eq_right h0

private theorem ratNegPart_of_nonneg {x : Rat} (h : 0 ≤ x) : ratNegPart x = 0 := by
  unfold ratNegPart; by_cases h0 : x ≤ 0
  · rw [ite_eq_left h0, Rat.le_antisymm h0 h]; rfl
  · exact ite_eq_right h0

private theorem ratNegPart_of_nonpos {x : Rat} (h : x ≤ 0) : ratNegPart x = -x := by
  unfold ratNegPart; exact ite_eq_left h

theorem l0HalfConjExact_max_eq_conjCoord {n p : Nat} (B : BwenProblem n p) (j : Fin p) (v : Rat)
    (hρ : 0 < B.rho j) (hlo0 : B.lo j ≤ 0) (hhi0 : 0 ≤ B.hi j)
    (hlp : 0 ≤ B.lamPos j) (hln : 0 ≤ B.lamNeg j) :
    max (l0HalfConjExact (v - B.lamPos j) (B.rho j) (B.hi j))
        (l0HalfConjExact (-v - B.lamNeg j) (B.rho j) (-B.lo j)) =
      B.conjCoord j v := by
  have hmaxDef : ∀ a b : Rat, max a b = if a ≤ b then b else a := fun _ _ => rfl
  have hnlo0 : 0 ≤ -B.lo j := by
    have := Rat.neg_le_neg hlo0; rwa [show -(0 : Rat) = 0 from rfl] at this
  unfold BwenProblem.conjCoord; simp only [hρ, ↓reduceIte]
  unfold ratSoftAsym ratClamp BwenProblem.penCoord
  by_cases hp : B.lamPos j < v
  · have hcn : -v - B.lamNeg j ≤ 0 := by
      have hv0 : 0 ≤ v := Rat.le_of_lt (rat_lt_of_le_of_lt hlp hp)
      have hnv : -v ≤ 0 := by
        have := Rat.neg_le_neg hv0; rwa [show -(0 : Rat) = 0 from rfl] at this
      exact r_tr (r_sub_le_self hln) hnv
    have hn0 : l0HalfConjExact (-v - B.lamNeg j) (B.rho j) (-B.lo j) = 0 := by
      unfold l0HalfConjExact; simp [hcn]
    have hpNN := l0HalfConjExact_nonneg (c := v - B.lamPos j) hρ hhi0
    rw [hn0, hmaxDef, show (if l0HalfConjExact (v - B.lamPos j) (B.rho j) (B.hi j) ≤ 0 then 0
      else l0HalfConjExact (v - B.lamPos j) (B.rho j) (B.hi j)) =
      l0HalfConjExact (v - B.lamPos j) (B.rho j) (B.hi j) by
      by_cases h : l0HalfConjExact (v - B.lamPos j) (B.rho j) (B.hi j) ≤ 0
      · rw [ite_eq_left h]; exact (Rat.le_antisymm h hpNN).symm
      · exact ite_eq_right h]
    simp only [hp, ↓reduceIte]
    have hxPos : 0 < (v - B.lamPos j) / B.rho j := rat_div_pos ((Rat.lt_iff_sub_pos _ _).mp hp) hρ
    have hnotLo : ¬((v - B.lamPos j) / B.rho j < B.lo j) :=
      Rat.not_lt.mpr (r_tr hlo0 (Rat.le_of_lt hxPos))
    simp only [hnotLo, ↓reduceIte]
    let x := if B.hi j < (v - B.lamPos j) / B.rho j then B.hi j else (v - B.lamPos j) / B.rho j
    have hxNN : 0 ≤ x := by dsimp only [x]; split; exact hhi0; exact Rat.le_of_lt hxPos
    rw [l0HalfConjExact_pos_branch hρ hp]
    change v * x - (B.lamPos j * x + (B.rho j / 2) * ratSq x) =
      v * x - (B.lamPos j * ratPosPart x + B.lamNeg j * ratNegPart x + B.rho j / 2 * ratSq x)
    rw [ratPosPart_of_nonneg hxNN, ratNegPart_of_nonneg hxNN, Rat.mul_zero, Rat.add_zero]
  · by_cases hn : v < -B.lamNeg j
    · have hcp : v - B.lamPos j ≤ 0 := by
        have hv0 : v ≤ 0 := Rat.le_of_lt (rat_lt_of_lt_of_le hn (by
          have := Rat.neg_le_neg hln; rwa [show -(0 : Rat) = 0 from rfl] at this))
        exact r_tr (r_sub_le_self hlp) hv0
      have hp0 : l0HalfConjExact (v - B.lamPos j) (B.rho j) (B.hi j) = 0 := by
        unfold l0HalfConjExact; simp [hcp]
      have hnNN := l0HalfConjExact_nonneg (c := -v - B.lamNeg j) hρ hnlo0
      rw [hp0, hmaxDef, ite_eq_left hnNN]; simp only [hp, hn, ↓reduceIte]
      have hnv : B.lamNeg j < -v := Rat.lt_neg_iff.mp hn
      have hnegDiv : (v + B.lamNeg j) / B.rho j = -((-v - B.lamNeg j) / B.rho j) := by
        rw [Rat.div_def, Rat.div_def, ← Rat.neg_mul, Rat.neg_sub, Rat.sub_eq_add_neg,
          Rat.neg_neg, Rat.add_comm]
      have hxNeg : (v + B.lamNeg j) / B.rho j < 0 := by
        rw [hnegDiv]; have := Rat.neg_lt_neg (rat_div_pos ((Rat.lt_iff_sub_pos _ _).mp hnv) hρ)
        rwa [show -(0 : Rat) = 0 from rfl] at this
      have hnotHi : ¬(B.hi j < (v + B.lamNeg j) / B.rho j) :=
        Rat.not_lt.mpr (r_tr (Rat.le_of_lt hxNeg) hhi0)
      have hcondEq : ((v + B.lamNeg j) / B.rho j < B.lo j) ↔
          (-B.lo j < (-v - B.lamNeg j) / B.rho j) := by rw [hnegDiv, Rat.neg_lt_iff]
      let y := if -B.lo j < (-v - B.lamNeg j) / B.rho j then -B.lo j
        else (-v - B.lamNeg j) / B.rho j
      have hyNN : 0 ≤ y := by
        dsimp only [y]; split; exact hnlo0
        exact Rat.le_of_lt (rat_div_pos ((Rat.lt_iff_sub_pos _ _).mp hnv) hρ)
      have hclampEq : (if (v + B.lamNeg j) / B.rho j < B.lo j then B.lo j
          else if B.hi j < (v + B.lamNeg j) / B.rho j then B.hi j
          else (v + B.lamNeg j) / B.rho j) = -y := by
        simp only [hnotHi, ↓reduceIte]
        by_cases hlt : (v + B.lamNeg j) / B.rho j < B.lo j
        · rw [ite_eq_left hlt]; dsimp only [y]; rw [ite_eq_left (hcondEq.mp hlt), Rat.neg_neg]
        · rw [ite_eq_right hlt]; dsimp only [y]
          rw [ite_eq_right (fun h => hlt (hcondEq.mpr h)), hnegDiv]
      rw [hclampEq, l0HalfConjExact_pos_branch hρ hnv]
      have hnyNP : -y ≤ 0 := by
        have := Rat.neg_le_neg hyNN; rwa [show -(0 : Rat) = 0 from rfl] at this
      rw [ratPosPart_of_nonpos hnyNP, ratNegPart_of_nonpos hnyNP, Rat.neg_neg,
        Rat.mul_zero, Rat.zero_add,
        show ratSq (-y) = ratSq y by unfold ratSq; rw [Rat.neg_mul, Rat.mul_neg, Rat.neg_neg]]
      change -v * y - (B.lamNeg j * y + B.rho j / 2 * ratSq y) = _; rw [Rat.neg_mul, ← Rat.mul_neg]
    · have hcp : v - B.lamPos j ≤ 0 := by
        rw [Rat.sub_right_le_iff_le_add, Rat.zero_add]; exact Rat.not_lt.mp hp
      have hcn : -v - B.lamNeg j ≤ 0 := by
        rw [Rat.sub_right_le_iff_le_add, Rat.zero_add, Rat.neg_le_iff]; exact Rat.not_lt.mp hn
      have hp0 : l0HalfConjExact (v - B.lamPos j) (B.rho j) (B.hi j) = 0 := by
        unfold l0HalfConjExact; simp [hcp]
      have hn0 : l0HalfConjExact (-v - B.lamNeg j) (B.rho j) (-B.lo j) = 0 := by
        unfold l0HalfConjExact; simp [hcn]
      rw [hp0, hn0, hmaxDef, ite_eq_left Rat.le_refl]; simp only [hp, hn, ↓reduceIte]
      have hz : (0 : Rat) / B.rho j = 0 := by rw [Rat.div_def, Rat.zero_mul]
      rw [hz, ite_eq_right (Rat.not_lt.mpr hlo0), ite_eq_right (Rat.not_lt.mpr hhi0),
        ratPosPart_of_nonneg Rat.le_refl, ratNegPart_of_nonneg Rat.le_refl]
      unfold ratSq
      rw [Rat.mul_zero, Rat.mul_zero, Rat.mul_zero, Rat.mul_zero, Rat.mul_zero,
        Rat.add_zero, Rat.add_zero, Rat.sub_self]

/-! ## 2. Signed Downward & Upward Accumulation Steps (`yt_lo`, `tt_hi`) -/

private theorem ldm_signed_prep {M : Rat} {k K : Nat}
    (hkLt : k < K) (hK : K ≤ bwenMaxDim) (hM0 : 0 ≤ M) (hM : M ≤ pow2Z 900) :
    (k : Rat) * (20 * u64 * M + 20 * eta64) + (4 * u64 * M + 4 * eta64) ≤
      (1 / 2) * M + pow2Z (-1049) ∧
    (3 / 2) * M + pow2Z (-1049) ≤ pow2Z 901 ∧
    4 * u64 * ((3 / 2) * M + pow2Z (-1049)) ≤ 6 * u64 * M + eta64 := by
  have hkM : k ≤ bwenMaxDim := Nat.le_trans (Nat.le_of_lt hkLt) hK
  have hErr : (k : Rat) * (20 * u64 * M + 20 * eta64) + (4 * u64 * M + 4 * eta64) ≤
      (1 / 2) * M + pow2Z (-1049) := by
    rw [Rat.mul_add, ← Rat.mul_assoc (k : Rat) (20 * u64)]; have ha := r_mr (n_mul_20u_le hkM) hM0
    have hb := r_mr p2_4u_le_quarter hM0
    have hc := p2_s (n_mul_20e_le hkM) p2_4e_le (-1049) rfl; have h1 := r_add_le (r_add_le ha hb) hc
    have hq2 : (1 / 4) * M + (1 / 4) * M = (1 / 2) * M := by
      rw [← Rat.add_mul, r_frac_add_frac 1 1 4 2 rfl, show (2 : Rat) / 4 = 1 / 2 by
          rw [Rat.div_def, Rat.div_def, Rat.one_mul, ← show (2 : Rat) * 2 = 4 by
              change ((2 : Nat) : Rat) * ((2 : Nat) : Rat) = ((4 : Nat) : Rat)
              rw [← Rat.natCast_mul],
            Rat.inv_mul_rev, ← Rat.mul_assoc, Rat.mul_inv_cancel 2 (by decide), Rat.one_mul]]
    rw [hq2] at h1; refine r_tr ?_ h1
    rw [show (k : Rat) * (20 * u64) * M + (k : Rat) * (20 * eta64) + (4 * u64 * M + 4 * eta64) =
      ((k : Rat) * (20 * u64) * M + 4 * u64 * M) + ((k : Rat) * (20 * eta64) + 4 * eta64) by
      ac_rfl]
    exact Rat.le_refl
  have h901 : (3 / 2) * M + pow2Z (-1049) ≤ pow2Z 901 :=
    p2_add_3half_half (r_ml hM (r_frac_nn 3 2)) (p2_half_of_le Rat.le_refl (b := 900) rfl) rfl
  have h4uSum : 4 * u64 * ((3 / 2) * M + pow2Z (-1049)) ≤ 6 * u64 * M + eta64 := by
    rw [Rat.mul_add]
    have h1 : 4 * u64 * ((3 / 2) * M) = 6 * u64 * M := by
      rw [show 4 * u64 * ((3 / 2) * M) = (4 * (3 / 2)) * (u64 * M) by ac_rfl,
        r_nat_mul_frac 4 3 2 6 rfl, Rat.mul_assoc]
    have h2 : 4 * u64 * pow2Z (-1049) ≤ eta64 := by
      rw [four_u64_eq, ← pow2Z_add]; unfold eta64; exact pow2Z_le_of_le (by decide)
    rw [h1]; exact r_al h2
  exact ⟨hErr, h901, h4uSum⟩

private theorem ldm_err_bump {M : Rat} (hM0 : 0 ≤ M) :
    (4 * u64 * M + 4 * eta64) + (6 * u64 * M + eta64 + 4 * eta64) ≤ 20 * u64 * M + 20 * eta64 := by
  have h10 : 4 * u64 * M + 6 * u64 * M = 10 * u64 * M := by
    rw [← Rat.add_mul, ← Rat.add_mul, r_nat_add 4 6 10 rfl]
  have h9 : 4 * eta64 + eta64 + 4 * eta64 = 9 * eta64 := by
    rw [show 4 * eta64 + eta64 + 4 * eta64 = (4 + 1 + 4) * eta64 by
      rw [Rat.add_mul, Rat.add_mul, Rat.one_mul], r_nat_add 4 1 5 rfl, r_nat_add 5 4 9 rfl]
  rw [show (4 * u64 * M + 4 * eta64) + (6 * u64 * M + eta64 + 4 * eta64) =
    (4 * u64 * M + 6 * u64 * M) + (4 * eta64 + eta64 + 4 * eta64) by ac_rfl, h10, h9]
  exact r_add_le (r_mr (r_mr (by decide) r_u64_nn) hM0) (r_mr (by decide) r_eta_nn)

theorem iv_signed_dn_step {sLo a b pVal rLo : BitVec 64}
    {exactOld M : Rat} {k K : Nat}
    (hsLoF : f64IsFinite sLo = true) (haF : f64IsFinite a = true) (hbF : f64IsFinite b = true)
    (hpRel : floatResultRel .d (UnpackedFloat.mul .binary64 (unpackFloat .d a) (unpackFloat .d b))
      pVal)
    (hrLoRel : floatResultRel .d (UnpackedFloat.add .binary64 (unpackFloat .d sLo)
      (unpackFloat .d (ivNextDn pVal))) rLo)
    (hkLt : k < K) (hK : K ≤ bwenMaxDim) (hM0 : 0 ≤ M) (hM : M ≤ pow2Z 900)
    (hProd : (f64ValRat a * f64ValRat b).abs ≤ M)
    (hNext : (exactOld + f64ValRat a * f64ValRat b).abs ≤ M)
    (hPrevLo : exactOld - (k : Rat) * (20 * u64 * M + 20 * eta64) ≤ f64ValRat sLo)
    (hPrevLoU : f64ValRat sLo ≤ exactOld) :
    let exactNew := exactOld + f64ValRat a * f64ValRat b
    f64IsFinite (ivNextDn pVal) = true ∧ f64IsFinite (ivNextDn rLo) = true ∧
    exactNew - ((k + 1 : Nat) : Rat) * (20 * u64 * M + 20 * eta64) ≤ f64ValRat (ivNextDn rLo) ∧
    f64ValRat (ivNextDn rLo) ≤ exactNew := by
  intro exactNew
  have ⟨hpDnF, hpDnU, hpDnL⟩ := ivNextDn_fmul_tight haF hbF hpRel
    (r_tr hProd (r_tr hM (pow2Z_le_of_le (by decide))))
  have h4uProd : 4 * u64 * (f64ValRat a * f64ValRat b).abs ≤ 4 * u64 * M := r_ml hProd (r_cu_nn 4)
  have ⟨hErrBound, hSum901, h4uSum⟩ := ldm_signed_prep hkLt hK hM0 hM
  have hSumLoU : f64ValRat sLo + f64ValRat (ivNextDn pVal) ≤ exactNew := r_add_le hPrevLoU hpDnU
  have hSumLoL : exactNew - ((k : Rat) * (20 * u64 * M + 20 * eta64) + (4 * u64 * M + 4 * eta64)) ≤
      f64ValRat sLo + f64ValRat (ivNextDn pVal) := by
    have h1 := r_add_le hPrevLo (r_tr (r_sub_le Rat.le_refl (r_ar h4uProd)) hpDnL)
    rwa [show exactOld - (k : Rat) * (20 * u64 * M + 20 * eta64) +
      (f64ValRat a * f64ValRat b - (4 * u64 * M + 4 * eta64)) =
      exactNew - ((k : Rat) * (20 * u64 * M + 20 * eta64) + (4 * u64 * M + 4 * eta64)) by
      dsimp only [exactNew]; simp only [Rat.sub_eq_add_neg, Rat.neg_add]; ac_rfl] at h1
  have h3halfEq : M + ((1 / 2) * M + pow2Z (-1049)) = (3 / 2) * M + pow2Z (-1049) := by
    rw [← Rat.add_assoc, r_add_half]
  have hErrNN : 0 ≤ (1 / 2) * M + pow2Z (-1049) :=
    r_an (r_mn (r_frac_nn 1 2) hM0) (Rat.le_of_lt (pow2Z_pos _))
  have hsLoSumAbs : (f64ValRat sLo + f64ValRat (ivNextDn pVal)).abs ≤
      (3 / 2) * M + pow2Z (-1049) := h3halfEq ▸ r_abs_of_band hNext
      (r_tr (r_sub_le Rat.le_refl hErrBound) hSumLoL)
      (r_tr hSumLoU (r_le_add_r hErrNN))
  have ⟨hrLoF, hrLoU, hrLoL⟩ := ivNextDn_fadd_tight hsLoF hpDnF hrLoRel
    (r_tr hsLoSumAbs (r_tr hSum901 (pow2Z_le_of_le (by decide))))
  have h4uLo := r_tr (r_ml hsLoSumAbs (r_cu_nn 4)) h4uSum
  refine ⟨hpDnF, hrLoF, ?_, r_tr hrLoU hSumLoU⟩
  have hfin := r_tr (r_sub_le hSumLoL (r_ar h4uLo)) hrLoL
  rw [r_sub_add_eq, Rat.add_assoc] at hfin; refine r_tr ?_ hfin
  rw [Rat.natCast_add, show ((1 : Nat) : Rat) = 1 from rfl, Rat.add_mul, Rat.one_mul]
  exact r_sub_le Rat.le_refl (r_al (ldm_err_bump hM0))

theorem iv_signed_up_step {sHi a b pVal rHi : BitVec 64}
    {exactOld M : Rat} {k K : Nat}
    (hsHiF : f64IsFinite sHi = true) (haF : f64IsFinite a = true) (hbF : f64IsFinite b = true)
    (hpRel : floatResultRel .d (UnpackedFloat.mul .binary64 (unpackFloat .d a) (unpackFloat .d b))
      pVal)
    (hrHiRel : floatResultRel .d (UnpackedFloat.add .binary64 (unpackFloat .d sHi)
      (unpackFloat .d (ivNextUp pVal))) rHi)
    (hkLt : k < K) (hK : K ≤ bwenMaxDim) (hM0 : 0 ≤ M) (hM : M ≤ pow2Z 900)
    (hProd : (f64ValRat a * f64ValRat b).abs ≤ M)
    (hNext : (exactOld + f64ValRat a * f64ValRat b).abs ≤ M)
    (hPrevHiL : exactOld ≤ f64ValRat sHi)
    (hPrevHi : f64ValRat sHi ≤ exactOld + (k : Rat) * (20 * u64 * M + 20 * eta64)) :
    let exactNew := exactOld + f64ValRat a * f64ValRat b
    f64IsFinite (ivNextUp pVal) = true ∧ f64IsFinite (ivNextUp rHi) = true ∧
    exactNew ≤ f64ValRat (ivNextUp rHi) ∧
    f64ValRat (ivNextUp rHi) ≤ exactNew + ((k + 1 : Nat) : Rat) * (20 * u64 * M + 20 * eta64) := by
  intro exactNew
  have ⟨hpUpF, hpUpL, hpUpU⟩ := ivNextUp_fmul_tight haF hbF hpRel
    (r_tr hProd (r_tr hM (pow2Z_le_of_le (by decide))))
  have h4uProd : 4 * u64 * (f64ValRat a * f64ValRat b).abs ≤ 4 * u64 * M := r_ml hProd (r_cu_nn 4)
  have ⟨hErrBound, hSum901, h4uSum⟩ := ldm_signed_prep hkLt hK hM0 hM
  have hSumHiL : exactNew ≤ f64ValRat sHi + f64ValRat (ivNextUp pVal) := r_add_le hPrevHiL hpUpL
  have hSumHiU : f64ValRat sHi + f64ValRat (ivNextUp pVal) ≤
      exactNew + ((k : Rat) * (20 * u64 * M + 20 * eta64) + (4 * u64 * M + 4 * eta64)) := by
    have h1 := r_add_le hPrevHi (r_tr hpUpU (r_ar (r_al h4uProd)))
    rwa [show exactOld + (k : Rat) * (20 * u64 * M + 20 * eta64) +
      (f64ValRat a * f64ValRat b + 4 * u64 * M + 4 * eta64) =
      exactNew + ((k : Rat) * (20 * u64 * M + 20 * eta64) + (4 * u64 * M + 4 * eta64)) by
      dsimp only [exactNew]; ac_rfl] at h1
  have h3halfEq : M + ((1 / 2) * M + pow2Z (-1049)) = (3 / 2) * M + pow2Z (-1049) := by
    rw [← Rat.add_assoc, r_add_half]
  have hErrNN : 0 ≤ (1 / 2) * M + pow2Z (-1049) :=
    r_an (r_mn (r_frac_nn 1 2) hM0) (Rat.le_of_lt (pow2Z_pos _))
  have hsHiSumAbs : (f64ValRat sHi + f64ValRat (ivNextUp pVal)).abs ≤
      (3 / 2) * M + pow2Z (-1049) := h3halfEq ▸ r_abs_of_band hNext
      (r_tr (r_sub_le_self hErrNN) hSumHiL)
      (r_tr hSumHiU (r_al hErrBound))
  have ⟨hrHiF, hrHiL, hrHiU⟩ := ivNextUp_fadd_tight hsHiF hpUpF hrHiRel
    (r_tr hsHiSumAbs (r_tr hSum901 (pow2Z_le_of_le (by decide))))
  have h4uHi := r_tr (r_ml hsHiSumAbs (r_cu_nn 4)) h4uSum
  refine ⟨hpUpF, hrHiF, r_tr hSumHiL hrHiL, ?_⟩
  have hfin := r_tr hrHiU (by
    rw [Rat.add_assoc]; exact r_add_le hSumHiU (r_ar h4uHi))
  rw [Rat.natCast_add, show ((1 : Nat) : Rat) = 1 from rfl, Rat.add_mul, Rat.one_mul]
  rw [Rat.add_assoc exactNew, Rat.add_assoc ((k : Rat) * _)] at hfin
  exact r_tr hfin (r_al (r_al (ldm_err_bump hM0)))

/-! ## 3. Shared Power-of-Two & Nonnegativity Helpers for Dual Bounds -/

private theorem rangeSum_const_eq {p : Nat} (k : Nat) (hk : k ≤ p) (c : Rat) :
    rangeSum 0 k (fun _ : Fin p => c) = (k : Rat) * c := by
  induction k with
  | zero =>
    unfold rangeSum
    rw [finSum_congr (g := fun _ => (0 : Rat)) (fun _ => by simp), finSum_zero,
      show ((0 : Nat) : Rat) = 0 from rfl, Rat.zero_mul]
  | succ m ih =>
    have hm : m < p := hk
    rw [rangeSum_step (Nat.zero_le _) hm (fun _ => c), ih (Nat.le_of_lt hm),
      Rat.natCast_add, show ((1 : Nat) : Rat) = 1 from rfl, Rat.add_mul, Rat.one_mul]

private theorem l0_dual_mcj_envelopes {n p : Nat} {B : BwenProblem n p}
    (R : BwenBoxRegime B) (hpL0 : p ≤ l0VsolvMaxP)
    (hρPos : 0 < R.ρMin) (hρ200 : pow2Z (-200) ≤ R.ρMin) :
    let M_v := (n : Rat) * R.M_X * l0LeafMrHat R
    let M_cj1 := (M_v + l0LeafDualDotErr R + R.M_lam) * R.M_β +
      ratSq (R.M_ρ * R.M_β + 4 * u64 * R.M_ρ * R.M_β + 4 * eta64) / R.ρMin +
      l0LeafHalfConjErr R
    0 ≤ l0LeafDualDotErr R ∧
    0 ≤ l0LeafHalfConjErr R ∧
    0 ≤ M_cj1 ∧
    M_v ≤ pow2Z 634 ∧
    M_v + l0LeafDualDotErr R + R.M_lam ≤ pow2Z 636 ∧
    l0LeafHalfConjErr R ≤ pow2Z 962 ∧
    M_cj1 ≤ pow2Z 1003 := by
  intro M_v M_cj1; have hBds := l0_regime_pow2_bounds R hpL0
  have hmrhNN := l0LeafMrHat_nonneg R; have hmrh414 : l0LeafMrHat R ≤ pow2Z 414 := hBds.2.2.2.1
  have hnLe20 : (n : Rat) ≤ pow2Z 20 := maxDim_le_pow2Z20 R.hDims.2.1
  have hMvNN : 0 ≤ M_v := r_mn (r_mn r_nn R.hMX) hmrhNN
  have hMv634 : M_v ≤ pow2Z 634 := p2_m (r_mn r_nn R.hMX) hmrhNN
      (p2_m r_nn R.hMX hnLe20 R.hNoOverflow.1 220 rfl)
      hmrh414 634 rfl
  have hδvNN : 0 ≤ l0LeafDualDotErr R := r_mn r_nn (r_an (r_mn (r_cu_nn 20) hMvNN) (r_ce_nn 20))
  have hMvSumNN : 0 ≤ M_v + l0LeafDualDotErr R + R.M_lam := r_an (r_an hMvNN hδvNN) R.hMlam
  have hMvSum636 : M_v + l0LeafDualDotErr R + R.M_lam ≤ pow2Z 636 :=
    p2_s (r_add_err_pow2 R.hDims.2.1 hMvNN hMv634 (b := 635) rfl rfl) R.hNoOverflow.2.2.2.1 636 rfl
  let δbar := l0LeafDualDotErr R + 4 * u64 * (M_v + l0LeafDualDotErr R + R.M_lam) + 4 * eta64
  have hdbNN : 0 ≤ δbar := r_an (r_an hδvNN (r_mn (r_cu_nn 4) hMvSumNN)) (r_ce_nn 4)
  let M_bar := M_v + l0LeafDualDotErr R + R.M_lam + δbar
  have hMbNN : 0 ≤ M_bar := r_an hMvSumNN hdbNN; let M_rb := R.M_ρ * R.M_β
  have hMrbNN : 0 ≤ M_rb := r_mn R.hMρ R.hMβ
  have hMrb400 : M_rb ≤ pow2Z 400 :=
    p2_m R.hMρ R.hMβ R.hNoOverflow.2.2.2.2.1 R.hNoOverflow.2.2.1 400 rfl
  have hTopNN : 0 ≤ M_rb + 4 * u64 * M_rb + 4 * eta64 :=
    r_an (r_an hMrbNN (r_mn (r_cu_nn 4) hMrbNN)) (r_ce_nn 4)
  have hTop401 : M_rb + 4 * u64 * M_rb + 4 * eta64 ≤ pow2Z 401 := by
    have h1 : M_rb + 4 * u64 * M_rb ≤ (3 / 2) * pow2Z 400 := by
      have hm := Rat.add_le_add_left (c := M_rb).mpr (r_mr p2_4u_le_half hMrbNN)
      rw [r_add_half] at hm; exact r_tr hm (r_ml hMrb400 (r_frac_nn 3 2))
    exact p2_add_3half_half h1 (p2_half_of_le p2_4e_le (b := 400) rfl) rfl
  have hT2 : ratSq (M_rb + 4 * u64 * M_rb + 4 * eta64) / R.ρMin ≤ pow2Z 1002 := by
    rw [rat_div_le_iff hρPos]; have hsq := p2_m hTopNN hTopNN hTop401 hTop401 802 rfl
    have hmul := rat_mul_le_mul (Rat.le_of_lt (pow2Z_pos 1002)) (Rat.le_of_lt (pow2Z_pos (-200)))
      Rat.le_refl hρ200
    rw [← pow2Z_add] at hmul; exact r_tr hsq hmul
  have hT1 : (M_v + l0LeafDualDotErr R + R.M_lam) * R.M_β ≤ pow2Z 836 :=
    p2_m hMvSumNN R.hMβ hMvSum636 R.hNoOverflow.2.2.1 836 rfl
  have hlinNN : 0 ≤ M_bar * R.M_β + (1 / 2) * R.M_ρ * ratSq R.M_β := r_an (r_mn hMbNN R.hMβ)
      (r_mn (r_mn (r_frac_nn 1 2) R.hMρ) (ratSq_nonneg R.M_β))
  have hhcNN : 0 ≤ l0LeafHalfConjErr R := by
    unfold l0LeafHalfConjErr
    have hbdy := rat_div_nonneg (ratSq_nonneg (4 * u64 * M_rb + 4 * eta64))
      (rat_mul_pos (by decide : (0 : Rat) < 2) hρPos)
    have hend := r_an (r_mn (r_cu_nn 32) hlinNN) (r_mn (r_an (by decide : (0 : Rat) ≤ 32)
        (r_mn (by decide : (0 : Rat) ≤ 4) R.hMρ)) r_eta_nn)
    have hint := r_an (r_mn (r_cu_nn 32)
        (rat_div_nonneg (ratSq_nonneg (M_rb + 4 * u64 * M_rb + 4 * eta64)) hρPos))
      (r_mn (r_an (by decide : (0 : Rat) ≤ 32)
        (rat_div_nonneg (by decide : (0 : Rat) ≤ 4) hρPos)) r_eta_nn)
    exact r_an (r_an (r_an (r_mn R.hMβ hdbNN) hbdy) hend) hint
  have hhc962 : l0LeafHalfConjErr R ≤ pow2Z 962 := by
    have hδv636 : l0LeafDualDotErr R ≤ pow2Z 636 :=
      r_tr (r_tr (r_le_add_l hMvNN) (r_le_add_r R.hMlam)) hMvSum636
    have hδbar638 : δbar ≤ pow2Z 638 := p2_s
        (p2_s hδv636 (r_tr (r_mul_le_of_le_one p2_4u_le_one hMvSumNN) hMvSum636) 637 rfl)
        p2_4e_le 638 rfl
    have hLip838 : R.M_β * δbar ≤ pow2Z 838 :=
      p2_m R.hMβ hdbNN R.hNoOverflow.2.2.1 hδbar638 838 rfl
    have hBdy902 : ratSq (4 * u64 * M_rb + 4 * eta64) / (2 * R.ρMin) ≤ pow2Z 902 := by
      rw [rat_div_le_iff (rat_mul_pos (by decide) hρPos)]
      have h1 := p2_m (r_cu_nn 4) hMrbNN p2_4u_le hMrb400 349 rfl
      have ha := p2_s h1 p2_4e_le 351 rfl; have hnn := r_an (r_mn (r_cu_nn 4) hMrbNN) (r_ce_nn 4)
      have hsq := p2_m hnn hnn ha ha 702 rfl
      have h2ρ : pow2Z (-200) ≤ 2 * R.ρMin := by
        rw [r_two_mul]; exact r_tr hρ200 (r_le_add_r (Rat.le_of_lt hρPos))
      have hmul := rat_mul_le_mul (Rat.le_of_lt (pow2Z_pos 902)) (Rat.le_of_lt (pow2Z_pos (-200)))
        Rat.le_refl h2ρ
      rw [← pow2Z_add] at hmul; exact r_tr hsq hmul
    have hEnd840 : 32 * u64 * (M_bar * R.M_β + (1 / 2) * R.M_ρ * ratSq R.M_β) +
        (32 + 4 * R.M_ρ) * eta64 ≤ pow2Z 840 := by
      have hMb639 : M_bar ≤ pow2Z 639 := p2_s hMvSum636 hδbar638 639 rfl
      have h1 := p2_m hMbNN R.hMβ hMb639 R.hNoOverflow.2.2.1 839 rfl
      have h2a := p2_m R.hMβ R.hMβ R.hNoOverflow.2.2.1 R.hNoOverflow.2.2.1 400 rfl
      have h2b := p2_m R.hMρ (ratSq_nonneg _) R.hNoOverflow.2.2.2.2.1 h2a 600 rfl
      have h2 : (1 / 2) * R.M_ρ * ratSq R.M_β ≤ pow2Z 600 := by
        rw [Rat.mul_assoc]
        exact r_tr (r_mul_le_of_le_one (r_frac_le_nat 1 2 1 rfl) (r_mn R.hMρ (ratSq_nonneg _))) h2b
      have hlin840 := p2_s h1 h2 840 rfl
      have ha := p2_m (r_cu_nn 32) hlinNN p2_32u_le hlin840 792 rfl
      have h202 := p2_m (by decide : (0 : Rat) ≤ 4) R.hMρ (p2_nat_le 4 2 rfl)
        R.hNoOverflow.2.2.2.2.1 202 rfl
      have h203 := p2_s (p2_nat_le 32 5 rfl) h202 203 rfl
      have hb := p2_m (r_an (by decide) (r_mn (by decide) R.hMρ))
        r_eta_nn h203 eta64_le_pow2Z (-870) rfl
      exact r_tr (p2_s ha hb 793 rfl) (pow2Z_le_of_le (by decide))
    have hInt960 : 32 * u64 * (ratSq (M_rb + 4 * u64 * M_rb + 4 * eta64) / R.ρMin) +
        (32 + 4 / R.ρMin) * eta64 ≤ pow2Z 960 := by
      have ha := p2_m (r_cu_nn 32) (rat_div_nonneg (ratSq_nonneg _) hρPos) p2_32u_le hT2 954 rfl
      have h4r : 4 / R.ρMin ≤ pow2Z 202 := by
        rw [rat_div_le_iff hρPos]
        have hmul := rat_mul_le_mul (Rat.le_of_lt (pow2Z_pos 202)) (Rat.le_of_lt (pow2Z_pos (-200)))
          Rat.le_refl hρ200
        rw [← pow2Z_add, show (202 : Int) + -200 = 2 from rfl, pow2Z_2_eq] at hmul; exact hmul
      have h203 := p2_s (p2_nat_le 32 5 rfl) h4r 203 rfl
      have hb := p2_m (r_an (by decide) (rat_div_nonneg (by decide) hρPos))
        r_eta_nn h203 eta64_le_pow2Z (-870) rfl
      exact r_tr (p2_s ha hb 955 rfl) (pow2Z_le_of_le (by decide))
    have h12 := p2_s hLip838 hBdy902 903 rfl; have h34 := p2_s hEnd840 hInt960 961 rfl
    have htot := p2_s h12 h34 962 rfl; unfold l0LeafHalfConjErr; rwa [← Rat.add_assoc] at htot
  have hMcjNN : 0 ≤ M_cj1 := r_an (r_an (r_mn hMvSumNN R.hMβ)
      (rat_div_nonneg (ratSq_nonneg _) hρPos)) hhcNN
  have hMcj1003 : M_cj1 ≤ pow2Z 1003 := by
    have hT2' : ratSq (R.M_ρ * R.M_β + 4 * u64 * R.M_ρ * R.M_β + 4 * eta64) / R.ρMin ≤
        pow2Z 1002 := by
      dsimp only [M_rb] at hT2; rwa [← Rat.mul_assoc (4 * u64) R.M_ρ R.M_β] at hT2
    have h13 := p2_s hT1 hhc962 963 rfl; have htot := p2_s hT2' h13 1003 rfl; dsimp only [M_cj1]
    rwa [show ratSq (R.M_ρ * R.M_β + 4 * u64 * R.M_ρ * R.M_β + 4 * eta64) / R.ρMin +
      ((M_v + l0LeafDualDotErr R + R.M_lam) * R.M_β + l0LeafHalfConjErr R) =
      (M_v + l0LeafDualDotErr R + R.M_lam) * R.M_β +
      ratSq (R.M_ρ * R.M_β + 4 * u64 * R.M_ρ * R.M_β + 4 * eta64) / R.ρMin +
      l0LeafHalfConjErr R by ac_rfl] at htot
  exact ⟨hδvNN, hhcNN, hMcjNN, hMv634, hMvSum636, hhc962, hMcj1003⟩

private theorem bwen_conjCoord_le_mcj1 {P : UnifiedProb} {lam0 : RVec P.p}
    {loVal hiVal : RVec P.p}
    {hlo : ∀ j, P.lo j = some (loVal j)} {hhi : ∀ j, P.hi j = some (hiVal j)}
    {hcurv : ∀ j : Fin P.p, 0 < finSum (fun i => ratSq (P.X i j)) + P.rho j}
    {R : BwenBoxRegime (P.toBwenProblem loVal hiVal hlo hhi hcurv)} {M_lam0 : Rat}
    (hL0 : L0ValidProb P lam0)
    (hReg : L0CompleteRegime P lam0 loVal hiVal hlo hhi hcurv R M_lam0)
    {θ : RVec P.n} (hθ : ∀ i : Fin P.n, (θ i).abs ≤ l0LeafMrHat R) (q : Fin P.p) :
    let B := P.toBwenProblem loVal hiVal hlo hhi hcurv
    let M_v := (P.n : Rat) * R.M_X * l0LeafMrHat R
    let M_cj1 := (M_v + l0LeafDualDotErr R + R.M_lam) * R.M_β +
      ratSq (R.M_ρ * R.M_β + 4 * u64 * R.M_ρ * R.M_β + 4 * eta64) / R.ρMin +
      l0LeafHalfConjErr R
    0 ≤ B.conjCoord q (P.xtVec θ q) ∧
    B.conjCoord q (P.xtVec θ q) + l0LeafHalfConjErr R ≤ M_cj1 := by
  intro B M_v M_cj1
  have hEnv := l0_dual_mcj_envelopes R hL0.2.2.1 hReg.1 (hReg.2.1 ▸ R.hNoOverflow.2.2.2.2.2.1)
  have hδvNN := hEnv.1
  have hlo0 : B.lo q ≤ 0 := by have h := (hL0.2.2.2 q).1; rw [hlo q] at h; exact h
  have hhi0 : 0 ≤ B.hi q := by have h := (hL0.2.2.2 q).2.1; rw [hhi q] at h; exact h
  have hnlo0 : 0 ≤ -B.lo q := by
    have := Rat.neg_le_neg hlo0; rwa [show -(0 : Rat) = 0 from rfl] at this
  have hρPos : 0 < R.ρMin := hReg.1
  have hρqPos : 0 < B.rho q := rat_lt_of_lt_of_le hρPos (R.hrhoLo q)
  have hMvNN : 0 ≤ M_v := r_mn (r_mn r_nn R.hMX) (l0LeafMrHat_nonneg R)
  have hvAbs : (P.xtVec θ q).abs ≤ M_v := r_xt_abs_le hθ q
  rw [← l0HalfConjExact_max_eq_conjCoord B q (P.xtVec θ q) hρqPos hlo0 hhi0
    (R.hlamNN q).1 (R.hlamNN q).2]
  have h1NN := l0HalfConjExact_nonneg (c := P.xtVec θ q - B.lamPos q) hρqPos hhi0
  have h2NN := l0HalfConjExact_nonneg (c := -P.xtVec θ q - B.lamNeg q) (b := -B.lo q) hρqPos hnlo0
  have hHalfLe : ∀ c b : Rat, c ≤ M_v → 0 ≤ b → b ≤ R.M_β → l0HalfConjExact c (B.rho q) b ≤
        (M_v + l0LeafDualDotErr R + R.M_lam) * R.M_β +
          ratSq (R.M_ρ * R.M_β + 4 * u64 * R.M_ρ * R.M_β + 4 * eta64) / R.ρMin := by
    intro c b hc hb0 hbLe
    have hterm1NN : 0 ≤ (M_v + l0LeafDualDotErr R + R.M_lam) * R.M_β :=
      r_mn (r_an (r_an hMvNN hδvNN) R.hMlam) R.hMβ
    have hterm2NN : 0 ≤ ratSq (R.M_ρ * R.M_β + 4 * u64 * R.M_ρ * R.M_β + 4 * eta64) / R.ρMin :=
      rat_div_nonneg (ratSq_nonneg _) hρPos
    unfold l0HalfConjExact
    by_cases h0 : c ≤ 0 ∨ b = 0
    · simp only [h0, ↓reduceIte]; exact r_an hterm1NN hterm2NN
    · simp only [h0, ↓reduceIte]
      have hc0 : 0 ≤ c := Rat.le_of_lt (Rat.not_le.mp fun h => h0 (Or.inl h))
      by_cases hge : B.rho q * b ≤ c
      · simp only [hge, ↓reduceIte]
        have hcb : c * b ≤ M_v * R.M_β := rat_mul_le_mul hc0 hb0 hc hbLe
        have hqNN : 0 ≤ (B.rho q / 2) * ratSq b :=
          r_mn (rat_div_nonneg (Rat.le_of_lt hρqPos) (by decide : (0 : Rat) < 2)) (ratSq_nonneg b)
        have h1 : M_v * R.M_β ≤ (M_v + l0LeafDualDotErr R + R.M_lam) * R.M_β := r_mr
            (r_tr (r_le_add_r hδvNN) (r_le_add_r R.hMlam)) R.hMβ
        exact r_tr (r_sub_le_self hqNN) (r_tr hcb (r_tr h1 (r_le_add_r hterm2NN)))
      · simp only [hge, ↓reduceIte]
        have hcLe : c ≤ R.M_ρ * R.M_β := r_tr (Rat.le_of_lt (Rat.not_le.mp hge))
            (rat_mul_le_mul (Rat.le_of_lt hρqPos) hb0 (R.hrhoHi q) hbLe)
        have hcTop : c ≤ R.M_ρ * R.M_β + 4 * u64 * R.M_ρ * R.M_β + 4 * eta64 :=
          r_tr hcLe (r_tr (r_le_add_r (r_mn (r_mn (r_cu_nn 4) R.hMρ) R.hMβ))
            (r_le_add_r (r_ce_nn 4)))
        have hsq := rat_mul_le_mul hc0 hc0 hcTop hcTop
        have h2ρq : 0 < 2 * B.rho q := rat_mul_pos (by decide) hρqPos
        have hdiv1 := rat_div_le_div_of_nonneg_right hsq h2ρq
        have hρ2 : R.ρMin ≤ 2 * B.rho q := by
          rw [r_two_mul]; exact r_tr (R.hrhoLo q) (r_le_add_r (Rat.le_of_lt hρqPos))
        have hdiv2 := r_ml (rat_one_div_le_one_div hρPos hρ2)
          (ratSq_nonneg (R.M_ρ * R.M_β + 4 * u64 * R.M_ρ * R.M_β + 4 * eta64))
        rw [Rat.div_def 1, Rat.div_def 1, Rat.one_mul, Rat.one_mul,
          ← Rat.div_def, ← Rat.div_def] at hdiv2
        exact r_tr (r_tr hdiv1 hdiv2) (r_le_add_l hterm1NN)
  have hhiLe : B.hi q ≤ R.M_β := (rat_abs_le_iff.mp (R.hbox q).2).2
  have hloLe : -B.lo q ≤ R.M_β := Rat.neg_le_iff.mpr (rat_abs_le_iff.mp (R.hbox q).1).1
  have ⟨hvLo, hvHi⟩ := rat_abs_le_iff.mp hvAbs
  have h1 := hHalfLe (P.xtVec θ q - B.lamPos q) (B.hi q)
    (r_tr (r_sub_le_self (R.hlamNN q).1) hvHi) hhi0 hhiLe
  have h2 := hHalfLe (-P.xtVec θ q - B.lamNeg q) (-B.lo q)
    (r_tr (r_sub_le_self (R.hlamNN q).2) (Rat.neg_le_iff.mpr hvLo)) hnlo0 hloLe
  have hmaxDef : ∀ x y : Rat, max x y = if x ≤ y then y else x := fun _ _ => rfl
  rw [hmaxDef]; dsimp only [M_cj1]
  constructor <;> split
  · exact h2NN
  · exact h1NN
  · exact r_ar h2
  · exact r_ar h1

/-! ## 4. Shared Fit-Envelope Helper & Dual Fit Combination Step (`half_tt_hi`, `dual_fit_lo`) -/

private theorem ldm_fit_envelopes {n p : Nat} {B : BwenProblem n p}
    (R : BwenBoxRegime B) (hpL0 : p ≤ l0VsolvMaxP) :
    let M_rh := l0LeafMrHat R
    let M_yt := (n : Rat) * R.M_y * M_rh
    let ytErr := (n : Rat) * (20 * u64 * M_yt + 20 * eta64)
    let M_tt := (n : Rat) * ratSq M_rh
    let ttErr := (n : Rat) * (20 * u64 * M_tt + 20 * eta64)
    let halfTtErr := (1 / 2) * ttErr + 4 * u64 * ((1 / 2) * (M_tt + ttErr)) + 4 * eta64
    let M_df := M_yt + ytErr + (1 / 2) * (M_tt + ttErr) + halfTtErr
    let dualFitErr := ytErr + halfTtErr + 4 * u64 * M_df + 4 * eta64
    (0 ≤ M_yt ∧ 0 ≤ M_tt ∧ 0 ≤ ytErr ∧ 0 ≤ ttErr ∧ 0 ≤ halfTtErr ∧ 0 ≤ M_df ∧ 0 ≤ dualFitErr) ∧
    (M_yt + ytErr ≤ pow2Z 635 ∧ M_tt + ttErr ≤ pow2Z 849 ∧
      halfTtErr ≤ pow2Z 850 ∧ M_df ≤ pow2Z 851 ∧ dualFitErr ≤ pow2Z 852) := by
  intro M_rh M_yt ytErr M_tt ttErr halfTtErr M_df dualFitErr
  have hBds := l0_regime_pow2_bounds R hpL0; have hmrhNN := l0LeafMrHat_nonneg R
  have hmrh414 : M_rh ≤ pow2Z 414 := hBds.2.2.2.1
  have hnLe20 : (n : Rat) ≤ pow2Z 20 := maxDim_le_pow2Z20 R.hDims.2.1
  have hMytNN : 0 ≤ M_yt := r_mn (r_mn r_nn R.hMy) hmrhNN
  have hMttNN : 0 ≤ M_tt := r_mn r_nn (ratSq_nonneg _)
  have hytENN : 0 ≤ ytErr := r_mn r_nn (r_an (r_mn (r_cu_nn 20) hMytNN) (r_ce_nn 20))
  have httENN : 0 ≤ ttErr := r_mn r_nn (r_an (r_mn (r_cu_nn 20) hMttNN) (r_ce_nn 20))
  have hhtENN : 0 ≤ halfTtErr := r_an (r_an (r_mn (r_frac_nn 1 2) httENN)
    (r_mn (r_cu_nn 4) (r_mn (r_frac_nn 1 2) (r_an hMttNN httENN)))) (r_ce_nn 4)
  have hMdfNN : 0 ≤ M_df := r_an (r_an (r_an hMytNN hytENN)
    (r_mn (r_frac_nn 1 2) (r_an hMttNN httENN))) hhtENN
  have hdfENN : 0 ≤ dualFitErr := r_an (r_an (r_an hytENN hhtENN)
    (r_mn (r_cu_nn 4) hMdfNN)) (r_ce_nn 4)
  have hMyt634 : M_yt ≤ pow2Z 634 := p2_m (r_mn r_nn R.hMy) hmrhNN
      (p2_m r_nn R.hMy hnLe20 R.hNoOverflow.2.1 220 rfl)
      hmrh414 634 rfl
  have hMtt848 : M_tt ≤ pow2Z 848 := p2_m r_nn (ratSq_nonneg _) hnLe20
      (p2_m hmrhNN hmrhNN hmrh414 hmrh414 828 rfl) 848 rfl
  have hyt635 : M_yt + ytErr ≤ pow2Z 635 := r_add_err_pow2 R.hDims.2.1 hMytNN hMyt634 rfl rfl
  have htt849 : M_tt + ttErr ≤ pow2Z 849 := r_add_err_pow2 R.hDims.2.1 hMttNN hMtt848 rfl rfl
  have hht850 : halfTtErr ≤ pow2Z 850 := by
    have h1 : (1 / 2) * ttErr ≤ (1 / 2) * (M_tt + ttErr) :=
      r_ml (r_le_add_l hMttNN) (r_frac_nn 1 2)
    have h2 : 4 * u64 * ((1 / 2) * (M_tt + ttErr)) ≤ (1 / 2) * (M_tt + ttErr) :=
      r_mul_le_of_le_one p2_4u_le_one (r_mn (r_frac_nn 1 2) (r_an hMttNN httENN))
    have h12 : (1 / 2) * ttErr + 4 * u64 * ((1 / 2) * (M_tt + ttErr)) ≤ pow2Z 849 := by
      have ha := r_add_le h1 h2
      rw [← Rat.add_mul, r_frac_add_frac 1 1 2 2 rfl, r_frac_eq_nat 2 2 1 rfl, Rat.one_mul] at ha
      exact r_tr ha htt849
    exact p2_s h12 p2_4e_le 850 rfl
  have hMdf851 : M_df ≤ pow2Z 851 := by
    have ha := p2_s hyt635
      (r_tr (r_mul_le_of_le_one (r_frac_le_nat 1 2 1 rfl) (r_an hMttNN httENN)) htt849) 850 rfl
    exact p2_s ha hht850 851 rfl
  have hDfErr852 : dualFitErr ≤ pow2Z 852 := by
    have h1 := p2_s (r_tr (r_le_add_l hMytNN) hyt635) hht850 851 rfl
    have h2 : 4 * u64 * M_df + 4 * eta64 ≤ pow2Z 851 := by
      have ha : 4 * u64 * M_df ≤ pow2Z 850 := by
        have hm := r_tr (r_mr p2_4u_le_half hMdfNN) (r_ml hMdf851 (r_frac_nn 1 2))
        rwa [show pow2Z 851 = 2 * pow2Z 850 by rw [← pow2Z_add_one]; rfl, r_half_mul_two] at hm
      exact p2_s ha p2_4e_le 851 rfl
    dsimp only [dualFitErr]; rw [Rat.add_assoc]; exact p2_s h1 h2 852 rfl
  exact ⟨⟨hMytNN, hMttNN, hytENN, httENN, hhtENN, hMdfNN, hdfENN⟩,
    ⟨hyt635, htt849, hht850, hMdf851, hDfErr852⟩⟩

theorem leaf_dual_fit_final_step {P : UnifiedProb} {lam0 : RVec P.p}
    {loVal hiVal : RVec P.p}
    {hlo : ∀ j, P.lo j = some (loVal j)} {hhi : ∀ j, P.hi j = some (hiVal j)}
    {hcurv : ∀ j : Fin P.p, 0 < finSum (fun i => ratSq (P.X i j)) + P.rho j}
    {R : BwenBoxRegime (P.toBwenProblem loVal hiVal hlo hhi hcurv)} {M_lam0 : Rat}
    (hL0 : L0ValidProb P lam0)
    (_hReg : L0BoxBaseRegime P lam0 loVal hiVal hlo hhi hcurv R M_lam0)
    {θ : RVec P.n} (hθ : ∀ i : Fin P.n, (θ i).abs ≤ l0LeafMrHat R)
    {ytLo ttHi rHalf rDf : BitVec 64}
    (hytF : f64IsFinite ytLo = true) (httF : f64IsFinite ttHi = true)
    (hHalf : floatResultRel .d (UnpackedFloat.mul .binary64
      (unpackFloat .d 0x3FE0000000000000#64) (unpackFloat .d ttHi)) rHalf)
    (hDf : floatResultRel .d (UnpackedFloat.sub .binary64
      (unpackFloat .d ytLo) (unpackFloat .d (ivNextUp rHalf))) rDf)
    (hytLo :
      let M_yt := (P.n : Rat) * R.M_y * l0LeafMrHat R
      dot P.y θ - (P.n : Rat) * (20 * u64 * M_yt + 20 * eta64) ≤ f64ValRat ytLo)
    (hytHi : f64ValRat ytLo ≤ dot P.y θ)
    (httLo : normSq θ ≤ f64ValRat ttHi)
    (httHi :
      let M_tt := (P.n : Rat) * ratSq (l0LeafMrHat R)
      f64ValRat ttHi ≤ normSq θ + (P.n : Rat) * (20 * u64 * M_tt + 20 * eta64)) :
    let M_rh := l0LeafMrHat R
    let M_yt := (P.n : Rat) * R.M_y * M_rh
    let ytErr := (P.n : Rat) * (20 * u64 * M_yt + 20 * eta64)
    let M_tt := (P.n : Rat) * ratSq M_rh
    let ttErr := (P.n : Rat) * (20 * u64 * M_tt + 20 * eta64)
    let halfTtErr := (1 / 2) * ttErr + 4 * u64 * ((1 / 2) * (M_tt + ttErr)) + 4 * eta64
    let M_df := M_yt + ytErr + (1 / 2) * (M_tt + ttErr) + halfTtErr
    let dualFitErr := ytErr + halfTtErr + 4 * u64 * M_df + 4 * eta64
    f64IsFinite (ivNextUp rHalf) = true ∧ f64IsFinite (ivNextDn rDf) = true ∧
    f64ValRat (ivNextDn rDf) ≤ dot P.y θ - (1 / 2) * normSq θ ∧
    dot P.y θ - (1 / 2) * normSq θ - dualFitErr ≤ f64ValRat (ivNextDn rDf) ∧
    (f64ValRat (ivNextDn rDf)).abs ≤ M_df + dualFitErr := by
  intro M_rh M_yt ytErr M_tt ttErr halfTtErr M_df dualFitErr
  have ⟨⟨_, _, hytENN, httENN, hhtENN, _, _⟩, ⟨_, htt849, _, hMdf851, _⟩⟩ :=
    ldm_fit_envelopes R hL0.2.2.1
  have hytAbs : (dot P.y θ).abs ≤ M_yt := by
    have h1 := finSum_abs_le (fun i : Fin P.n => P.y i * θ i)
    have h2 : finSum (fun i : Fin P.n => (P.y i * θ i).abs) ≤
        finSum (fun _ : Fin P.n => R.M_y * M_rh) := finSum_le fun i => by
        rw [rat_abs_mul]
        exact rat_mul_le_mul (rat_abs_nonneg _) (rat_abs_nonneg _) (R.hy i) (hθ i)
    rw [finSum_const, ← Rat.mul_assoc] at h2; exact r_tr h1 h2
  have httExactLe : normSq θ ≤ M_tt := by
    have h1 : normSq θ ≤ finSum (fun _ : Fin P.n => ratSq M_rh) := by
      unfold normSq; refine finSum_le fun i => rat_sq_le_sq_of_abs_le ?_
      rw [r_abs_of_nonneg (l0LeafMrHat_nonneg R)]; exact hθ i
    rwa [finSum_const] at h1
  have httNN : 0 ≤ f64ValRat ttHi := r_tr (normSq_nonneg _) httLo
  have httLeSum : f64ValRat ttHi ≤ M_tt + ttErr := r_tr httHi (r_ar httExactLe)
  have hHalfNN : 0 ≤ f64ValRat 0x3FE0000000000000#64 * f64ValRat ttHi := by
    rw [f64ValRat_half]; exact r_mn (r_frac_nn 1 2) httNN
  have hHalfBd : (f64ValRat 0x3FE0000000000000#64 * f64ValRat ttHi).abs ≤ pow2Z 849 := by
    rw [r_abs_of_nonneg hHalfNN, f64ValRat_half]
    exact r_tr (r_mul_le_of_le_one (r_frac_le_nat 1 2 1 rfl) httNN) (r_tr httLeSum htt849)
  have ⟨hhF, hhLo, hhHi⟩ := ivNextUp_fmul_tight LeafPrimalBound.f64IsFinite_half httF hHalf
    (r_tr hHalfBd (pow2Z_le_of_le (by decide)))
  rw [f64ValRat_half] at hhLo; rw [r_abs_of_nonneg hHalfNN, f64ValRat_half] at hhHi
  have hhLoNorm : (1 / 2) * normSq θ ≤ f64ValRat (ivNextUp rHalf) :=
    r_tr (r_ml httLo (r_frac_nn 1 2)) hhLo
  have hhTight : f64ValRat (ivNextUp rHalf) ≤ (1 / 2) * normSq θ + halfTtErr := by
    have hm1 := r_ml httHi (r_frac_nn 1 2); rw [Rat.mul_add] at hm1
    have hm2 := r_ml (r_ml httLeSum (r_frac_nn 1 2)) (r_cu_nn 4)
    have h1 := r_tr hhHi (r_ar (r_add_le hm1 hm2))
    rwa [Rat.add_assoc ((1 / 2) * normSq θ), Rat.add_assoc ((1 / 2) * normSq θ)] at h1
  have hhLeTop : f64ValRat (ivNextUp rHalf) ≤ (1 / 2) * (M_tt + ttErr) + halfTtErr :=
    r_tr hhTight (r_ar (r_ml (r_tr httExactLe (r_le_add_r httENN)) (r_frac_nn 1 2)))
  have hytAbsLe : (f64ValRat ytLo).abs ≤ M_yt + ytErr :=
    r_abs_of_band hytAbs hytLo (r_tr hytHi (r_le_add_r hytENN))
  have hhhNN : 0 ≤ f64ValRat (ivNextUp rHalf) :=
    r_tr (r_mn (r_frac_nn 1 2) (normSq_nonneg _)) hhLoNorm
  have hDiffAbsLe : (f64ValRat ytLo - f64ValRat (ivNextUp rHalf)).abs ≤ M_df := by
    rw [show M_df = (M_yt + ytErr) + ((1 / 2) * (M_tt + ttErr) + halfTtErr) by
      dsimp only [M_df]; ac_rfl]
    exact r_abs_sub hytAbsLe (by rw [r_abs_of_nonneg hhhNN]; exact hhLeTop)
  have ⟨hdfF, hdfU, hdfL⟩ := ivNextDn_fsub_tight hytF hhF hDf
    (r_tr hDiffAbsLe (r_tr hMdf851 (pow2Z_le_of_le (by decide))))
  have h4uMdf := r_ml hDiffAbsLe (r_cu_nn 4)
  have hDfAbs : (f64ValRat (ivNextDn rDf)).abs ≤ M_df + dualFitErr := by
    have herr : 4 * u64 * (f64ValRat ytLo - f64ValRat (ivNextUp rHalf)).abs +
        4 * eta64 ≤ dualFitErr :=
      r_tr (r_ar h4uMdf)
        (by dsimp only [dualFitErr]; rw [Rat.add_assoc]; exact r_le_add_l (r_an hytENN hhtENN))
    have hdfNN : 0 ≤ dualFitErr := r_tr
      (r_an (r_mn (r_cu_nn 4) (rat_abs_nonneg _)) (r_ce_nn 4)) herr
    exact r_abs_of_band hDiffAbsLe (r_tr (r_sub_le Rat.le_refl herr) hdfL)
      (r_tr hdfU (r_le_add_r hdfNN))
  refine ⟨hhF, hdfF, r_tr hdfU (r_sub_le hytHi hhLoNorm), ?_, hDfAbs⟩
  have hsub1 := r_sub_le hytLo hhTight
  rw [show dot P.y θ - ytErr - ((1 / 2) * normSq θ + halfTtErr) =
    dot P.y θ - (1 / 2) * normSq θ - (ytErr + halfTtErr) by
    simp only [Rat.sub_eq_add_neg, Rat.neg_add]; ac_rfl] at hsub1
  have hfin := r_tr (r_sub_le hsub1 (r_ar h4uMdf)) hdfL
  rwa [r_sub_add_eq, ← Rat.add_assoc] at hfin

/-! ## 5. Coordinate Conjugate Prep & `conj_hi` Step -/

theorem leaf_dual_barc_prep {P : UnifiedProb} {lam0 : RVec P.p}
    {loVal hiVal : RVec P.p}
    {hlo : ∀ j, P.lo j = some (loVal j)} {hhi : ∀ j, P.hi j = some (hiVal j)}
    {hcurv : ∀ j : Fin P.p, 0 < finSum (fun i => ratSq (P.X i j)) + P.rho j}
    {R : BwenBoxRegime (P.toBwenProblem loVal hiVal hlo hhi hcurv)} {M_lam0 : Rat}
    (hL0 : L0ValidProb P lam0)
    (hReg : L0CompleteRegime P lam0 loVal hiVal hlo hhi hcurv R M_lam0)
    {θ : RVec P.n} (hθ : ∀ i : Fin P.n, (θ i).abs ≤ l0LeafMrHat R) (j : Fin P.p)
    {vLo vHi lpW lnW rCp rCn : BitVec 64}
    (hvLoF : f64IsFinite vLo = true) (hvHiF : f64IsFinite vHi = true)
    (hlpF : f64IsFinite lpW = true) (hlpEq : f64ValRat lpW = P.lamPos j)
    (hlnF : f64IsFinite lnW = true) (hlnEq : f64ValRat lnW = P.lamNeg j)
    (hvLoLo : P.xtVec θ j - l0LeafDualDotErr R ≤ f64ValRat vLo)
    (hvLoHi : f64ValRat vLo ≤ P.xtVec θ j)
    (hvHiLo : P.xtVec θ j ≤ f64ValRat vHi)
    (hvHiHi : f64ValRat vHi ≤ P.xtVec θ j + l0LeafDualDotErr R)
    (hCp : floatResultRel .d (UnpackedFloat.sub .binary64
      (unpackFloat .d vHi) (unpackFloat .d lpW)) rCp)
    (hCn : floatResultRel .d (UnpackedFloat.sub .binary64
      (unpackFloat .d (vLo ^^^ 0x8000000000000000#64)) (unpackFloat .d lnW)) rCn) :
    let M_v := (P.n : Rat) * R.M_X * l0LeafMrHat R
    let δv := l0LeafDualDotErr R
    let δbar := δv + 4 * u64 * (M_v + δv + R.M_lam) + 4 * eta64
    let M_bar := M_v + δv + R.M_lam + δbar
    M_bar ≤ pow2Z 645 ∧
    f64IsFinite (ivNextUp rCp) = true ∧ f64IsFinite (ivNextUp rCn) = true ∧
    (f64ValRat (ivNextUp rCp)).abs ≤ M_bar ∧ (f64ValRat (ivNextUp rCn)).abs ≤ M_bar ∧
    P.xtVec θ j - P.lamPos j ≤ f64ValRat (ivNextUp rCp) ∧
    f64ValRat (ivNextUp rCp) ≤ P.xtVec θ j - P.lamPos j + δbar ∧
    -P.xtVec θ j - P.lamNeg j ≤ f64ValRat (ivNextUp rCn) ∧
    f64ValRat (ivNextUp rCn) ≤ -P.xtVec θ j - P.lamNeg j + δbar := by
  intro M_v δv δbar M_bar
  have hEnv := l0_dual_mcj_envelopes R hL0.2.2.1 hReg.1 (hReg.2.1 ▸ R.hNoOverflow.2.2.2.2.2.1)
  have hδvNN : 0 ≤ δv := hEnv.1; have hMvSum636 : M_v + δv + R.M_lam ≤ pow2Z 636 := hEnv.2.2.2.2.1
  have hMvNN : 0 ≤ M_v := r_mn (r_mn r_nn R.hMX) (l0LeafMrHat_nonneg R)
  have hMvSumNN : 0 ≤ M_v + δv + R.M_lam := r_an (r_an hMvNN hδvNN) R.hMlam
  have hδbar638 : δbar ≤ pow2Z 638 := p2_s
      (p2_s (r_tr (r_tr (r_le_add_l hMvNN) (r_le_add_r R.hMlam)) hMvSum636)
        (r_tr (r_mul_le_of_le_one p2_4u_le_one hMvSumNN) hMvSum636) 637 rfl)
      p2_4e_le 638 rfl
  have hMbar645 : M_bar ≤ pow2Z 645 := p2_s hMvSum636 hδbar638 645 rfl
  have hvAbs : (P.xtVec θ j).abs ≤ M_v := r_xt_abs_le hθ j
  have hvHiAbs : (f64ValRat vHi).abs ≤ M_v + δv :=
    r_abs_of_band hvAbs (r_tr (r_sub_le_self hδvNN) hvHiLo) hvHiHi
  have hvLoAbs : (f64ValRat vLo).abs ≤ M_v + δv :=
    r_abs_of_band hvAbs hvLoLo (r_tr hvLoHi (r_le_add_r hδvNN))
  have hCpAbs : (f64ValRat vHi - f64ValRat lpW).abs ≤ M_v + δv + R.M_lam := by
    rw [hlpEq]
    exact r_abs_sub hvHiAbs
      (by rw [r_abs_of_nonneg (x := P.lamPos j) (R.hlamNN j).1]; exact (R.hlam j).1)
  have hCnAbs : (f64ValRat (vLo ^^^ 0x8000000000000000#64) - f64ValRat lnW).abs ≤
      M_v + δv + R.M_lam := by
    rw [f64ValRat_neg, hlnEq]
    exact r_abs_sub (by rwa [rat_abs_neg])
      (by rw [r_abs_of_nonneg (x := P.lamNeg j) (R.hlamNN j).2]; exact (R.hlam j).2)
  have ⟨hcpF, hcpLo, hcpHi⟩ := ivNextUp_fsub_tight hvHiF hlpF hCp
    (r_tr hCpAbs (r_tr hMvSum636 (pow2Z_le_of_le (by decide))))
  have hnvLoF : f64IsFinite (vLo ^^^ 0x8000000000000000#64) = true := by
    rw [f64IsFinite_fneg]; exact hvLoF
  have ⟨hcnF, hcnLo, hcnHi⟩ := ivNextUp_fsub_tight hnvLoF hlnF hCn
    (r_tr hCnAbs (r_tr hMvSum636 (pow2Z_le_of_le (by decide))))
  have h4uCp := r_ml hCpAbs (r_cu_nn 4); have h4uCn := r_ml hCnAbs (r_cu_nn 4)
  have hδbarNN : 0 ≤ δbar := r_an (r_an hδvNN (r_mn (r_cu_nn 4) hMvSumNN)) (r_ce_nn 4)
  have hcpBarAbs : (f64ValRat (ivNextUp rCp)).abs ≤ M_bar := by
    have hdb : 4 * u64 * (f64ValRat vHi - f64ValRat lpW).abs + 4 * eta64 ≤ δbar :=
      r_tr (r_ar h4uCp) (by dsimp only [δbar]; rw [Rat.add_assoc δv]; exact r_le_add_l hδvNN)
    exact r_abs_of_band hCpAbs (r_tr (r_sub_le_self hδbarNN) hcpLo)
      (r_tr hcpHi (by rw [Rat.add_assoc]; exact r_al hdb))
  have hcnBarAbs : (f64ValRat (ivNextUp rCn)).abs ≤ M_bar := by
    have hdb : 4 * u64 * (f64ValRat (vLo ^^^ 0x8000000000000000#64) - f64ValRat lnW).abs +
        4 * eta64 ≤ δbar := r_tr (r_ar h4uCn)
        (by dsimp only [δbar]; rw [Rat.add_assoc δv]; exact r_le_add_l hδvNN)
    exact r_abs_of_band hCnAbs (r_tr (r_sub_le_self hδbarNN) hcnLo)
      (r_tr hcnHi (by rw [Rat.add_assoc]; exact r_al hdb))
  rw [hlpEq] at hcpLo hcpHi h4uCp; rw [f64ValRat_neg, hlnEq] at hcnLo hcnHi h4uCn
  refine ⟨hMbar645, hcpF, hcnF, hcpBarAbs, hcnBarAbs, r_tr (r_sub_le hvHiLo Rat.le_refl) hcpLo, ?_,
    r_tr (r_sub_le (Rat.neg_le_neg hvLoHi) Rat.le_refl) hcnLo, ?_⟩
  · have h1 := r_add_le (r_add_le (r_sub_le hvHiHi (Rat.le_refl (a := P.lamPos j))) h4uCp)
      (Rat.le_refl (a := 4 * eta64))
    refine r_tr hcpHi (r_tr h1 ?_)
    dsimp only [δbar]
    rw [show P.xtVec θ j + δv - P.lamPos j + 4 * u64 * (M_v + δv + R.M_lam) + 4 * eta64 =
      P.xtVec θ j - P.lamPos j + (δv + 4 * u64 * (M_v + δv + R.M_lam) + 4 * eta64) by
      rw [Rat.sub_eq_add_neg, Rat.sub_eq_add_neg]; ac_rfl]
    exact Rat.le_refl
  · have hnvLo : -f64ValRat vLo ≤ -P.xtVec θ j + δv := by
      have := Rat.neg_le_neg hvLoLo; rwa [Rat.neg_sub, Rat.sub_eq_add_neg, Rat.add_comm] at this
    have h1 := r_add_le (r_add_le (r_sub_le hnvLo (Rat.le_refl (a := P.lamNeg j))) h4uCn)
      (Rat.le_refl (a := 4 * eta64))
    refine r_tr hcnHi (r_tr h1 ?_)
    dsimp only [δbar]
    rw [show -P.xtVec θ j + δv - P.lamNeg j + 4 * u64 * (M_v + δv + R.M_lam) + 4 * eta64 =
      -P.xtVec θ j - P.lamNeg j + (δv + 4 * u64 * (M_v + δv + R.M_lam) + 4 * eta64) by
      rw [Rat.sub_eq_add_neg, Rat.sub_eq_add_neg]; ac_rfl]
    exact Rat.le_refl

theorem leaf_dual_conj_sum_step {P : UnifiedProb} {lam0 : RVec P.p}
    {loVal hiVal : RVec P.p}
    {hlo : ∀ j, P.lo j = some (loVal j)} {hhi : ∀ j, P.hi j = some (hiVal j)}
    {hcurv : ∀ j : Fin P.p, 0 < finSum (fun i => ratSq (P.X i j)) + P.rho j}
    {R : BwenBoxRegime (P.toBwenProblem loVal hiVal hlo hhi hcurv)} {M_lam0 : Rat}
    (hL0 : L0ValidProb P lam0)
    (hReg : L0CompleteRegime P lam0 loVal hiVal hlo hhi hcurv R M_lam0)
    {θ : RVec P.n} (hθ : ∀ i : Fin P.n, (θ i).abs ≤ l0LeafMrHat R) (j : Fin P.p)
    {conjHi cjW rConj : BitVec 64} {a : Fin P.p → NodeState}
    (hconjF : f64IsFinite conjHi = true) (hcjF : f64IsFinite cjW = true)
    (hConj : floatResultRel .d (UnpackedFloat.add .binary64
      (unpackFloat .d conjHi) (unpackFloat .d cjW)) rConj)
    (ha1 : a j = .fixed1)
    (hcjNN : 0 ≤ f64ValRat cjW)
    (hcjTight :
      let B := P.toBwenProblem loVal hiVal hlo hhi hcurv
      f64ValRat cjW ≤ B.conjCoord j (P.xtVec θ j) + l0LeafHalfConjErr R)
    (hPrevL : 0 ≤ f64ValRat conjHi)
    (hPrevU :
      let B := P.toBwenProblem loVal hiVal hlo hhi hcurv
      let M_v := (P.n : Rat) * R.M_X * l0LeafMrHat R
      let M_cj1 := (M_v + l0LeafDualDotErr R + R.M_lam) * R.M_β +
        ratSq (R.M_ρ * R.M_β + 4 * u64 * R.M_ρ * R.M_β + 4 * eta64) / R.ρMin +
        l0LeafHalfConjErr R
      f64ValRat conjHi ≤
        rangeSum 0 j.val (fun q => if a q = .fixed1 then B.conjCoord q (P.xtVec θ q) else 0) +
          (j.val : Rat) * (l0LeafHalfConjErr R + 8 * u64 * ((P.p : Rat) * M_cj1) + 8 * eta64)) :
    let B := P.toBwenProblem loVal hiVal hlo hhi hcurv
    let M_v := (P.n : Rat) * R.M_X * l0LeafMrHat R
    let M_cj1 := (M_v + l0LeafDualDotErr R + R.M_lam) * R.M_β +
      ratSq (R.M_ρ * R.M_β + 4 * u64 * R.M_ρ * R.M_β + 4 * eta64) / R.ρMin +
      l0LeafHalfConjErr R
    f64IsFinite (ivNextUp rConj) = true ∧
    f64ValRat conjHi + f64ValRat cjW ≤ f64ValRat (ivNextUp rConj) ∧
    f64ValRat (ivNextUp rConj) ≤ rangeSum 0 (j.val + 1)
        (fun q => if a q = .fixed1 then B.conjCoord q (P.xtVec θ q) else 0) +
        ((j.val + 1 : Nat) : Rat) *
          (l0LeafHalfConjErr R + 8 * u64 * ((P.p : Rat) * M_cj1) + 8 * eta64) := by
  intro B M_v M_cj1
  have hEnv := l0_dual_mcj_envelopes R hL0.2.2.1 hReg.1 (hReg.2.1 ▸ R.hNoOverflow.2.2.2.2.2.1)
  have hMcjNN : 0 ≤ M_cj1 := hEnv.2.2.1; have hMcj1003 : M_cj1 ≤ pow2Z 1003 := hEnv.2.2.2.2.2.2
  have hpLe4096 : (P.p : Rat) ≤ pow2Z 12 := maxP_le_pow2Z12 hL0.2.2.1
  let pMcj := (P.p : Rat) * M_cj1; have hpMcjNN : 0 ≤ pMcj := r_mn r_nn hMcjNN
  have hpMcj1015 : pMcj ≤ pow2Z 1015 := p2_m r_nn hMcjNN hpLe4096 hMcj1003 1015 rfl
  have hRangeDiff :
      rangeSum 0 j.val (fun q => if a q = .fixed1 then B.conjCoord q (P.xtVec θ q) else 0) +
        (j.val : Rat) * l0LeafHalfConjErr R +
        (B.conjCoord j (P.xtVec θ j) + l0LeafHalfConjErr R) ≤ pMcj := by
    have h1 : rangeSum 0 j.val
        (fun q => if a q = .fixed1 then B.conjCoord q (P.xtVec θ q) else 0) +
        (j.val : Rat) * l0LeafHalfConjErr R ≤ (j.val : Rat) * M_cj1 := by
      have hle1 : rangeSum 0 j.val
          (fun q => if a q = .fixed1 then B.conjCoord q (P.xtVec θ q) else 0) +
          rangeSum 0 j.val (fun _ : Fin P.p => l0LeafHalfConjErr R) ≤
          rangeSum 0 j.val (fun _ : Fin P.p => M_cj1) := by
        unfold rangeSum; rw [← finSum_add]; refine finSum_le fun q => ?_
        by_cases hqj : 0 ≤ q.val ∧ q.val < j.val
        · simp only [hqj.1, hqj.2, and_self, ↓reduceIte]
          have hq := bwen_conjCoord_le_mcj1 hL0 hReg hθ q
          split
          · exact hq.2
          · rw [Rat.zero_add]; exact r_tr (r_le_add_l hq.1) hq.2
        · simp only [hqj, ↓reduceIte, Rat.add_zero]; exact Rat.le_refl
      rwa [rangeSum_const_eq j.val (Nat.le_of_lt j.isLt),
        rangeSum_const_eq j.val (Nat.le_of_lt j.isLt)] at hle1
    have h2 := (bwen_conjCoord_le_mcj1 hL0 hReg hθ j).2
    have hm := r_mr (Rat.natCast_le_natCast.mpr j.isLt) hMcjNN
    rw [Nat.succ_eq_add_one, Rat.natCast_add, show ((1 : Nat) : Rat) = 1 from rfl,
      Rat.add_mul, Rat.one_mul] at hm
    exact r_tr (r_add_le h1 h2) hm
  have hSumLe : f64ValRat conjHi + f64ValRat cjW ≤ (5 / 4) * pMcj + pow2Z (-1058) := by
    have hjLe : (j.val : Rat) ≤ (P.p : Rat) := Rat.natCast_le_natCast.mpr (Nat.le_of_lt j.isLt)
    have haddNN : 0 ≤ 8 * u64 * pMcj + 8 * eta64 := r_an (r_mn (r_cu_nn 8) hpMcjNN) (r_ce_nn 8)
    have h1 := r_mr hjLe haddNN
    rw [Rat.mul_add (P.p : Rat), ← Rat.mul_assoc (P.p : Rat) (8 * u64)] at h1
    have h2 := r_tr h1 (r_add_le (r_mr (p_mul_8u_le hL0.2.2.1) hpMcjNN) (p_mul_8e_le hL0.2.2.1))
    have h3 := r_add_le hPrevU hcjTight
    have hsplit : (j.val : Rat) * (l0LeafHalfConjErr R + 8 * u64 * pMcj + 8 * eta64) =
        (j.val : Rat) * l0LeafHalfConjErr R + (j.val : Rat) * (8 * u64 * pMcj + 8 * eta64) := by
      rw [Rat.add_assoc, Rat.mul_add]
    rw [hsplit] at h3
    have h4 := r_tr h3 (by
      rw [show rangeSum 0 j.val
        (fun q => if a q = .fixed1 then B.conjCoord q (P.xtVec θ q) else 0) +
        ((j.val : Rat) * l0LeafHalfConjErr R + (j.val : Rat) * (8 * u64 * pMcj + 8 * eta64)) +
        (B.conjCoord j (P.xtVec θ j) + l0LeafHalfConjErr R) =
        (rangeSum 0 j.val (fun q => if a q = .fixed1 then B.conjCoord q (P.xtVec θ q) else 0) +
          (j.val : Rat) * l0LeafHalfConjErr R +
          (B.conjCoord j (P.xtVec θ j) + l0LeafHalfConjErr R)) +
        (j.val : Rat) * (8 * u64 * pMcj + 8 * eta64) by ac_rfl]
      exact r_add_le hRangeDiff h2)
    rwa [← Rat.add_assoc, r_add_quarter] at h4
  have hSumNN : 0 ≤ f64ValRat conjHi + f64ValRat cjW := r_an hPrevL hcjNN
  have hSum1016 : (5 / 4) * pMcj + pow2Z (-1058) ≤ pow2Z 1016 := p2_add_3half_half
      (r_tr (r_mr (r_frac_le_frac 5 4 3 2 rfl) hpMcjNN) (r_ml hpMcj1015 (r_frac_nn 3 2)))
      (p2_half_of_le Rat.le_refl (b := 1015) rfl) rfl
  have hSumAbs : (f64ValRat conjHi + f64ValRat cjW).abs ≤ pow2Z 1016 := by
    rw [r_abs_of_nonneg hSumNN]; exact r_tr hSumLe hSum1016
  have ⟨hupF, hupL, hupU⟩ := ivNextUp_fadd_tight hconjF hcjF hConj
    (r_tr hSumAbs (pow2Z_le_of_le (by decide)))
  rw [r_abs_of_nonneg hSumNN] at hupU
  have h4uSum : 4 * u64 * (f64ValRat conjHi + f64ValRat cjW) + 4 * eta64 ≤
      8 * u64 * pMcj + 8 * eta64 := by
    have h1 := r_ml hSumLe (r_cu_nn 4); rw [Rat.mul_add (4 * u64) ((5 / 4) * pMcj)] at h1
    have ha : 4 * u64 * ((5 / 4) * pMcj) ≤ 8 * u64 * pMcj := by
      rw [show 4 * u64 * ((5 / 4) * pMcj) = (4 * (5 / 4)) * (u64 * pMcj) by ac_rfl,
        r_nat_mul_frac 4 5 4 5 rfl, ← Rat.mul_assoc]
      exact r_mr (r_mr (by decide) r_u64_nn) hpMcjNN
    have hb : 4 * u64 * pow2Z (-1058) ≤ eta64 := by
      rw [four_u64_eq, ← pow2Z_add]; unfold eta64; exact pow2Z_le_of_le (by decide)
    exact r_tr (r_ar (r_tr h1 (r_add_le ha hb))) (by rw [Rat.add_assoc]; exact r_al (by
        rw [show eta64 + 4 * eta64 = 5 * eta64 by
          rw [← r_nat_add 1 4 5 rfl, Rat.add_mul, Rat.one_mul]]
        exact r_mr (by decide) r_eta_nn))
  have hstep := rangeSum_step (Nat.zero_le _) j.isLt
    (fun q => if a q = .fixed1 then B.conjCoord q (P.xtVec θ q) else 0)
  refine ⟨hupF, hupL, ?_⟩
  rw [hstep, Rat.natCast_add, show ((1 : Nat) : Rat) = 1 from rfl, Rat.add_mul, Rat.one_mul]
  simp only [ha1, ↓reduceIte]
  have hfin := r_tr hupU (by
    rw [Rat.add_assoc]; exact r_add_le (r_add_le hPrevU hcjTight) h4uSum)
  rwa [show rangeSum 0 j.val (fun q => if a q = .fixed1 then B.conjCoord q (P.xtVec θ q) else 0) +
    (j.val : Rat) * (l0LeafHalfConjErr R + 8 * u64 * pMcj + 8 * eta64) +
    (B.conjCoord j (P.xtVec θ j) + l0LeafHalfConjErr R) + (8 * u64 * pMcj + 8 * eta64) =
    rangeSum 0 j.val (fun q => if a q = .fixed1 then B.conjCoord q (P.xtVec θ q) else 0) +
    B.conjCoord j (P.xtVec θ j) +
    ((j.val : Rat) * (l0LeafHalfConjErr R + 8 * u64 * pMcj + 8 * eta64) +
      (l0LeafHalfConjErr R + 8 * u64 * pMcj + 8 * eta64)) by ac_rfl] at hfin

/-! ## 6. Final Dual Combination Step (`base_lo`, `D_lo`, and `|D_lo| ≤ pow2Z 1018`) -/

theorem leaf_dual_final_step {P : UnifiedProb} {lam0 : RVec P.p}
    {loVal hiVal : RVec P.p}
    {hlo : ∀ j, P.lo j = some (loVal j)} {hhi : ∀ j, P.hi j = some (hiVal j)}
    {hcurv : ∀ j : Fin P.p, 0 < finSum (fun i => ratSq (P.X i j)) + P.rho j}
    {R : BwenBoxRegime (P.toBwenProblem loVal hiVal hlo hhi hcurv)} {M_lam0 : Rat}
    (hL0 : L0ValidProb P lam0)
    (hReg : L0CompleteRegime P lam0 loVal hiVal hlo hhi hcurv R M_lam0)
    {a : Fin P.p → NodeState} (hleaf : ∀ j : Fin P.p, a j ≠ .undec)
    {θ : RVec P.n} (hθ : ∀ i : Fin P.n, (θ i).abs ≤ l0LeafMrHat R)
    {dfLo flLo cjHi rBase rD : BitVec 64}
    (hdfF : f64IsFinite dfLo = true) (hflF : f64IsFinite flLo = true)
    (hcjF : f64IsFinite cjHi = true)
    (hBase : floatResultRel .d (UnpackedFloat.add .binary64
      (unpackFloat .d dfLo) (unpackFloat .d flLo)) rBase)
    (hD : floatResultRel .d (UnpackedFloat.sub .binary64
      (unpackFloat .d (ivNextDn rBase)) (unpackFloat .d cjHi)) rD)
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
      (f64ValRat dfLo).abs ≤ M_df + dualFitErr)
    (hflLo :
      let M_l0s := (P.p : Rat) * M_lam0
      let lam0Err := (P.p : Rat) * (8 * u64 * M_l0s + 8 * eta64)
      finSum (fun j => if a j = .fixed1 then lam0 j else 0) - lam0Err ≤ f64ValRat flLo ∧
      f64ValRat flLo ≤ finSum (fun j => if a j = .fixed1 then lam0 j else 0))
    (hcjHi :
      let B := P.toBwenProblem loVal hiVal hlo hhi hcurv
      let M_v := (P.n : Rat) * R.M_X * l0LeafMrHat R
      let M_cj1 := (M_v + l0LeafDualDotErr R + R.M_lam) * R.M_β +
        ratSq (R.M_ρ * R.M_β + 4 * u64 * R.M_ρ * R.M_β + 4 * eta64) / R.ρMin +
        l0LeafHalfConjErr R
      let conjErr := (P.p : Rat) *
        (l0LeafHalfConjErr R + 8 * u64 * ((P.p : Rat) * M_cj1) + 8 * eta64)
      0 ≤ f64ValRat cjHi ∧
      f64ValRat cjHi ≤
        finSum (fun j => if a j = .fixed1 then B.conjCoord j (P.xtVec θ j) else 0) + conjErr) :
    let Pl0 := toL0BwenProb P lam0 hL0 loVal hiVal hlo hhi hcurv
    f64IsFinite (ivNextDn rBase) = true ∧ f64IsFinite (ivNextDn rD) = true ∧
    (f64ValRat (ivNextDn rD)).abs ≤ pow2Z 1018 ∧
    Pl0.nodeDualObj a θ - l0LeafDualFpErr R M_lam0 ≤ f64ValRat (ivNextDn rD) := by
  intro Pl0; let B := P.toBwenProblem loVal hiVal hlo hhi hcurv
  let M_rh := l0LeafMrHat R; let M_yt := (P.n : Rat) * R.M_y * M_rh
  let ytErr := (P.n : Rat) * (20 * u64 * M_yt + 20 * eta64); let M_tt := (P.n : Rat) * ratSq M_rh
  let ttErr := (P.n : Rat) * (20 * u64 * M_tt + 20 * eta64)
  let halfTtErr := (1 / 2) * ttErr + 4 * u64 * ((1 / 2) * (M_tt + ttErr)) + 4 * eta64
  let M_df := M_yt + ytErr + (1 / 2) * (M_tt + ttErr) + halfTtErr
  let dualFitErr := ytErr + halfTtErr + 4 * u64 * M_df + 4 * eta64
  let M_l0s := (P.p : Rat) * M_lam0; let lam0Err := (P.p : Rat) * (8 * u64 * M_l0s + 8 * eta64)
  let M_v := (P.n : Rat) * R.M_X * M_rh
  let M_cj1 := (M_v + l0LeafDualDotErr R + R.M_lam) * R.M_β +
    ratSq (R.M_ρ * R.M_β + 4 * u64 * R.M_ρ * R.M_β + 4 * eta64) / R.ρMin +
    l0LeafHalfConjErr R
  let conjErr := (P.p : Rat) * (l0LeafHalfConjErr R + 8 * u64 * ((P.p : Rat) * M_cj1) + 8 * eta64)
  let M_base := M_df + dualFitErr + M_l0s + lam0Err
  let baseErr := dualFitErr + lam0Err + 4 * u64 * M_base + 4 * eta64
  let M_D := M_base + baseErr + (P.p : Rat) * M_cj1 + conjErr
  have ⟨⟨_, _, _, _, _, hMdfNN, hdfENN⟩, ⟨_, _, _, hMdf851, hDfErr852⟩⟩ :=
    ldm_fit_envelopes R hL0.2.2.1
  have hEnv := l0_dual_mcj_envelopes R hL0.2.2.1 hReg.1 (hReg.2.1 ▸ R.hNoOverflow.2.2.2.2.2.1)
  have hhcNN : 0 ≤ l0LeafHalfConjErr R := hEnv.2.1; have hMcjNN : 0 ≤ M_cj1 := hEnv.2.2.1
  have hhc962 : l0LeafHalfConjErr R ≤ pow2Z 962 := hEnv.2.2.2.2.2.1
  have hMcj1003 : M_cj1 ≤ pow2Z 1003 := hEnv.2.2.2.2.2.2
  have hpLe4096 : (P.p : Rat) ≤ pow2Z 12 := maxP_le_pow2Z12 hL0.2.2.1
  have hMl0sNN : 0 ≤ M_l0s := r_mn r_nn hReg.2.2.1
  have hl0ENN : 0 ≤ lam0Err := r_mn r_nn (r_an (r_mn (r_cu_nn 8) hMl0sNN) (r_ce_nn 8))
  have hMbaseNN : 0 ≤ M_base := r_an (r_an (r_an hMdfNN hdfENN) hMl0sNN) hl0ENN
  have hflSumLe : finSum (fun j => if a j = .fixed1 then lam0 j else 0) ≤ M_l0s := by
    have h1 : finSum (fun j => if a j = .fixed1 then lam0 j else 0) ≤
        finSum (fun _ : Fin P.p => M_lam0) :=
      finSum_le fun j => by split; exact hReg.2.2.2.2 j; exact hReg.2.2.1
    rwa [finSum_const] at h1
  have hflSumNN : 0 ≤ finSum (fun j => if a j = .fixed1 then lam0 j else 0) :=
    finSum_nonneg fun j => by split; exact (hL0.2.2.2 j).2.2; exact Rat.le_refl
  have hflAbs : (f64ValRat flLo).abs ≤ M_l0s + lam0Err :=
    r_abs_of_band (by rw [r_abs_of_nonneg hflSumNN]; exact hflSumLe)
      hflLo.1 (r_tr hflLo.2 (r_le_add_r hl0ENN))
  have hBaseAbs : (f64ValRat dfLo + f64ValRat flLo).abs ≤ M_base := by
    rw [show M_base = (M_df + dualFitErr) + (M_l0s + lam0Err) by dsimp only [M_base]; ac_rfl]
    exact r_abs_add hdfLo.2 hflAbs
  have hMbase854 : M_base ≤ pow2Z 854 := by
    have hMl0s212 : M_l0s ≤ pow2Z 212 := p2_m r_nn hReg.2.2.1 hpLe4096 hReg.2.2.2.1 212 rfl
    have hl0E212 : lam0Err ≤ pow2Z 212 := by
      have ha := p2_m (r_cu_nn 8) hMl0sNN p2_8u_le hMl0s212 162 rfl
      have hb := p2_s ha p2_8e_le 163 rfl; have hnn := r_an (r_mn (r_cu_nn 8) hMl0sNN) (r_ce_nn 8)
      exact r_tr (p2_m r_nn hnn hpLe4096 hb 175 rfl) (pow2Z_le_of_le (by decide))
    have ha := p2_s hMdf851 hDfErr852 853 rfl; have hb := p2_s hMl0s212 hl0E212 213 rfl
    rw [show M_base = (M_df + dualFitErr) + (M_l0s + lam0Err) by dsimp only [M_base]; ac_rfl]
    exact p2_s ha hb 854 rfl
  have ⟨hbF, hbU, hbL⟩ := ivNextDn_fadd_tight hdfF hflF hBase
    (r_tr hBaseAbs (r_tr hMbase854 (pow2Z_le_of_le (by decide))))
  have h4uBase := r_ml hBaseAbs (r_cu_nn 4)
  have hBaseValAbs : (f64ValRat (ivNextDn rBase)).abs ≤ M_base + baseErr := by
    have herr : 4 * u64 * (f64ValRat dfLo + f64ValRat flLo).abs + 4 * eta64 ≤ baseErr :=
      r_tr (r_ar h4uBase)
        (by dsimp only [baseErr]; rw [Rat.add_assoc]; exact r_le_add_l (r_an hdfENN hl0ENN))
    have hbENN : 0 ≤ baseErr := r_tr (r_an (r_mn (r_cu_nn 4) (rat_abs_nonneg _)) (r_ce_nn 4)) herr
    exact r_abs_of_band hBaseAbs (r_tr (r_sub_le Rat.le_refl herr) hbL)
      (r_tr hbU (r_le_add_r hbENN))
  have hConjExactLe : finSum (fun j => if a j = .fixed1 then B.conjCoord j (P.xtVec θ j) else 0) ≤
      (P.p : Rat) * M_cj1 := by
    have h1 : finSum (fun j => if a j = .fixed1 then B.conjCoord j (P.xtVec θ j) else 0) ≤
        finSum (fun _ : Fin P.p => M_cj1) := finSum_le fun q => by
        split
        · exact r_tr (r_le_add_r hhcNN) (bwen_conjCoord_le_mcj1 hL0 hReg hθ q).2
        · exact hMcjNN
    rwa [finSum_const] at h1
  have hSubAbs : (f64ValRat (ivNextDn rBase) - f64ValRat cjHi).abs ≤ M_D := by
    have hcjAbs : (f64ValRat cjHi).abs ≤ (P.p : Rat) * M_cj1 + conjErr := by
      rw [r_abs_of_nonneg hcjHi.1]; exact r_tr hcjHi.2 (r_ar hConjExactLe)
    rw [show M_D = (M_base + baseErr) + ((P.p : Rat) * M_cj1 + conjErr) by
      dsimp only [M_D]; ac_rfl]
    exact r_abs_sub hBaseValAbs hcjAbs
  have hMD1017 : M_D ≤ pow2Z 1017 := by
    have hBaseErr855 : baseErr ≤ pow2Z 855 := by
      have h1 : dualFitErr + lam0Err ≤ pow2Z 854 := r_tr (by
          rw [show M_base = (M_df + M_l0s) + (dualFitErr + lam0Err) by dsimp only [M_base]; ac_rfl]
          exact r_le_add_l (r_an hMdfNN hMl0sNN)) hMbase854
      have h2 : 4 * u64 * M_base + 4 * eta64 ≤ pow2Z 854 := by
        have ha : 4 * u64 * M_base ≤ pow2Z 853 := by
          have hm := r_tr (r_mr p2_4u_le_half hMbaseNN) (r_ml hMbase854 (r_frac_nn 1 2))
          rwa [show pow2Z 854 = 2 * pow2Z 853 by rw [← pow2Z_add_one]; rfl, r_half_mul_two] at hm
        exact p2_s ha p2_4e_le 854 rfl
      dsimp only [baseErr]; rw [Rat.add_assoc]; exact p2_s h1 h2 855 rfl
    have hBaseTot856 := p2_s hMbase854 hBaseErr855 856 rfl
    have hpMcj1015 : (P.p : Rat) * M_cj1 ≤ pow2Z 1015 :=
      p2_m r_nn hMcjNN hpLe4096 hMcj1003 1015 rfl
    have hConjErr990 : conjErr ≤ pow2Z 990 := by
      have ha := p2_m (r_cu_nn 8) (r_mn r_nn hMcjNN) p2_8u_le hpMcj1015 965 rfl
      have hb := p2_s ha p2_8e_le 966 rfl; have hc := p2_s hhc962 hb 967 rfl
      rw [← Rat.add_assoc] at hc
      have hnn := r_an (r_an hhcNN (r_mn (r_cu_nn 8) (r_mn (@r_nn P.p) hMcjNN))) (r_ce_nn 8)
      exact r_tr (p2_m r_nn hnn hpLe4096 hc 979 rfl) (pow2Z_le_of_le (by decide))
    have hcTot1016 := p2_s hpMcj1015 hConjErr990 1016 rfl
    rw [show M_D = (M_base + baseErr) + ((P.p : Rat) * M_cj1 + conjErr) by
      dsimp only [M_D]; ac_rfl]
    exact p2_s hBaseTot856 hcTot1016 1017 rfl
  have ⟨hdF, hdU, hdL⟩ := ivNextDn_fsub_tight hbF hcjF hD
    (r_tr hSubAbs (r_tr hMD1017 (pow2Z_le_of_le (by decide))))
  have h4uMD := r_ml hSubAbs (r_cu_nn 4)
  have hDAbs1018 : (f64ValRat (ivNextDn rD)).abs ≤ pow2Z 1018 := by
    have hMDNN : 0 ≤ M_D := r_tr (rat_abs_nonneg _) hSubAbs
    have herr : 4 * u64 * (f64ValRat (ivNextDn rBase) - f64ValRat cjHi).abs + 4 * eta64 ≤
        (1 / 2) * M_D + 4 * eta64 := r_ar
        (r_tr h4uMD (r_mr p2_4u_le_half hMDNN))
    have herrNN : 0 ≤ (1 / 2) * M_D + 4 * eta64 := r_an (r_mn (r_frac_nn 1 2) hMDNN) (r_ce_nn 4)
    have hband := r_abs_of_band hSubAbs (r_tr (r_sub_le Rat.le_refl herr) hdL)
      (r_tr hdU (r_le_add_r herrNN))
    have h3h : M_D + (1 / 2) * M_D ≤ (3 / 2) * pow2Z 1017 := by
      rw [r_add_half]; exact r_ml hMD1017 (r_frac_nn 3 2)
    exact r_tr hband (by
      rw [← Rat.add_assoc]
      exact p2_add_3half_half h3h (p2_half_of_le p2_4e_le (b := 1017) rfl) rfl)
  have hNodeEq : Pl0.nodeDualObj a θ = dot P.y θ - (1 / 2) * normSq θ +
      finSum (fun j => if a j = .fixed1 then lam0 j else 0) -
      finSum (fun j => if a j = .fixed1 then B.conjCoord j (P.xtVec θ j) else 0) := by
    unfold L0BwenProb.nodeDualObj
    have hc : finSum (fun j : Fin P.p => Pl0.nodeConjCoord j (a j) (Pl0.xtVec θ j)) =
        finSum (fun j : Fin P.p => if a j = .fixed1 then B.conjCoord j (P.xtVec θ j) else 0) -
        finSum (fun j : Fin P.p => if a j = .fixed1 then lam0 j else 0) := by
      rw [← finSum_sub]; refine finSum_congr fun j => ?_
      unfold L0BwenProb.nodeConjCoord
      cases ha : a j with
      | fixed0 => simp [Rat.sub_self]
      | fixed1 => rfl
      | undec => exact absurd ha (hleaf j)
    change dot P.y θ - (1 / 2) * normSq θ - _ = _
    rw [hc]; simp only [Rat.sub_eq_add_neg, Rat.neg_add, Rat.neg_neg]; ac_rfl
  refine ⟨hbF, hdF, hDAbs1018, ?_⟩
  rw [hNodeEq]
  have hBaseLo : dot P.y θ - (1 / 2) * normSq θ +
      finSum (fun j => if a j = .fixed1 then lam0 j else 0) - baseErr ≤
      f64ValRat (ivNextDn rBase) := by
    have h1 := r_add_le hdfLo.1 hflLo.1; have h2 := r_tr (r_sub_le h1 (r_ar h4uBase)) hbL
    rwa [show dot P.y θ - (1 / 2) * normSq θ - dualFitErr +
      (finSum (fun j => if a j = .fixed1 then lam0 j else 0) - lam0Err) -
      (4 * u64 * M_base + 4 * eta64) =
      dot P.y θ - (1 / 2) * normSq θ +
      finSum (fun j => if a j = .fixed1 then lam0 j else 0) - baseErr by
      dsimp only [baseErr]; simp only [Rat.sub_eq_add_neg, Rat.neg_add]; ac_rfl] at h2
  have hDLo : dot P.y θ - (1 / 2) * normSq θ +
      finSum (fun j => if a j = .fixed1 then lam0 j else 0) -
      finSum (fun j => if a j = .fixed1 then B.conjCoord j (P.xtVec θ j) else 0) -
      (baseErr + conjErr + 4 * u64 * M_D + 4 * eta64) ≤ f64ValRat (ivNextDn rD) := by
    have h1 := r_sub_le hBaseLo hcjHi.2; have h2 := r_tr (r_sub_le h1 (r_ar h4uMD)) hdL
    rwa [show dot P.y θ - (1 / 2) * normSq θ +
      finSum (fun j => if a j = .fixed1 then lam0 j else 0) - baseErr -
      (finSum (fun j => if a j = .fixed1 then B.conjCoord j (P.xtVec θ j) else 0) + conjErr) -
      (4 * u64 * M_D + 4 * eta64) =
      dot P.y θ - (1 / 2) * normSq θ +
      finSum (fun j => if a j = .fixed1 then lam0 j else 0) -
      finSum (fun j => if a j = .fixed1 then B.conjCoord j (P.xtVec θ j) else 0) -
      (baseErr + conjErr + 4 * u64 * M_D + 4 * eta64) by
      simp only [Rat.sub_eq_add_neg, Rat.neg_add]; ac_rfl] at h2
  exact hDLo

end

#assert_std3 l0HalfConjExact_max_eq_conjCoord
#assert_std3 l0HalfConjExact_mono_lip
#assert_std3 iv_signed_dn_step
#assert_std3 iv_signed_up_step
#assert_std3 leaf_dual_fit_final_step
#assert_std3 leaf_dual_barc_prep
#assert_std3 leaf_dual_conj_sum_step
#assert_std3 leaf_dual_final_step

end LeanQbe.T.Examples.NumOpt.Proofs.L0Solver.LeafDualMath
