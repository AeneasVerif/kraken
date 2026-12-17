/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.NumOpt.Proofs.L0.L0Card.CompleteSpecs
public import LeanQbe.T.Examples.NumOpt.Spec.L0.L0RscAndCoercive
public import LeanQbe.T.Examples.NumOpt.Proofs.Convex.DualGap.DualHalfCoordComp
import LeanQbe.T.Examples.NumOpt.Proofs.L0.L0Card.LeafCcdCardMath
import LeanQbe.T.Examples.NumOpt.Proofs.L0.L0Solver.LeafMath
import LeanQbe.T.Examples.NumOpt.Proofs.L0.L0Solver.LeafPrimalBound
import LeanQbe.T.Examples.NumOpt.Proofs.L0.L0Solver.LeafCcdMath
meta import LeanQbe.T.Native.Std3Guard

/-!
# `NumOpt.Proofs.L0Card.RelaxedCoordMath`: Shared Support-`K` Drift, Dual, & RN-Even Step Math

Pure (`<= std3`, zero `sorry`, zero legacy tactics, zero C0 stepping) support-`K` building blocks
shared by BOTH `RelaxedPolyKMath.lean` (`ρ > 0` polynomial + support-`K`) AND `RelaxedRscMath.lean`
(`ρ = 0` Pure BSS under `RestrictedStrongConvex P K μK`):
1. `l0CardDriftK`, `l0CardEpsCoordK` (parameterized by `cMin ≥ 2^-200`), `l0CardDualFpErrK`
   (matching `bwenCoordConjHiPGenCompSpec`, ZERO `p`, works at `ρ = 0`!).
2. `l0_card_k_coord_curv_g_prox` & `l0_card_k_res_add_step` (RN-even active coordinate update &
   residual update for BOTH `cMin = Rg.ρMin` and `cMin = μK` at `ρ = 0`!).
3. Shared `card_penCoord_diff_le`, `leaf_res_abs_le_MrK`, `leaf_obj_sub_of_supported`, and
   nonnegativity helpers for `l0LeafPrimalFpErrK`, `l0CardDualFpErrK`, `l0CardNudgeErr`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.NumOpt.Proofs.L0Card.RelaxedCoordMath

open LeanQbe.T LeanQbe.T.FC FC.Head Float.Model
open LeanQbe.T.Examples.NumOpt.Spec
open LeanQbe.T.Examples.NumOpt.Proofs
open LeanQbe.T.Examples.NumOpt.Proofs.DualGap.DualHalfCoordComp
open LeanQbe.T.Examples.NumOpt.Proofs.L0CardSpecs
open LeanQbe.T.Examples.NumOpt.Proofs.L0Card.CompleteSpecs
open LeanQbe.T.Examples.NumOpt.Proofs.L0Card.LeafCcdCardMath
open LeanQbe.T.Examples.NumOpt.Proofs.L0Solver.LeafMath
open LeanQbe.T.Examples.NumOpt.Proofs.L0Solver.LeafPrimalBound
open LeanQbe.T.Examples.NumOpt.Proofs.L0Solver.LeafCcdMath

@[expose] public section

/-! ## 1. Support-`K` Drift, Coord Rounding, & Outward Dual-Lower Definitions -/

/-- Support-`K` in-sweep residual drift after `t` active (`FIXED1`) updates following a per-sweep
sparse column-major refresh (`l0LeafDeltaR0K`). -/
def l0CardDriftK (K t : Nat) (M_y M_X M_β : Rat) : Rat :=
  ratPow (1 + u64) t *
    (l0LeafDeltaR0K K M_y M_X M_β + (t : Rat) * (8 * u64 * l0LeafMrK K M_y M_X M_β + 2 * eta64))

/-- Support-`K` per-coordinate RN-even rounding error parameterized by `cMin` (`ρMin` for `ρ > 0`,
`μK` for `ρ = 0` Pure BSS RSC). Matches `l0LeafECycK`'s `ec` identically when `cMin = ρMin`. -/
def l0CardEpsCoordK (n K : Nat) (M_X M_y M_β _M_lam M_ρ cMin : Rat) : Rat :=
  let MrK := l0LeafMrK K M_y M_X M_β
  let cMax := l0LeafCMax n M_X M_ρ
  let mg := (n : Rat) * ratSq M_X * M_β + (n : Rat) * M_X * MrK
  let dCol := 2 * (n : Rat) * (n : Rat) * u64 * ratSq M_X + 2 * (n : Rat) * eta64
  let dA := (1 + u64) * dCol + u64 * cMax
  let dDiag := (1 + u64) * dCol * M_β + u64 * (n : Rat) * ratSq M_X * M_β + eta64
  let dDot := 2 * (n : Rat) * (n : Rat) * u64 * M_X * l0LeafMrHatK K M_y M_X M_β +
    2 * (n : Rat) * eta64
  let dC := (1 + u64) * (dDot + (n : Rat) * M_X * l0LeafDeltaRMaxK K M_y M_X M_β + dDiag) + u64 * mg
  ((2 + u64) * u64 * (mg + dC) + dC) / (cMin / 2) + (mg * dA) / ((cMin / 2) * cMin) + eta64

/-- Support-`K` correlation bound `M_v = n * M_X * MrHatK` for `bwenCoordConjHiPGenCompSpec`. -/
def l0CardDualMvK (n K : Nat) (M_X M_y M_β : Rat) : Rat :=
  (n : Rat) * M_X * l0LeafMrHatK K M_y M_X M_β

/-- Support-`K` `iv_dot_f64` correlation half-width `δ_v` (ZERO `p`!). -/
def l0CardDualDvK (n K : Nat) (M_X M_y M_β : Rat) : Rat :=
  32 * (n : Rat) * u64 * l0CardDualMvK n K M_X M_y M_β + 32 * (n : Rat) * eta64

/-- Support-`K` per-coordinate conjugate rounding overhead from `bwenCoordConjHiPGenCompSpec`
(ZERO `p`, works at BOTH `ρ > 0` AND `ρ = 0` Pure BSS!). -/
def l0CardDualConjDeltaK (n K : Nat) (M_X M_y M_β M_lam M_ρ : Rat) : Rat :=
  coordConjDeltaGen M_β M_lam M_ρ (l0CardDualMvK n K M_X M_y M_β) (l0CardDualDvK n K M_X M_y M_β)

/-- Support-`K` total outward dual-lower error (`bwen_l0_card_compute_conj` +
`bwen_l0_card_node_dual_lower` at `u = 0, k1 ≤ K`, ZERO `p`, works at `ρ = 0` Pure BSS!). -/
def l0CardDualFpErrK (n K : Nat) (M_X M_y M_β M_lam M_ρ M_lam0 : Rat) : Rat :=
  let M_rh := l0LeafMrHatK K M_y M_X M_β
  let M_df := (n : Rat) * (M_y * M_rh + ratSq M_rh)
  let M_v := l0CardDualMvK n K M_X M_y M_β
  let δ_c := l0CardDualConjDeltaK n K M_X M_y M_β M_lam M_ρ
  let M_cj := (K : Rat) * (M_β * (M_v + M_lam) + M_ρ * ratSq M_β)
  let M_l0 := (K : Rat) * M_lam0
  let E_df := 128 * ((n : Rat) + 1) * u64 * M_df + 128 * ((n : Rat) + 1) * eta64
  let E_l0 := (K : Rat) * (8 * u64 * M_l0 + 8 * eta64)
  let E_cj := 2 * (K : Rat) * δ_c + 64 * ((K : Rat) + 1) * u64 * M_cj + 64 * ((K : Rat) + 1) * eta64
  let M_base := M_df + E_df + M_l0 + E_l0
  E_df + E_l0 + E_cj + 4 * u64 * M_base + 4 * eta64 + 4 * u64 * (M_base + M_cj + E_cj) + 4 * eta64

end

private local instance : Std.Associative (α := Rat) (· + ·) := ⟨Rat.add_assoc⟩
private local instance : Std.Commutative (α := Rat) (· + ·) := ⟨Rat.add_comm⟩
private local instance : Std.Associative (α := Rat) (· * ·) := ⟨Rat.mul_assoc⟩
private local instance : Std.Commutative (α := Rat) (· * ·) := ⟨Rat.mul_comm⟩

private abbrev r_u : (0 : Rat) ≤ u64 := Rat.le_of_lt u64_pos
private abbrev r_e : (0 : Rat) ≤ eta64 := Rat.le_of_lt eta64_pos
private abbrev r_nn (n : Nat) : (0 : Rat) ≤ (n : Rat) := Rat.natCast_nonneg
private abbrev r_tr {a b c : Rat} (h1 : a ≤ b) (h2 : b ≤ c) : a ≤ c := Rat.le_trans h1 h2
private abbrev r_an {a b : Rat} (ha : 0 ≤ a) (hb : 0 ≤ b) : 0 ≤ a + b := Rat.add_nonneg ha hb
private abbrev r_mn {a b : Rat} (ha : 0 ≤ a) (hb : 0 ≤ b) : 0 ≤ a * b := Rat.mul_nonneg ha hb
private abbrev r_al {a b c : Rat} (h : a ≤ b) : c + a ≤ c + b := Rat.add_le_add_left.mpr h
private abbrev r_ar {a b c : Rat} (h : a ≤ b) : a + c ≤ b + c := Rat.add_le_add_right.mpr h
private abbrev r_ml {a b c : Rat} (h : a ≤ b) (hc : 0 ≤ c) : c * a ≤ c * b :=
  Rat.mul_le_mul_of_nonneg_left h hc
private abbrev r_mr {a b c : Rat} (h : a ≤ b) (hc : 0 ≤ c) : a * c ≤ b * c :=
  Rat.mul_le_mul_of_nonneg_right h hc
private theorem r_add {a b c d : Rat} (h1 : a ≤ b) (h2 : c ≤ d) : a + c ≤ b + d :=
  r_tr (r_ar h1) (r_al h2)
private theorem r_add3 {a1 a2 a3 b1 b2 b3 : Rat} (h1 : a1 ≤ b1) (h2 : a2 ≤ b2) (h3 : a3 ≤ b3) :
    a1 + a2 + a3 ≤ b1 + b2 + b3 := r_add (r_add h1 h2) h3
private theorem r_sub {a b c d : Rat} (h1 : a ≤ b) (h2 : d ≤ c) : a - c ≤ b - d := by
  rw [Rat.sub_eq_add_neg, Rat.sub_eq_add_neg]; exact r_add h1 (Rat.neg_le_neg h2)
private theorem r_le_add_r {a b : Rat} (hb : 0 ≤ b) : a ≤ a + b := by
  have h := r_al (c := a) hb; rwa [Rat.add_zero] at h
private theorem r_le_add_l {a b : Rat} (ha : 0 ≤ a) : b ≤ a + b := by
  have h := r_ar (c := b) ha; rwa [Rat.zero_add] at h
private theorem r_sub_mul (a b c : Rat) : (a - b) * c = a * c - b * c := by
  rw [Rat.sub_eq_add_neg, Rat.add_mul, Rat.neg_mul, ← Rat.sub_eq_add_neg]
private theorem r_mul_sub (a b c : Rat) : a * (b - c) = a * b - a * c := by
  rw [Rat.sub_eq_add_neg, Rat.mul_add, Rat.mul_neg, ← Rat.sub_eq_add_neg]
private theorem r_neg_sub (a b : Rat) : -(a - b) = b - a := by
  rw [Rat.sub_eq_add_neg, Rat.sub_eq_add_neg, Rat.neg_add, Rat.neg_neg, Rat.add_comm]
private theorem r_add_sub_cancel (a b : Rat) : a - b + b = a := by
  rw [Rat.sub_eq_add_neg, Rat.add_assoc, Rat.neg_add_cancel, Rat.add_zero]
private theorem r_sub_tri (a b c : Rat) : (a - b) + (b - c) = a - c := by
  rw [Rat.sub_eq_add_neg, Rat.sub_eq_add_neg, Rat.sub_eq_add_neg,
    show a + -b + (b + -c) = a + (-b + b) + -c by ac_rfl, Rat.neg_add_cancel, Rat.add_zero]
private theorem r_le1_mul {a b : Rat} (ha : a ≤ 1) (hb : 0 ≤ b) : a * b ≤ b := by
  have h := r_mr ha hb; rwa [Rat.one_mul] at h
private theorem r_1le_mul {a b : Rat} (ha : 1 ≤ a) (hb : 0 ≤ b) : b ≤ a * b := by
  have h := r_mr ha hb; rwa [Rat.one_mul] at h
private theorem r_nle (a b : Nat) (h : Nat.ble a b = true) :
    OfNat.ofNat (α := Rat) a ≤ OfNat.ofNat b := Rat.natCast_le_natCast.mpr (Nat.le_of_ble_eq_true h)
private theorem r_nlt (a b : Nat) (h : Nat.ble (a + 1) b = true) :
    OfNat.ofNat (α := Rat) a < OfNat.ofNat b :=
  Rat.natCast_lt_natCast.mpr (Nat.le_of_ble_eq_true h)
private theorem r_nadd (a b c : Nat) (h : (a + b == c) = true) :
    OfNat.ofNat (α := Rat) a + OfNat.ofNat b = OfNat.ofNat c := by
  change (a : Rat) + (b : Rat) = (c : Rat); rw [← Rat.natCast_add, beq_iff_eq.mp h]
private theorem r_nmul (a b c : Nat) (h : (a * b == c) = true) :
    OfNat.ofNat (α := Rat) a * OfNat.ofNat b = OfNat.ofNat c := by
  change (a : Rat) * (b : Rat) = (c : Rat); rw [← Rat.natCast_mul, beq_iff_eq.mp h]
private theorem r_qnn (a b : Nat) (hb : Nat.ble 1 b = true) :
    (0 : Rat) ≤ OfNat.ofNat a / OfNat.ofNat b :=
  rat_div_nonneg Rat.natCast_nonneg (Rat.natCast_pos.mpr (Nat.le_of_ble_eq_true hb))
private theorem r_qle (a b c d : Nat)
    (h : (Nat.ble 1 b && Nat.ble 1 d && Nat.ble (a * d) (c * b)) = true) :
    OfNat.ofNat (α := Rat) a / OfNat.ofNat b ≤ OfNat.ofNat c / OfNat.ofNat d := by
  have ⟨h1, h3⟩ := Bool.and_eq_true_iff.mp h; have ⟨hb, hd⟩ := Bool.and_eq_true_iff.mp h1
  change (a : Rat) / (b : Rat) ≤ (c : Rat) / (d : Rat)
  rw [rat_div_le_iff (Rat.natCast_pos.mpr (Nat.le_of_ble_eq_true hb)),
    show (c : Rat) / (d : Rat) * (b : Rat) = ((c : Rat) * (b : Rat)) / (d : Rat) by
      rw [Rat.div_def, Rat.div_def]; ac_rfl,
    rat_le_div_iff (Rat.natCast_pos.mpr (Nat.le_of_ble_eq_true hd)),
    ← Rat.natCast_mul, ← Rat.natCast_mul]
  exact Rat.natCast_le_natCast.mpr (Nat.le_of_ble_eq_true h3)
private theorem r_qle_n (a b c : Nat) (h : (Nat.ble 1 b && Nat.ble a (c * b)) = true) :
    OfNat.ofNat (α := Rat) a / OfNat.ofNat b ≤ OfNat.ofNat c := by
  have ⟨hb, hle⟩ := Bool.and_eq_true_iff.mp h; change (a : Rat) / (b : Rat) ≤ (c : Rat)
  rw [rat_div_le_iff (Rat.natCast_pos.mpr (Nat.le_of_ble_eq_true hb)), ← Rat.natCast_mul]
  exact Rat.natCast_le_natCast.mpr (Nat.le_of_ble_eq_true hle)
private theorem r_qeq_n (a b c : Nat) (h : (Nat.ble 1 b && (a == c * b)) = true) :
    OfNat.ofNat (α := Rat) a / OfNat.ofNat b = OfNat.ofNat c := by
  have ⟨hb, heq⟩ := Bool.and_eq_true_iff.mp h; change (a : Rat) / (b : Rat) = (c : Rat)
  have h1 : (a : Rat) = (c : Rat) * (b : Rat) := by rw [← Rat.natCast_mul, beq_iff_eq.mp heq]
  rw [h1, Rat.mul_div_cancel (Rat.ne_of_gt (Rat.natCast_pos.mpr (Nat.le_of_ble_eq_true hb)))]
private theorem r_qeq (a b c d : Nat)
    (h : (Nat.ble 1 b && Nat.ble 1 d && (a * d == c * b)) = true) :
    OfNat.ofNat (α := Rat) a / OfNat.ofNat b = OfNat.ofNat c / OfNat.ofNat d := by
  have ⟨h1, heq⟩ := Bool.and_eq_true_iff.mp h; have ⟨hb, hd⟩ := Bool.and_eq_true_iff.mp h1
  exact Rat.le_antisymm
    (r_qle a b c d (Bool.and_eq_true_iff.mpr
      ⟨h1, Nat.ble_eq.mpr (Nat.le_of_eq (beq_iff_eq.mp heq))⟩))
    (r_qle c d a b (Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨hd, hb⟩,
      Nat.ble_eq.mpr (Nat.le_of_eq (beq_iff_eq.mp heq).symm)⟩))
private theorem r_qmul_n (a b c d : Nat) (h : (Nat.ble 1 b && (a * c == d * b)) = true) :
    OfNat.ofNat (α := Rat) a / OfNat.ofNat b * OfNat.ofNat c = OfNat.ofNat d := by
  change (a : Rat) / (b : Rat) * (c : Rat) = (d : Rat)
  rw [Rat.div_def, Rat.mul_assoc, Rat.mul_comm ((b : Rat)⁻¹), ← Rat.mul_assoc, ← Rat.div_def,
    ← Rat.natCast_mul]; exact r_qeq_n (a * c) b d h
private theorem r_qmul_q (a b c d e f : Nat)
    (h : (Nat.ble 1 b && Nat.ble 1 d && Nat.ble 1 f && (a * c * f == e * (b * d))) = true) :
    OfNat.ofNat (α := Rat) a / OfNat.ofNat b * (OfNat.ofNat c / OfNat.ofNat d) =
    OfNat.ofNat e / OfNat.ofNat f := by
  have ⟨h1, heq⟩ := Bool.and_eq_true_iff.mp h
  have ⟨h2, hf⟩ := Bool.and_eq_true_iff.mp h1; have ⟨hb, hd⟩ := Bool.and_eq_true_iff.mp h2
  have hbP := Rat.natCast_pos.mpr (Nat.le_of_ble_eq_true hb)
  have hdP := Rat.natCast_pos.mpr (Nat.le_of_ble_eq_true hd)
  have hfP := Rat.natCast_pos.mpr (Nat.le_of_ble_eq_true hf)
  change (a : Rat) / (b : Rat) * ((c : Rat) / (d : Rat)) = (e : Rat) / (f : Rat)
  have hL : (a : Rat) / (b : Rat) * ((c : Rat) / (d : Rat)) *
      ((b : Rat) * (d : Rat) * (f : Rat)) = ((a * c * f : Nat) : Rat) := by
    rw [Rat.div_def, Rat.div_def,
      show (a : Rat) * (b : Rat)⁻¹ * ((c : Rat) * (d : Rat)⁻¹) *
        ((b : Rat) * (d : Rat) * (f : Rat)) =
        (a : Rat) * (c : Rat) * (f : Rat) * ((b : Rat)⁻¹ * (b : Rat)) *
        ((d : Rat)⁻¹ * (d : Rat)) by ac_rfl,
      Rat.inv_mul_cancel _ (Rat.ne_of_gt hbP), Rat.inv_mul_cancel _ (Rat.ne_of_gt hdP),
      Rat.mul_one, Rat.mul_one, ← Rat.natCast_mul, ← Rat.natCast_mul]
  have hR : (e : Rat) / (f : Rat) * ((b : Rat) * (d : Rat) * (f : Rat)) =
      ((e * (b * d) : Nat) : Rat) := by
    rw [Rat.div_def,
      show (e : Rat) * (f : Rat)⁻¹ * ((b : Rat) * (d : Rat) * (f : Rat)) =
        (e : Rat) * ((b : Rat) * (d : Rat)) * ((f : Rat)⁻¹ * (f : Rat)) by ac_rfl,
      Rat.inv_mul_cancel _ (Rat.ne_of_gt hfP), Rat.mul_one, ← Rat.natCast_mul, ← Rat.natCast_mul]
  have hne := Rat.ne_of_gt (rat_mul_pos (rat_mul_pos hbP hdP) hfP)
  have hEq : (a : Rat) / (b : Rat) * ((c : Rat) / (d : Rat)) *
      ((b : Rat) * (d : Rat) * (f : Rat)) =
      (e : Rat) / (f : Rat) * ((b : Rat) * (d : Rat) * (f : Rat)) := by
    rw [hL, hR, beq_iff_eq.mp heq]
  have h3 := congrArg (· * ((b : Rat) * (d : Rat) * (f : Rat))⁻¹) hEq
  rwa [Rat.mul_assoc ((a : Rat) / (b : Rat) * ((c : Rat) / (d : Rat))),
    Rat.mul_assoc ((e : Rat) / (f : Rat)), Rat.mul_inv_cancel _ hne,
    Rat.mul_one, Rat.mul_one] at h3
private theorem r_nsub_q (c a b e : Nat)
    (h : (Nat.ble 1 b && Nat.ble a (c * b) && (c * b - a == e)) = true) :
    OfNat.ofNat (α := Rat) c - OfNat.ofNat a / OfNat.ofNat b = OfNat.ofNat e / OfNat.ofNat b := by
  have ⟨h1, heq⟩ := Bool.and_eq_true_iff.mp h; have ⟨hb, hle⟩ := Bool.and_eq_true_iff.mp h1
  have hadd : OfNat.ofNat (α := Rat) e / OfNat.ofNat b + OfNat.ofNat a / OfNat.ofNat b =
      OfNat.ofNat c := by
    have hs : e + a = c * b := by
      rw [← beq_iff_eq.mp heq, Nat.sub_add_cancel (Nat.le_of_ble_eq_true hle)]
    change (e : Rat) / (b : Rat) + (a : Rat) / (b : Rat) = (c : Rat)
    rw [Rat.div_def, Rat.div_def, ← Rat.add_mul, ← Rat.div_def, ← Rat.natCast_add, hs]
    exact r_qeq_n (c * b) b c (Bool.and_eq_true_iff.mpr ⟨hb, beq_iff_eq.mpr rfl⟩)
  rw [← hadd, Rat.sub_eq_add_neg, Rat.add_assoc, Rat.add_neg_cancel, Rat.add_zero]
private theorem r_sub_zero (a : Rat) : a - 0 = a := by
  rw [Rat.sub_eq_add_neg, Rat.neg_zero, Rat.add_zero]
private theorem r_zero_sub (a : Rat) : 0 - a = -a := by
  rw [Rat.sub_eq_add_neg, Rat.zero_add]
private theorem r_div_self {a : Rat} (h : a ≠ 0) : a / a = 1 := by
  rw [Rat.div_def, Rat.mul_inv_cancel _ h]
private theorem r_sub_nn {a b : Rat} (h : b ≤ a) : 0 ≤ a - b := by
  have h1 := r_sub h (Rat.le_refl (a := b)); rwa [Rat.sub_self] at h1
private theorem r_mul_one_div (a b : Rat) : a * (1 / b) = a / b := by
  rw [Rat.div_def, Rat.div_def, Rat.one_mul]
private theorem r_abs_nn {x : Rat} (h : 0 ≤ x) : x.abs = x := by rw [rat_abs_eq, ite_eq_left h]
private theorem r_abs_sub_le (a b : Rat) : (a - b).abs ≤ a.abs + b.abs := by
  rw [Rat.sub_eq_add_neg, ← rat_abs_neg b]; exact rat_abs_add_le a (-b)
private theorem r_p2_nat_le (c k : Nat) (h : Nat.ble c (2 ^ k) = true) :
    OfNat.ofNat (α := Rat) c ≤ pow2Z (k : Int) := by
  change (c : Rat) ≤ pow2Z (k : Int); rw [pow2Z_ofNat_eq k]
  exact Rat.natCast_le_natCast.mpr (Nat.le_of_ble_eq_true h)
private theorem r_p2_scale {x : Rat} (c k : Nat) (e r : Int) (hx : x ≤ pow2Z e)
    (h1 : Nat.ble c (2 ^ k) = true) (h2 : decide ((k : Int) + e ≤ r) = true) :
    OfNat.ofNat c * x ≤ pow2Z r := by
  have h1' : OfNat.ofNat c * x ≤ pow2Z (k : Int) * pow2Z e :=
    r_tr (r_ml hx (r_nle 0 c rfl)) (r_mr (r_p2_nat_le c k h1) (Rat.le_of_lt (pow2Z_pos e)))
  rw [← pow2Z_add] at h1'; exact r_tr h1' (pow2Z_le_of_le (of_decide_eq_true h2))
private theorem r_1u_ge1 : (1 : Rat) ≤ 1 + u64 := r_le_add_r r_u
private theorem r_1u_nn : (0 : Rat) ≤ 1 + u64 := r_an (r_nle 0 1 rfl) r_u
private theorem r_1u_le2 : 1 + u64 ≤ 2 := by
  rw [← r_nadd 1 1 2 rfl]; exact r_al (r_tr u64_le_half (r_qle_n 1 2 1 rfl))
private theorem r_u128 : u64 ≤ 1 / 128 := by
  have h := r_ml u64_mul_32_le_quarter (r_qnn 1 32 rfl)
  rw [← Rat.mul_assoc, r_qmul_n 1 32 32 1 rfl, Rat.one_mul] at h
  exact r_tr h (by rw [r_qmul_q 1 32 1 4 1 128 rfl]; exact Rat.le_refl)
private theorem r_div2_eq (a : Rat) : a / 2 = (1 / 2) * a := by
  rw [Rat.div_def, Rat.div_def, Rat.one_mul, Rat.mul_comm]

public section

/-! ## 2. Basic Envelopes, Nonnegativity, & Penalty Lipschitz Lemmas -/

private theorem ratSoftAsym_abs_le_k {lp ln x : Rat} (hlp : 0 ≤ lp) (hln : 0 ≤ ln) :
    (ratSoftAsym lp ln x).abs ≤ x.abs := by
  unfold ratSoftAsym; rw [rat_abs_eq x]
  by_cases h1 : lp < x
  · have hx0 : 0 ≤ x := Rat.le_of_lt (rat_lt_of_le_of_lt hlp h1)
    simp only [h1, ↓reduceIte, hx0]
    rw [r_abs_nn (r_sub_nn (Rat.le_of_lt h1))]
    have h := r_sub (Rat.le_refl (a := x)) hlp; rwa [r_sub_zero] at h
  · by_cases h2 : x < -ln
    · have hxn : ¬((0 : Rat) ≤ x) := fun hx0 =>
        Rat.lt_irrefl (rat_lt_of_lt_of_le (rat_lt_of_le_of_lt hx0 h2)
          (by have := Rat.neg_le_neg hln; rwa [Rat.neg_zero] at this))
      have hxl : ¬(0 ≤ x + ln) := fun h0 => by
        have hlt := Rat.add_lt_add_right (c := ln).mpr h2
        rw [Rat.neg_add_cancel] at hlt
        exact Rat.lt_irrefl (rat_lt_of_le_of_lt h0 hlt)
      simp only [h1, h2, ↓reduceIte, hxn]
      rw [rat_abs_eq (x + ln), ite_eq_right hxl, Rat.neg_add]
      have h := r_al (c := -x) (Rat.neg_le_neg hln); rwa [Rat.neg_zero, Rat.add_zero] at h
    · simp only [h1, h2, ↓reduceIte, show (0 : Rat).abs = 0 by decide]
      by_cases hx0 : 0 ≤ x
      · simp only [hx0, ↓reduceIte]
      · simp only [hx0, ↓reduceIte]
        have hlt : x < 0 := Rat.not_le.mp hx0
        have h := Rat.neg_le_neg (Rat.le_of_lt hlt); rwa [Rat.neg_zero] at h

private theorem ratPow_ge_one_k (t : Nat) : (1 : Rat) ≤ ratPow (1 + u64) t := by
  induction t with
  | zero => exact Rat.le_refl
  | succ k ih =>
    rw [ratPow_succ]
    exact r_tr ih (r_1le_mul r_1u_ge1 (r_tr (r_nle 0 1 rfl) ih))

private theorem ratPow_mono_k {a b : Nat} (h : a ≤ b) :
    ratPow (1 + u64) a ≤ ratPow (1 + u64) b := by
  induction h with
  | refl => exact Rat.le_refl
  | @step m _ ih =>
    rw [ratPow_succ]
    exact r_tr ih (r_1le_mul r_1u_ge1 (r_tr (r_nle 0 1 rfl) (ratPow_ge_one_k m)))

theorem l0LeafMrK_nonneg (K : Nat) {M_y M_X M_β : Rat}
    (hMy : 0 ≤ M_y) (hMX : 0 ≤ M_X) (hMβ : 0 ≤ M_β) : 0 ≤ l0LeafMrK K M_y M_X M_β :=
  r_an hMy (r_mn (r_mn (r_nn K) hMX) hMβ)

theorem l0LeafMrK_le_Mr {n p K : Nat} {B : BwenProblem n p} (Rg : BwenBoxRegime B)
    (hKp : K ≤ p) : l0LeafMrK K Rg.M_y Rg.M_X Rg.M_β ≤ Rg.M_r := by
  unfold l0LeafMrK BwenBoxRegime.M_r
  rw [Rat.mul_assoc (K : Rat), Rat.mul_assoc (p : Rat)]
  exact r_al (r_mr (Rat.natCast_le_natCast.mpr hKp) (r_mn Rg.hMX Rg.hMβ))

theorem l0LeafDeltaR0K_nonneg (K : Nat) {M_y M_X M_β : Rat}
    (hMy : 0 ≤ M_y) (hMX : 0 ≤ M_X) (hMβ : 0 ≤ M_β) : 0 ≤ l0LeafDeltaR0K K M_y M_X M_β := by
  unfold l0LeafDeltaR0K
  have hmr := l0LeafMrK_nonneg K hMy hMX hMβ
  exact r_an (r_mn (r_mn (r_mn (r_nle 0 4 rfl) (r_nn K)) r_u) hmr)
    (r_mn (r_mn (r_nle 0 4 rfl) (r_nn K)) r_e)

theorem l0LeafDeltaRMaxK_nonneg (K : Nat) {M_y M_X M_β : Rat}
    (hMy : 0 ≤ M_y) (hMX : 0 ≤ M_X) (hMβ : 0 ≤ M_β) : 0 ≤ l0LeafDeltaRMaxK K M_y M_X M_β := by
  unfold l0LeafDeltaRMaxK
  have hmr := l0LeafMrK_nonneg K hMy hMX hMβ
  exact r_an (r_mn (r_mn (r_mn (r_nle 0 24 rfl) (r_nn K)) r_u) hmr)
    (r_mn (r_mn (r_nle 0 12 rfl) (r_nn K)) r_e)

theorem l0LeafMrHatK_nonneg (K : Nat) {M_y M_X M_β : Rat}
    (hMy : 0 ≤ M_y) (hMX : 0 ≤ M_X) (hMβ : 0 ≤ M_β) : 0 ≤ l0LeafMrHatK K M_y M_X M_β :=
  r_an (l0LeafMrK_nonneg K hMy hMX hMβ) (l0LeafDeltaRMaxK_nonneg K hMy hMX hMβ)

theorem l0LeafDeltaRMaxK_le_card {n p K : Nat} {B : BwenProblem n p} (Rg : BwenBoxRegime B)
    (hKp : K ≤ p) : l0LeafDeltaRMaxK K Rg.M_y Rg.M_X Rg.M_β ≤ l0CardDeltaRMax Rg := by
  unfold l0LeafDeltaRMaxK l0CardDeltaRMax
  have hmr := l0LeafMrK_nonneg K Rg.hMy Rg.hMX Rg.hMβ
  have hmrLe := l0LeafMrK_le_Mr Rg hKp
  have hKpR : (K : Rat) ≤ (p : Rat) := Rat.natCast_le_natCast.mpr hKp
  have h1a : 24 * (K : Rat) * u64 ≤ 65536 * (p : Rat) * u64 :=
    r_mr (rat_mul_le_mul (r_nle 0 24 rfl) (r_nn K) (r_nle 24 65536 rfl) hKpR) r_u
  have h1 := rat_mul_le_mul (r_mn (r_mn (r_nle 0 24 rfl) (r_nn K)) r_u) hmr h1a hmrLe
  have h2 : 12 * (K : Rat) * eta64 ≤ 16384 * (p : Rat) * eta64 :=
    r_mr (rat_mul_le_mul (r_nle 0 12 rfl) (r_nn K) (r_nle 12 16384 rfl) hKpR) r_e
  exact r_add h1 h2

theorem l0LeafMrHatK_le_card {n p K : Nat} {B : BwenProblem n p} (Rg : BwenBoxRegime B)
    (hKp : K ≤ p) : l0LeafMrHatK K Rg.M_y Rg.M_X Rg.M_β ≤ l0CardMrHat Rg :=
  r_add (l0LeafMrK_le_Mr Rg hKp) (l0LeafDeltaRMaxK_le_card Rg hKp)

theorem l0CardDriftK_zero (K : Nat) (M_y M_X M_β : Rat) :
    l0CardDriftK K 0 M_y M_X M_β = l0LeafDeltaR0K K M_y M_X M_β := by
  unfold l0CardDriftK
  rw [ratPow_zero, Rat.one_mul, show ((0 : Nat) : Rat) = 0 from rfl, Rat.zero_mul, Rat.add_zero]

theorem l0CardDriftK_mono {K a b : Nat} {M_y M_X M_β : Rat}
    (hMy : 0 ≤ M_y) (hMX : 0 ≤ M_X) (hMβ : 0 ≤ M_β) (hab : a ≤ b) :
    l0CardDriftK K a M_y M_X M_β ≤ l0CardDriftK K b M_y M_X M_β := by
  unfold l0CardDriftK
  have hmr := l0LeafMrK_nonneg K hMy hMX hMβ
  have hstepNN : 0 ≤ 8 * u64 * l0LeafMrK K M_y M_X M_β + 2 * eta64 :=
    r_an (r_mn (r_mn (r_nle 0 8 rfl) r_u) hmr) (r_mn (r_nle 0 2 rfl) r_e)
  have h0NN := l0LeafDeltaR0K_nonneg K hMy hMX hMβ
  have habR := r_mr (Rat.natCast_le_natCast.mpr hab) hstepNN
  exact rat_mul_le_mul (r_tr (r_nle 0 1 rfl) (ratPow_ge_one_k a))
    (r_an h0NN (r_mn (r_nn a) hstepNN)) (ratPow_mono_k hab) (r_al habR)

theorem l0CardDriftK_le_max {K t : Nat} {M_y M_X M_β : Rat}
    (hMy : 0 ≤ M_y) (hMX : 0 ≤ M_X) (hMβ : 0 ≤ M_β)
    (hKM : K ≤ l0CardMaxP) (ht : t ≤ K) :
    l0CardDriftK K t M_y M_X M_β ≤ l0LeafDeltaRMaxK K M_y M_X M_β := by
  unfold l0CardDriftK l0LeafDeltaRMaxK
  have hmr := l0LeafMrK_nonneg K hMy hMX hMβ
  have hpow2 : ratPow (1 + u64) t ≤ 2 :=
    ratPow_one_add_u64_le_two (Nat.le_trans ht (Nat.le_trans hKM (by decide)))
  have hstepNN : 0 ≤ 8 * u64 * l0LeafMrK K M_y M_X M_β + 2 * eta64 :=
    r_an (r_mn (r_mn (r_nle 0 8 rfl) r_u) hmr) (r_mn (r_nle 0 2 rfl) r_e)
  have htK := r_mr (Rat.natCast_le_natCast.mpr ht) hstepNN
  have h0NN := l0LeafDeltaR0K_nonneg K hMy hMX hMβ
  have hsumNN : 0 ≤ l0LeafDeltaR0K K M_y M_X M_β +
      (t : Rat) * (8 * u64 * l0LeafMrK K M_y M_X M_β + 2 * eta64) :=
    r_an h0NN (r_mn (r_nn t) hstepNN)
  have hsumLe : l0LeafDeltaR0K K M_y M_X M_β +
      (t : Rat) * (8 * u64 * l0LeafMrK K M_y M_X M_β + 2 * eta64) ≤
      12 * (K : Rat) * u64 * l0LeafMrK K M_y M_X M_β + 6 * (K : Rat) * eta64 := by
    refine r_tr (r_al htK) ?_
    unfold l0LeafDeltaR0K
    rw [Rat.mul_add (K : Rat),
      show 4 * (K : Rat) * u64 * l0LeafMrK K M_y M_X M_β + 4 * (K : Rat) * eta64 +
        ((K : Rat) * (8 * u64 * l0LeafMrK K M_y M_X M_β) + (K : Rat) * (2 * eta64)) =
        (4 + 8) * ((K : Rat) * u64 * l0LeafMrK K M_y M_X M_β) +
        (4 + 2) * ((K : Rat) * eta64) by
        rw [Rat.add_mul, Rat.add_mul]; ac_rfl,
      r_nadd 4 8 12 rfl, r_nadd 4 2 6 rfl,
      show 12 * ((K : Rat) * u64 * l0LeafMrK K M_y M_X M_β) + 6 * ((K : Rat) * eta64) =
        12 * (K : Rat) * u64 * l0LeafMrK K M_y M_X M_β + 6 * (K : Rat) * eta64 by ac_rfl]
    exact Rat.le_refl
  have hmul := rat_mul_le_mul (r_tr (r_nle 0 1 rfl) (ratPow_ge_one_k t)) hsumNN hpow2 hsumLe
  refine r_tr hmul ?_
  rw [Rat.mul_add 2,
    show 2 * (12 * (K : Rat) * u64 * l0LeafMrK K M_y M_X M_β) =
      (2 * 12) * (K : Rat) * u64 * l0LeafMrK K M_y M_X M_β by ac_rfl,
    show 2 * (6 * (K : Rat) * eta64) = (2 * 6) * (K : Rat) * eta64 by ac_rfl,
    r_nmul 2 12 24 rfl, r_nmul 2 6 12 rfl]
  exact Rat.le_refl

/-- Exact support-`K` residual bound `|B.res β i| ≤ l0LeafMrK K` when `supportCount β ≤ K`. -/
theorem leaf_res_abs_le_MrK {n p K : Nat} {B : BwenProblem n p} (Rg : BwenBoxRegime B)
    {β : RVec p} (hβ : B.BoxFeas β) (hSupp : supportCount β ≤ K) (i : Fin n) :
    (B.res β i).abs ≤ l0LeafMrK K Rg.M_y Rg.M_X Rg.M_β := by
  unfold BwenProblem.res vecSub BwenProblem.matVec
  have htri := r_abs_sub_le (B.y i) (finSum fun j => B.X i j * β j)
  have hl1 : (finSum fun j => B.X i j * β j).abs ≤
      finSum (fun j : Fin p => if decide (β j ≠ 0) then Rg.M_X * Rg.M_β else 0) := by
    refine r_tr (finSum_abs_le_l1 _) ?_
    unfold l1Norm; refine finSum_le fun j => ?_
    dsimp only
    by_cases hz : β j = 0
    · have hdec : decide (β j ≠ 0) = false := decide_eq_false (fun hne => hne hz)
      rw [hdec, hz]; simp only [Bool.false_eq_true, ↓reduceIte, Rat.mul_zero]
      rw [show (0 : Rat).abs = 0 by decide]; exact Rat.le_refl
    · simp only [hz, ne_eq, not_false_eq_true, decide_true, ↓reduceIte, rat_abs_mul]
      exact rat_mul_le_mul (rat_abs_nonneg _) (rat_abs_nonneg _) (Rg.hX i j)
        (Rg.boxFeas_abs_le hβ j)
  rw [finSum_ite_bool_const] at hl1
  have hsc : finCount (fun j : Fin p => decide (β j ≠ 0)) = supportCount β :=
    finCount_congr fun j => by by_cases hz : β j = 0 <;> simp [hz]
  rw [hsc] at hl1
  have hK := r_mr (Rat.natCast_le_natCast.mpr hSupp) (r_mn Rg.hMX Rg.hMβ)
  unfold l0LeafMrK; rw [Rat.mul_assoc (K : Rat)]
  exact r_tr htri (r_add (Rg.hy i) (r_tr hl1 hK))

/-- Local Lipschitz + quadratic upper bound on `B.penCoord j u - B.penCoord j v`. -/
theorem card_penCoord_diff_le {n p : Nat} (B : BwenProblem n p) (R : BwenBoxRegime B)
    (j : Fin p) {u v : Rat} (_hu : (u).abs ≤ R.M_β) (hv : (v).abs ≤ R.M_β) :
    B.penCoord j u - B.penCoord j v ≤
      (R.M_lam + R.M_ρ * R.M_β) * (u - v).abs + (R.M_ρ / 2) * ratSq (u - v) := by
  have hpos : ratPosPart u - ratPosPart v ≤ (u - v).abs := by
    unfold ratPosPart
    by_cases hu0 : 0 ≤ u
    · simp only [hu0, ↓reduceIte]
      by_cases hv0 : 0 ≤ v
      · simp only [hv0, ↓reduceIte]; exact rat_le_abs (u - v)
      · simp only [hv0, ↓reduceIte, r_sub_zero]
        have hlt : v < 0 := Rat.not_le.mp hv0
        have hu1 : u ≤ u - v := by
          have h := r_sub (Rat.le_refl (a := u)) (Rat.le_of_lt hlt); rwa [r_sub_zero] at h
        exact r_tr hu1 (rat_le_abs (u - v))
    · simp only [hu0, ↓reduceIte]
      by_cases hv0 : 0 ≤ v
      · simp only [hv0, ↓reduceIte, r_zero_sub]
        have h := Rat.neg_le_neg hv0; rw [Rat.neg_zero] at h
        exact r_tr h (rat_abs_nonneg (u - v))
      · simp only [hv0, ↓reduceIte, Rat.sub_self]; exact rat_abs_nonneg (u - v)
  have hneg : ratNegPart u - ratNegPart v ≤ (u - v).abs := by
    unfold ratNegPart
    by_cases hu0 : u ≤ 0
    · simp only [hu0, ↓reduceIte]
      by_cases hv0 : v ≤ 0
      · simp only [hv0, ↓reduceIte]
        rw [show -u - -v = -(u - v) by
          rw [Rat.sub_eq_add_neg, Rat.neg_neg, Rat.sub_eq_add_neg, Rat.neg_add, Rat.neg_neg]]
        exact rat_neg_le_abs (u - v)
      · simp only [hv0, ↓reduceIte, r_sub_zero]
        have hlt : 0 < v := Rat.not_le.mp hv0
        have h1 : -u ≤ -(u - v) := by
          rw [r_neg_sub, Rat.sub_eq_add_neg]; exact r_le_add_l (Rat.le_of_lt hlt)
        exact r_tr h1 (rat_neg_le_abs (u - v))
    · simp only [hu0, ↓reduceIte]
      by_cases hv0 : v ≤ 0
      · simp only [hv0, ↓reduceIte, r_zero_sub, Rat.neg_neg]
        exact r_tr hv0 (rat_abs_nonneg (u - v))
      · simp only [hv0, ↓reduceIte, Rat.sub_self]; exact rat_abs_nonneg (u - v)
  have hl1 : B.lamPos j * (ratPosPart u - ratPosPart v) +
      B.lamNeg j * (ratNegPart u - ratNegPart v) ≤ R.M_lam * (u - v).abs := by
    have hlp0 := (R.hlamNN j).1; have hln0 := (R.hlamNN j).2
    have h1 := r_mr (R.hlam j).1 (rat_abs_nonneg (u - v))
    have h2 := r_mr (R.hlam j).2 (rat_abs_nonneg (u - v))
    by_cases hu0 : 0 ≤ u
    · have hnu : ratNegPart u = 0 := by
        unfold ratNegPart; by_cases h : u ≤ 0
        · simp only [h, ↓reduceIte]; rw [Rat.le_antisymm h hu0, Rat.neg_zero]
        · simp only [h, ↓reduceIte]
      have hnv : 0 ≤ ratNegPart v := by
        unfold ratNegPart; by_cases h : v ≤ 0
        · simp only [h, ↓reduceIte]
          have h' := Rat.neg_le_neg h; rwa [Rat.neg_zero] at h'
        · simp only [h, ↓reduceIte]; exact Rat.le_refl
      have h3 := r_ml hpos hlp0
      have h4 : B.lamNeg j * (0 - ratNegPart v) ≤ 0 := by
        rw [r_zero_sub, Rat.mul_neg]
        have h' := Rat.neg_le_neg (r_mn hln0 hnv); rwa [Rat.neg_zero] at h'
      rw [hnu]
      have hs := r_add (r_tr h3 h1) h4; rwa [Rat.add_zero] at hs
    · have hpu : ratPosPart u = 0 := by unfold ratPosPart; simp only [hu0, ↓reduceIte]
      have hpv : 0 ≤ ratPosPart v := by
        unfold ratPosPart; by_cases h : 0 ≤ v
        · simp only [h, ↓reduceIte]
        · simp only [h, ↓reduceIte]; exact Rat.le_refl
      have h3 := r_ml hneg hln0
      have h4 : B.lamPos j * (0 - ratPosPart v) ≤ 0 := by
        rw [r_zero_sub, Rat.mul_neg]
        have h' := Rat.neg_le_neg (r_mn hlp0 hpv); rwa [Rat.neg_zero] at h'
      rw [hpu]
      have hs := r_add h4 (r_tr h3 h2); rwa [Rat.zero_add] at hs
  have hquad : (B.rho j / 2) * (ratSq u - ratSq v) ≤
      R.M_ρ * R.M_β * (u - v).abs + (R.M_ρ / 2) * ratSq (u - v) := by
    have hexp : ratSq u - ratSq v = 2 * v * (u - v) + ratSq (u - v) := by
      unfold ratSq
      have hsq : ∀ a b : Rat, a * a - b * b = 2 * b * (a - b) + (a - b) * (a - b) := fun a b => by
        rw [← r_nadd 1 1 2 rfl, Rat.add_mul 1 1, Rat.one_mul, Rat.add_mul,
          r_mul_sub, r_mul_sub, r_sub_mul, r_sub_mul]
        simp only [Rat.sub_eq_add_neg, Rat.neg_add, Rat.neg_neg]
        rw [show b * a + -(b * b) + (b * a + -(b * b)) +
            (a * a + -(b * a) + (-(a * b) + b * b)) =
            a * a + -(b * b) + ((b * a + -(b * a)) + ((b * a + -(a * b)) + (-(b * b) + b * b))) by
            ac_rfl,
          Rat.add_neg_cancel, Rat.mul_comm a b, Rat.add_neg_cancel, Rat.neg_add_cancel,
          Rat.add_zero, Rat.add_zero, Rat.add_zero]
      exact hsq u v
    have h1 : v * (u - v) ≤ R.M_β * (u - v).abs := by
      have ha := rat_le_abs (v * (u - v)); rw [rat_abs_mul] at ha
      exact r_tr ha (rat_mul_le_mul (rat_abs_nonneg v) (rat_abs_nonneg (u - v)) hv Rat.le_refl)
    have h12 : ratSq u - ratSq v ≤ 2 * R.M_β * (u - v).abs + ratSq (u - v) := by
      rw [hexp, Rat.mul_assoc 2 v, Rat.mul_assoc 2 R.M_β]
      exact r_ar (r_ml h1 (r_nle 0 2 rfl))
    have h2 := r_ml h12 (rat_div_nonneg (B.hrho j) (r_nlt 0 2 rfl))
    have h3 := r_mr (rat_div_le_div_of_nonneg_right (R.hrhoHi j) (r_nlt 0 2 rfl))
      (r_an (r_mn (r_mn (r_nle 0 2 rfl) R.hMβ) (rat_abs_nonneg (u - v))) (ratSq_nonneg (u - v)))
    refine r_tr (r_tr h2 h3) ?_
    rw [Rat.mul_add (R.M_ρ / 2),
      show (R.M_ρ / 2) * (2 * R.M_β * (u - v).abs) =
        R.M_ρ * ((1 / 2) * 2) * R.M_β * (u - v).abs by rw [r_div2_eq]; ac_rfl,
      r_qmul_n 1 2 2 1 rfl, Rat.mul_one]
    exact Rat.le_refl
  unfold BwenProblem.penCoord
  have hre : ∀ a1 a2 a3 b1 b2 b3 : Rat,
      (a1 + a2 + a3) - (b1 + b2 + b3) = (a1 - b1) + (a2 - b2) + (a3 - b3) :=
    fun a1 a2 a3 b1 b2 b3 => by
      simp only [Rat.sub_eq_add_neg, Rat.neg_add]; ac_rfl
  rw [hre, ← r_mul_sub, ← r_mul_sub, ← r_mul_sub]
  refine r_tr (r_add hl1 hquad) ?_
  rw [Rat.add_mul R.M_lam, Rat.add_assoc]; exact Rat.le_refl

theorem l0CardDualMvK_pow2_bounds {n p K : Nat} {B : BwenProblem n p} (Rg : BwenBoxRegime B)
    (hpM : p ≤ l0CardMaxP) (hKp : K ≤ p) :
    0 ≤ l0CardDualMvK n K Rg.M_X Rg.M_y Rg.M_β ∧
    l0CardDualMvK n K Rg.M_X Rg.M_y Rg.M_β ≤ pow2Z 644 ∧
    0 ≤ l0CardDualDvK n K Rg.M_X Rg.M_y Rg.M_β ∧
    l0CardDualDvK n K Rg.M_X Rg.M_y Rg.M_β ≤ pow2Z 616 := by
  have hBds := l0_card_regime_pow2_bounds Rg hpM
  have hMrHatLe := l0LeafMrHatK_le_card Rg hKp
  have hMrHatNN := l0LeafMrHatK_nonneg K Rg.hMy Rg.hMX Rg.hMβ
  have hMvNN : 0 ≤ l0CardDualMvK n K Rg.M_X Rg.M_y Rg.M_β :=
    r_mn (r_mn (r_nn n) Rg.hMX) hMrHatNN
  have hn20 : (n : Rat) ≤ pow2Z 20 := maxDim_le_pow2Z20 Rg.hDims.2.1
  have hMv636 : l0CardDualMvK n K Rg.M_X Rg.M_y Rg.M_β ≤ pow2Z 636 := by
    have h1 := pow2Z_mul_le (r_nn n) Rg.hMX hn20 Rg.hNoOverflow.1 (c := 220) (by decide)
    have h2 : l0CardMrHat Rg ≤ pow2Z 416 := hBds.2.2.1
    exact pow2Z_mul_le (r_mn (r_nn n) Rg.hMX) hMrHatNN h1 (r_tr hMrHatLe h2) (c := 636) (by decide)
  have hDvNN : 0 ≤ l0CardDualDvK n K Rg.M_X Rg.M_y Rg.M_β :=
    r_an (r_mn (r_mn (r_mn (r_nle 0 32 rfl) (r_nn n)) r_u) hMvNN)
      (r_mn (r_mn (r_nle 0 32 rfl) (r_nn n)) r_e)
  have hDv616 : l0CardDualDvK n K Rg.M_X Rg.M_y Rg.M_β ≤ pow2Z 616 := by
    unfold l0CardDualDvK
    have h32n : 32 * (n : Rat) ≤ pow2Z 25 := r_p2_scale 32 5 20 25 hn20 rfl rfl
    have h32nNN : 0 ≤ 32 * (n : Rat) := r_mn (r_nle 0 32 rfl) (r_nn n)
    have h1 := pow2Z_mul_le h32nNN r_u h32n u64_le_pow2Z (c := -28) (by decide)
    have h2 := pow2Z_mul_le (r_mn h32nNN r_u) hMvNN h1 hMv636 (c := 608) (by decide)
    have h3 := pow2Z_mul_le h32nNN r_e h32n eta64_le_pow2Z (c := -1050) (by decide)
    exact pow2Z_sum_le h2 h3 (k := 608) (c := 616) (by decide) (by decide) (by decide)
  exact ⟨hMvNN, r_tr hMv636 (pow2Z_le_of_le (by decide)), hDvNN, hDv616⟩

theorem l0CardEpsCoordK_nonneg {n K : Nat} {M_X M_y M_β M_lam M_ρ cMin : Rat}
    (hMX : 0 ≤ M_X) (hMy : 0 ≤ M_y) (hMβ : 0 ≤ M_β) (hMρ : 0 ≤ M_ρ) (hcPos : 0 < cMin) :
    0 ≤ l0CardEpsCoordK n K M_X M_y M_β M_lam M_ρ cMin := by
  unfold l0CardEpsCoordK l0LeafCMax
  let MrK := l0LeafMrK K M_y M_X M_β
  let cMax := (n : Rat) * ratSq M_X + M_ρ
  let mg := (n : Rat) * ratSq M_X * M_β + (n : Rat) * M_X * MrK
  let dCol := 2 * (n : Rat) * (n : Rat) * u64 * ratSq M_X + 2 * (n : Rat) * eta64
  let dA := (1 + u64) * dCol + u64 * cMax
  let dDiag := (1 + u64) * dCol * M_β + u64 * (n : Rat) * ratSq M_X * M_β + eta64
  let dDot :=
    2 * (n : Rat) * (n : Rat) * u64 * M_X * l0LeafMrHatK K M_y M_X M_β + 2 * (n : Rat) * eta64
  let dC :=
    (1 + u64) * (dDot + (n : Rat) * M_X * l0LeafDeltaRMaxK K M_y M_X M_β + dDiag) + u64 * mg
  change 0 ≤
    ((2 + u64) * u64 * (mg + dC) + dC) / (cMin / 2) + mg * dA / ((cMin / 2) * cMin) + eta64
  have hmr : 0 ≤ MrK := l0LeafMrK_nonneg K hMy hMX hMβ
  have hmrH := l0LeafMrHatK_nonneg K hMy hMX hMβ
  have hdm := l0LeafDeltaRMaxK_nonneg K hMy hMX hMβ
  have hn := r_nn n; have h2n := r_mn (r_nle 0 2 rfl) hn
  have hcmax : 0 ≤ cMax := r_an (r_mn hn (ratSq_nonneg M_X)) hMρ
  have hmg : 0 ≤ mg := r_an (r_mn (r_mn hn (ratSq_nonneg M_X)) hMβ) (r_mn (r_mn hn hMX) hmr)
  have hdCol : 0 ≤ dCol :=
    r_an (r_mn (r_mn (r_mn h2n hn) r_u) (ratSq_nonneg M_X)) (r_mn h2n r_e)
  have hdA : 0 ≤ dA := r_an (r_mn r_1u_nn hdCol) (r_mn r_u hcmax)
  have hdDiag : 0 ≤ dDiag :=
    r_an (r_an (r_mn (r_mn r_1u_nn hdCol) hMβ)
      (r_mn (r_mn (r_mn r_u hn) (ratSq_nonneg M_X)) hMβ)) r_e
  have hdDot : 0 ≤ dDot := r_an (r_mn (r_mn (r_mn (r_mn h2n hn) r_u) hMX) hmrH) (r_mn h2n r_e)
  have hdC : 0 ≤ dC :=
    r_an (r_mn r_1u_nn (r_an (r_an hdDot (r_mn (r_mn hn hMX) hdm)) hdDiag)) (r_mn r_u hmg)
  have ht1 : 0 ≤ ((2 + u64) * u64 * (mg + dC) + dC) / (cMin / 2) :=
    rat_div_nonneg
      (r_an (r_mn (r_mn (r_an (r_nle 0 2 rfl) r_u) r_u) (r_an hmg hdC)) hdC)
      (rat_div_pos hcPos (r_nlt 0 2 rfl))
  have ht2 := rat_div_nonneg (r_mn hmg hdA)
    (rat_mul_pos (rat_div_pos hcPos (r_nlt 0 2 rfl)) hcPos)
  exact r_an (r_an ht1 ht2) r_e

theorem l0LeafPrimalFpErrK_nonneg (n K : Nat) {M_X M_y M_β M_lam M_ρ M_lam0 : Rat}
    (hMX : 0 ≤ M_X) (hMy : 0 ≤ M_y) (hMβ : 0 ≤ M_β) (hMlam : 0 ≤ M_lam) (hMρ : 0 ≤ M_ρ)
    (hMl0 : 0 ≤ M_lam0) : 0 ≤ l0LeafPrimalFpErrK n K M_X M_y M_β M_lam M_ρ M_lam0 := by
  unfold l0LeafPrimalFpErrK
  let MrK := l0LeafMrK K M_y M_X M_β
  let Δr := (K : Rat) * (20 * u64 * MrK + 20 * eta64)
  let r2Max := ratSq (MrK + Δr)
  let fitRowErr := 2 * MrK * Δr + ratSq Δr + 4 * u64 * r2Max + 4 * eta64
  let fitSumErr :=
    (n : Rat) * fitRowErr + (n : Rat) * (8 * u64 * ((n : Rat) * r2Max) + 8 * eta64)
  let M_fit := (n : Rat) * r2Max + fitSumErr
  let halfFitErr := (1 / 2) * fitSumErr + 4 * u64 * ((1 / 2) * M_fit) + 4 * eta64
  let M_pen1 := M_lam * M_β + (1 / 2) * M_ρ * ratSq M_β + M_lam0
  let penSumErr := (K : Rat) * (32 * u64 * M_pen1 + (32 + 4 * M_ρ) * eta64 +
    16 * u64 * ((K : Rat) * M_pen1) + 16 * eta64)
  let M_tot := (1 / 2) * M_fit + (K : Rat) * M_pen1 + halfFitErr + penSumErr
  change 0 ≤ halfFitErr + penSumErr + 4 * u64 * M_tot + 4 * eta64
  have hmr : 0 ≤ MrK := l0LeafMrK_nonneg K hMy hMX hMβ
  have hn := r_nn n; have hK := r_nn K
  have hdr : 0 ≤ Δr :=
    r_mn hK (r_an (r_mn (r_mn (r_nle 0 20 rfl) r_u) hmr) (r_mn (r_nle 0 20 rfl) r_e))
  have hr2 : 0 ≤ r2Max := ratSq_nonneg _
  have hfr : 0 ≤ fitRowErr :=
    r_an (r_an (r_an (r_mn (r_mn (r_nle 0 2 rfl) hmr) hdr) (ratSq_nonneg Δr))
      (r_mn (r_mn (r_nle 0 4 rfl) r_u) hr2)) (r_mn (r_nle 0 4 rfl) r_e)
  have hfs : 0 ≤ fitSumErr :=
    r_an (r_mn hn hfr) (r_mn hn (r_an (r_mn (r_mn (r_nle 0 8 rfl) r_u) (r_mn hn hr2))
      (r_mn (r_nle 0 8 rfl) r_e)))
  have hmf : 0 ≤ M_fit := r_an (r_mn hn hr2) hfs
  have hhf : 0 ≤ halfFitErr :=
    r_an (r_an (r_mn (r_qnn 1 2 rfl) hfs)
      (r_mn (r_mn (r_nle 0 4 rfl) r_u) (r_mn (r_qnn 1 2 rfl) hmf))) (r_mn (r_nle 0 4 rfl) r_e)
  have hmp : 0 ≤ M_pen1 :=
    r_an (r_an (r_mn hMlam hMβ) (r_mn (r_mn (r_qnn 1 2 rfl) hMρ) (ratSq_nonneg M_β))) hMl0
  have hps : 0 ≤ penSumErr :=
    r_mn hK (r_an (r_an (r_an (r_mn (r_mn (r_nle 0 32 rfl) r_u) hmp)
      (r_mn (r_an (r_nle 0 32 rfl) (r_mn (r_nle 0 4 rfl) hMρ)) r_e))
      (r_mn (r_mn (r_nle 0 16 rfl) r_u) (r_mn hK hmp))) (r_mn (r_nle 0 16 rfl) r_e))
  have hmt : 0 ≤ M_tot :=
    r_an (r_an (r_an (r_mn (r_qnn 1 2 rfl) hmf) (r_mn hK hmp)) hhf) hps
  exact r_an (r_an (r_an hhf hps) (r_mn (r_mn (r_nle 0 4 rfl) r_u) hmt)) (r_mn (r_nle 0 4 rfl) r_e)

theorem l0CardDualFpErrK_nonneg (n K : Nat) {M_X M_y M_β M_lam M_ρ M_lam0 : Rat}
    (hMX : 0 ≤ M_X) (hMy : 0 ≤ M_y) (hMβ : 0 ≤ M_β) (hMlam : 0 ≤ M_lam) (hMρ : 0 ≤ M_ρ)
    (hMl0 : 0 ≤ M_lam0) : 0 ≤ l0CardDualFpErrK n K M_X M_y M_β M_lam M_ρ M_lam0 := by
  unfold l0CardDualFpErrK l0CardDualConjDeltaK coordConjDeltaGen l0CardDualMvK l0CardDualDvK
  let MrH := l0LeafMrHatK K M_y M_X M_β
  let Mv := (n : Rat) * M_X * MrH
  let Dv := 32 * (n : Rat) * u64 * Mv + 32 * (n : Rat) * eta64
  let cj1 := M_β * (Mv + M_lam) + M_ρ * ratSq M_β
  let dC := 4 * M_β * Dv + 128 * u64 * cj1 + 128 * (M_β + M_ρ + 1) * eta64 + 128 * pow2Z (-870)
  let Mdf := (n : Rat) * (M_y * MrH + ratSq MrH)
  let Mcj := (K : Rat) * cj1
  let Ml0 := (K : Rat) * M_lam0
  let edf := 128 * ((n : Rat) + 1) * u64 * Mdf + 128 * ((n : Rat) + 1) * eta64
  let el0 := (K : Rat) * (8 * u64 * Ml0 + 8 * eta64)
  let ecj :=
    2 * (K : Rat) * dC + 64 * ((K : Rat) + 1) * u64 * Mcj + 64 * ((K : Rat) + 1) * eta64
  let M_base := Mdf + edf + Ml0 + el0
  change 0 ≤ edf + el0 + ecj + 4 * u64 * M_base + 4 * eta64 +
    4 * u64 * (M_base + Mcj + ecj) + 4 * eta64
  have hn := r_nn n; have hK := r_nn K
  have hmr : 0 ≤ MrH := l0LeafMrHatK_nonneg K hMy hMX hMβ
  have hmv : 0 ≤ Mv := r_mn (r_mn hn hMX) hmr
  have hdv : 0 ≤ Dv :=
    r_an (r_mn (r_mn (r_mn (r_nle 0 32 rfl) hn) r_u) hmv) (r_mn (r_mn (r_nle 0 32 rfl) hn) r_e)
  have hcj1 : 0 ≤ cj1 := r_an (r_mn hMβ (r_an hmv hMlam)) (r_mn hMρ (ratSq_nonneg M_β))
  have hdc : 0 ≤ dC :=
    r_an (r_an (r_an (r_mn (r_mn (r_nle 0 4 rfl) hMβ) hdv)
      (r_mn (r_mn (r_nle 0 128 rfl) r_u) hcj1))
      (r_mn (r_mn (r_nle 0 128 rfl) (r_an (r_an hMβ hMρ) (r_nle 0 1 rfl))) r_e))
      (r_mn (r_nle 0 128 rfl) (Rat.le_of_lt (pow2Z_pos (-870))))
  have hmdf : 0 ≤ Mdf := r_mn hn (r_an (r_mn hMy hmr) (ratSq_nonneg MrH))
  have hmcj : 0 ≤ Mcj := r_mn hK hcj1
  have hml0 : 0 ≤ Ml0 := r_mn hK hMl0
  have hn1 := r_an hn (r_nle 0 1 rfl); have hK1 := r_an hK (r_nle 0 1 rfl)
  have hedf : 0 ≤ edf :=
    r_an (r_mn (r_mn (r_mn (r_nle 0 128 rfl) hn1) r_u) hmdf) (r_mn (r_mn (r_nle 0 128 rfl) hn1) r_e)
  have hel0 : 0 ≤ el0 :=
    r_mn hK (r_an (r_mn (r_mn (r_nle 0 8 rfl) r_u) hml0) (r_mn (r_nle 0 8 rfl) r_e))
  have hecj : 0 ≤ ecj :=
    r_an (r_an (r_mn (r_mn (r_nle 0 2 rfl) hK) hdc)
      (r_mn (r_mn (r_mn (r_nle 0 64 rfl) hK1) r_u) hmcj)) (r_mn (r_mn (r_nle 0 64 rfl) hK1) r_e)
  have hmb : 0 ≤ M_base := r_an (r_an (r_an hmdf hedf) hml0) hel0
  exact r_an (r_an (r_an (r_an (r_an (r_an hedf hel0) hecj)
    (r_mn (r_mn (r_nle 0 4 rfl) r_u) hmb)) (r_mn (r_nle 0 4 rfl) r_e))
    (r_mn (r_mn (r_nle 0 4 rfl) r_u) (r_an (r_an hmb hmcj) hecj))) (r_mn (r_nle 0 4 rfl) r_e)

theorem l0CardNudgeErr_nonneg {n p : Nat} {B : BwenProblem n p} (Rg : BwenBoxRegime B) :
    0 ≤ l0CardNudgeErr Rg := by
  unfold l0CardNudgeErr
  have hn := r_nn n; have hp := r_nn p
  have h2n := r_mn (r_nle 0 2 rfl) hn
  have h1 := r_mn (r_mn (r_mn (r_mn h2n hn) r_u) Rg.hMX) (l0LeafMrHat_nonneg Rg)
  have h2 := r_mn h2n r_e
  have hdr0 : 0 ≤ l0LeafDeltaR0 Rg := by
    unfold l0LeafDeltaR0
    exact r_an (r_mn (r_mn (r_mn (r_nle 0 4 rfl) hp) r_u) Rg.M_r_nonneg)
      (r_mn (r_mn (r_nle 0 4 rfl) hp) r_e)
  have h3 := r_mn (r_mn hn Rg.hMX) hdr0
  exact r_mn (r_mn (r_nn (p + 1)) (r_an (r_an h1 h2) h3)) Rg.hMβ

theorem leaf_obj_sub_of_supported {n p K : Nat} {P : L0BwenProb n p}
    (Rg : BwenBoxRegime P.toBwenProblem) (a : Fin p → NodeState)
    (hleaf : ∀ j, a j ≠ .undec) (hcard : nodeFixed1Count a ≤ K)
    {β1 β2 : RVec p} (h1 : (leafBwenProb P a).BoxFeas β1) (h2 : (leafBwenProb P a).BoxFeas β2)
    {eps : Rat} (heps : 0 ≤ eps)
    (hdiff : ∀ j : Fin p, a j = .fixed1 → (β1 j - β2 j).abs ≤ eps) :
    let B_a := leafBwenProb P a
    let MrK := l0LeafMrK K Rg.M_y Rg.M_X Rg.M_β
    let G1 := (n : Rat) * Rg.M_X * MrK + Rg.M_lam + Rg.M_ρ * Rg.M_β
    B_a.obj β1 - B_a.obj β2 ≤
      ((K : Rat) * ((n : Rat) * (K : Rat) * ratSq Rg.M_X + Rg.M_ρ) / 2) * ratSq eps +
        (K : Rat) * G1 * eps := by
  intro B_a MrK G1
  have hS1 := leafBoxFeas_supportedOn P a hleaf h1
  have hS2 := leafBoxFeas_supportedOn P a hleaf h2
  have hSubS := supportedOn_vecSub hS1 hS2
  have hLmax : ∀ j : Fin p, leafSupportMask a j = true → P.colSq j ≤ (n : Rat) * ratSq Rg.M_X := by
    intro j _; unfold BwenProblem.colSq normSq BwenProblem.col; rw [← finSum_const (n := n)]
    exact finSum_le fun i => rat_sq_le_sq_of_abs_le (by rw [r_abs_nn Rg.hMX]; exact Rg.hX i j)
  have hNormD : normSq (vecSub β1 β2) ≤ (K : Rat) * ratSq eps := by
    unfold normSq vecSub
    have hs := finSum_le (f := fun j : Fin p => ratSq (β1 j - β2 j))
      (g := fun j : Fin p => if a j == .fixed1 then ratSq eps else 0) fun j => by
        cases ha : a j with
        | undec => exact absurd ha (hleaf j)
        | fixed0 =>
          have h01 := hS1 j (by unfold leafSupportMask; rw [ha]; rfl)
          have h02 := hS2 j (by unfold leafSupportMask; rw [ha]; rfl)
          rw [h01, h02]; unfold ratSq; simp only [Rat.sub_self, Rat.mul_zero, beq_iff_eq,
            reduceCtorEq, ↓reduceIte]; exact Rat.le_refl
        | fixed1 =>
          simp only [beq_self_eq_true, ↓reduceIte]
          exact rat_sq_le_sq_of_abs_le (a := β1 j - β2 j) (b := eps)
            (by rw [r_abs_nn heps]; exact hdiff j ha)
    rw [finSum_ite_bool_const] at hs
    exact r_tr hs (r_mr (Rat.natCast_le_natCast.mpr
      (by exact hcard : finCount (fun j => a j == .fixed1) ≤ K)) (ratSq_nonneg eps))
  have hMv : normSq (vecSub (B_a.matVec β1) (B_a.matVec β2)) ≤
      (K : Rat) * ((n : Rat) * ratSq Rg.M_X) * normSq (vecSub β1 β2) := by
    have heq : vecSub (B_a.matVec β1) (B_a.matVec β2) = P.matVec (vecSub β1 β2) :=
      funext fun _ => by
      unfold vecSub BwenProblem.matVec; rw [← finSum_sub]
      exact finSum_congr fun _ => by dsimp only [B_a, leafBwenProb]; exact (r_mul_sub _ _ _).symm
    rw [heq]
    exact normSq_matVec_le_of_supportedOn P hcard
      (r_mn (r_nn n) (ratSq_nonneg Rg.M_X)) hLmax hSubS
  have hSupp2 : supportCount β2 ≤ K := by
    refine Nat.le_trans (finCount_le fun j hj => ?_) hcard
    cases ha : a j with
    | fixed1 => rfl
    | undec => exact absurd ha (hleaf j)
    | fixed0 =>
      have h02 := hS2 j (by unfold leafSupportMask; rw [ha]; rfl); simp [h02] at hj
  have hExp := B_a.obj_sub_expansion β1 β2
  have hPenLin : finSum (fun j => B_a.penCoord j (β1 j) - B_a.penCoord j (β2 j)) -
      finSum (fun j => B_a.corr β2 j * (β1 j - β2 j)) ≤
      (K : Rat) * (Rg.M_ρ / 2) * ratSq eps + (K : Rat) * G1 * eps := by
    rw [← finSum_sub]
    have hs := finSum_le
      (f := fun j => B_a.penCoord j (β1 j) - B_a.penCoord j (β2 j) - B_a.corr β2 j * (β1 j - β2 j))
      (g := fun j => if a j == .fixed1 then (Rg.M_ρ / 2) * ratSq eps + G1 * eps else 0) fun j => by
        cases ha : a j with
        | undec => exact absurd ha (hleaf j)
        | fixed0 =>
          have h01 := hS1 j (by unfold leafSupportMask; rw [ha]; rfl)
          have h02 := hS2 j (by unfold leafSupportMask; rw [ha]; rfl)
          rw [h01, h02]; simp only [Rat.sub_self, Rat.mul_zero, beq_iff_eq, reduceCtorEq,
            ↓reduceIte]; exact Rat.le_refl
        | fixed1 =>
          simp only [beq_self_eq_true, ↓reduceIte]
          have hd := hdiff j ha
          have hcorr : (B_a.corr β2 j).abs ≤ (n : Rat) * Rg.M_X * MrK := by
            unfold BwenProblem.corr dot BwenProblem.col; refine r_tr (finSum_abs_le_l1 _) ?_
            unfold l1Norm
            rw [Rat.mul_assoc (n : Rat), ← finSum_const (n := n)]
            exact finSum_le fun i => by
              rw [rat_abs_mul]
              exact rat_mul_le_mul (rat_abs_nonneg _) (rat_abs_nonneg _) (Rg.hX i j)
                (leaf_res_abs_le_MrK (leafRegimeOf P Rg a) h2 hSupp2 i)
          have hlin1 : -(B_a.corr β2 j * (β1 j - β2 j)) ≤ (n : Rat) * Rg.M_X * MrK * eps := by
            have h1' := rat_neg_le_abs (B_a.corr β2 j * (β1 j - β2 j))
            rw [rat_abs_mul] at h1'
            exact r_tr h1' (rat_mul_le_mul (rat_abs_nonneg _) (rat_abs_nonneg _) hcorr hd)
          have hpen1 : B_a.penCoord j (β1 j) - B_a.penCoord j (β2 j) ≤
              (Rg.M_lam + Rg.M_ρ * Rg.M_β) * eps + (Rg.M_ρ / 2) * ratSq eps := by
            have hpl := card_penCoord_diff_le B_a (leafRegimeOf P Rg a) j
              ((leafRegimeOf P Rg a).boxFeas_abs_le h1 j)
              ((leafRegimeOf P Rg a).boxFeas_abs_le h2 j)
            dsimp only [leafRegimeOf] at hpl
            have hm1 := r_ml hd (r_an Rg.hMlam (r_mn Rg.hMρ Rg.hMβ))
            have hm2 := r_ml
              (rat_sq_le_sq_of_abs_le (a := β1 j - β2 j) (b := eps)
                (by rw [r_abs_nn heps]; exact hd))
              (rat_div_nonneg Rg.hMρ (r_nlt 0 2 rfl))
            exact r_tr hpl (r_add hm1 hm2)
          rw [Rat.sub_eq_add_neg]
          refine r_tr (r_add hpen1 hlin1) ?_
          dsimp only [G1]
          rw [Rat.add_mul ((n : Rat) * Rg.M_X * MrK + Rg.M_lam),
            Rat.add_mul ((n : Rat) * Rg.M_X * MrK), Rat.add_mul Rg.M_lam]
          rw [show Rg.M_lam * eps + Rg.M_ρ * Rg.M_β * eps + (Rg.M_ρ / 2) * ratSq eps +
            (n : Rat) * Rg.M_X * MrK * eps =
            (Rg.M_ρ / 2) * ratSq eps + ((n : Rat) * Rg.M_X * MrK * eps + Rg.M_lam * eps +
              Rg.M_ρ * Rg.M_β * eps) by ac_rfl]
          exact Rat.le_refl
    rw [finSum_ite_bool_const] at hs
    have hG1nn : 0 ≤ G1 :=
      r_an (r_an (r_mn (r_mn (r_nn n) Rg.hMX) (l0LeafMrK_nonneg K Rg.hMy Rg.hMX Rg.hMβ))
        Rg.hMlam) (r_mn Rg.hMρ Rg.hMβ)
    have hnn : 0 ≤ (Rg.M_ρ / 2) * ratSq eps + G1 * eps :=
      r_an (r_mn (rat_div_nonneg Rg.hMρ (r_nlt 0 2 rfl)) (ratSq_nonneg eps)) (r_mn hG1nn heps)
    have hfin := r_tr hs (r_mr (Rat.natCast_le_natCast.mpr
      (by exact hcard : finCount (fun j => a j == .fixed1) ≤ K)) hnn)
    rwa [Rat.mul_add (K : Rat), ← Rat.mul_assoc (K : Rat), ← Rat.mul_assoc (K : Rat)] at hfin
  have hmv2 := r_ml hNormD (r_mn (r_nn K) (r_mn (r_nn n) (ratSq_nonneg Rg.M_X)))
  have h12 := r_ml (r_tr hMv hmv2) (r_qnn 1 2 rfl)
  rw [hExp,
    show (1 / 2) * normSq (vecSub (B_a.matVec β1) (B_a.matVec β2)) -
      finSum (fun j => B_a.corr β2 j * (β1 j - β2 j)) +
      finSum (fun j => B_a.penCoord j (β1 j) - B_a.penCoord j (β2 j)) =
      (1 / 2) * normSq (vecSub (B_a.matVec β1) (B_a.matVec β2)) +
      (finSum (fun j => B_a.penCoord j (β1 j) - B_a.penCoord j (β2 j)) -
        finSum (fun j => B_a.corr β2 j * (β1 j - β2 j))) by
      simp only [Rat.sub_eq_add_neg]; ac_rfl]
  refine r_tr (r_add h12 hPenLin) ?_
  have halg : ∀ k nv mx2 mp e2 g : Rat,
      (1 / 2) * (k * (nv * mx2) * (k * e2)) + (k * (mp / 2) * e2 + k * g) =
      (k * (nv * k * mx2 + mp) / 2) * e2 + k * g := fun k nv mx2 mp e2 g => by
    rw [r_div2_eq mp, r_div2_eq (k * (nv * k * mx2 + mp)), Rat.mul_add k, Rat.mul_add (1 / 2),
      Rat.add_mul ((1 / 2) * (k * (nv * k * mx2))), ← Rat.add_assoc]
    congr 1; congr 1 <;> ac_rfl
  rw [show (K : Rat) * G1 * eps = (K : Rat) * (G1 * eps) by ac_rfl, halg]
  exact Rat.le_refl

/-! ## 3. RN-Even Support-`K` Coordinate & Residual Steps (`ρ > 0` AND `ρ = 0` Pure BSS!) -/

private theorem l0_card_k_delta_abs_bound {n p : Nat} {B : BwenProblem n p}
    (R : BwenBoxRegime B) (j : Fin p) {β : RVec p} {boldW bnewW deltaW : BitVec 64}
    (hboldF : f64IsFinite boldW = true) (hboldV : f64ValRat boldW = β j)
    (hbnewF : f64IsFinite bnewW = true) (hβjAbs : (β j).abs ≤ R.M_β)
    (hbnewBox : B.lo j ≤ f64ValRat bnewW ∧ f64ValRat bnewW ≤ B.hi j)
    (hdeltaRel : floatResultRel .d (UnpackedFloat.sub .binary64
      (unpackFloat .d boldW) (unpackFloat .d bnewW)) deltaW) :
    let adW := deltaW &&& 0x7FFFFFFFFFFFFFFF#64
    f64IsFinite deltaW = true ∧ f64IsFinite adW = true ∧
    (1 - u64) * (f64ValRat bnewW - β j).abs ≤ f64ValRat adW := by
  have ⟨hdNN, hdNO⟩ := fsub_nearestOrOverflow hboldF hbnewF
  have hdEq : deltaW = f64Sub boldW bnewW := floatResultRel_eq_pack_of_res_not_nan hdeltaRel hdNN
  have hbnewAbs : (f64ValRat bnewW).abs ≤ R.M_β := by
    have h1 := (rat_abs_le_iff.mp (R.hbox j).1).1; have h2 := (rat_abs_le_iff.mp (R.hbox j).2).2
    exact rat_abs_le_iff.mpr ⟨r_tr h1 hbnewBox.1, r_tr hbnewBox.2 h2⟩
  have hdF : f64IsFinite deltaW = true := by
    rw [hdEq]; refine f64IsFinite_of_nearestOrOverflow_lt hdNO ?_
    have ht := r_tr (r_abs_sub_le (f64ValRat boldW) (f64ValRat bnewW))
      (by rw [hboldV]; exact r_add hβjAbs hbnewAbs)
    rw [← Rat.one_mul R.M_β, ← Rat.add_mul, r_nadd 1 1 2 rfl] at ht
    exact pow2Z_le_lt_maxFinP (r_tr ht (r_p2_scale 2 1 200 201 R.hNoOverflow.2.2.1 rfl rfl))
      (by decide)
  have hdRelErr := fsub_exact_subnormal_relErr hboldF hbnewF (hdEq ▸ hdF)
  rw [← hdEq, hboldV] at hdRelErr
  have hsym : (β j - f64ValRat bnewW).abs = (f64ValRat bnewW - β j).abs := by
    rw [← r_neg_sub (f64ValRat bnewW) (β j), rat_abs_neg]
  have htri := rat_abs_add_le (f64ValRat deltaW) (β j - f64ValRat bnewW - f64ValRat deltaW)
  rw [show f64ValRat deltaW + (β j - f64ValRat bnewW - f64ValRat deltaW) =
    β j - f64ValRat bnewW by rw [Rat.add_comm, r_add_sub_cancel]] at htri
  have hsym2 : (β j - f64ValRat bnewW - f64ValRat deltaW).abs =
      (f64ValRat deltaW - (β j - f64ValRat bnewW)).abs := by
    rw [← r_neg_sub (f64ValRat deltaW) (β j - f64ValRat bnewW), rat_abs_neg]
  refine ⟨hdF, by rw [f64IsFinite_fabs]; exact hdF, ?_⟩
  rw [f64ValRat_fabs, r_sub_mul, Rat.one_mul, ← hsym]
  have h1 := r_sub (r_tr htri (r_al (by rw [hsym2]; exact hdRelErr)))
    (Rat.le_refl (a := u64 * (β j - f64ValRat bnewW).abs))
  rwa [Rat.sub_eq_add_neg (_ + _), Rat.add_assoc, Rat.add_neg_cancel, Rat.add_zero] at h1

private theorem l0_card_k_mg_dck_le {n p K : Nat} {B : BwenProblem n p} (R : BwenBoxRegime B)
    (hKp : K ≤ p) :
    let MrK := l0LeafMrK K R.M_y R.M_X R.M_β
    let dMaxK := l0LeafDeltaRMaxK K R.M_y R.M_X R.M_β
    let MrHatK := l0LeafMrHatK K R.M_y R.M_X R.M_β
    let mgK := (n : Rat) * ratSq R.M_X * R.M_β + (n : Rat) * R.M_X * MrK
    let dDotK := 2 * (n : Rat) * (n : Rat) * u64 * R.M_X * MrHatK + 2 * (n : Rat) * eta64
    let dDriftK := (n : Rat) * R.M_X * dMaxK
    let dCK := (1 + u64) * (dDotK + dDriftK + R.δ_diag) + u64 * mgK
    mgK ≤ R.M_g ∧ dDotK ≤ l0CardDeltaDot R ∧ dDriftK ≤ l0CardDeltaDrift R ∧
      dCK ≤ l0CardDeltaC R := by
  intro MrK dMaxK MrHatK mgK dDotK dDriftK dCK
  have hMrKLe : MrK ≤ R.M_r := l0LeafMrK_le_Mr R hKp
  have hDMaxKLe : dMaxK ≤ l0CardDeltaRMax R := l0LeafDeltaRMaxK_le_card R hKp
  have hMrHatKLe : MrHatK ≤ l0CardMrHat R := l0LeafMrHatK_le_card R hKp
  have hMgKLe : mgK ≤ R.M_g := r_al (r_ml hMrKLe (r_mn (r_nn n) R.hMX))
  have hDDotKLe : dDotK ≤ l0CardDeltaDot R :=
    r_ar (r_ml hMrHatKLe (r_mn (r_mn (r_mn (r_mn (r_nle 0 2 rfl) (r_nn n)) (r_nn n)) r_u) R.hMX))
  have hDDriftKLe : dDriftK ≤ l0CardDeltaDrift R := r_ml hDMaxKLe (r_mn (r_nn n) R.hMX)
  have hDCKLe : dCK ≤ l0CardDeltaC R :=
    r_add (r_ml (r_ar (r_add hDDotKLe hDDriftKLe)) r_1u_nn) (r_ml hMgKLe r_u)
  exact ⟨hMgKLe, hDDotKLe, hDDriftKLe, hDCKLe⟩

private theorem k_coord_xunc_props
    {gW curvW lpW lnW loW hiW xuncW bnewW : BitVec 64} {cMin : Rat}
    (hgF : f64IsFinite gW = true) (hcurvF : f64IsFinite curvW = true)
    (hlpF : f64IsFinite lpW = true) (hlpNN : 0 ≤ f64ValRat lpW)
    (hlnF : f64IsFinite lnW = true) (hlnNN : 0 ≤ f64ValRat lnW)
    (hloF : f64IsFinite loW = true) (hhiF : f64IsFinite hiW = true)
    (hboxW : f64ValRat loW ≤ f64ValRat hiW)
    (hcurvPos : 0 < f64ValRat curvW) (hcurvLo : cMin / 2 ≤ f64ValRat curvW)
    (hc200 : pow2Z (-200) ≤ cMin) (hgAbs637 : (f64ValRat gW).abs ≤ pow2Z 637)
    (hBrPos : f64ValRat lpW < f64ValRat gW → ∃ numW : BitVec 64,
      floatResultRel .d (UnpackedFloat.sub .binary64
        (unpackFloat .d gW) (unpackFloat .d lpW)) numW ∧
      floatResultRel .d (UnpackedFloat.div .binary64
        (unpackFloat .d numW) (unpackFloat .d curvW)) xuncW)
    (hBrNeg : ¬(f64ValRat lpW < f64ValRat gW) → f64ValRat gW < -f64ValRat lnW → ∃ numW : BitVec 64,
      floatResultRel .d (UnpackedFloat.add .binary64
        (unpackFloat .d gW) (unpackFloat .d lnW)) numW ∧
      floatResultRel .d (UnpackedFloat.div .binary64
        (unpackFloat .d numW) (unpackFloat .d curvW)) xuncW)
    (hBrZero : ¬(f64ValRat lpW < f64ValRat gW) → ¬(f64ValRat gW < -f64ValRat lnW) → xuncW = 0#64)
    (hbnewDef : bnewW = if fcmpLeaf .gt .d (if fcmpLeaf .lt .d xuncW loW then loW else xuncW) hiW
      then hiW else (if fcmpLeaf .lt .d xuncW loW then loW else xuncW)) :
    f64IsFinite xuncW = true ∧ f64IsFinite bnewW = true ∧
    ((f64ValRat lpW < f64ValRat gW →
        f64IsFinite (f64Sub gW lpW) = true ∧ xuncW = f64Div (f64Sub gW lpW) curvW) ∧
      (¬(f64ValRat lpW < f64ValRat gW) → f64ValRat gW < -f64ValRat lnW →
        f64IsFinite (f64Add gW lnW) = true ∧ xuncW = f64Div (f64Add gW lnW) curvW) ∧
      (¬(f64ValRat lpW < f64ValRat gW) → ¬(f64ValRat gW < -f64ValRat lnW) →
        f64ValRat xuncW = 0)) ∧
    f64ValRat bnewW = ratClamp (f64ValRat loW) (f64ValRat hiW) (f64ValRat xuncW) := by
  have hcurvNe : f64ValRat curvW ≠ 0 := Rat.ne_of_gt hcurvPos
  have hcurv201 : pow2Z (-201) ≤ f64ValRat curvW := by
    have h2 : pow2Z (-200) = 2 * pow2Z (-201) := by
      rw [show (-200 : Int) = (-201) + 1 by decide, pow2Z_add_one]
    have hhalf : pow2Z (-201) = pow2Z (-200) / 2 := by
      rw [h2, r_div2_eq, ← Rat.mul_assoc, r_qmul_n 1 2 2 1 rfl, Rat.one_mul]
    rw [hhalf]
    exact r_tr (rat_div_le_div_of_nonneg_right hc200 (r_nlt 0 2 rfl)) hcurvLo
  have hdivFinOf : ∀ (numW : BitVec 64), f64IsFinite numW = true →
      (f64ValRat numW).abs ≤ pow2Z 638 → f64IsFinite (f64Div numW curvW) = true :=
    fun numW hnumF hnumAbs => by
      have ⟨_, hdNO⟩ := fdiv_nearestOrOverflow hnumF hcurvF hcurvNe
      refine f64IsFinite_of_nearestOrOverflow_lt hdNO ?_
      have hqAbs : (f64ValRat numW / f64ValRat curvW).abs =
          (f64ValRat numW).abs / f64ValRat curvW := by
        have hm := rat_abs_mul (f64ValRat numW / f64ValRat curvW) (f64ValRat curvW)
        rw [r_abs_nn (Rat.le_of_lt hcurvPos), Rat.div_mul_cancel hcurvNe] at hm
        have h := congrArg (· / f64ValRat curvW) hm
        rw [Rat.mul_div_cancel hcurvNe] at h; exact h.symm
      rw [hqAbs]
      have hinv := rat_one_div_le_one_div (pow2Z_pos (-201)) hcurv201
      have hmul := rat_mul_le_mul (rat_abs_nonneg _)
        (rat_div_nonneg (r_nle 0 1 rfl) hcurvPos) hnumAbs hinv
      have hpowEq : pow2Z 638 * (1 / pow2Z (-201)) = pow2Z 839 := by
        have hp : pow2Z 839 * pow2Z (-201) = pow2Z 638 := by rw [← pow2Z_add]; rfl
        rw [← hp, Rat.mul_assoc, r_mul_one_div, r_div_self (Rat.ne_of_gt (pow2Z_pos (-201))),
          Rat.mul_one]
      rw [r_mul_one_div, hpowEq] at hmul; exact pow2Z_le_lt_maxFinP hmul (by decide)
  have h638 : 2 * pow2Z 637 = pow2Z 638 := by
    rw [show (638 : Int) = 637 + 1 by decide, pow2Z_add_one]
  have hxuncRes : f64IsFinite xuncW = true ∧
      (f64ValRat lpW < f64ValRat gW →
        f64IsFinite (f64Sub gW lpW) = true ∧ xuncW = f64Div (f64Sub gW lpW) curvW) ∧
      (¬(f64ValRat lpW < f64ValRat gW) → f64ValRat gW < -f64ValRat lnW →
        f64IsFinite (f64Add gW lnW) = true ∧ xuncW = f64Div (f64Add gW lnW) curvW) ∧
      (¬(f64ValRat lpW < f64ValRat gW) → ¬(f64ValRat gW < -f64ValRat lnW) →
        f64ValRat xuncW = 0) := by
    by_cases h1 : f64ValRat lpW < f64ValRat gW
    · obtain ⟨numW, hnumRel, hdivRel⟩ := hBrPos h1
      have ⟨hnumNN, hnumNO⟩ := fsub_nearestOrOverflow hgF hlpF
      have hnumEq : numW = f64Sub gW lpW := floatResultRel_eq_pack_of_res_not_nan hnumRel hnumNN
      have hnumExAbs : (f64ValRat gW - f64ValRat lpW).abs ≤ pow2Z 637 := by
        rw [r_abs_nn (r_sub_nn (Rat.le_of_lt h1))]
        have hsub := r_sub (Rat.le_refl (a := f64ValRat gW)) hlpNN; rw [r_sub_zero] at hsub
        exact r_tr hsub (r_tr (rat_le_abs _) hgAbs637)
      have hnumF : f64IsFinite (f64Sub gW lpW) = true :=
        f64IsFinite_of_nearestOrOverflow_lt hnumNO (pow2Z_le_lt_maxFinP hnumExAbs (by decide))
      have hnumRelErr := fsub_exact_subnormal_relErr hgF hlpF hnumF
      have hnumAbs636 : (f64ValRat (f64Sub gW lpW)).abs ≤ pow2Z 638 := by
        have ht := rat_abs_add_le (f64ValRat (f64Sub gW lpW) - (f64ValRat gW - f64ValRat lpW))
          (f64ValRat gW - f64ValRat lpW)
        rw [r_add_sub_cancel] at ht
        have hle := r_tr ht (r_ar hnumRelErr)
        rw [show u64 * (f64ValRat gW - f64ValRat lpW).abs + (f64ValRat gW - f64ValRat lpW).abs =
          (1 + u64) * (f64ValRat gW - f64ValRat lpW).abs by
          rw [Rat.add_mul, Rat.one_mul, Rat.add_comm]] at hle
        rw [← h638]
        exact r_tr hle (rat_mul_le_mul r_1u_nn (rat_abs_nonneg _) r_1u_le2 hnumExAbs)
      have ⟨hdNN, _⟩ := fdiv_nearestOrOverflow hnumF hcurvF hcurvNe
      rw [hnumEq] at hdivRel
      have hxEq : xuncW = f64Div (f64Sub gW lpW) curvW :=
        floatResultRel_eq_pack_of_res_not_nan hdivRel hdNN
      exact ⟨hxEq ▸ hdivFinOf _ hnumF hnumAbs636, fun _ => ⟨hnumF, hxEq⟩,
        fun h => absurd h1 h, fun h => absurd h1 h⟩
    · by_cases h2 : f64ValRat gW < -f64ValRat lnW
      · obtain ⟨numW, hnumRel, hdivRel⟩ := hBrNeg h1 h2
        have ⟨hnumNN, hnumNO⟩ := fadd_nearestOrOverflow hgF hlnF
        have hnumEq : numW = f64Add gW lnW := floatResultRel_eq_pack_of_res_not_nan hnumRel hnumNN
        have hgn : ¬(0 ≤ f64ValRat gW + f64ValRat lnW) := fun h0 => by
          have hlt := Rat.add_lt_add_right (c := f64ValRat lnW).mpr h2
          rw [Rat.neg_add_cancel] at hlt; exact Rat.lt_irrefl (rat_lt_of_le_of_lt h0 hlt)
        have hnumExAbs : (f64ValRat gW + f64ValRat lnW).abs ≤ pow2Z 637 := by
          rw [rat_abs_eq (f64ValRat gW + f64ValRat lnW), ite_eq_right hgn, Rat.neg_add]
          have hle := r_al (c := -f64ValRat gW) (Rat.neg_le_neg hlnNN)
          rw [Rat.neg_zero, Rat.add_zero] at hle
          exact r_tr hle (r_tr (rat_neg_le_abs _) hgAbs637)
        have hnumF : f64IsFinite (f64Add gW lnW) = true :=
          f64IsFinite_of_nearestOrOverflow_lt hnumNO (pow2Z_le_lt_maxFinP hnumExAbs (by decide))
        have hnumRelErr := fadd_exact_subnormal_relErr hgF hlnF hnumF
        have hnumAbs636 : (f64ValRat (f64Add gW lnW)).abs ≤ pow2Z 638 := by
          have ht := rat_abs_add_le (f64ValRat (f64Add gW lnW) - (f64ValRat gW + f64ValRat lnW))
            (f64ValRat gW + f64ValRat lnW)
          rw [r_add_sub_cancel] at ht
          have hle := r_tr ht (r_ar hnumRelErr)
          rw [show u64 * (f64ValRat gW + f64ValRat lnW).abs + (f64ValRat gW + f64ValRat lnW).abs =
            (1 + u64) * (f64ValRat gW + f64ValRat lnW).abs by
            rw [Rat.add_mul, Rat.one_mul, Rat.add_comm]] at hle
          rw [← h638]
          exact r_tr hle (rat_mul_le_mul r_1u_nn (rat_abs_nonneg _) r_1u_le2 hnumExAbs)
        have ⟨hdNN, _⟩ := fdiv_nearestOrOverflow hnumF hcurvF hcurvNe
        rw [hnumEq] at hdivRel
        have hxEq : xuncW = f64Div (f64Add gW lnW) curvW :=
          floatResultRel_eq_pack_of_res_not_nan hdivRel hdNN
        exact ⟨hxEq ▸ hdivFinOf _ hnumF hnumAbs636, fun h => absurd h h1,
          fun _ _ => ⟨hnumF, hxEq⟩, fun _ h => absurd h2 h⟩
      · rw [hBrZero h1 h2]
        exact ⟨f64IsFinite_zero, fun h => absurd h h1, fun _ h => absurd h h2,
          fun _ _ => f64ValRat_zero⟩
  have hxuncF := hxuncRes.1
  have hbnewF : f64IsFinite bnewW = true := by rw [hbnewDef]; split <;> split <;> assumption
  have hbnewVal : f64ValRat bnewW =
      ratClamp (f64ValRat loW) (f64ValRat hiW) (f64ValRat xuncW) := by
    rw [hbnewDef]; unfold ratClamp
    by_cases hlt : fcmpLeaf .lt .d xuncW loW = true
    · have hltR := (fcmpLeaf_eq_rat_lt hxuncF hloF).mp hlt
      have hngt : fcmpLeaf .gt .d loW hiW = false := by
        cases h : fcmpLeaf .gt .d loW hiW with
        | false => rfl
        | true =>
          exact absurd (rat_lt_of_le_of_lt hboxW ((fcmpLeaf_eq_rat_gt hloF hhiF).mp h))
            (Rat.lt_irrefl)
      simp [hlt, hltR, hngt]
    · have hnltR : ¬(f64ValRat xuncW < f64ValRat loW) :=
        fun hc => hlt ((fcmpLeaf_eq_rat_lt hxuncF hloF).mpr hc)
      by_cases hgt : fcmpLeaf .gt .d xuncW hiW = true
      · have hgtR := (fcmpLeaf_eq_rat_gt hxuncF hhiF).mp hgt
        simp [hlt, hnltR, hgt, hgtR]
      · have hngtR : ¬(f64ValRat hiW < f64ValRat xuncW) :=
          fun hc => hgt ((fcmpLeaf_eq_rat_gt hxuncF hhiF).mpr hc)
        simp [hlt, hnltR, hgt, hngtR]
  exact ⟨hxuncF, hbnewF, hxuncRes.2, hbnewVal⟩

/-- **Support-`K` RN-Even Coordinate Step (`<= std3`):** Works for BOTH `ρ > 0` (`cMin = Rg.ρMin`)
AND `ρ = 0` Pure BSS RSC (`cMin = μK` via `rsc_colSq_ge_mu`)! -/
theorem l0_card_k_coord_curv_g_prox {n p K : Nat} {B : BwenProblem n p} (R : BwenBoxRegime B)
    (hpM : p ≤ l0CardMaxP) (hKp : K ≤ p) {cMin : Rat} (hcPos : 0 < cMin)
    (hc200 : pow2Z (-200) ≤ cMin) {t : Nat} (ht : t ≤ K)
    {β : RVec p} (j : Fin p) (hβBox : B.BoxFeas β) (hSupp : supportCount β ≤ K)
    (hcurvLoJ : cMin ≤ B.curv j)
    {rVec : RVec n} (hrDrift : ∀ i : Fin n, (rVec i - B.res β i).abs ≤
      l0CardDriftK K t R.M_y R.M_X R.M_β)
    {x2W xrW rhoW boldW lpW lnW loW hiW curvW x2bW gW : BitVec 64}
    (hx2F : f64IsFinite x2W = true) (hx2NN : 0 ≤ f64ValRat x2W)
    (hx2Err : (f64ValRat x2W - B.colSq j).abs ≤
      2 * (n : Rat) * u64 * finSum (fun i : Fin n => (B.X i j * B.X i j).abs) +
        2 * (n : Rat) * eta64)
    (hxrF : f64IsFinite xrW = true)
    (hxrErr : (f64ValRat xrW - dot (B.col j) rVec).abs ≤
      2 * (n : Rat) * u64 * finSum (fun i : Fin n => (B.X i j * rVec i).abs) +
        2 * (n : Rat) * eta64)
    (hrhoF : f64IsFinite rhoW = true) (hrhoV : f64ValRat rhoW = B.rho j)
    (hboldF : f64IsFinite boldW = true) (hboldV : f64ValRat boldW = β j)
    (hlpF : f64IsFinite lpW = true) (hlpV : f64ValRat lpW = B.lamPos j)
    (hlnF : f64IsFinite lnW = true) (hlnV : f64ValRat lnW = B.lamNeg j)
    (hloF : f64IsFinite loW = true) (hloV : f64ValRat loW = B.lo j)
    (hhiF : f64IsFinite hiW = true) (hhiV : f64ValRat hiW = B.hi j)
    (hcurvRel : floatResultRel .d (UnpackedFloat.add .binary64
      (unpackFloat .d x2W) (unpackFloat .d rhoW)) curvW)
    (hx2bRel : floatResultRel .d (UnpackedFloat.mul .binary64
      (unpackFloat .d x2W) (unpackFloat .d boldW)) x2bW)
    (hgRel : floatResultRel .d (UnpackedFloat.add .binary64
      (unpackFloat .d x2bW) (unpackFloat .d xrW)) gW) :
    (f64IsFinite curvW = true ∧ cMin / 2 ≤ f64ValRat curvW ∧ 0 < f64ValRat curvW ∧
      (f64ValRat curvW - B.curv j).abs ≤ R.δ_a) ∧
    (f64IsFinite x2bW = true ∧ f64IsFinite gW = true) ∧
    (∀ (xuncW bnewW : BitVec 64),
      (f64ValRat lpW < f64ValRat gW → ∃ numW : BitVec 64,
        floatResultRel .d (UnpackedFloat.sub .binary64
          (unpackFloat .d gW) (unpackFloat .d lpW)) numW ∧
        floatResultRel .d (UnpackedFloat.div .binary64
          (unpackFloat .d numW) (unpackFloat .d curvW)) xuncW) →
      (¬(f64ValRat lpW < f64ValRat gW) → f64ValRat gW < -f64ValRat lnW → ∃ numW : BitVec 64,
        floatResultRel .d (UnpackedFloat.add .binary64
          (unpackFloat .d gW) (unpackFloat .d lnW)) numW ∧
        floatResultRel .d (UnpackedFloat.div .binary64
          (unpackFloat .d numW) (unpackFloat .d curvW)) xuncW) →
      (¬(f64ValRat lpW < f64ValRat gW) → ¬(f64ValRat gW < -f64ValRat lnW) → xuncW = 0#64) →
      (bnewW = if fcmpLeaf .gt .d (if fcmpLeaf .lt .d xuncW loW then loW else xuncW) hiW
               then hiW else (if fcmpLeaf .lt .d xuncW loW then loW else xuncW)) →
      f64IsFinite xuncW = true ∧ f64IsFinite bnewW = true ∧
      B.lo j ≤ f64ValRat bnewW ∧ f64ValRat bnewW ≤ B.hi j ∧
      (f64ValRat bnewW - B.coordTarget β j).abs ≤
        l0CardEpsCoordK n K R.M_X R.M_y R.M_β R.M_lam R.M_ρ cMin ∧
      ∀ (deltaW : BitVec 64),
        floatResultRel .d (UnpackedFloat.sub .binary64
          (unpackFloat .d boldW) (unpackFloat .d bnewW)) deltaW →
        let adW := deltaW &&& 0x7FFFFFFFFFFFFFFF#64
        f64IsFinite deltaW = true ∧ f64IsFinite adW = true ∧
        (1 - u64) * (f64ValRat bnewW - β j).abs ≤ f64ValRat adW) := by
  have hBds := l0_card_regime_pow2_bounds R hpM
  have ⟨_, _, _, hnMX2_420, hcmax421, hδcol389, hMg634, hsum619, _, hMgdc635⟩ := hBds
  let MrK := l0LeafMrK K R.M_y R.M_X R.M_β
  let dMaxK := l0LeafDeltaRMaxK K R.M_y R.M_X R.M_β
  let MrHatK := l0LeafMrHatK K R.M_y R.M_X R.M_β
  let mgK := (n : Rat) * ratSq R.M_X * R.M_β + (n : Rat) * R.M_X * MrK
  let dDotK := 2 * (n : Rat) * (n : Rat) * u64 * R.M_X * MrHatK + 2 * (n : Rat) * eta64
  let dDriftK := (n : Rat) * R.M_X * dMaxK
  let dCK := (1 + u64) * (dDotK + dDriftK + R.δ_diag) + u64 * mgK
  have ⟨hMgKLe, hDDotKLe, hDDriftKLe, hDCKLe⟩ := l0_card_k_mg_dck_le R hKp
  have hcolLe : B.colSq j ≤ (n : Rat) * ratSq R.M_X := by
    unfold BwenProblem.colSq normSq BwenProblem.col; rw [← finSum_const (n := n)]
    exact finSum_le fun i => rat_sq_le_sq_of_abs_le (by rw [r_abs_nn R.hMX]; exact R.hX i j)
  have hcolAbsEq : finSum (fun i : Fin n => (B.X i j * B.X i j).abs) = B.colSq j := by
    unfold BwenProblem.colSq normSq BwenProblem.col
    exact finSum_congr fun i => r_abs_nn (ratSq_nonneg (B.X i j))
  have hx2δcol : (f64ValRat x2W - B.colSq j).abs ≤ R.δ_col := by
    rw [hcolAbsEq] at hx2Err; unfold BwenBoxRegime.δ_col
    have hm := r_ml hcolLe (r_mn (r_mn (r_nle 0 2 rfl) (r_nn n)) r_u)
    rw [show 2 * (n : Rat) * u64 * ((n : Rat) * ratSq R.M_X) =
      2 * (n : Rat) * (n : Rat) * u64 * ratSq R.M_X by ac_rfl] at hm
    exact r_tr hx2Err (r_ar hm)
  have hcurvLe : B.curv j ≤ R.c_max := r_add hcolLe (R.hrhoHi j)
  have hcurvSumNN : 0 ≤ f64ValRat x2W + f64ValRat rhoW := by rw [hrhoV]; exact r_an hx2NN (B.hrho j)
  have hcurvSumLe : f64ValRat x2W + f64ValRat rhoW ≤ R.c_max + R.δ_col := by
    rw [hrhoV]
    have hx2 := r_ar (c := B.colSq j) (rat_abs_le_iff.mp hx2δcol).2
    rw [r_add_sub_cancel] at hx2
    have h1 := r_ar (c := B.rho j) hx2
    rw [show R.δ_col + B.colSq j + B.rho j = B.curv j + R.δ_col by
      unfold BwenProblem.curv; ac_rfl] at h1
    exact r_tr h1 (r_ar hcurvLe)
  have ⟨hcurvNN, hcurvNO⟩ := fadd_nearestOrOverflow hx2F hrhoF
  have hcurvEq : curvW = f64Add x2W rhoW := floatResultRel_eq_pack_of_res_not_nan hcurvRel hcurvNN
  have hcurvF : f64IsFinite curvW = true := by
    rw [hcurvEq]; refine f64IsFinite_of_nearestOrOverflow_lt hcurvNO ?_
    rw [r_abs_nn hcurvSumNN]
    exact pow2Z_le_lt_maxFinP (r_tr hcurvSumLe (pow2Z_sum_le hcmax421 hδcol389 (k := 421)
      (c := 422) (by decide) (by decide) (by decide))) (by decide)
  have hcurvRelErr := fadd_exact_subnormal_relErr hx2F hrhoF (hcurvEq ▸ hcurvF)
  rw [← hcurvEq, r_abs_nn hcurvSumNN] at hcurvRelErr
  have hcurvLo : cMin / 2 ≤ f64ValRat curvW := by
    have hn20 : (n : Rat) ≤ pow2Z 20 := maxDim_le_pow2Z20 R.hDims.2.1
    have h2n : 2 * (n : Rat) ≤ pow2Z 21 := r_p2_scale 2 1 20 21 hn20 rfl rfl
    have h2nNN : 0 ≤ 2 * (n : Rat) := r_mn (r_nle 0 2 rfl) (r_nn n)
    have h2nu : 2 * (n : Rat) * u64 ≤ 1 / 4 := by
      have hm := pow2Z_mul_le h2nNN r_u h2n u64_le_pow2Z (c := -32) (by decide)
      exact r_tr hm (by rw [← pow2Z_neg2_eq]; exact pow2Z_le_of_le (by decide))
    have h2ne : 2 * (n : Rat) * eta64 ≤ (1 / 8) * cMin := by
      have hm := pow2Z_mul_le h2nNN r_e h2n eta64_le_pow2Z (c := -1054) (by decide)
      have h8 : pow2Z (-200) = 8 * pow2Z (-203) := by
        rw [show (-200 : Int) = (-201) + 1 by decide, pow2Z_add_one,
          show (-201 : Int) = (-202) + 1 by decide, pow2Z_add_one,
          show (-202 : Int) = (-203) + 1 by decide, pow2Z_add_one,
          ← Rat.mul_assoc, ← Rat.mul_assoc, r_nmul 2 2 4 rfl, r_nmul 4 2 8 rfl]
      have h203 : pow2Z (-203) = (1 / 8) * pow2Z (-200) := by
        rw [h8, ← Rat.mul_assoc, r_qmul_n 1 8 8 1 rfl, Rat.one_mul]
      exact r_tr (r_tr hm (pow2Z_le_of_le (b := -203) (by decide)))
        (by rw [h203]; exact r_ml hc200 (r_qnn 1 8 rfl))
    have hcolNN : 0 ≤ B.colSq j := normSq_nonneg _
    have hx2Ge : (3 / 4) * B.colSq j - 2 * (n : Rat) * eta64 ≤ f64ValRat x2W := by
      rw [hcolAbsEq] at hx2Err
      have hlo := (rat_abs_le_iff.mp hx2Err).1
      have h1 := r_ar (c := B.colSq j) hlo; rw [r_add_sub_cancel] at h1
      have hm := r_mr h2nu hcolNN
      have h2 := r_sub (Rat.le_refl (a := B.colSq j)) (r_ar (c := 2 * (n : Rat) * eta64) hm)
      rw [show B.colSq j - ((1 / 4) * B.colSq j + 2 * (n : Rat) * eta64) =
        (1 - 1 / 4) * B.colSq j - 2 * (n : Rat) * eta64 by
        rw [r_sub_mul, Rat.one_mul, Rat.sub_eq_add_neg, Rat.sub_eq_add_neg,
          Rat.sub_eq_add_neg, Rat.neg_add]; ac_rfl,
        r_nsub_q 1 1 4 3 rfl] at h2
      have h3 : -(2 * (n : Rat) * u64 * B.colSq j + 2 * (n : Rat) * eta64) + B.colSq j =
          B.colSq j - (2 * (n : Rat) * u64 * B.colSq j + 2 * (n : Rat) * eta64) := by
        rw [Rat.sub_eq_add_neg, Rat.add_comm]
      rw [h3] at h1; exact r_tr h2 h1
    have hsumGe : (5 / 8) * cMin ≤ f64ValRat x2W + f64ValRat rhoW := by
      rw [hrhoV]
      have hrho34 : (3 / 4) * B.rho j ≤ B.rho j := r_le1_mul (r_qle_n 3 4 1 rfl) (B.hrho j)
      have h1 := r_add hx2Ge hrho34
      rw [show (3 / 4) * B.colSq j - 2 * (n : Rat) * eta64 + (3 / 4) * B.rho j =
        (3 / 4) * B.curv j - 2 * (n : Rat) * eta64 by
        unfold BwenProblem.curv; rw [Rat.mul_add (3 / 4), Rat.sub_eq_add_neg, Rat.sub_eq_add_neg]
        ac_rfl] at h1
      have h34_18 : (3 / 4 : Rat) - 1 / 8 = 5 / 8 := by
        rw [r_qeq 3 4 6 8 rfl, Rat.div_def, Rat.div_def, ← r_sub_mul, ← r_nadd 5 1 6 rfl,
          Rat.sub_eq_add_neg, Rat.add_assoc, Rat.add_neg_cancel, Rat.add_zero, ← Rat.div_def]
      have h2 := r_sub (r_ml hcurvLoJ (r_qnn 3 4 rfl)) h2ne
      rw [← r_sub_mul, h34_18] at h2
      exact r_tr h2 h1
    have h1u : (4 / 5 : Rat) ≤ 1 - u64 := by
      have h := r_sub (Rat.le_refl (a := (1 : Rat))) (r_tr r_u128 (r_qle 1 128 1 5 rfl))
      rwa [r_nsub_q 1 1 5 4 rfl] at h
    have hm := rat_mul_le_mul (r_qnn 4 5 rfl) (r_mn (r_qnn 5 8 rfl) (Rat.le_of_lt hcPos))
      h1u hsumGe
    rw [← Rat.mul_assoc, r_qmul_q 4 5 5 8 1 2 rfl, ← r_div2_eq] at hm
    have hlo := r_ar (c := f64ValRat x2W + f64ValRat rhoW) (rat_abs_le_iff.mp hcurvRelErr).1
    rw [r_add_sub_cancel, show -(u64 * (f64ValRat x2W + f64ValRat rhoW)) +
      (f64ValRat x2W + f64ValRat rhoW) = (1 - u64) * (f64ValRat x2W + f64ValRat rhoW) by
      rw [r_sub_mul, Rat.one_mul, Rat.sub_eq_add_neg, Rat.add_comm]] at hlo
    exact r_tr hm hlo
  have hcurvPos : 0 < f64ValRat curvW :=
    rat_lt_of_lt_of_le (rat_div_pos hcPos (r_nlt 0 2 rfl)) hcurvLo
  have hcurvErr : (f64ValRat curvW - B.curv j).abs ≤ R.δ_a := by
    have htri := rat_abs_add_le (f64ValRat curvW - (f64ValRat x2W + f64ValRat rhoW))
      ((f64ValRat x2W + f64ValRat rhoW) - B.curv j)
    rw [r_sub_tri, show (f64ValRat x2W + f64ValRat rhoW) - B.curv j = f64ValRat x2W - B.colSq j by
      rw [hrhoV]; unfold BwenProblem.curv
      rw [Rat.sub_eq_add_neg, Rat.neg_add,
        show f64ValRat x2W + B.rho j + (-B.colSq j + -B.rho j) =
          f64ValRat x2W + -B.colSq j + (B.rho j + -B.rho j) by ac_rfl,
        Rat.add_neg_cancel, Rat.add_zero, ← Rat.sub_eq_add_neg]] at htri
    have hm := r_ml hcurvSumLe r_u
    refine r_tr htri (r_tr (r_add (r_tr hcurvRelErr hm) hx2δcol) ?_)
    unfold BwenBoxRegime.δ_a
    rw [Rat.mul_add u64, Rat.add_mul (1 : Rat) u64, Rat.one_mul, Rat.add_comm (u64 * R.c_max),
      Rat.add_assoc, Rat.add_comm (u64 * R.c_max), ← Rat.add_assoc, Rat.add_comm R.δ_col]
    exact Rat.le_refl
  have hδtLe : l0CardDriftK K t R.M_y R.M_X R.M_β ≤ dMaxK :=
    l0CardDriftK_le_max R.hMy R.hMX R.hMβ (Nat.le_trans hKp hpM) ht
  have hrHat : ∀ i : Fin n, (rVec i).abs ≤ MrHatK := fun i => by
    have htri := rat_abs_add_le (rVec i - B.res β i) (B.res β i)
    rw [r_add_sub_cancel] at htri
    have hadd := r_add (leaf_res_abs_le_MrK R hβBox hSupp i) (r_tr (hrDrift i) hδtLe)
    rw [Rat.add_comm] at hadd; exact r_tr htri hadd
  have hxrAbsSum : finSum (fun i : Fin n => (B.X i j * rVec i).abs) ≤
      (n : Rat) * R.M_X * MrHatK := by
    rw [Rat.mul_assoc (n : Rat), ← finSum_const (n := n)]
    exact finSum_le fun i => by
      rw [rat_abs_mul]
      exact rat_mul_le_mul (rat_abs_nonneg _) (rat_abs_nonneg _) (R.hX i j) (hrHat i)
  have hxrDotErr : (f64ValRat xrW - dot (B.col j) rVec).abs ≤ dDotK := by
    dsimp only [dDotK]
    have hm := r_ml hxrAbsSum (r_mn (r_mn (r_nle 0 2 rfl) (r_nn n)) r_u)
    rw [show 2 * (n : Rat) * u64 * ((n : Rat) * R.M_X * MrHatK) =
      2 * (n : Rat) * (n : Rat) * u64 * R.M_X * MrHatK by ac_rfl] at hm
    exact r_tr hxrErr (r_ar hm)
  have hxrDriftErr : (dot (B.col j) rVec - B.corr β j).abs ≤ dDriftK := by
    unfold BwenProblem.corr dot BwenProblem.col; dsimp only [dDriftK]
    have heq : finSum (fun i => B.X i j * rVec i) - finSum (fun i => B.X i j * B.res β i) =
        finSum (fun i => B.X i j * (rVec i - B.res β i)) := by
      rw [← finSum_sub]; exact finSum_congr fun i => (r_mul_sub _ _ _).symm
    rw [heq]; refine r_tr (finSum_abs_le_l1 _) ?_; unfold l1Norm
    rw [Rat.mul_assoc (n : Rat), ← finSum_const (n := n)]
    exact finSum_le fun i => by
      rw [rat_abs_mul]
      exact rat_mul_le_mul (rat_abs_nonneg _) (rat_abs_nonneg _) (R.hX i j) (r_tr (hrDrift i) hδtLe)
  have hβjAbs : (β j).abs ≤ R.M_β := R.boxFeas_abs_le hβBox j
  have hx2Le : f64ValRat x2W ≤ (n : Rat) * ratSq R.M_X + R.δ_col := by
    have h1 := r_ar (c := B.colSq j) (rat_abs_le_iff.mp hx2δcol).2
    rw [r_add_sub_cancel, Rat.add_comm] at h1; exact r_tr h1 (r_ar hcolLe)
  have hx2bProdAbs : (f64ValRat x2W * f64ValRat boldW).abs ≤
      ((n : Rat) * ratSq R.M_X + R.δ_col) * R.M_β := by
    rw [rat_abs_mul, hboldV, r_abs_nn hx2NN]
    exact rat_mul_le_mul hx2NN (rat_abs_nonneg _) hx2Le hβjAbs
  have ⟨hx2bNN, hx2bNO⟩ := fmul_nearestOrOverflow hx2F hboldF
  have hx2bEq : x2bW = f64Mul x2W boldW := floatResultRel_eq_pack_of_res_not_nan hx2bRel hx2bNN
  have hx2bF : f64IsFinite x2bW = true := by
    rw [hx2bEq]; refine f64IsFinite_of_nearestOrOverflow_lt hx2bNO ?_
    have h1 := pow2Z_sum_le hnMX2_420 hδcol389 (k := 420) (c := 421)
      (by decide) (by decide) (by decide)
    have hnn := r_an (r_mn (r_nn n) (ratSq_nonneg R.M_X)) R.δ_col_nonneg
    have h2 := pow2Z_mul_le hnn R.hMβ h1 R.hNoOverflow.2.2.1 (c := 621) (by decide)
    exact pow2Z_le_lt_maxFinP (r_tr hx2bProdAbs h2) (by decide)
  have hx2bMix := fmul_mixedRnErr hx2F hboldF (hx2bEq ▸ hx2bF)
  unfold MixedRnErr at hx2bMix; rw [← hx2bEq] at hx2bMix
  have hx2bDiagErr : (f64ValRat x2bW - B.colSq j * β j).abs ≤ R.δ_diag := by
    have htri := rat_abs_add_le (f64ValRat x2bW - f64ValRat x2W * f64ValRat boldW)
      (f64ValRat x2W * f64ValRat boldW - B.colSq j * β j)
    rw [r_sub_tri] at htri
    have hdiff : (f64ValRat x2W * f64ValRat boldW - B.colSq j * β j).abs ≤ R.δ_col * R.M_β := by
      rw [hboldV, ← r_sub_mul, rat_abs_mul]
      exact rat_mul_le_mul (rat_abs_nonneg _) (rat_abs_nonneg _) hx2δcol hβjAbs
    have hm := r_ml hx2bProdAbs r_u
    refine r_tr htri (r_tr (r_add (r_tr hx2bMix (r_ar hm)) hdiff) ?_)
    unfold BwenBoxRegime.δ_diag
    rw [Rat.add_mul (1 : Rat) u64, Rat.one_mul, Rat.add_mul (R.δ_col),
      Rat.add_mul ((n : Rat) * ratSq R.M_X), Rat.mul_add u64]
    rw [show u64 * ((n : Rat) * ratSq R.M_X * R.M_β) + u64 * (R.δ_col * R.M_β) + eta64 +
      R.δ_col * R.M_β = R.δ_col * R.M_β + u64 * R.δ_col * R.M_β +
      u64 * (n : Rat) * ratSq R.M_X * R.M_β + eta64 by ac_rfl]
    exact Rat.le_refl
  have hgExAbs : (B.colSq j * β j + B.corr β j).abs ≤ mgK := by
    have htri := rat_abs_add_le (B.colSq j * β j) (B.corr β j)
    have h1 : (B.colSq j * β j).abs ≤ (n : Rat) * ratSq R.M_X * R.M_β := by
      have hcsNN : 0 ≤ B.colSq j := normSq_nonneg _
      rw [rat_abs_mul, r_abs_nn hcsNN]
      exact rat_mul_le_mul hcsNN (rat_abs_nonneg _) hcolLe hβjAbs
    have h2 : (B.corr β j).abs ≤ (n : Rat) * R.M_X * MrK := by
      unfold BwenProblem.corr dot BwenProblem.col; refine r_tr (finSum_abs_le_l1 _) ?_
      unfold l1Norm; rw [Rat.mul_assoc (n : Rat), ← finSum_const (n := n)]
      exact finSum_le fun i => by
        rw [rat_abs_mul]
        exact rat_mul_le_mul (rat_abs_nonneg _) (rat_abs_nonneg _) (R.hX i j)
          (leaf_res_abs_le_MrK R hβBox hSupp i)
    exact r_tr htri (r_add h1 h2)
  have hgSumErr : (f64ValRat x2bW + f64ValRat xrW - (B.colSq j * β j + B.corr β j)).abs ≤
      dDotK + dDriftK + R.δ_diag := by
    have h1 := rat_abs_add_le (f64ValRat xrW - dot (B.col j) rVec) (dot (B.col j) rVec - B.corr β j)
    have h2 := rat_abs_add_le (f64ValRat xrW - B.corr β j) (f64ValRat x2bW - B.colSq j * β j)
    rw [r_sub_tri] at h1
    rw [show f64ValRat xrW - B.corr β j + (f64ValRat x2bW - B.colSq j * β j) =
      f64ValRat x2bW + f64ValRat xrW - (B.colSq j * β j + B.corr β j) by
      simp only [Rat.sub_eq_add_neg, Rat.neg_add]; ac_rfl] at h2
    exact r_tr h2 (r_add (r_tr h1 (r_add hxrDotErr hxrDriftErr)) hx2bDiagErr)
  have hgSumAbs : (f64ValRat x2bW + f64ValRat xrW).abs ≤ mgK + (dDotK + dDriftK + R.δ_diag) := by
    have ht := rat_abs_add_le (f64ValRat x2bW + f64ValRat xrW - (B.colSq j * β j + B.corr β j))
      (B.colSq j * β j + B.corr β j)
    rw [r_add_sub_cancel] at ht; rw [Rat.add_comm mgK]
    exact r_tr ht (r_add hgSumErr hgExAbs)
  have ⟨hgNN, hgNO⟩ := fadd_nearestOrOverflow hx2bF hxrF
  have hgEq : gW = f64Add x2bW xrW := floatResultRel_eq_pack_of_res_not_nan hgRel hgNN
  have hgF : f64IsFinite gW = true := by
    rw [hgEq]; refine f64IsFinite_of_nearestOrOverflow_lt hgNO ?_
    have hsumLe := r_add hMgKLe (r_ar (c := R.δ_diag) (r_add hDDotKLe hDDriftKLe))
    exact pow2Z_le_lt_maxFinP (r_tr (r_tr hgSumAbs hsumLe)
      (pow2Z_sum_le hMg634 hsum619 (k := 636) (c := 637) (by decide) (by decide) (by decide)))
      (by decide)
  have hgRelErr := fadd_exact_subnormal_relErr hx2bF hxrF (hgEq ▸ hgF)
  rw [← hgEq] at hgRelErr
  have hgErr : (f64ValRat gW - (B.colSq j * β j + B.corr β j)).abs ≤ dCK := by
    have ht := rat_abs_add_le (f64ValRat gW - (f64ValRat x2bW + f64ValRat xrW))
      (f64ValRat x2bW + f64ValRat xrW - (B.colSq j * β j + B.corr β j))
    rw [r_sub_tri] at ht
    have hm := r_ml hgSumAbs r_u
    refine r_tr ht (r_tr (r_add (r_tr hgRelErr hm) hgSumErr) ?_)
    dsimp only [dCK]; rw [Rat.mul_add u64, Rat.add_mul (1 : Rat) u64, Rat.one_mul,
      show u64 * mgK + u64 * (dDotK + dDriftK + R.δ_diag) + (dDotK + dDriftK + R.δ_diag) =
        dDotK + dDriftK + R.δ_diag + u64 * (dDotK + dDriftK + R.δ_diag) + u64 * mgK by ac_rfl]
    exact Rat.le_refl
  have hgAbsLe : (f64ValRat gW).abs ≤ mgK + dCK := by
    have ht := rat_abs_add_le (f64ValRat gW - (B.colSq j * β j + B.corr β j))
      (B.colSq j * β j + B.corr β j)
    rw [r_add_sub_cancel] at ht; rw [Rat.add_comm mgK]; exact r_tr ht (r_add hgErr hgExAbs)
  refine ⟨⟨hcurvF, hcurvLo, hcurvPos, hcurvErr⟩, ⟨hx2bF, hgF⟩,
    fun xuncW bnewW hBrPos hBrNeg hBrZero hbnewDef => ?_⟩
  have hgAbs637 : (f64ValRat gW).abs ≤ pow2Z 637 :=
    r_tr hgAbsLe (r_tr (r_add hMgKLe hDCKLe) hMgdc635)
  have ⟨hxuncF, hbnewF, hxuncBr, hbnewVal⟩ := k_coord_xunc_props hgF hcurvF
    hlpF (hlpV ▸ (R.hlamNN j).1) hlnF (hlnV ▸ (R.hlamNN j).2) hloF hhiF
    (by rw [hloV, hhiV]; exact B.hbox j) hcurvPos hcurvLo hc200 hgAbs637
    hBrPos hBrNeg hBrZero hbnewDef
  have hProx := leaf_scalar_prox_err hgF hcurvF hlpF hlnF hloF hhiF
    (hlpV ▸ (R.hlamNN j).1) (hlnV ▸ (R.hlamNN j).2) (by rw [hloV, hhiV]; exact B.hbox j)
    hcurvPos (B.curv_pos j) hgErr hcurvErr hxuncF hxuncBr hbnewVal
  have hbnewBox : B.lo j ≤ f64ValRat bnewW ∧ f64ValRat bnewW ≤ B.hi j := by
    rw [hloV, hhiV] at hProx; exact hProx.1
  have hbnewErr : (f64ValRat bnewW - B.coordTarget β j).abs ≤
      l0CardEpsCoordK n K R.M_X R.M_y R.M_β R.M_lam R.M_ρ cMin := by
    have h2 := hProx.2; rw [hloV, hhiV, hlpV, hlnV] at h2
    have htEq : ratClamp (B.lo j) (B.hi j)
        (ratSoftAsym (B.lamPos j) (B.lamNeg j) (B.colSq j * β j + B.corr β j) / B.curv j) =
        B.coordTarget β j := rfl
    rw [htEq] at h2
    have hsCLe : (ratSoftAsym (B.lamPos j) (B.lamNeg j) (f64ValRat gW)).abs ≤ mgK + dCK :=
      r_tr (ratSoftAsym_abs_le_k (R.hlamNN j).1 (R.hlamNN j).2) hgAbsLe
    have hsExLe : (ratSoftAsym (B.lamPos j) (B.lamNeg j) (B.colSq j * β j + B.corr β j)).abs ≤
        mgK := r_tr (ratSoftAsym_abs_le_k (R.hlamNN j).1 (R.hlamNN j).2) hgExAbs
    have hδcNN : 0 ≤ dCK := r_tr (rat_abs_nonneg _) hgErr
    have h2uNN : 0 ≤ (2 + u64) * u64 := r_mn (r_an (r_nle 0 2 rfl) r_u) r_u
    have hinvC := rat_one_div_le_one_div (rat_div_pos hcPos (r_nlt 0 2 rfl)) hcurvLo
    have hnum1 := r_ar (c := dCK) (r_ml hsCLe h2uNN)
    have ht1 : ((2 + u64) * u64 * (ratSoftAsym (B.lamPos j) (B.lamNeg j) (f64ValRat gW)).abs +
        dCK) / f64ValRat curvW ≤ ((2 + u64) * u64 * (mgK + dCK) + dCK) / (cMin / 2) := by
      have hm := rat_mul_le_mul (r_an (r_mn h2uNN (rat_abs_nonneg _)) hδcNN)
        (rat_div_nonneg (r_nle 0 1 rfl) hcurvPos) hnum1 hinvC
      rwa [r_mul_one_div, r_mul_one_div] at hm
    have hdenProd : (cMin / 2) * cMin ≤ f64ValRat curvW * B.curv j :=
      rat_mul_le_mul (rat_div_nonneg (Rat.le_of_lt hcPos) (r_nlt 0 2 rfl))
        (Rat.le_of_lt hcPos) hcurvLo hcurvLoJ
    have hinvCD := rat_one_div_le_one_div
      (rat_mul_pos (rat_div_pos hcPos (r_nlt 0 2 rfl)) hcPos) hdenProd
    have hnum2 := r_mr hsExLe R.δ_a_nonneg
    have ht2 : (ratSoftAsym (B.lamPos j) (B.lamNeg j) (B.colSq j * β j + B.corr β j)).abs * R.δ_a /
        (f64ValRat curvW * B.curv j) ≤ mgK * R.δ_a / ((cMin / 2) * cMin) := by
      have hm := rat_mul_le_mul (r_mn (rat_abs_nonneg _) R.δ_a_nonneg)
        (rat_div_nonneg (r_nle 0 1 rfl) (rat_mul_pos hcurvPos (B.curv_pos j))) hnum2 hinvCD
      rwa [r_mul_one_div, r_mul_one_div] at hm
    have hEqE : ((2 + u64) * u64 * (mgK + dCK) + dCK) / (cMin / 2) +
        mgK * R.δ_a / ((cMin / 2) * cMin) + eta64 =
        l0CardEpsCoordK n K R.M_X R.M_y R.M_β R.M_lam R.M_ρ cMin := by
      dsimp only [mgK, dCK, dDotK, dDriftK, MrK, dMaxK, MrHatK]
      unfold l0CardEpsCoordK l0LeafCMax BwenBoxRegime.δ_a BwenBoxRegime.δ_col
        BwenBoxRegime.δ_diag BwenBoxRegime.c_max
      rfl
    rw [← hEqE]; exact r_tr h2 (r_ar (r_add ht1 ht2))
  exact ⟨hxuncF, hbnewF, hbnewBox.1, hbnewBox.2, hbnewErr, fun deltaW hdeltaRel =>
    l0_card_k_delta_abs_bound R j hboldF hboldV hbnewF (R.boxFeas_abs_le hβBox j) hbnewBox
      hdeltaRel⟩

/-- **Support-`K` RN-Even Residual Update (`<= std3`):** Advances `l0CardDriftK K t` →
`l0CardDriftK K (t + 1)` at any active (`FIXED1`) coordinate (`t < K`). -/
theorem l0_card_k_res_add_step {n p K : Nat} {B : BwenProblem n p} (R : BwenBoxRegime B)
    (hpM : p ≤ l0CardMaxP) (hKp : K ≤ p) {t : Nat} (ht : t < K)
    {β : RVec p} (j : Fin p) (i : Fin n) (hβBox : B.BoxFeas β) (_hSupp : supportCount β ≤ K)
    {boldW bnewW deltaW xW rW prodW rNewW : BitVec 64}
    (hboldF : f64IsFinite boldW = true) (hboldV : f64ValRat boldW = β j)
    (hbnewF : f64IsFinite bnewW = true)
    (hbnewBox : B.lo j ≤ f64ValRat bnewW ∧ f64ValRat bnewW ≤ B.hi j)
    (hSupp' : supportCount (setCoord β j (f64ValRat bnewW)) ≤ K)
    (hdeltaRel : floatResultRel .d (UnpackedFloat.sub .binary64
      (unpackFloat .d boldW) (unpackFloat .d bnewW)) deltaW)
    (hdeltaF : f64IsFinite deltaW = true)
    (hxF : f64IsFinite xW = true) (hxV : f64ValRat xW = B.X i j)
    (hrF : f64IsFinite rW = true)
    (hrDrift : (f64ValRat rW - B.res β i).abs ≤ l0CardDriftK K t R.M_y R.M_X R.M_β)
    (hpRel : floatResultRel .d (UnpackedFloat.mul .binary64
      (unpackFloat .d deltaW) (unpackFloat .d xW)) prodW)
    (hrNewRel : floatResultRel .d (UnpackedFloat.add .binary64
      (unpackFloat .d rW) (unpackFloat .d prodW)) rNewW) :
    let β' := setCoord β j (f64ValRat bnewW)
    f64IsFinite prodW = true ∧ f64IsFinite rNewW = true ∧
    (f64ValRat rNewW - B.res β' i).abs ≤ l0CardDriftK K (t + 1) R.M_y R.M_X R.M_β := by
  intro β'
  let MrK := l0LeafMrK K R.M_y R.M_X R.M_β
  have hBds := l0_card_regime_pow2_bounds R hpM
  have hMrK_nn := l0LeafMrK_nonneg K R.hMy R.hMX R.hMβ
  have hMrK_le := l0LeafMrK_le_Mr R hKp
  have hMr415 : MrK ≤ pow2Z 415 := r_tr hMrK_le (l0_card_base_pow2_bounds R hpM).1
  have hβ'Box : B.BoxFeas β' := B.setCoord_boxFeas hβBox j hbnewBox
  have hβjAbs : (β j).abs ≤ R.M_β := R.boxFeas_abs_le hβBox j
  have hbnewAbs : (f64ValRat bnewW).abs ≤ R.M_β := by
    have h1 := (rat_abs_le_iff.mp (R.hbox j).1).1; have h2 := (rat_abs_le_iff.mp (R.hbox j).2).2
    exact rat_abs_le_iff.mpr ⟨r_tr h1 hbnewBox.1, r_tr hbnewBox.2 h2⟩
  have hdiffAbs : (β j - f64ValRat bnewW).abs ≤ 2 * R.M_β := by
    have ht' := r_tr (r_abs_sub_le (β j) (f64ValRat bnewW)) (r_add hβjAbs hbnewAbs)
    rwa [← Rat.one_mul R.M_β, ← Rat.add_mul, r_nadd 1 1 2 rfl] at ht'
  have ⟨hdNN, _⟩ := fsub_nearestOrOverflow hboldF hbnewF
  have hdEq : deltaW = f64Sub boldW bnewW := floatResultRel_eq_pack_of_res_not_nan hdeltaRel hdNN
  have hdRelErr := fsub_exact_subnormal_relErr hboldF hbnewF (hdEq ▸ hdeltaF)
  rw [← hdEq, hboldV] at hdRelErr
  have hdAbsLe : (f64ValRat deltaW).abs ≤ (1 + u64) * (2 * R.M_β) := by
    have ht' := rat_abs_add_le (f64ValRat deltaW - (β j - f64ValRat bnewW)) (β j - f64ValRat bnewW)
    rw [r_add_sub_cancel] at ht'
    have h1 := r_tr ht' (r_add (r_tr hdRelErr (r_ml hdiffAbs r_u)) hdiffAbs)
    rwa [show u64 * (2 * R.M_β) + 2 * R.M_β = (1 + u64) * (2 * R.M_β) by
      rw [Rat.add_mul 1 u64, Rat.one_mul, Rat.add_comm]] at h1
  have hK1 : (1 : Rat) ≤ (K : Rat) :=
    Rat.natCast_le_natCast.mpr (Nat.succ_le_of_lt (Nat.lt_of_le_of_lt (Nat.zero_le t) ht))
  have hMXβLe : R.M_X * R.M_β ≤ MrK := by
    dsimp only [MrK]; unfold l0LeafMrK; rw [Rat.mul_assoc (K : Rat)]
    exact r_tr (r_1le_mul hK1 (r_mn R.hMX R.hMβ)) (r_le_add_l R.hMy)
  have hdxAbs : (f64ValRat deltaW * f64ValRat xW).abs ≤ (1 + u64) * (2 * MrK) := by
    rw [rat_abs_mul, hxV]
    have h1 := rat_mul_le_mul (rat_abs_nonneg _) (rat_abs_nonneg _) hdAbsLe (R.hX i j)
    have h2 := r_ml hMXβLe (r_mn (r_nle 0 2 rfl) r_1u_nn)
    rw [show (1 + u64) * (2 * R.M_β) * R.M_X = 2 * (1 + u64) * (R.M_X * R.M_β) by ac_rfl] at h1
    rw [show 2 * (1 + u64) * MrK = (1 + u64) * (2 * MrK) by ac_rfl] at h2
    exact r_tr h1 h2
  have ⟨hpNN, hpNO⟩ := fmul_nearestOrOverflow hdeltaF hxF
  have hpEq : prodW = f64Mul deltaW xW := floatResultRel_eq_pack_of_res_not_nan hpRel hpNN
  have hpF : f64IsFinite prodW = true := by
    rw [hpEq]; refine f64IsFinite_of_nearestOrOverflow_lt hpNO ?_
    have h1 := r_mr r_1u_le2 (r_mn (r_nle 0 2 rfl) hMrK_nn)
    rw [← Rat.mul_assoc 2 2, r_nmul 2 2 4 rfl] at h1
    exact pow2Z_le_lt_maxFinP (r_tr (r_tr hdxAbs h1) (r_p2_scale 4 2 415 417 hMr415 rfl rfl))
      (by decide)
  have hpMix := fmul_mixedRnErr hdeltaF hxF (hpEq ▸ hpF)
  unfold MixedRnErr at hpMix; rw [← hpEq] at hpMix
  have hResUpdate : B.res β' i = B.res β i + (β j - f64ValRat bnewW) * B.X i j := by
    have hsub : B.matVec β' i - B.matVec β i = (f64ValRat bnewW - β j) * B.X i j := by
      unfold BwenProblem.matVec
      rw [← finSum_sub, finSum_congr (g := fun k => if k = j then (f64ValRat bnewW - β j) * B.X i j
        else 0) fun k => by
          dsimp only [β']; unfold setCoord; by_cases hkj : k = j
          · subst hkj; simp only [↓reduceIte]; rw [← r_mul_sub, Rat.mul_comm]
          · simp only [hkj, ↓reduceIte, Rat.sub_self], finSum_ite_eq]
    unfold BwenProblem.res vecSub
    have hmv : B.matVec β' i = B.matVec β i + (f64ValRat bnewW - β j) * B.X i j := by
      rw [← hsub, Rat.add_comm, r_add_sub_cancel]
    rw [hmv, Rat.sub_eq_add_neg, Rat.neg_add, ← Rat.add_assoc, ← Rat.sub_eq_add_neg (B.y i),
      ← Rat.neg_mul, r_neg_sub]
  have hpDiffErr : (f64ValRat prodW - (β j - f64ValRat bnewW) * B.X i j).abs ≤
      6 * u64 * MrK + eta64 := by
    have ht1 := rat_abs_add_le (f64ValRat prodW - f64ValRat deltaW * f64ValRat xW)
      (f64ValRat deltaW * f64ValRat xW - (β j - f64ValRat bnewW) * B.X i j)
    rw [r_sub_tri] at ht1
    have h2 : (f64ValRat deltaW * f64ValRat xW - (β j - f64ValRat bnewW) * B.X i j).abs ≤
        2 * u64 * MrK := by
      rw [hxV, ← r_sub_mul, rat_abs_mul]
      have hm1 := r_ml hdiffAbs r_u
      have hm2 := rat_mul_le_mul (rat_abs_nonneg _) (rat_abs_nonneg _) (r_tr hdRelErr hm1)
        (R.hX i j)
      have hm3 := r_ml hMXβLe (r_mn (r_nle 0 2 rfl) r_u)
      rw [show u64 * (2 * R.M_β) * R.M_X = 2 * u64 * (R.M_X * R.M_β) by ac_rfl] at hm2
      exact r_tr hm2 hm3
    have h3 := r_ml hdxAbs r_u
    have h4 := r_mr r_1u_le2 (r_mn r_u (r_mn (r_nle 0 2 rfl) hMrK_nn))
    rw [show u64 * ((1 + u64) * (2 * MrK)) = (1 + u64) * (u64 * (2 * MrK)) by ac_rfl] at h3
    rw [show 2 * (u64 * (2 * MrK)) = (2 * 2) * u64 * MrK by ac_rfl, r_nmul 2 2 4 rfl] at h4
    refine r_tr ht1 (r_tr (r_add (r_tr hpMix (r_ar (r_tr h3 h4))) h2) ?_)
    rw [show 4 * u64 * MrK + eta64 + 2 * u64 * MrK = (4 + 2) * (u64 * MrK) + eta64 by
      rw [Rat.add_mul]; ac_rfl, r_nadd 4 2 6 rfl, ← Rat.mul_assoc 6]
    exact Rat.le_refl
  have hmidErr : (f64ValRat rW + f64ValRat prodW - B.res β' i).abs ≤
      l0CardDriftK K t R.M_y R.M_X R.M_β + 6 * u64 * MrK + eta64 := by
    have ht1 := rat_abs_add_le (f64ValRat rW - B.res β i)
      (f64ValRat prodW - (β j - f64ValRat bnewW) * B.X i j)
    rw [show f64ValRat rW - B.res β i + (f64ValRat prodW - (β j - f64ValRat bnewW) * B.X i j) =
      f64ValRat rW + f64ValRat prodW - B.res β' i by
      rw [hResUpdate]; simp only [Rat.sub_eq_add_neg, Rat.neg_add]; ac_rfl] at ht1
    rw [Rat.add_assoc (l0CardDriftK K t R.M_y R.M_X R.M_β)]
    exact r_tr ht1 (r_add hrDrift hpDiffErr)
  have hmidAbs : (f64ValRat rW + f64ValRat prodW).abs ≤
      MrK + l0CardDriftK K t R.M_y R.M_X R.M_β + 6 * u64 * MrK + eta64 := by
    have ht1 := rat_abs_add_le (f64ValRat rW + f64ValRat prodW - B.res β' i) (B.res β' i)
    rw [r_add_sub_cancel] at ht1
    have h1 := r_tr ht1 (r_add hmidErr (leaf_res_abs_le_MrK R hβ'Box hSupp' i))
    rwa [show l0CardDriftK K t R.M_y R.M_X R.M_β + 6 * u64 * MrK + eta64 + MrK =
      MrK + l0CardDriftK K t R.M_y R.M_X R.M_β + 6 * u64 * MrK + eta64 by ac_rfl] at h1
  have ⟨hrNN, hrNO⟩ := fadd_nearestOrOverflow hrF hpF
  have hrEq : rNewW = f64Add rW prodW := floatResultRel_eq_pack_of_res_not_nan hrNewRel hrNN
  have hδtLe : l0CardDriftK K t R.M_y R.M_X R.M_β ≤ l0LeafDeltaRMaxK K R.M_y R.M_X R.M_β :=
    l0CardDriftK_le_max R.hMy R.hMX R.hMβ (Nat.le_trans hKp hpM) (Nat.le_of_lt ht)
  have h6u1 : 6 * u64 ≤ 1 := by
    have h := r_ml r_u128 (r_nle 0 6 rfl)
    exact r_tr h (by rw [show (6 : Rat) * (1 / 128) = 6 / 128 by
      rw [Rat.div_def, Rat.div_def, Rat.one_mul]]; exact r_qle_n 6 128 1 rfl)
  have hrNewF : f64IsFinite rNewW = true := by
    rw [hrEq]; refine f64IsFinite_of_nearestOrOverflow_lt hrNO ?_
    have hMrHat416 : l0CardMrHat R ≤ pow2Z 416 := hBds.2.2.1
    have h1 : MrK + l0CardDriftK K t R.M_y R.M_X R.M_β ≤ pow2Z 416 :=
      r_tr (r_al hδtLe) (r_tr (l0LeafMrHatK_le_card R hKp) hMrHat416)
    have h2 : 6 * u64 * MrK ≤ pow2Z 416 :=
      r_tr (r_le1_mul h6u1 hMrK_nn) (r_tr hMr415 (pow2Z_le_of_le (by decide)))
    have h3 : eta64 ≤ pow2Z 416 := r_tr eta64_le_pow2Z (pow2Z_le_of_le (by decide))
    have hsum := r_tr hmidAbs (r_add3 h1 h2 h3)
    rw [show pow2Z 416 + pow2Z 416 + pow2Z 416 = 3 * pow2Z 416 by
      rw [← r_nadd 2 1 3 rfl, ← r_nadd 1 1 2 rfl, Rat.add_mul, Rat.add_mul, Rat.one_mul]] at hsum
    exact pow2Z_le_lt_maxFinP (r_tr hsum (r_p2_scale 3 2 416 418 Rat.le_refl rfl rfl)) (by decide)
  have hrRelErr := fadd_exact_subnormal_relErr hrF hpF (hrEq ▸ hrNewF)
  rw [← hrEq] at hrRelErr
  refine ⟨hpF, hrNewF, ?_⟩
  have htri := rat_abs_add_le (f64ValRat rNewW - (f64ValRat rW + f64ValRat prodW))
    (f64ValRat rW + f64ValRat prodW - B.res β' i)
  rw [r_sub_tri] at htri
  have hm := r_ml hmidAbs r_u
  have h6u : u64 * (6 * u64 * MrK) ≤ u64 * MrK := by
    rw [show u64 * (6 * u64 * MrK) = (6 * u64) * (u64 * MrK) by ac_rfl]
    exact r_le1_mul h6u1 (r_mn r_u hMrK_nn)
  have hue : u64 * eta64 ≤ eta64 := r_le1_mul (r_tr u64_le_half (r_qle_n 1 2 1 rfl)) r_e
  have hstep : (1 + u64) * l0CardDriftK K t R.M_y R.M_X R.M_β + (8 * u64 * MrK + 2 * eta64) ≤
      l0CardDriftK K (t + 1) R.M_y R.M_X R.M_β := by
    unfold l0CardDriftK; rw [ratPow_succ, Rat.natCast_add]
    have hpow1 : 1 ≤ ratPow (1 + u64) (t + 1) := ratPow_ge_one_k (t + 1)
    have hAnn : 0 ≤ 8 * u64 * MrK + 2 * eta64 :=
      r_an (r_mn (r_mn (r_nle 0 8 rfl) r_u) hMrK_nn) (r_mn (r_nle 0 2 rfl) r_e)
    have h1 := r_1le_mul hpow1 hAnn
    rw [ratPow_succ] at h1; dsimp only [MrK] at h1 ⊢
    refine r_tr (r_al h1) ?_
    have halg : ∀ a b d0 t' A : Rat,
        a * (b * (d0 + t' * A)) + a * b * A = a * b * (d0 + (t' + 1) * A) := fun a b d0 t' A => by
      rw [Rat.add_mul t' 1, Rat.one_mul, Rat.mul_add (a * b) d0,
        Rat.mul_add (a * b) (t' * A), ← Rat.mul_assoc a b (d0 + t' * A),
        Rat.mul_add (a * b) d0 (t' * A), Rat.add_assoc]
    rw [show ((1 : Nat) : Rat) = 1 from rfl, halg]; exact Rat.le_refl
  have hcomb : u64 * (MrK + l0CardDriftK K t R.M_y R.M_X R.M_β + 6 * u64 * MrK + eta64) +
      (l0CardDriftK K t R.M_y R.M_X R.M_β + 6 * u64 * MrK + eta64) ≤
      (1 + u64) * l0CardDriftK K t R.M_y R.M_X R.M_β + (8 * u64 * MrK + 2 * eta64) := by
    rw [Rat.mul_add u64, Rat.mul_add u64, Rat.mul_add u64]
    have hbound := r_ar (c := l0CardDriftK K t R.M_y R.M_X R.M_β + 6 * u64 * MrK + eta64)
      (r_add (r_al (c := u64 * MrK + u64 * l0CardDriftK K t R.M_y R.M_X R.M_β) h6u) hue)
    refine r_tr hbound ?_
    have halg : ∀ u m d e : Rat,
        u * m + u * d + u * m + e + (d + 6 * u * m + e) =
        (1 + u) * d + (8 * u * m + 2 * e) := fun u m d e => by
      rw [← r_nadd 2 6 8 rfl, ← r_nadd 1 1 2 rfl]
      simp only [Rat.add_mul, Rat.one_mul]; ac_rfl
    rw [halg]; exact Rat.le_refl
  exact r_tr htri (r_tr (r_add (r_tr hrRelErr hm) hmidErr) (r_tr hcomb hstep))

#assert_std3 l0CardDriftK_le_max
#assert_std3 leaf_res_abs_le_MrK
#assert_std3 card_penCoord_diff_le
#assert_std3 l0CardDualMvK_pow2_bounds
#assert_std3 l0CardEpsCoordK_nonneg
#assert_std3 leaf_obj_sub_of_supported
#assert_std3 l0_card_k_coord_curv_g_prox
#assert_std3 l0_card_k_res_add_step

end
end LeanQbe.T.Examples.NumOpt.Proofs.L0Card.RelaxedCoordMath
