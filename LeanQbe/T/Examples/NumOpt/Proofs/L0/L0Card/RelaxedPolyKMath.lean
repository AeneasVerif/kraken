/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.NumOpt.Proofs.L0.L0Card.RelaxedCoordMath
import LeanQbe.T.Examples.NumOpt.Proofs.L0.L0Solver.LeafMath
import LeanQbe.T.Examples.NumOpt.Proofs.L0.L0Solver.LeafCcdMath
meta import LeanQbe.T.Native.Std3Guard

/-!
# `NumOpt.Proofs.L0Card.RelaxedPolyKMath`: Support-`K` (`ρ > 0`) Leaf Contraction & Closure Math

Pure (`<= std3`, zero `sorry`, zero legacy tactics, zero C0 stepping) support-`K` (`ρ > 0`) leaf
convergence & closure theory composing `CR-1`'s `l0LeafECycK`, `l0LeafPrimalFpErrK`,
`bwen_leaf_primal_subopt_to_dual_gap_K`, and `bwen_leaf_dualObj_sub_le_of_res_err_K`:
1. `l0_card_polyK_cycle_contraction` (`q = bwenCycleFactorQ K ρMin (l0LeafLipK n K M_X)`).
2. `l0_card_polyK_early_stop_dual_gap` (ZERO `p` early-stop `2e-13` KKT dual-gap bound).
3. `l0CardPolyKFpFloor` (ZERO `p` when `exactCard = false`!), `l0CardPolyKIterBound`, and
   `l0_card_polyK_leaf_gap_closes`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.NumOpt.Proofs.L0Card.RelaxedPolyKMath

open LeanQbe.T Float.Model
open LeanQbe.T.Examples.NumOpt.Spec
open LeanQbe.T.Examples.NumOpt.Proofs.L0Card.CompleteSpecs
open LeanQbe.T.Examples.NumOpt.Proofs.L0Card.RelaxedCoordMath
open LeanQbe.T.Examples.NumOpt.Proofs.L0Solver.LeafMath
open LeanQbe.T.Examples.NumOpt.Proofs.L0Solver.LeafCcdMath

@[expose] public section

/-- Support-`K` early-stop (`max_delta < 1e-13`) KKT dual-gap bound at `ρ > 0` (ZERO `p`!). -/
def l0CardStopGapK (n K : Nat) (M_X M_y M_β M_lam M_ρ ρMin : Rat) : Rat :=
  let εc := l0CardEpsCoordK n K M_X M_y M_β M_lam M_ρ ρMin
  let Δv := ((K + 1 : Nat) : Rat) * (n : Rat) * ratSq M_X * (l0CardStopDeltaEff + εc)
  let M_corr := (n : Rat) * M_X * l0LeafMrK K M_y M_X M_β
  let L_pen := M_lam + M_ρ * M_β + M_corr
  (K : Rat) * (ratSq Δv / (2 * ρMin) + L_pen * εc)

/-- Support-`K` combined non-decaying leaf error floor base (`ρ > 0`; `exactCard = false` is
100% `p`-FREE!). -/
def l0CardPolyKBase {n p : Nat} {B : BwenProblem n p} (Rg : BwenBoxRegime B)
    (K : Nat) (M_lam0 : Rat) (exactCard : Bool) : Rat :=
  (1 + 4 * u64) *
    (l0LeafCcdDualFloorK n K Rg.M_X Rg.M_y Rg.M_β Rg.M_lam Rg.M_ρ Rg.ρMin +
      l0CardStopGapK n K Rg.M_X Rg.M_y Rg.M_β Rg.M_lam Rg.M_ρ Rg.ρMin +
      l0LeafDualThetaErrK n K Rg.M_X Rg.M_y Rg.M_β +
      l0LeafPrimalFpErrK n K Rg.M_X Rg.M_y Rg.M_β Rg.M_lam Rg.M_ρ M_lam0 +
      l0CardDualFpErrK n K Rg.M_X Rg.M_y Rg.M_β Rg.M_lam Rg.M_ρ M_lam0 +
      (if exactCard then l0CardNudgeErr Rg else 0)) +
  4 * eta64

/-- **Tightened Support-`K` Leaf Error Floor (`l0CardPolyKFpFloor`, `ρ > 0`):**
When `exactCard = false` (`.atMost K`), depends ONLY on `(n, K)` — **ZERO ambient `p`**! -/
def l0CardPolyKFpFloor {n p : Nat} {B : BwenProblem n p} (Rg : BwenBoxRegime B)
    (K : Nat) (M_lam0 : Rat) (exactCard : Bool) : Rat :=
  let base := l0CardPolyKBase Rg K M_lam0 exactCard
  if exactCard then max (2 * base) (l0CardNudgeMinTol Rg) else base

/-- **Tightened Support-`K` Leaf Sweep Budget (`l0CardPolyKIterBound`, `ρ > 0`):**
Uses support-`K` contraction `bwenCycleRatioC K ρMin (l0LeafLipK n K M_X)` — **ZERO ambient `p`**!
  -/
def l0CardPolyKIterBound {n p : Nat} {B : BwenProblem n p} (Rg : BwenBoxRegime B)
    (K : Nat) (M_lam0 tol : Rat) (exactCard : Bool) : Nat :=
  let L_K := l0LeafLipK n K Rg.M_X
  let base := l0CardPolyKBase Rg K M_lam0 exactCard
  let avail := if exactCard then tol / 2 - base else tol - base
  let scale := (1 + 4 * u64) * (4 * (K : Rat) * l0LeafCMax n Rg.M_X Rg.M_ρ / Rg.ρMin)
  max 1 (bwenCodeIterBound K Rg.ρMin L_K 0 (l0LeafH0K n Rg.M_y) (avail / scale))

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
private theorem r_sub_zero (a : Rat) : a - 0 = a := by
  rw [Rat.sub_eq_add_neg, Rat.neg_zero, Rat.add_zero]
private theorem r_zero_sub (a : Rat) : 0 - a = -a := by
  rw [Rat.sub_eq_add_neg, Rat.zero_add]
private theorem r_neg_sub (a b : Rat) : -(a - b) = b - a := by
  rw [Rat.sub_eq_add_neg, Rat.sub_eq_add_neg, Rat.neg_add, Rat.neg_neg, Rat.add_comm]
private theorem r_add_sub_cancel (a b : Rat) : a - b + b = a := by
  rw [Rat.sub_eq_add_neg, Rat.add_assoc, Rat.neg_add_cancel, Rat.add_zero]
private theorem r_sub_tri (a b c : Rat) : (a - b) + (b - c) = a - c := by
  rw [Rat.sub_eq_add_neg, Rat.sub_eq_add_neg, Rat.sub_eq_add_neg,
    show a + -b + (b + -c) = a + (-b + b) + -c by ac_rfl, Rat.neg_add_cancel, Rat.add_zero]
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
private theorem r_qeq_n (a b c : Nat) (h : (Nat.ble 1 b && (a == c * b)) = true) :
    OfNat.ofNat (α := Rat) a / OfNat.ofNat b = OfNat.ofNat c := by
  have ⟨hb, heq⟩ := Bool.and_eq_true_iff.mp h; change (a : Rat) / (b : Rat) = (c : Rat)
  have h1 : (a : Rat) = (c : Rat) * (b : Rat) := by rw [← Rat.natCast_mul, beq_iff_eq.mp heq]
  rw [h1, Rat.mul_div_cancel (Rat.ne_of_gt (Rat.natCast_pos.mpr (Nat.le_of_ble_eq_true hb)))]
private theorem r_qmul_n (a b c d : Nat) (h : (Nat.ble 1 b && (a * c == d * b)) = true) :
    OfNat.ofNat (α := Rat) a / OfNat.ofNat b * OfNat.ofNat c = OfNat.ofNat d := by
  change (a : Rat) / (b : Rat) * (c : Rat) = (d : Rat)
  rw [Rat.div_def, Rat.mul_assoc, Rat.mul_comm ((b : Rat)⁻¹), ← Rat.mul_assoc, ← Rat.div_def,
    ← Rat.natCast_mul]; exact r_qeq_n (a * c) b d h
private theorem r_sub_nn {a b : Rat} (h : b ≤ a) : 0 ≤ a - b := by
  have h1 := r_sub h (Rat.le_refl (a := b)); rwa [Rat.sub_self] at h1
private theorem r_sub_pos {a b : Rat} (h : b < a) : 0 < a - b := by
  have h1 := Rat.add_lt_add_right (c := -b).mpr h
  rwa [Rat.add_neg_cancel, ← Rat.sub_eq_add_neg] at h1
private theorem r_abs_nn {x : Rat} (h : 0 ≤ x) : x.abs = x := by rw [rat_abs_eq, ite_eq_left h]
private theorem r_div2_eq (a : Rat) : a / 2 = (1 / 2) * a := by
  rw [Rat.div_def, Rat.div_def, Rat.one_mul, Rat.mul_comm]
private theorem r_inv_mul_pair {a b : Rat} (ha : a ≠ 0) (hb : b ≠ 0) :
    (a * b)⁻¹ = a⁻¹ * b⁻¹ := by
  have hab : a * b ≠ 0 := fun h0 => hb (by
    have h := congrArg (a⁻¹ * ·) h0
    rwa [← Rat.mul_assoc, Rat.inv_mul_cancel _ ha, Rat.one_mul, Rat.mul_zero] at h)
  have hm : (a * b) * (a⁻¹ * b⁻¹) = 1 := by
    rw [show a * b * (a⁻¹ * b⁻¹) = (a * a⁻¹) * (b * b⁻¹) by ac_rfl,
      Rat.mul_inv_cancel _ ha, Rat.mul_inv_cancel _ hb, Rat.mul_one]
  have h := congrArg ((a * b)⁻¹ * ·) hm
  rw [← Rat.mul_assoc, Rat.inv_mul_cancel _ hab, Rat.one_mul, Rat.mul_one] at h; exact h.symm
private theorem r_young_sub {r d ρ : Rat} (hρ : 0 < ρ) :
    r * d - (ρ / 2) * ratSq d ≤ ratSq r / (2 * ρ) := by
  have h2ρ : 0 < 2 * ρ := rat_mul_pos (r_nlt 0 2 rfl) hρ
  have hne : ρ ≠ 0 := Rat.ne_of_gt hρ
  have hsq := rat_div_nonneg (ratSq_nonneg (r - ρ * d)) h2ρ
  have halg : ratSq (r - ρ * d) / (2 * ρ) = ratSq r / (2 * ρ) - r * d + (ρ / 2) * ratSq d := by
    unfold ratSq
    rw [r_sub_mul, r_mul_sub, r_mul_sub, Rat.div_def, Rat.div_def, Rat.div_def,
      r_inv_mul_pair (by decide : (2 : Rat) ≠ 0) hne, r_sub_mul, r_sub_mul, r_sub_mul]
    have h1 : r * (ρ * d) * (2⁻¹ * ρ⁻¹) = (1 / 2) * (r * d) := by
      rw [Rat.div_def, Rat.one_mul,
        show r * (ρ * d) * (2⁻¹ * ρ⁻¹) = 2⁻¹ * (r * d) * (ρ * ρ⁻¹) by ac_rfl,
        Rat.mul_inv_cancel _ hne, Rat.mul_one]
    have h2 : ρ * d * r * (2⁻¹ * ρ⁻¹) = (1 / 2) * (r * d) := by
      rw [show ρ * d * r = r * (ρ * d) by ac_rfl]; exact h1
    have h3 : ρ * d * (ρ * d) * (2⁻¹ * ρ⁻¹) = ρ * 2⁻¹ * (d * d) := by
      rw [show ρ * d * (ρ * d) * (2⁻¹ * ρ⁻¹) = ρ * 2⁻¹ * (d * d) * (ρ * ρ⁻¹) by ac_rfl,
        Rat.mul_inv_cancel _ hne, Rat.mul_one]
    have hhalf2 : (1 / 2 : Rat) + 1 / 2 = 1 := by
      rw [← Rat.mul_one (1 / 2 : Rat), ← Rat.mul_add, r_nadd 1 1 2 rfl, r_qmul_n 1 2 2 1 rfl]
    rw [h1, h2, h3]
    simp only [Rat.sub_eq_add_neg, Rat.neg_add, Rat.neg_neg]
    rw [show r * r * (2⁻¹ * ρ⁻¹) + -((1 / 2) * (r * d)) +
        (-((1 / 2) * (r * d)) + ρ * 2⁻¹ * (d * d)) =
        r * r * (2⁻¹ * ρ⁻¹) + -(((1 / 2) + (1 / 2)) * (r * d)) + ρ * 2⁻¹ * (d * d) by
        rw [Rat.add_mul, Rat.neg_add]; ac_rfl, hhalf2, Rat.one_mul]
  rw [halg] at hsq
  have h1 := r_al (c := r * d - (ρ / 2) * ratSq d) hsq
  rw [Rat.add_zero] at h1
  rwa [show r * d - (ρ / 2) * ratSq d + (ratSq r / (2 * ρ) - r * d + (ρ / 2) * ratSq d) =
    ratSq r / (2 * ρ) by
    simp only [Rat.sub_eq_add_neg]
    rw [show r * d + -((ρ / 2) * ratSq d) + (ratSq r / (2 * ρ) + -(r * d) + (ρ / 2) * ratSq d) =
      ratSq r / (2 * ρ) + ((r * d + -(r * d)) + (-((ρ / 2) * ratSq d) + (ρ / 2) * ratSq d)) by
      ac_rfl, Rat.add_neg_cancel, Rat.neg_add_cancel, Rat.add_zero, Rat.add_zero]] at h1

public section

private theorem l0LeafCcdDualFloorK_nonneg (n K : Nat) {M_X M_y M_β M_lam M_ρ ρMin : Rat}
    (hMX : 0 ≤ M_X) (hMy : 0 ≤ M_y) (hMβ : 0 ≤ M_β) (hMlam : 0 ≤ M_lam) (hMρ : 0 ≤ M_ρ)
    (hρPos : 0 < ρMin) : 0 ≤ l0LeafCcdDualFloorK n K M_X M_y M_β M_lam M_ρ ρMin := by
  unfold l0LeafCcdDualFloorK l0LeafECycK l0LeafCMax l0LeafLipK
  have hcMax : 0 ≤ (n : Rat) * ratSq M_X + M_ρ := r_an (r_mn (r_nn n) (ratSq_nonneg M_X)) hMρ
  let ec := l0CardEpsCoordK n K M_X M_y M_β M_lam M_ρ ρMin
  have hε : 0 ≤ ec :=
    l0CardEpsCoordK_nonneg (n := n) (K := K) (M_lam := M_lam) hMX hMy hMβ hMρ hρPos
  let cMax := (n : Rat) * ratSq M_X + M_ρ
  let L_K := (n : Rat) * (K : Rat) * ratSq M_X
  let g1 := (n : Rat) * M_X * l0LeafMrK K M_y M_X M_β + M_lam + M_ρ * M_β
  let eStep := (cMax / 2) * ratSq ec + g1 * ec
  let ePath := (K : Rat) * ((4 / ρMin) * eStep + 2 * ratSq ec)
  let eW :=
    ((K : Rat) * ((n : Rat) * (K : Rat) * ratSq M_X + M_ρ) / 2) * ratSq ec + (K : Rat) * g1 * ec
  change 0 ≤ (4 * (K : Rat) * cMax / ρMin) *
    (((eW + ((K : Rat) * ratSq L_K / ρMin) * (ePath + 4 * (K : Rat) * ratSq ec)) /
      (1 + bwenCycleRatioC K ρMin L_K)) / (1 - bwenCycleFactorQ K ρMin L_K))
  have hcNN : 0 ≤ bwenCycleRatioC K ρMin L_K :=
    rat_div_nonneg (r_mn (r_mn (r_nle 0 4 rfl) (r_nn K)) (ratSq_nonneg L_K))
      (rat_mul_pos hρPos hρPos)
  have h1c : 0 < 1 + bwenCycleRatioC K ρMin L_K :=
    rat_lt_of_lt_of_le (r_nlt 0 1 rfl) (r_le_add_r hcNN)
  have h1mq : 0 < 1 - bwenCycleFactorQ K ρMin L_K := by
    unfold bwenCycleFactorQ
    have hne : 1 + bwenCycleRatioC K ρMin L_K ≠ 0 := Rat.ne_of_gt h1c
    have hrew : ∀ x : Rat, 1 + x ≠ 0 → 1 - x / (1 + x) = 1 / (1 + x) := fun x hnx => by
      have h1 : (1 + x) / (1 + x) = 1 := by rw [Rat.div_def, Rat.mul_inv_cancel _ hnx]
      have h' := congrArg (· - x / (1 + x)) h1
      rw [Rat.div_def (1 + x), Rat.div_def x, ← r_sub_mul,
        Rat.sub_eq_add_neg (1 + x), Rat.add_assoc, Rat.add_neg_cancel, Rat.add_zero,
        ← Rat.div_def] at h'
      exact h'.symm
    rw [hrew _ hne]; exact rat_div_pos (r_nlt 0 1 rfl) h1c
  have hG1 : 0 ≤ g1 :=
    r_an (r_an (r_mn (r_mn (r_nn n) hMX) (l0LeafMrK_nonneg K hMy hMX hMβ)) hMlam) (r_mn hMρ hMβ)
  have heStep : 0 ≤ eStep :=
    r_an (r_mn (rat_div_nonneg hcMax (r_nlt 0 2 rfl)) (ratSq_nonneg ec)) (r_mn hG1 hε)
  have hePath : 0 ≤ ePath :=
    r_mn (r_nn K) (r_an (r_mn (rat_div_nonneg (r_nle 0 4 rfl) hρPos) heStep)
      (r_mn (r_nle 0 2 rfl) (ratSq_nonneg ec)))
  have hkn : 0 ≤ (n : Rat) * (K : Rat) * ratSq M_X + M_ρ :=
    r_an (r_mn (r_mn (r_nn n) (r_nn K)) (ratSq_nonneg M_X)) hMρ
  have heW : 0 ≤ eW :=
    r_an (r_mn (rat_div_nonneg (r_mn (r_nn K) hkn) (r_nlt 0 2 rfl)) (ratSq_nonneg ec))
      (r_mn (r_mn (r_nn K) hG1) hε)
  have hEC : 0 ≤ (eW + ((K : Rat) * ratSq L_K / ρMin) * (ePath + 4 * (K : Rat) * ratSq ec)) /
      (1 + bwenCycleRatioC K ρMin L_K) :=
    rat_div_nonneg (r_an heW (r_mn (rat_div_nonneg (r_mn (r_nn K) (ratSq_nonneg L_K)) hρPos)
      (r_an hePath (r_mn (r_mn (r_nle 0 4 rfl) (r_nn K)) (ratSq_nonneg ec))))) h1c
  exact r_mn (rat_div_nonneg (r_mn (r_mn (r_nle 0 4 rfl) (r_nn K)) hcMax) hρPos)
    (rat_div_nonneg hEC h1mq)

private theorem l0CardStopGapK_nonneg (n K : Nat) {M_X M_y M_β M_lam M_ρ ρMin : Rat}
    (hMX : 0 ≤ M_X) (hMy : 0 ≤ M_y) (hMβ : 0 ≤ M_β) (hMlam : 0 ≤ M_lam) (hMρ : 0 ≤ M_ρ)
    (hρPos : 0 < ρMin) : 0 ≤ l0CardStopGapK n K M_X M_y M_β M_lam M_ρ ρMin := by
  unfold l0CardStopGapK
  let εc := l0CardEpsCoordK n K M_X M_y M_β M_lam M_ρ ρMin
  let Δv := ((K + 1 : Nat) : Rat) * (n : Rat) * ratSq M_X * (l0CardStopDeltaEff + εc)
  let L_pen := M_lam + M_ρ * M_β + (n : Rat) * M_X * l0LeafMrK K M_y M_X M_β
  change 0 ≤ (K : Rat) * (ratSq Δv / (2 * ρMin) + L_pen * εc)
  have hε : 0 ≤ εc :=
    l0CardEpsCoordK_nonneg (n := n) (K := K) (M_lam := M_lam) hMX hMy hMβ hMρ hρPos
  have h1 : 0 ≤ ratSq Δv / (2 * ρMin) :=
    rat_div_nonneg (ratSq_nonneg Δv) (rat_mul_pos (r_nlt 0 2 rfl) hρPos)
  have hL : 0 ≤ L_pen :=
    r_an (r_an hMlam (r_mn hMρ hMβ))
      (r_mn (r_mn (r_nn n) hMX) (l0LeafMrK_nonneg K hMy hMX hMβ))
  exact r_mn (r_nn K) (r_an h1 (r_mn hL hε))

private theorem polyK_approxCycle_final_at_step {p : Nat} {steps pre suf : List (ApproxStep p)}
    {st : ApproxStep p} (β0 : RVec p)
    (hnodup : (steps.map ApproxStep.coord).Nodup)
    (hsp : steps = pre ++ st :: suf) (hacc : st.accepted = true) :
    approxCycle steps β0 st.coord = st.value := by
  have hnotS : st.coord ∉ suf.map ApproxStep.coord := by
    rw [hsp, List.map_append, List.map_cons] at hnodup
    exact (List.nodup_cons.mp (List.nodup_append.mp hnodup).2.1).1
  rw [hsp, approxCycle_append]
  have hstep : approxCycle (st :: suf) (approxCycle pre β0) =
      approxCycle suf (setCoord (approxCycle pre β0) st.coord st.value) := by
    dsimp only [approxCycle]; unfold applyApproxStep; rw [hacc]; simp only [↓reduceIte]
  rw [hstep, approxCycle_apply_of_not_mem hnotS]
  unfold setCoord; simp only [↓reduceIte]

private theorem polyK_corr_setCoord {n p : Nat} (B : BwenProblem n p) (β : RVec p)
    (j : Fin p) (v : Rat) :
    B.corr (setCoord β j v) j = B.corr β j + B.colSq j * (β j - v) := by
  unfold BwenProblem.corr BwenProblem.colSq normSq dot BwenProblem.col BwenProblem.res vecSub
    BwenProblem.matVec
  have hstep : ∀ i : Fin n, B.y i - finSum (fun k => B.X i k * setCoord β j v k) =
      (B.y i - finSum (fun k => B.X i k * β k)) + B.X i j * (β j - v) := fun i => by
    have hsub : finSum (fun k => B.X i k * setCoord β j v k) - finSum (fun k => B.X i k * β k) =
        B.X i j * (v - β j) := by
      rw [← finSum_sub, finSum_congr (g := fun k => if k = j then B.X i j * (v - β j) else 0)
        fun k => by
          unfold setCoord; by_cases h : k = j
          · subst h; simp only [↓reduceIte]; exact (r_mul_sub _ _ _).symm
          · simp only [h, ↓reduceIte, Rat.sub_self],
        finSum_ite_eq]
    have hmv : finSum (fun k => B.X i k * setCoord β j v k) =
        finSum (fun k => B.X i k * β k) + B.X i j * (v - β j) := by
      rw [← hsub, Rat.add_comm, r_add_sub_cancel]
    rw [hmv, Rat.sub_eq_add_neg, Rat.neg_add, ← Rat.add_assoc, ← Rat.sub_eq_add_neg (B.y i),
      ← Rat.mul_neg, r_neg_sub]
  rw [finSum_congr
    (g := fun i => B.X i j * (B.y i - finSum fun k => B.X i k * β k) +
      B.X i j * (B.X i j * (β j - v))) (fun i => by rw [hstep i, Rat.mul_add]), finSum_add]
  have h2 : finSum (fun i : Fin n => B.X i j * (B.X i j * (β j - v))) =
      finSum (fun i : Fin n => ratSq (B.X i j)) * (β j - v) := by
    rw [finSum_congr (g := fun i => (β j - v) * ratSq (B.X i j))
      fun i => by unfold ratSq; ac_rfl, finSum_mul_left, Rat.mul_comm]
  rw [h2]

private theorem polyK_stop_coord_gap {n p : Nat} (B : BwenProblem n p)
    (R : BwenBoxRegime B) (hρPos : 0 < R.ρMin) (j : Fin p)
    {β β_j : RVec p} {εc Δv M_corr : Rat}
    (hβ : B.BoxFeas β) (hεc : 0 ≤ εc)
    (hclose : (β j - B.coordTarget β_j j).abs ≤ εc)
    (hcorr : (B.corr β j - (B.corr β_j j + B.colSq j * (β_j j - B.coordTarget β_j j))).abs ≤ Δv)
    (hcorrBd : (B.corr β j).abs ≤ M_corr) :
    B.penCoord j (β j) + B.conjCoord j (B.corr β j) - β j * B.corr β j ≤
      ratSq Δv / (2 * R.ρMin) + (R.M_lam + R.M_ρ * R.M_β + M_corr) * εc := by
  let t := B.coordTarget β_j j
  let w' := B.corr β_j j + B.colSq j * (β_j j - t)
  have ht : B.lo j ≤ t ∧ t ≤ B.hi j := B.coordTarget_boxFeas β_j j
  obtain ⟨z, hz, hcj⟩ := B.conjCoord_attained j (B.corr β j)
  have hpenZ := B.penCoord_ge_of_coordTarget β_j j hz
  have hρd := r_mr (rat_div_le_div_of_nonneg_right (R.hrhoLo j) (r_nlt 0 2 rfl))
    (ratSq_nonneg (z - t))
  have hmax : B.corr β j * z - B.penCoord j z ≤
      B.corr β j * t - B.penCoord j t + ratSq Δv / (2 * R.ρMin) := by
    let δ := B.corr β j - w'
    let d := z - t
    have hyoung : δ * d - (R.ρMin / 2) * ratSq d ≤ ratSq δ / (2 * R.ρMin) := r_young_sub hρPos
    have hΔNN : 0 ≤ Δv := r_tr (rat_abs_nonneg _) hcorr
    have hsqLe : ratSq δ ≤ ratSq Δv :=
      rat_sq_le_sq_of_abs_le (a := δ) (b := Δv) (by rw [r_abs_nn hΔNN]; exact hcorr)
    have hdivLe := rat_div_le_div_of_nonneg_right hsqLe (rat_mul_pos (r_nlt 0 2 rfl) hρPos)
    have hpenZ' : w' * (z - t) + (R.ρMin / 2) * ratSq (z - t) ≤
        B.penCoord j z - B.penCoord j t := by
      have h1 : w' * (z - t) + (B.rho j / 2) * ratSq (z - t) ≤ B.penCoord j z - B.penCoord j t := by
        dsimp only [w', t]; rw [← polyK_corr_setCoord B β_j j t]; exact hpenZ
      exact r_tr (r_al hρd) h1
    have hsub1 := r_sub (Rat.le_refl (a := B.corr β j * (z - t))) hpenZ'
    rw [show B.corr β j * (z - t) - (w' * (z - t) + (R.ρMin / 2) * ratSq (z - t)) =
      δ * d - (R.ρMin / 2) * ratSq d by
        dsimp only [δ, d]; rw [r_sub_mul]
        simp only [Rat.sub_eq_add_neg, Rat.neg_add]; ac_rfl] at hsub1
    have hle1 := r_tr hsub1 (r_tr hyoung hdivLe)
    have hadd1 := r_ar (c := B.corr β j * t - B.penCoord j t) hle1
    rw [show B.corr β j * (z - t) - (B.penCoord j z - B.penCoord j t) +
        (B.corr β j * t - B.penCoord j t) = B.corr β j * z - B.penCoord j z by
        rw [r_mul_sub]; simp only [Rat.sub_eq_add_neg, Rat.neg_add, Rat.neg_neg]
        rw [show B.corr β j * z + -(B.corr β j * t) + (-B.penCoord j z + B.penCoord j t) +
            (B.corr β j * t + -B.penCoord j t) =
            B.corr β j * z + -B.penCoord j z +
            ((-(B.corr β j * t) + B.corr β j * t) + (B.penCoord j t + -B.penCoord j t)) by ac_rfl,
          Rat.neg_add_cancel, Rat.add_neg_cancel, Rat.add_zero, Rat.add_zero],
      Rat.add_comm (ratSq Δv / (2 * R.ρMin))] at hadd1
    exact hadd1
  have hpenDiff : B.penCoord j (β j) - B.penCoord j t ≤ (R.M_lam + R.M_ρ * R.M_β) * εc := by
    have htAbs : t.abs ≤ R.M_β := by
      have ⟨h1, h2⟩ := R.hbox j; rw [rat_abs_le_iff] at h1 h2 ⊢
      exact ⟨r_tr h1.1 ht.1, r_tr ht.2 h2.2⟩
    have hβAbs := R.boxFeas_abs_le hβ j
    have hpos : ratPosPart (β j) - ratPosPart t ≤ εc := by
      have h1 : ratPosPart (β j) - ratPosPart t ≤ (β j - t).abs := by
        unfold ratPosPart
        by_cases hu0 : 0 ≤ β j
        · simp only [hu0, ↓reduceIte]
          by_cases hv0 : 0 ≤ t
          · simp only [hv0, ↓reduceIte]; exact rat_le_abs (β j - t)
          · simp only [hv0, ↓reduceIte, r_sub_zero]
            have hu1 : β j ≤ β j - t := by
              have h := r_sub (Rat.le_refl (a := β j)) (Rat.le_of_lt (Rat.not_le.mp hv0))
              rwa [r_sub_zero] at h
            exact r_tr hu1 (rat_le_abs (β j - t))
        · simp only [hu0, ↓reduceIte]
          by_cases hv0 : 0 ≤ t
          · simp only [hv0, ↓reduceIte, r_zero_sub]
            have h := Rat.neg_le_neg hv0; rw [Rat.neg_zero] at h
            exact r_tr h (rat_abs_nonneg _)
          · simp only [hv0, ↓reduceIte, Rat.sub_self]; exact rat_abs_nonneg _
      exact r_tr h1 hclose
    have hneg : ratNegPart (β j) - ratNegPart t ≤ εc := by
      have h1 : ratNegPart (β j) - ratNegPart t ≤ (β j - t).abs := by
        unfold ratNegPart
        by_cases hu0 : β j ≤ 0
        · simp only [hu0, ↓reduceIte]
          by_cases hv0 : t ≤ 0
          · simp only [hv0, ↓reduceIte]
            rw [show -β j - -t = -(β j - t) by
              simp only [Rat.sub_eq_add_neg, Rat.neg_add, Rat.neg_neg]]
            exact rat_neg_le_abs (β j - t)
          · simp only [hv0, ↓reduceIte, r_sub_zero]
            have h1' : -β j ≤ -(β j - t) := by
              rw [r_neg_sub, Rat.sub_eq_add_neg]
              exact r_le_add_l (Rat.le_of_lt (Rat.not_le.mp hv0))
            exact r_tr h1' (rat_neg_le_abs (β j - t))
        · simp only [hu0, ↓reduceIte]
          by_cases hv0 : t ≤ 0
          · simp only [hv0, ↓reduceIte, r_zero_sub, Rat.neg_neg]
            exact r_tr hv0 (rat_abs_nonneg _)
          · simp only [hv0, ↓reduceIte, Rat.sub_self]; exact rat_abs_nonneg _
      exact r_tr h1 hclose
    have hl1 : B.lamPos j * (ratPosPart (β j) - ratPosPart t) +
        B.lamNeg j * (ratNegPart (β j) - ratNegPart t) ≤ R.M_lam * εc := by
      have h1 := r_mr (R.hlam j).1 hεc
      have h2 := r_mr (R.hlam j).2 hεc
      by_cases hu0 : 0 ≤ β j
      · have hnu : ratNegPart (β j) = 0 := by
          unfold ratNegPart; by_cases h : β j ≤ 0
          · simp only [h, ↓reduceIte]; rw [Rat.le_antisymm h hu0, Rat.neg_zero]
          · simp only [h, ↓reduceIte]
        have hnv : 0 ≤ ratNegPart t := by
          unfold ratNegPart; by_cases h : t ≤ 0
          · simp only [h, ↓reduceIte]; have h' := Rat.neg_le_neg h; rwa [Rat.neg_zero] at h'
          · simp only [h, ↓reduceIte]; exact Rat.le_refl
        have h3 := r_ml hpos (R.hlamNN j).1
        have h4 : B.lamNeg j * (0 - ratNegPart t) ≤ 0 := by
          rw [r_zero_sub, Rat.mul_neg]
          have h' := Rat.neg_le_neg (r_mn (R.hlamNN j).2 hnv); rwa [Rat.neg_zero] at h'
        rw [hnu]; have hs := r_add (r_tr h3 h1) h4; rwa [Rat.add_zero] at hs
      · have hpu : ratPosPart (β j) = 0 := by unfold ratPosPart; simp only [hu0, ↓reduceIte]
        have hpv : 0 ≤ ratPosPart t := by
          unfold ratPosPart; by_cases h : 0 ≤ t
          · simp only [h, ↓reduceIte]
          · simp only [h, ↓reduceIte]; exact Rat.le_refl
        have h3 := r_ml hneg (R.hlamNN j).2
        have h4 : B.lamPos j * (0 - ratPosPart t) ≤ 0 := by
          rw [r_zero_sub, Rat.mul_neg]
          have h' := Rat.neg_le_neg (r_mn (R.hlamNN j).1 hpv); rwa [Rat.neg_zero] at h'
        rw [hpu]; have hs := r_add h4 (r_tr h3 h2); rwa [Rat.zero_add] at hs
    have hq : (B.rho j / 2) * (ratSq (β j) - ratSq t) ≤ R.M_ρ * R.M_β * εc := by
      have hsq : ratSq (β j) - ratSq t = (β j + t) * (β j - t) := by
        unfold ratSq; rw [Rat.add_mul, r_mul_sub, r_mul_sub]
        simp only [Rat.sub_eq_add_neg]
        rw [show β j * β j + -(β j * t) + (t * β j + -(t * t)) =
          β j * β j + -(t * t) + (-(β j * t) + t * β j) by ac_rfl,
          Rat.mul_comm t (β j), Rat.neg_add_cancel, Rat.add_zero]
      have hsum : (β j + t).abs ≤ 2 * R.M_β := by
        have h := r_tr (rat_abs_add_le (β j) t) (r_add hβAbs htAbs)
        rwa [← Rat.one_mul R.M_β, ← Rat.add_mul, r_nadd 1 1 2 rfl] at h
      have hprod : (β j + t) * (β j - t) ≤ 2 * R.M_β * εc := by
        have ha := rat_le_abs ((β j + t) * (β j - t)); rw [rat_abs_mul] at ha
        exact r_tr ha (rat_mul_le_mul (rat_abs_nonneg _) (rat_abs_nonneg _) hsum hclose)
      have h1 := r_ml (show ratSq (β j) - ratSq t ≤ 2 * R.M_β * εc by rw [hsq]; exact hprod)
        (rat_div_nonneg (B.hrho j) (r_nlt 0 2 rfl))
      have h2 := r_mr (rat_div_le_div_of_nonneg_right (R.hrhoHi j) (r_nlt 0 2 rfl))
        (r_mn (r_mn (r_nle 0 2 rfl) R.hMβ) hεc)
      refine r_tr (r_tr h1 h2) ?_
      rw [show (R.M_ρ / 2) * (2 * R.M_β * εc) = R.M_ρ * ((1 / 2) * 2) * R.M_β * εc by
        rw [r_div2_eq]; ac_rfl, r_qmul_n 1 2 2 1 rfl, Rat.mul_one]
      exact Rat.le_refl
    unfold BwenProblem.penCoord
    have hre : ∀ a1 a2 a3 b1 b2 b3 : Rat,
        (a1 + a2 + a3) - (b1 + b2 + b3) = (a1 - b1) + (a2 - b2) + (a3 - b3) :=
      fun _ _ _ _ _ _ => by simp only [Rat.sub_eq_add_neg, Rat.neg_add]; ac_rfl
    rw [hre, ← r_mul_sub, ← r_mul_sub, ← r_mul_sub, Rat.add_mul R.M_lam]
    exact r_add hl1 hq
  have hcorrDiff : B.corr β j * (t - β j) ≤ M_corr * εc := by
    have ha := rat_le_abs (B.corr β j * (t - β j)); rw [rat_abs_mul] at ha
    have hsym : (t - β j).abs = (β j - t).abs := by rw [← r_neg_sub (β j) t, rat_abs_neg]
    rw [hsym] at ha
    exact r_tr ha (rat_mul_le_mul (rat_abs_nonneg _) (rat_abs_nonneg _) hcorrBd hclose)
  rw [hcj]
  have htot := r_add (r_add hmax hpenDiff) hcorrDiff
  rw [show B.corr β j * z - B.penCoord j z + (B.penCoord j (β j) - B.penCoord j t) +
      B.corr β j * (t - β j) =
      B.penCoord j (β j) + (B.corr β j * z - B.penCoord j z) - β j * B.corr β j +
      (B.corr β j * t - B.penCoord j t) by
      rw [r_mul_sub]; simp only [Rat.sub_eq_add_neg]; ac_rfl] at htot
  have hsub := r_sub htot (Rat.le_refl (a := B.corr β j * t - B.penCoord j t))
  rw [Rat.sub_eq_add_neg (_ + (B.corr β j * t - B.penCoord j t)), Rat.add_assoc,
    Rat.add_neg_cancel, Rat.add_zero] at hsub
  refine r_tr hsub ?_
  rw [show B.corr β j * t - B.penCoord j t + ratSq Δv / (2 * R.ρMin) +
      (R.M_lam + R.M_ρ * R.M_β) * εc + M_corr * εc - (B.corr β j * t - B.penCoord j t) =
      ratSq Δv / (2 * R.ρMin) + (R.M_lam + R.M_ρ * R.M_β + M_corr) * εc by
      rw [Rat.add_mul (R.M_lam + R.M_ρ * R.M_β)]; simp only [Rat.sub_eq_add_neg]
      rw [show B.corr β j * t + -B.penCoord j t + ratSq Δv / (2 * R.ρMin) +
          (R.M_lam + R.M_ρ * R.M_β) * εc + M_corr * εc + -(B.corr β j * t + -B.penCoord j t) =
          ratSq Δv / (2 * R.ρMin) + ((R.M_lam + R.M_ρ * R.M_β) * εc + M_corr * εc) +
          ((B.corr β j * t + -B.penCoord j t) + -(B.corr β j * t + -B.penCoord j t)) by ac_rfl,
        Rat.add_neg_cancel, Rat.add_zero]]
  exact Rat.le_refl

private theorem l0LeafECycK_eq_epsK (n K : Nat) (M_X M_y M_β M_lam M_ρ ρMin : Rat) :
    let εc := l0CardEpsCoordK n K M_X M_y M_β M_lam M_ρ ρMin
    let cMax := l0LeafCMax n M_X M_ρ
    let L_K := l0LeafLipK n K M_X
    let MrK := l0LeafMrK K M_y M_X M_β
    let G1 := (n : Rat) * M_X * MrK + M_lam + M_ρ * M_β
    let eStep := (cMax / 2) * ratSq εc + G1 * εc
    let ePath := (K : Rat) * ((4 / ρMin) * eStep + 2 * ratSq εc)
    let c := bwenCycleRatioC K ρMin L_K
    (((K : Rat) * ((n : Rat) * (K : Rat) * ratSq M_X + M_ρ) / 2) * ratSq εc +
      (K : Rat) * G1 * εc + ((K : Rat) * ratSq L_K / ρMin) * (ePath + 4 * (K : Rat) * ratSq εc)) /
      (1 + c) = l0LeafECycK n K M_X M_y M_β M_lam M_ρ ρMin := by
  unfold l0LeafECycK l0CardEpsCoordK; rfl

private theorem polyK_rat_add_mul_div (c x y d : Rat) (_hd : d ≠ 0) :
    (c * x + y) / d = (c / d) * x + y / d := by
  rw [Rat.div_def, Rat.div_def, Rat.div_def, Rat.add_mul]; ac_rfl

private theorem polyK_tele_actualStepSq_le {n p K : Nat} (B_a : BwenProblem n p)
    (a : Fin p → NodeState) (hcard : nodeFixed1Count a ≤ K)
    {β0 : RVec p} {steps : List (ApproxStep p)} {cCoef stepErr : Rat}
    (hcoords : steps.map ApproxStep.coord = List.finRange p)
    (hacc : ∀ st ∈ steps, st.accepted = true) (hstepNN : 0 ≤ stepErr)
    (hstepBound : ∀ (pre : List (ApproxStep p)) (st : ApproxStep p) (suf : List (ApproxStep p)),
      steps = pre ++ st :: suf →
      let βcur := approxCycle pre β0
      let βnxt := setCoord βcur st.coord st.value
      ratSq (st.value - βcur st.coord) ≤
        cCoef * (B_a.obj βcur - B_a.obj βnxt) +
          (if a st.coord == .fixed1 then stepErr else 0)) :
    actualStepSq steps β0 ≤
      cCoef * (B_a.obj β0 - B_a.obj (approxCycle steps β0)) + (K : Rat) * stepErr := by
  have htele : ∀ (xs pre0 : List (ApproxStep p)), steps = pre0 ++ xs →
      actualStepSq xs (approxCycle pre0 β0) ≤
        cCoef * (B_a.obj (approxCycle pre0 β0) -
          B_a.obj (approxCycle xs (approxCycle pre0 β0))) +
        ((xs.filter (fun s => a s.coord == .fixed1)).length : Rat) * stepErr := by
    intro xs; induction xs with
    | nil =>
      intro _ _; simp only [actualStepSq, approxCycle, List.filter_nil, List.length_nil,
        Rat.sub_self, Rat.mul_zero, show ((0 : Nat) : Rat) = 0 from rfl, Rat.zero_mul,
        Rat.add_zero]
      exact Rat.le_refl
    | cons st tl ih =>
      intro pre0 hsp
      have hstAcc := hacc st (by rw [hsp]; simp)
      have h1 := hstepBound pre0 st tl hsp; dsimp only at h1
      have hih := ih (pre0 ++ [st]) (by rw [hsp]; simp)
      have hcyc : approxCycle (pre0 ++ [st]) β0 =
        setCoord (approxCycle pre0 β0) st.coord st.value := by
        rw [approxCycle_append]; dsimp only [approxCycle]; unfold applyApproxStep; rw [hstAcc]
        simp only [↓reduceIte]
      rw [hcyc] at hih
      have hactCons : actualStepSq (st :: tl) (approxCycle pre0 β0) =
          ratSq (st.value - approxCycle pre0 β0 st.coord) +
            actualStepSq tl (setCoord (approxCycle pre0 β0) st.coord st.value) := by
        dsimp only [actualStepSq]; unfold applyApproxStep; rw [hstAcc]
        simp only [↓reduceIte, setCoord]
      have hcycCons : approxCycle (st :: tl) (approxCycle pre0 β0) =
          approxCycle tl (setCoord (approxCycle pre0 β0) st.coord st.value) := by
        dsimp only [approxCycle]; unfold applyApproxStep; rw [hstAcc]; simp only [↓reduceIte]
      rw [hactCons, hcycCons, List.filter_cons]
      have hcomb := r_add h1 hih
      rw [show cCoef * (B_a.obj (approxCycle pre0 β0) -
            B_a.obj (setCoord (approxCycle pre0 β0) st.coord st.value)) +
          (if a st.coord == .fixed1 then stepErr else 0) +
          (cCoef * (B_a.obj (setCoord (approxCycle pre0 β0) st.coord st.value) -
            B_a.obj (approxCycle tl (setCoord (approxCycle pre0 β0) st.coord st.value))) +
            ((tl.filter (fun s => a s.coord == .fixed1)).length : Rat) * stepErr) =
          (cCoef * (B_a.obj (approxCycle pre0 β0) -
            B_a.obj (setCoord (approxCycle pre0 β0) st.coord st.value)) +
            cCoef * (B_a.obj (setCoord (approxCycle pre0 β0) st.coord st.value) -
              B_a.obj (approxCycle tl (setCoord (approxCycle pre0 β0) st.coord st.value)))) +
          ((if a st.coord == .fixed1 then stepErr else 0) +
            ((tl.filter (fun s => a s.coord == .fixed1)).length : Rat) * stepErr) by ac_rfl,
        ← Rat.mul_add cCoef, r_sub_tri] at hcomb
      cases hfi : a st.coord == .fixed1
      · simp only [hfi, Bool.false_eq_true, ↓reduceIte, Rat.zero_add] at hcomb ⊢; exact hcomb
      · simp only [hfi, ↓reduceIte, List.length_cons, Rat.natCast_add] at hcomb ⊢
        rw [show stepErr + ((tl.filter (fun s => a s.coord == .fixed1)).length : Rat) * stepErr =
          (((tl.filter (fun s => a s.coord == .fixed1)).length : Rat) + ((1 : Nat) : Rat)) *
            stepErr by
          rw [show ((1 : Nat) : Rat) = 1 from rfl, Rat.add_mul, Rat.one_mul, Rat.add_comm]] at hcomb
        exact hcomb
  have hfull := htele steps [] (by simp); simp only [approxCycle] at hfull
  have hfiltLe : (steps.filter (fun s => a s.coord == .fixed1)).length ≤ K := by
    have hmap : ∀ (l : List (ApproxStep p)),
        (l.filter (fun s => a s.coord == .fixed1)).length =
        ((l.map ApproxStep.coord).filter (fun j => a j == .fixed1)).length := by
      intro l; induction l with
      | nil => rfl
      | cons s tl ih =>
        simp only [List.filter_cons, List.map_cons]
        cases a s.coord == .fixed1 <;> simp [ih]
    rw [hmap steps, hcoords]
    have hfc : ((List.finRange p).filter (fun j => a j == .fixed1)).length =
      nodeFixed1Count a := by
      unfold nodeFixed1Count finCount
      have hgen : ∀ (l : List (Fin p)) (acc : Nat),
          l.foldl (fun c j => if (a j == .fixed1) = true then c + 1 else c) acc =
            acc + (l.filter (fun j => a j == .fixed1)).length := by
        intro l; induction l with
        | nil => intro acc; simp
        | cons x xs ih =>
          intro acc; simp only [List.foldl_cons, List.filter_cons]
          cases a x == .fixed1 with
          | true =>
            simp only [↓reduceIte, List.length_cons]
            rw [ih, Nat.add_assoc, Nat.add_comm 1]
          | false => simp only [Bool.false_eq_true, ↓reduceIte]; exact ih acc
      simpa using (hgen (List.finRange p) 0).symm
    rw [hfc]; exact hcard
  exact r_tr hfull (r_al (r_mr (Rat.natCast_le_natCast.mpr hfiltLe) hstepNN))

private theorem polyK_step_obj_diff {n p K : Nat} {P : L0BwenProb n p}
    (Rg : BwenBoxRegime P.toBwenProblem) (a : Fin p → NodeState)
    (hleaf : ∀ j, a j ≠ .undec) (hcard : nodeFixed1Count a ≤ K)
    {βcur : RVec p} (j : Fin p) {val tVal εc : Rat} (hεcNN : 0 ≤ εc)
    (hnBox : (leafBwenProb P a).BoxFeas (setCoord βcur j val))
    (htBox : (leafBwenProb P a).BoxFeas (setCoord βcur j tVal))
    (herr : (val - tVal).abs ≤ εc) :
    let B_a := leafBwenProb P a
    let cMax := l0LeafCMax n Rg.M_X Rg.M_ρ
    let G1 := (n : Rat) * Rg.M_X * l0LeafMrK K Rg.M_y Rg.M_X Rg.M_β + Rg.M_lam + Rg.M_ρ * Rg.M_β
    B_a.obj (setCoord βcur j val) - B_a.obj (setCoord βcur j tVal) ≤
      (cMax / 2) * ratSq εc + G1 * εc := by
  intro B_a cMax G1
  let βnxt := setCoord βcur j val; let βt := setCoord βcur j tVal
  let MrK := l0LeafMrK K Rg.M_y Rg.M_X Rg.M_β
  have hexp := B_a.obj_sub_expansion βnxt βt
  have hmv : normSq (vecSub (B_a.matVec βnxt) (B_a.matVec βt)) =
      B_a.colSq j * ratSq (val - tVal) := by
    have h1 : ∀ i : Fin n, B_a.matVec βnxt i - B_a.matVec βt i = B_a.X i j * (val - tVal) :=
      fun i => by
        unfold BwenProblem.matVec; rw [← finSum_sub]
        rw [finSum_congr (g := fun k => if k = j then B_a.X i j * (val - tVal) else 0) fun k => by
            dsimp only [βnxt, βt]; unfold setCoord
            by_cases h : k = j
            · subst h; simp only [↓reduceIte]; exact (r_mul_sub _ _ _).symm
            · simp only [h, ↓reduceIte, Rat.sub_self], finSum_ite_eq]
    unfold normSq vecSub BwenProblem.colSq BwenProblem.col
    have hcolEq : finSum (fun i : Fin n => ratSq (B_a.matVec βnxt i - B_a.matVec βt i)) =
        finSum (fun i : Fin n => ratSq (val - tVal) * ratSq (B_a.X i j)) :=
      finSum_congr fun i => by rw [h1 i]; unfold ratSq; ac_rfl
    rw [hcolEq, finSum_mul_left, Rat.mul_comm]; rfl
  have hcolLe : B_a.colSq j ≤ (n : Rat) * ratSq Rg.M_X := by
    unfold BwenProblem.colSq normSq BwenProblem.col; rw [← finSum_const (n := n)]
    exact finSum_le fun i => rat_sq_le_sq_of_abs_le (a := B_a.X i j) (b := Rg.M_X)
      (by rw [r_abs_nn Rg.hMX]; exact Rg.hX i j)
  have htSupp : supportCount βt ≤ K := by
    refine Nat.le_trans (finCount_le fun k hk => ?_) hcard
    cases hak : a k with
    | fixed1 => rfl
    | undec => exact absurd hak (hleaf k)
    | fixed0 =>
      have h0 := leafBoxFeas_supportedOn P a hleaf htBox k
        (by unfold leafSupportMask; rw [hak]; rfl)
      dsimp only [βt] at hk; simp [h0] at hk
  have hcorr : (B_a.corr βt j).abs ≤ (n : Rat) * Rg.M_X * MrK := by
    unfold BwenProblem.corr dot BwenProblem.col; refine r_tr (finSum_abs_le_l1 _) ?_
    unfold l1Norm; rw [Rat.mul_assoc (n : Rat), ← finSum_const (n := n)]
    exact finSum_le fun i => by
      rw [rat_abs_mul]
      exact rat_mul_le_mul (rat_abs_nonneg _) (rat_abs_nonneg _) (Rg.hX i j)
        (leaf_res_abs_le_MrK (leafRegimeOf P Rg a) htBox htSupp i)
  have hpenSum : finSum (fun k => B_a.penCoord k (βnxt k) - B_a.penCoord k (βt k)) =
      B_a.penCoord j val - B_a.penCoord j tVal := by
    rw [finSum_congr (g := fun k => if k = j then B_a.penCoord j val - B_a.penCoord j tVal else 0)
      fun k => by
        dsimp only [βnxt, βt]; unfold setCoord
        by_cases h : k = j
        · subst h; simp only [↓reduceIte]
        · simp only [h, ↓reduceIte, Rat.sub_self], finSum_ite_eq]
  have hcorrSum : finSum (fun k => B_a.corr βt k * (βnxt k - βt k)) =
      B_a.corr βt j * (val - tVal) := by
    rw [finSum_congr (g := fun k => if k = j then B_a.corr βt j * (val - tVal) else 0) fun k => by
        dsimp only [βnxt, βt]; unfold setCoord
        by_cases h : k = j
        · subst h; simp only [↓reduceIte]
        · simp only [h, ↓reduceIte, Rat.sub_self, Rat.mul_zero], finSum_ite_eq]
  have hpenD := card_penCoord_diff_le B_a (leafRegimeOf P Rg a) j
    ((leafRegimeOf P Rg a).boxFeas_abs_le hnBox j)
    ((leafRegimeOf P Rg a).boxFeas_abs_le htBox j)
  dsimp only [leafRegimeOf, βnxt, βt] at hpenD; simp only [setCoord, ↓reduceIte] at hpenD
  have hsqE := rat_sq_le_sq_of_abs_le (a := val - tVal) (b := εc)
    (by rw [r_abs_nn hεcNN]; exact herr)
  have h1h := r_ml (rat_mul_le_mul (normSq_nonneg _) (ratSq_nonneg _) hcolLe hsqE) (r_qnn 1 2 rfl)
  have h2' := r_ml hsqE (rat_div_nonneg Rg.hMρ (r_nlt 0 2 rfl))
  have h3' := r_ml herr (r_an Rg.hMlam (r_mn Rg.hMρ Rg.hMβ))
  have h4' : -(B_a.corr βt j * (val - tVal)) ≤ (n : Rat) * Rg.M_X * MrK * εc := by
    have ha' := rat_neg_le_abs (B_a.corr βt j * (val - tVal)); rw [rat_abs_mul] at ha'
    exact r_tr ha' (rat_mul_le_mul (rat_abs_nonneg _) (rat_abs_nonneg _) hcorr herr)
  have hpen2 := r_tr hpenD (r_add h3' h2')
  rw [hmv, hpenSum, hcorrSum] at hexp
  have hcomb : (1 / 2) * (B_a.colSq j * ratSq (val - tVal)) - B_a.corr βt j * (val - tVal) +
      (B_a.penCoord j val - B_a.penCoord j tVal) ≤
      (1 / 2) * ((n : Rat) * ratSq Rg.M_X * ratSq εc) + (n : Rat) * Rg.M_X * MrK * εc +
      ((Rg.M_lam + Rg.M_ρ * Rg.M_β) * εc + (Rg.M_ρ / 2) * ratSq εc) := by
    rw [Rat.sub_eq_add_neg]; exact r_add (r_add h1h h4') hpen2
  rw [hexp]
  refine r_tr hcomb ?_
  dsimp only [cMax, G1]; unfold l0LeafCMax
  rw [r_div2_eq ((n : Rat) * ratSq Rg.M_X + Rg.M_ρ), r_div2_eq Rg.M_ρ,
    Rat.mul_add (1 / 2), Rat.add_mul ((1 / 2) * _),
    Rat.add_mul ((n : Rat) * Rg.M_X * MrK + Rg.M_lam), Rat.add_mul ((n : Rat) * Rg.M_X * MrK),
    Rat.add_mul Rg.M_lam]
  rw [show (1 / 2) * ((n : Rat) * ratSq Rg.M_X * ratSq εc) + (n : Rat) * Rg.M_X * MrK * εc +
      (Rg.M_lam * εc + Rg.M_ρ * Rg.M_β * εc + (1 / 2) * Rg.M_ρ * ratSq εc) =
      (1 / 2) * ((n : Rat) * ratSq Rg.M_X) * ratSq εc + (1 / 2) * Rg.M_ρ * ratSq εc +
      ((n : Rat) * Rg.M_X * MrK * εc + Rg.M_lam * εc + Rg.M_ρ * Rg.M_β * εc) by ac_rfl]
  exact Rat.le_refl

private theorem polyK_vg_bound {n p : Nat} {P : L0BwenProb n p}
    (Rg : BwenBoxRegime P.toBwenProblem) (hρPos : 0 < Rg.ρMin)
    (a : Fin p → NodeState) (hleaf : ∀ j, a j ≠ .undec)
    (before : Fin p → RVec p) {γ : RVec p} (hγ : (leafBwenProb P a).BoxFeas γ) :
    let B_a := leafBwenProb P a
    let S := leafSupportMask a
    let w : RVec p := fun j => B_a.coordTarget (before j) j
    let hat : Fin p → RVec p := fun j => setCoord (before j) j (w j)
    B_a.obj w - B_a.obj γ ≤
      (1 / (2 * Rg.ρMin)) *
        finSum (fun j => if S j then ratSq (B_a.corr (hat j) j - B_a.corr w j) else 0) := by
  intro B_a S w hat
  have hwBox : B_a.BoxFeas w := fun j => B_a.coordTarget_boxFeas (before j) j
  have hγS := leafBoxFeas_supportedOn P a hleaf hγ
  have hwS := leafBoxFeas_supportedOn P a hleaf hwBox
  have hexp := B_a.obj_sub_expansion γ w
  have hfitNN : 0 ≤ (1 / 2) * normSq (vecSub (B_a.matVec γ) (B_a.matVec w)) :=
    r_mn (r_qnn 1 2 rfl) (normSq_nonneg _)
  have hsum_ge : -(1 / (2 * Rg.ρMin)) *
      finSum (fun j => if S j then ratSq (B_a.corr (hat j) j - B_a.corr w j) else 0) ≤
      finSum (fun j => B_a.penCoord j (γ j) - B_a.penCoord j (w j) -
        B_a.corr w j * (γ j - w j)) := by
    rw [← finSum_mul_left]; refine finSum_le fun j => ?_
    cases hSj : S j with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, Rat.mul_zero]
      rw [hγS j hSj, hwS j hSj, Rat.sub_self, Rat.sub_self, Rat.mul_zero, Rat.sub_self]
      exact Rat.le_refl
    | true =>
      simp only [↓reduceIte]; have hpen := B_a.penCoord_ge_of_coordTarget (before j) j (hγ j)
      have hρd := r_mr (rat_div_le_div_of_nonneg_right (Rg.hrhoLo j) (r_nlt 0 2 rfl))
        (ratSq_nonneg (γ j - w j))
      let r := B_a.corr (hat j) j - B_a.corr w j; let d := γ j - w j
      have hyoung : -(1 / (2 * Rg.ρMin)) * ratSq r ≤ r * d + (Rg.ρMin / 2) * ratSq d := by
        have h1 := r_young_sub (r := -r) (d := d) hρPos
        rw [show ratSq (-r) = ratSq r by unfold ratSq; rw [Rat.neg_mul, Rat.mul_neg, Rat.neg_neg],
          Rat.neg_mul] at h1
        have h2 := Rat.neg_le_neg h1
        rw [Rat.sub_eq_add_neg, Rat.neg_add, Rat.neg_neg, Rat.neg_neg] at h2
        rwa [show -(ratSq r / (2 * Rg.ρMin)) = -(1 / (2 * Rg.ρMin)) * ratSq r by
          rw [Rat.div_def, Rat.div_def, Rat.one_mul, Rat.neg_mul]; ac_rfl] at h2
      have hrhoEq : B_a.rho j = P.toBwenProblem.rho j := rfl
      rw [← hrhoEq] at hρd
      have hpen' : B_a.corr (hat j) j * (γ j - w j) + (B_a.rho j / 2) * ratSq (γ j - w j) ≤
          B_a.penCoord j (γ j) - B_a.penCoord j (w j) := by
        dsimp only [w, hat]; exact hpen
      have hsub' := r_sub (r_tr (r_al hρd) hpen') (Rat.le_refl (a := B_a.corr w j * (γ j - w j)))
      rw [show B_a.corr (hat j) j * (γ j - w j) + (Rg.ρMin / 2) * ratSq (γ j - w j) -
        B_a.corr w j * (γ j - w j) = r * d + (Rg.ρMin / 2) * ratSq d by
          dsimp only [r, d]; rw [r_sub_mul]; simp only [Rat.sub_eq_add_neg]; ac_rfl] at hsub'
      exact r_tr hyoung hsub'
  rw [finSum_sub] at hsum_ge
  have h1 := r_add hfitNN hsum_ge
  rw [Rat.zero_add, show (1 / 2) * normSq (vecSub (B_a.matVec γ) (B_a.matVec w)) +
      (finSum (fun j => B_a.penCoord j (γ j) - B_a.penCoord j (w j)) -
        finSum (fun j => B_a.corr w j * (γ j - w j))) =
      B_a.obj γ - B_a.obj w by rw [hexp]; simp only [Rat.sub_eq_add_neg]; ac_rfl] at h1
  have h2 := Rat.neg_le_neg h1
  rwa [r_neg_sub, Rat.neg_mul, Rat.neg_neg] at h2

/-- **Support-`K` (`ρ > 0`) Cycle Contraction (`<= std3`):** Composes `CR-1`'s `l0LeafECycK` and
`bwenCycleFactorQ K ρMin (l0LeafLipK n K M_X)` (ZERO ambient `p`!). -/
theorem l0_card_polyK_cycle_contraction {n p K : Nat} {P : L0BwenProb n p}
    (Rg : BwenBoxRegime P.toBwenProblem) (hρPos : 0 < Rg.ρMin)
    (a : Fin p → NodeState) (hleaf : ∀ j, a j ≠ .undec) (hcard : nodeFixed1Count a ≤ K)
    {β0 : RVec p} {steps : List (ApproxStep p)}
    (hcoords : steps.map ApproxStep.coord = List.finRange p)
    (hacc : ∀ st ∈ steps, st.accepted = true)
    (hβ0 : (leafBwenProb P a).BoxFeas β0)
    (hstepBox : ∀ st ∈ steps, (leafBwenProb P a).lo st.coord ≤ st.value ∧
      st.value ≤ (leafBwenProb P a).hi st.coord)
    (hstepErr : ∀ pre st suf, steps = pre ++ st :: suf →
      (st.value - (leafBwenProb P a).coordTarget (approxCycle pre β0) st.coord).abs ≤
        l0CardEpsCoordK n K Rg.M_X Rg.M_y Rg.M_β Rg.M_lam Rg.M_ρ Rg.ρMin) :
    let B_a := leafBwenProb P a
    let q := bwenCycleFactorQ K Rg.ρMin (l0LeafLipK n K Rg.M_X)
    B_a.BoxFeas (approxCycle steps β0) ∧
    ∀ γ : RVec p, B_a.BoxFeas γ →
      B_a.obj (approxCycle steps β0) - B_a.obj γ ≤
        q * (B_a.obj β0 - B_a.obj γ) +
          l0LeafECycK n K Rg.M_X Rg.M_y Rg.M_β Rg.M_lam Rg.M_ρ Rg.ρMin := by
  intro B_a q
  let εc := l0CardEpsCoordK n K Rg.M_X Rg.M_y Rg.M_β Rg.M_lam Rg.M_ρ Rg.ρMin
  have hεcNN : 0 ≤ εc := l0CardEpsCoordK_nonneg Rg.hMX Rg.hMy Rg.hMβ Rg.hMρ hρPos
  have hfinBox := leaf_approxCycle_boxFeas steps hβ0 (fun s hs _ => hstepBox s hs)
  refine ⟨hfinBox, fun γ hγ => ?_⟩
  have hnodup : (steps.map ApproxStep.coord).Nodup := by rw [hcoords]; exact List.nodup_finRange p
  have hcov : ∀ j : Fin p, ∃ pre st suf, steps = pre ++ st :: suf ∧ st.coord = j := fun j => by
    have hmem : j ∈ steps.map ApproxStep.coord := by rw [hcoords]; exact List.mem_finRange j
    obtain ⟨st, hstMem, hstEq⟩ := List.mem_map.mp hmem
    obtain ⟨pre, suf, hsp⟩ := List.append_of_mem hstMem
    exact ⟨pre, st, suf, hsp, hstEq⟩
  let before : Fin p → RVec p := fun j => approxCycle (Classical.choose (hcov j)) β0
  let w : RVec p := fun j => B_a.coordTarget (before j) j
  have hwBox : B_a.BoxFeas w := fun j => B_a.coordTarget_boxFeas (before j) j
  have hBeforeSpec : ∀ j : Fin p, ∃ pre st suf, steps = pre ++ st :: suf ∧ st.coord = j ∧
      before j = approxCycle pre β0 := fun j => by
    let pre := Classical.choose (hcov j)
    obtain ⟨st, suf, hsp, hcj⟩ := Classical.choose_spec (hcov j)
    exact ⟨pre, st, suf, hsp, hcj, rfl⟩
  have hfinSubW : ∀ j : Fin p, a j = .fixed1 → (approxCycle steps β0 j - w j).abs ≤ εc :=
    fun j _ => by
    obtain ⟨pre, st, suf, hsp, hcj, hbj⟩ := hBeforeSpec j
    have hval := polyK_approxCycle_final_at_step β0 hnodup hsp (hacc st (by rw [hsp]; simp))
    rw [hcj] at hval
    have herr := hstepErr pre st suf hsp; rw [hcj, ← hbj, ← hval] at herr; exact herr
  have hEw := leaf_obj_sub_of_supported Rg a hleaf hcard hfinBox hwBox hεcNN hfinSubW
  have hΔ2 : normSq (vecSub (approxCycle steps β0) w) ≤ (K : Rat) * ratSq εc := by
    unfold normSq vecSub
    have hs := finSum_le (f := fun j => ratSq (approxCycle steps β0 j - w j))
      (g := fun j => if a j == .fixed1 then ratSq εc else 0) fun j => by
        cases ha : a j with
        | undec => exact absurd ha (hleaf j)
        | fixed0 =>
          have h1 :=
            leafBoxFeas_supportedOn P a hleaf hfinBox j (by unfold leafSupportMask; rw [ha]; rfl)
          have h2 :=
            leafBoxFeas_supportedOn P a hleaf hwBox j (by unfold leafSupportMask; rw [ha]; rfl)
          rw [h1, h2]; unfold ratSq; simp only [Rat.sub_self, Rat.mul_zero, beq_iff_eq,
            reduceCtorEq, ↓reduceIte]; exact Rat.le_refl
        | fixed1 =>
          simp only [beq_self_eq_true, ↓reduceIte]
          exact rat_sq_le_sq_of_abs_le (a := approxCycle steps β0 j - w j) (b := εc)
            (by rw [r_abs_nn hεcNN]; exact hfinSubW j ha)
    rw [finSum_ite_bool_const] at hs
    exact r_tr hs (r_mr (Rat.natCast_le_natCast.mpr
      (by exact hcard : finCount (fun j => a j == .fixed1) ≤ K)) (ratSq_nonneg εc))
  let cMax := l0LeafCMax n Rg.M_X Rg.M_ρ
  let MrK := l0LeafMrK K Rg.M_y Rg.M_X Rg.M_β
  let G1 := (n : Rat) * Rg.M_X * MrK + Rg.M_lam + Rg.M_ρ * Rg.M_β
  let eStep := (cMax / 2) * ratSq εc + G1 * εc
  let ePath := (K : Rat) * ((4 / Rg.ρMin) * eStep + 2 * ratSq εc)
  have hPath : actualStepSq steps β0 ≤ (4 / Rg.ρMin) * (B_a.obj β0 -
    B_a.obj (approxCycle steps β0)) + ePath := by
    have hstepBound : ∀ (pre : List (ApproxStep p)) (st : ApproxStep p) (suf : List (ApproxStep p)),
        steps = pre ++ st :: suf →
        let βcur := approxCycle pre β0
        let βnxt := setCoord βcur st.coord st.value
        ratSq (st.value - βcur st.coord) ≤
          (4 / Rg.ρMin) * (B_a.obj βcur - B_a.obj βnxt) +
            (if a st.coord == .fixed1 then (4 / Rg.ρMin) * eStep + 2 * ratSq εc else 0) := by
      intro pre st suf hsp βcur βnxt
      have hcurBox : B_a.BoxFeas βcur := leaf_approxCycle_boxFeas pre hβ0 (fun s hs _ =>
        hstepBox s (by rw [hsp]; exact List.mem_append_left _ hs))
      cases ha : a st.coord with
      | undec => exact absurd ha (hleaf st.coord)
      | fixed0 =>
        have h0c := leafBoxFeas_supportedOn P a hleaf hcurBox st.coord
          (by unfold leafSupportMask; rw [ha]; rfl)
        have hboxS := hstepBox st (by rw [hsp]; simp)
        dsimp only [B_a, leafBwenProb] at hboxS; simp only [ha, ↓reduceIte] at hboxS
        have hv0 : st.value = 0 := Rat.le_antisymm hboxS.2 hboxS.1
        have hbnxtEq : βnxt = βcur := funext fun k => by
          dsimp only [βnxt]; unfold setCoord; by_cases hkc : k = st.coord
          · subst hkc; simp [hv0, h0c]
          · simp [hkc]
        rw [hv0, h0c, hbnxtEq]; unfold ratSq; simp only [Rat.sub_self, Rat.mul_zero, beq_iff_eq,
          reduceCtorEq, ↓reduceIte, Rat.add_zero]; exact Rat.le_refl
      | fixed1 =>
        simp only [beq_self_eq_true, ↓reduceIte]
        let tVal := B_a.coordTarget βcur st.coord
        let βt := setCoord βcur st.coord tVal
        have htBox : B_a.BoxFeas βt :=
          B_a.setCoord_boxFeas hcurBox st.coord (B_a.coordTarget_boxFeas βcur st.coord)
        have hnBox : B_a.BoxFeas βnxt :=
          B_a.setCoord_boxFeas hcurBox st.coord (hstepBox st (by rw [hsp]; simp))
        have herr := hstepErr pre st suf hsp
        have hgain := B_a.coordGain_ge_half_quad hcurBox st.coord
        have hcurvGe : Rg.ρMin ≤ B_a.curv st.coord := by
          unfold BwenProblem.curv BwenProblem.colSq
          exact r_tr (Rg.hrhoLo st.coord) (r_le_add_l (normSq_nonneg (B_a.col st.coord)))
        have hq1 : (Rg.ρMin / 2) * ratSq (tVal - βcur st.coord) ≤ B_a.obj βcur - B_a.obj βt :=
          r_tr (r_mr (rat_div_le_div_of_nonneg_right hcurvGe (r_nlt 0 2 rfl))
            (ratSq_nonneg (tVal - βcur st.coord))) hgain
        have hdiffObj : B_a.obj βnxt - B_a.obj βt ≤ eStep :=
          polyK_step_obj_diff Rg a hleaf hcard st.coord hεcNN hnBox htBox herr
        have htri := rat_sq_add_le_two_mul (st.value - tVal) (tVal - βcur st.coord)
        rw [r_sub_tri] at htri
        have hsqE := rat_sq_le_sq_of_abs_le (a := st.value - tVal) (b := εc)
          (by rw [r_abs_nn hεcNN]; exact herr)
        have hsum1 : (Rg.ρMin / 2) * ratSq (tVal - βcur st.coord) ≤
            (B_a.obj βcur - B_a.obj βnxt) + eStep := by
          have h1 := r_add (Rat.le_refl (a := B_a.obj βcur - B_a.obj βnxt)) hdiffObj
          rw [r_sub_tri] at h1; exact r_tr hq1 h1
        have hmul4 := r_ml hsum1 (rat_div_nonneg (r_nle 0 4 rfl) hρPos)
        have hne : Rg.ρMin ≠ 0 := Rat.ne_of_gt hρPos
        have h4eq : (4 / Rg.ρMin) * ((Rg.ρMin / 2) * ratSq (tVal - βcur st.coord)) =
            2 * ratSq (tVal - βcur st.coord) := by
          rw [Rat.div_def, Rat.div_def,
            show 4 * Rg.ρMin⁻¹ * (Rg.ρMin * 2⁻¹ * ratSq (tVal - βcur st.coord)) =
              ((4 : Rat) * 2⁻¹) * (Rg.ρMin⁻¹ * Rg.ρMin) * ratSq (tVal - βcur st.coord) by ac_rfl,
            ← Rat.div_def 4 2, r_qeq_n 4 2 2 rfl, Rat.inv_mul_cancel _ hne, Rat.mul_one]
        rw [h4eq, Rat.mul_add (4 / Rg.ρMin)] at hmul4
        refine r_tr htri (r_tr (r_add (r_ml hsqE (r_nle 0 2 rfl)) hmul4) ?_)
        rw [show 2 * ratSq εc + ((4 / Rg.ρMin) * (B_a.obj βcur - B_a.obj βnxt) +
            (4 / Rg.ρMin) * eStep) =
          (4 / Rg.ρMin) * (B_a.obj βcur - B_a.obj βnxt) +
            ((4 / Rg.ρMin) * eStep + 2 * ratSq εc) by ac_rfl]
        exact Rat.le_refl
    have hstepNN : 0 ≤ (4 / Rg.ρMin) * eStep + 2 * ratSq εc := by
      have hcNN : 0 ≤ cMax := r_an (r_mn (r_nn n) (ratSq_nonneg Rg.M_X)) Rg.hMρ
      have hgNN : 0 ≤ G1 :=
        r_an (r_an (r_mn (r_mn (r_nn n) Rg.hMX) (l0LeafMrK_nonneg K Rg.hMy Rg.hMX Rg.hMβ))
          Rg.hMlam) (r_mn Rg.hMρ Rg.hMβ)
      have heNN : 0 ≤ eStep :=
        r_an (r_mn (rat_div_nonneg hcNN (r_nlt 0 2 rfl)) (ratSq_nonneg εc)) (r_mn hgNN hεcNN)
      exact r_an (r_mn (rat_div_nonneg (r_nle 0 4 rfl) hρPos) heNN)
        (r_mn (r_nle 0 2 rfl) (ratSq_nonneg εc))
    exact polyK_tele_actualStepSq_le B_a a hcard hcoords hacc hstepNN hstepBound
  let S := leafSupportMask a
  let hat : Fin p → RVec p := fun j => setCoord (before j) j (w j)
  have hvg := polyK_vg_bound Rg hρPos a hleaf before hγ
  have hLmax : ∀ j : Fin p, S j = true → P.colSq j ≤ (n : Rat) * ratSq Rg.M_X := fun j _ => by
    unfold BwenProblem.colSq normSq BwenProblem.col; rw [← finSum_const (n := n)]
    exact finSum_le fun i => rat_sq_le_sq_of_abs_le (a := P.X i j) (b := Rg.M_X)
      (by rw [r_abs_nn Rg.hMX]; exact Rg.hX i j)
  have hcorr_bd : ∀ j : Fin p, S j = true →
      ratSq (B_a.corr (hat j) j - B_a.corr w j) ≤
        (K : Rat) * ratSq ((n : Rat) * ratSq Rg.M_X) *
          (4 * normSq (vecSub (approxCycle steps β0) w) + 2 * actualStepSq steps β0) :=
            fun j hj => by
    obtain ⟨pre, st, suf, hsp, hcj, hbj⟩ := hBeforeSpec j
    have hpreBox : B_a.BoxFeas (before j) := by
      rw [hbj]; exact leaf_approxCycle_boxFeas pre hβ0 (fun s hs _ =>
        hstepBox s (by rw [hsp]; exact List.mem_append_left _ hs))
    have hhatS : SupportedOn S (hat j) :=
      leafBoxFeas_supportedOn P a hleaf (B_a.setCoord_boxFeas hpreBox j (B_a.coordTarget_boxFeas
        (before j) j))
    have hwS := leafBoxFeas_supportedOn P a hleaf hwBox
    have htri : normSq (vecSub (hat j) w) ≤
        2 * normSq (vecSub (approxCycle steps β0) (hat j)) + 2 *
          normSq (vecSub (approxCycle steps β0) w) := by
      unfold normSq vecSub; rw [← finSum_mul_left, ← finSum_mul_left, ← finSum_add]
      refine finSum_le fun k => ?_
      have hsq :=
        rat_sq_add_le_two_mul (hat j k - approxCycle steps β0 k) (approxCycle steps β0 k - w k)
      rw [r_sub_tri,
        show ratSq (hat j k - approxCycle steps β0 k) = ratSq (approxCycle steps β0 k - hat j k) by
          unfold ratSq; rw [← r_neg_sub (approxCycle steps β0 k) (hat j k),
            Rat.neg_mul, Rat.mul_neg, Rat.neg_neg]] at hsq
      exact hsq
    have hfh : normSq (vecSub (approxCycle steps β0) (hat j)) ≤
        ratSq (approxCycle steps β0 j - w j) + actualStepSq steps β0 := by
      have hraw := BwenProblem.normSq_final_sub_hat_le hnodup β0 hsp (w j)
      dsimp only at hraw; rw [hcj] at hraw
      rwa [show hat j = setCoord (approxCycle pre β0) j (w j) by dsimp only [hat]; rw [hbj]]
    have hsingle : ratSq (approxCycle steps β0 j - w j) ≤
      normSq (vecSub (approxCycle steps β0) w) :=
      finSum_le_of_nonneg_single (fun k => ratSq_nonneg _) j
    have hLnn : 0 ≤ (n : Rat) * ratSq Rg.M_X := r_mn (r_nn n) (ratSq_nonneg Rg.M_X)
    have hcomb : normSq (vecSub (hat j) w) ≤
        4 * normSq (vecSub (approxCycle steps β0) w) + 2 * actualStepSq steps β0 := by
      have h2 := r_tr htri (r_ar (r_ml (r_tr hfh (r_ar hsingle)) (r_nle 0 2 rfl)))
      refine r_tr h2 ?_
      rw [Rat.mul_add 2,
        show 2 * normSq (vecSub (approxCycle steps β0) w) + 2 * actualStepSq steps β0 +
          2 * normSq (vecSub (approxCycle steps β0) w) =
          (2 + 2) * normSq (vecSub (approxCycle steps β0) w) + 2 * actualStepSq steps β0 by
          rw [Rat.add_mul]; ac_rfl, r_nadd 2 2 4 rfl]
      exact Rat.le_refl
    exact r_tr (rsc_corr_diff_sq_le P hcard hLnn hLmax hhatS hwS hj)
      (r_ml hcomb (r_mn (r_nn K) (ratSq_nonneg _)))
  have hsum_bd : finSum (fun j => if S j then ratSq (B_a.corr (hat j) j - B_a.corr w j) else 0) ≤
      (K : Rat) * ((K : Rat) * ratSq ((n : Rat) * ratSq Rg.M_X) *
        (4 * normSq (vecSub (approxCycle steps β0) w) + 2 * actualStepSq steps β0)) := by
    have h1 := finSum_le
      (f := fun j => if S j then ratSq (B_a.corr (hat j) j - B_a.corr w j) else 0)
      (g := fun j => if S j then (K : Rat) * ratSq ((n : Rat) * ratSq Rg.M_X) *
        (4 * normSq (vecSub (approxCycle steps β0) w) + 2 * actualStepSq steps β0) else 0)
      fun j => by cases hSj : S j with | true => simp [hcorr_bd j hSj] | false => simp
    rw [finSum_ite_bool_const] at h1
    exact r_tr h1 (r_mr (Rat.natCast_le_natCast.mpr (by exact hcard : finCount S ≤ K))
      (r_mn (r_mn (r_nn K) (ratSq_nonneg _))
        (r_an (r_mn (r_nle 0 4 rfl) (normSq_nonneg _))
          (r_mn (r_nle 0 2 rfl) (actualStepSq_nonneg steps β0)))))
  have hLipRel : (K : Rat) * (K : Rat) * ratSq ((n : Rat) * ratSq Rg.M_X) ≤
      (K : Rat) * ratSq (l0LeafLipK n K Rg.M_X) := by
    unfold l0LeafLipK
    have hsqE : ratSq ((n : Rat) * (K : Rat) * ratSq Rg.M_X) =
        (K : Rat) * (K : Rat) * ratSq ((n : Rat) * ratSq Rg.M_X) := by unfold ratSq; ac_rfl
    rw [hsqE]
    cases K with
    | zero => simp
    | succ k' =>
      have h1 : (1 : Rat) ≤ ((k' + 1 : Nat) : Rat) := Rat.natCast_le_natCast.mpr (Nat.succ_pos k')
      have hnn := r_mn (r_mn (r_nn (k' + 1)) (r_nn (k' + 1)))
        (ratSq_nonneg ((n : Rat) * ratSq Rg.M_X))
      have hm := r_mr h1 hnn; rwa [Rat.one_mul] at hm
  let L_K := l0LeafLipK n K Rg.M_X
  let c := bwenCycleRatioC K Rg.ρMin L_K
  have hne : Rg.ρMin ≠ 0 := Rat.ne_of_gt hρPos
  have hvg2 : B_a.obj w - B_a.obj γ ≤
      ((K : Rat) * ratSq L_K / Rg.ρMin) * (actualStepSq steps β0 + 2 *
        normSq (vecSub (approxCycle steps β0) w)) := by
    have hm := r_ml hsum_bd (rat_div_nonneg (r_nle 0 1 rfl) (rat_mul_pos (r_nlt 0 2 rfl) hρPos))
    have h1 := r_mr (rat_div_le_div_of_nonneg_right hLipRel hρPos)
      (r_an (actualStepSq_nonneg steps β0)
        (r_mn (r_nle 0 2 rfl) (normSq_nonneg (vecSub (approxCycle steps β0) w))))
    have hmEq : (1 / (2 * Rg.ρMin)) * ((K : Rat) * ((K : Rat) * ratSq ((n : Rat) * ratSq Rg.M_X) *
        (4 * normSq (vecSub (approxCycle steps β0) w) + 2 * actualStepSq steps β0))) =
        ((K : Rat) * (K : Rat) * ratSq ((n : Rat) * ratSq Rg.M_X) / Rg.ρMin) *
          (actualStepSq steps β0 + 2 * normSq (vecSub (approxCycle steps β0) w)) := by
      have halg : ∀ m k l2 nw ns : Rat, m ≠ 0 →
          (1 / (2 * m)) * (k * (k * l2 * (4 * nw + 2 * ns))) =
          (k * k * l2 / m) * (ns + 2 * nw) := fun m k l2 nw ns hmn => by
        rw [Rat.div_def, Rat.div_def, Rat.one_mul, r_inv_mul_pair (by decide : (2 : Rat) ≠ 0) hmn,
          Rat.mul_add (k * l2), Rat.mul_add k, Rat.mul_add (2⁻¹ * m⁻¹),
          Rat.mul_add (k * k * l2 * m⁻¹)]
        have ha : 2⁻¹ * m⁻¹ * (k * (k * l2 * (4 * nw))) = k * k * l2 * m⁻¹ * (2 * nw) := by
          rw [show 2⁻¹ * m⁻¹ * (k * (k * l2 * (4 * nw))) =
            ((4 : Rat) * 2⁻¹) * (k * k * l2 * m⁻¹ * nw) by ac_rfl,
            ← Rat.div_def 4 2, r_qeq_n 4 2 2 rfl]; ac_rfl
        have hb : 2⁻¹ * m⁻¹ * (k * (k * l2 * (2 * ns))) = k * k * l2 * m⁻¹ * ns := by
          rw [show 2⁻¹ * m⁻¹ * (k * (k * l2 * (2 * ns))) =
            (2⁻¹ * (2 : Rat)) * (k * k * l2 * m⁻¹ * ns) by ac_rfl,
            Rat.inv_mul_cancel _ (by decide), Rat.one_mul]
        rw [ha, hb, Rat.add_comm]
      exact halg Rg.ρMin (K : Rat) (ratSq ((n : Rat) * ratSq Rg.M_X)) _ _ hne
    rw [hmEq] at hm
    exact r_tr hvg (r_tr hm h1)
  have hpath2 : actualStepSq steps β0 + 2 * normSq (vecSub (approxCycle steps β0) w) ≤
      (4 / Rg.ρMin) * (B_a.obj β0 - B_a.obj (approxCycle steps β0)) +
        (ePath + 4 * ((K : Rat) * ratSq εc)) := by
    have h24 : 2 * normSq (vecSub (approxCycle steps β0) w) ≤ 4 * ((K : Rat) * ratSq εc) :=
      r_tr (r_mr (r_nle 2 4 rfl) (normSq_nonneg _)) (r_ml hΔ2 (r_nle 0 4 rfl))
    have h := r_add hPath h24; rwa [Rat.add_assoc] at h
  have hpath_mul := r_ml hpath2
    (rat_div_nonneg (r_mn (r_nn K) (ratSq_nonneg L_K)) hρPos)
  have hce : ((K : Rat) * ratSq L_K / Rg.ρMin) * (4 / Rg.ρMin) = c := by
    dsimp only [c]; unfold bwenCycleRatioC ratSq
    rw [Rat.div_def, Rat.div_def, Rat.div_def, r_inv_mul_pair hne hne]; ac_rfl
  have hcNN : 0 ≤ c :=
    rat_div_nonneg (r_mn (r_mn (r_nle 0 4 rfl) (r_nn K)) (ratSq_nonneg L_K))
      (rat_mul_pos hρPos hρPos)
  have h1cPos : 0 < 1 + c := rat_lt_of_lt_of_le (r_nlt 0 1 rfl) (r_le_add_r hcNN)
  have hne1 : 1 + c ≠ 0 := Rat.ne_of_gt h1cPos
  rw [Rat.mul_add ((K : Rat) * ratSq L_K / Rg.ρMin) ((4 / Rg.ρMin) * _), ← Rat.mul_assoc, hce,
    show B_a.obj β0 - B_a.obj (approxCycle steps β0) =
      (B_a.obj β0 - B_a.obj γ) - (B_a.obj (approxCycle steps β0) - B_a.obj γ) by
      simp only [Rat.sub_eq_add_neg, Rat.neg_add, Rat.neg_neg]
      rw [show B_a.obj β0 + -B_a.obj γ + (-B_a.obj (approxCycle steps β0) + B_a.obj γ) =
        B_a.obj β0 + -B_a.obj (approxCycle steps β0) + (-B_a.obj γ + B_a.obj γ) by ac_rfl,
        Rat.neg_add_cancel, Rat.add_zero]] at hpath_mul
  let numE := ((K : Rat) * ((n : Rat) * (K : Rat) * ratSq Rg.M_X + Rg.M_ρ) / 2) * ratSq εc +
    (K : Rat) * G1 * εc + ((K : Rat) * ratSq L_K / Rg.ρMin) * (ePath + 4 * ((K : Rat) * ratSq εc))
  have hnumLe : (1 + c) * (B_a.obj (approxCycle steps β0) - B_a.obj γ) ≤
      c * (B_a.obj β0 - B_a.obj γ) + numE := by
    have h1 := r_add hEw (r_tr hvg2 hpath_mul)
    rw [r_sub_tri] at h1
    have h2 := r_ar (c := c * (B_a.obj (approxCycle steps β0) - B_a.obj γ)) h1
    rw [show B_a.obj (approxCycle steps β0) - B_a.obj γ +
        c * (B_a.obj (approxCycle steps β0) - B_a.obj γ) =
        (1 + c) * (B_a.obj (approxCycle steps β0) - B_a.obj γ) by
        rw [Rat.add_mul 1 c, Rat.one_mul]] at h2
    refine r_tr h2 ?_
    dsimp only [numE, G1, MrK]
    rw [r_mul_sub c, show ((K : Rat) * ((n : Rat) * (K : Rat) * ratSq Rg.M_X + Rg.M_ρ) / 2) *
        ratSq εc + (K : Rat) * ((n : Rat) * Rg.M_X * l0LeafMrK K Rg.M_y Rg.M_X Rg.M_β +
          Rg.M_lam + Rg.M_ρ * Rg.M_β) * εc +
        (c * (B_a.obj β0 - B_a.obj γ) - c * (B_a.obj (approxCycle steps β0) - B_a.obj γ) +
          ((K : Rat) * ratSq L_K / Rg.ρMin) * (ePath + 4 * ((K : Rat) * ratSq εc))) +
        c * (B_a.obj (approxCycle steps β0) - B_a.obj γ) =
        c * (B_a.obj β0 - B_a.obj γ) +
        (((K : Rat) * ((n : Rat) * (K : Rat) * ratSq Rg.M_X + Rg.M_ρ) / 2) * ratSq εc +
          (K : Rat) * ((n : Rat) * Rg.M_X * l0LeafMrK K Rg.M_y Rg.M_X Rg.M_β +
            Rg.M_lam + Rg.M_ρ * Rg.M_β) * εc +
          ((K : Rat) * ratSq L_K / Rg.ρMin) * (ePath + 4 * ((K : Rat) * ratSq εc))) +
        (-(c * (B_a.obj (approxCycle steps β0) - B_a.obj γ)) +
          c * (B_a.obj (approxCycle steps β0) - B_a.obj γ)) by
        simp only [Rat.sub_eq_add_neg]; ac_rfl,
      Rat.neg_add_cancel, Rat.add_zero]
    exact Rat.le_refl
  have hdiv := rat_div_le_div_of_nonneg_right hnumLe h1cPos
  have hEcycEq : numE / (1 + c) = l0LeafECycK n K Rg.M_X Rg.M_y Rg.M_β Rg.M_lam Rg.M_ρ Rg.ρMin := by
    have h4 : 4 * ((K : Rat) * ratSq εc) = 4 * (K : Rat) * ratSq εc := by ac_rfl
    dsimp only [numE]; rw [h4]
    exact l0LeafECycK_eq_epsK n K Rg.M_X Rg.M_y Rg.M_β Rg.M_lam Rg.M_ρ Rg.ρMin
  have hdivL : (1 + c) * (B_a.obj (approxCycle steps β0) - B_a.obj γ) / (1 + c) =
      B_a.obj (approxCycle steps β0) - B_a.obj γ := by
    rw [Rat.mul_comm (1 + c), Rat.mul_div_cancel hne1]
  have hdivR : (c * (B_a.obj β0 - B_a.obj γ) + numE) / (1 + c) =
      q * (B_a.obj β0 - B_a.obj γ) +
        l0LeafECycK n K Rg.M_X Rg.M_y Rg.M_β Rg.M_lam Rg.M_ρ Rg.ρMin := by
    have hqDef : q = c / (1 + c) := rfl
    rw [← hEcycEq, hqDef]
    exact polyK_rat_add_mul_div c (B_a.obj β0 - B_a.obj γ) numE (1 + c) hne1
  rw [hdivL, hdivR] at hdiv
  exact hdiv

/-- **Support-`K` Early-Stop (`max_delta < 1e-13`) Dual-Gap Bound at `ρ > 0` (`<= std3`):** -/
theorem l0_card_polyK_early_stop_dual_gap {n p K : Nat} {P : L0BwenProb n p}
    (Rg : BwenBoxRegime P.toBwenProblem) (hρPos : 0 < Rg.ρMin)
    (a : Fin p → NodeState) (hleaf : ∀ j, a j ≠ .undec) (hcard : nodeFixed1Count a ≤ K)
    {β0 : RVec p} {steps : List (ApproxStep p)}
    (hcoords : steps.map ApproxStep.coord = List.finRange p)
    (hacc : ∀ st ∈ steps, st.accepted = true)
    (hβ0 : (leafBwenProb P a).BoxFeas β0)
    (hstepBox : ∀ st ∈ steps, (leafBwenProb P a).lo st.coord ≤ st.value ∧
      st.value ≤ (leafBwenProb P a).hi st.coord)
    (hstepErr : ∀ pre st suf, steps = pre ++ st :: suf →
      (st.value - (leafBwenProb P a).coordTarget (approxCycle pre β0) st.coord).abs ≤
        l0CardEpsCoordK n K Rg.M_X Rg.M_y Rg.M_β Rg.M_lam Rg.M_ρ Rg.ρMin)
    (hstepMove : ∀ pre st suf, steps = pre ++ st :: suf →
      (st.value - approxCycle pre β0 st.coord).abs ≤ l0CardStopDeltaEff) :
    let B_a := leafBwenProb P a
    let β' := approxCycle steps β0
    B_a.obj β' - B_a.dualObj (B_a.res β') ≤
      l0CardStopGapK n K Rg.M_X Rg.M_y Rg.M_β Rg.M_lam Rg.M_ρ Rg.ρMin := by
  intro B_a β'
  let R_a := leafRegimeOf P Rg a
  let εc := l0CardEpsCoordK n K Rg.M_X Rg.M_y Rg.M_β Rg.M_lam Rg.M_ρ Rg.ρMin
  have hεcNN : 0 ≤ εc := l0CardEpsCoordK_nonneg Rg.hMX Rg.hMy Rg.hMβ Rg.hMρ hρPos
  have hδNN : (0 : Rat) ≤ l0CardStopDeltaEff := r_qnn 2 10000000000000 rfl
  have hβ'Box : B_a.BoxFeas β' := leaf_approxCycle_boxFeas steps hβ0 (fun s hs _ => hstepBox s hs)
  have hβ'Supp : supportCount β' ≤ K := by
    refine Nat.le_trans (finCount_le fun j hj => ?_) hcard
    cases ha : a j with
    | fixed1 => rfl
    | undec => exact absurd ha (hleaf j)
    | fixed0 =>
      have h0 :=
        leafBoxFeas_supportedOn P a hleaf hβ'Box j (by unfold leafSupportMask; rw [ha]; rfl)
      simp [h0] at hj
  have hnodup : (steps.map ApproxStep.coord).Nodup := by rw [hcoords]; exact List.nodup_finRange p
  have hdec := B_a.dualGap_decomposition β' (B_a.res β')
  have hres0 : normSq (vecSub (B_a.res β') (B_a.res β')) = 0 := by
    unfold normSq vecSub ratSq
    rw [finSum_congr (g := fun _ => (0 : Rat)) (fun _ => by rw [Rat.sub_self, Rat.mul_zero]),
      finSum_zero]
  let Δv := ((K + 1 : Nat) : Rat) * (n : Rat) * ratSq Rg.M_X * (l0CardStopDeltaEff + εc)
  let M_corr := (n : Rat) * Rg.M_X * l0LeafMrK K Rg.M_y Rg.M_X Rg.M_β
  let L_pen := Rg.M_lam + Rg.M_ρ * Rg.M_β + M_corr
  have hterm : ∀ j : Fin p, B_a.penCoord j (β' j) + B_a.conjCoord j (B_a.corr β' j) -
      β' j * B_a.corr β' j ≤ if a j == .fixed1 then ratSq Δv / (2 * Rg.ρMin) + L_pen * εc else 0 :=
    fun j => by
      cases ha : a j with
      | undec => exact absurd ha (hleaf j)
      | fixed0 =>
        have h0 :=
          leafBoxFeas_supportedOn P a hleaf hβ'Box j (by unfold leafSupportMask; rw [ha]; rfl)
        have hlo0 : B_a.lo j = 0 := by dsimp only [B_a, leafBwenProb]; simp [ha]
        have hhi0 : B_a.hi j = 0 := by dsimp only [B_a, leafBwenProb]; simp [ha]
        have hpen0 : B_a.penCoord j 0 = 0 := by
          unfold BwenProblem.penCoord ratPosPart ratNegPart ratSq
          simp only [Rat.le_refl, ↓reduceIte, Rat.neg_zero, Rat.mul_zero, Rat.add_zero]
        have hcj0 : B_a.conjCoord j (B_a.corr β' j) = 0 := by
          obtain ⟨z, hz, hv⟩ := B_a.conjCoord_attained j (B_a.corr β' j)
          rw [hlo0, hhi0] at hz
          rw [hv, Rat.le_antisymm hz.2 hz.1, Rat.mul_zero, hpen0, Rat.sub_self]
        change _ ≤ if (NodeState.fixed0 == NodeState.fixed1) then _ else 0
        simp only [show (NodeState.fixed0 == NodeState.fixed1) = false from rfl,
          Bool.false_eq_true, ↓reduceIte]
        rw [h0, hcj0, hpen0, Rat.add_zero, Rat.zero_mul, Rat.sub_self]; exact Rat.le_refl
      | fixed1 =>
        simp only [beq_self_eq_true, ↓reduceIte]
        have hmem : j ∈ steps.map ApproxStep.coord := by rw [hcoords]; exact List.mem_finRange j
        obtain ⟨st, hstMem, hstEq⟩ := List.mem_map.mp hmem
        obtain ⟨pre, suf, hsp⟩ := List.append_of_mem hstMem
        let βj := approxCycle pre β0
        let z := B_a.coordTarget βj j
        have hβjBox := leaf_approxCycle_boxFeas pre hβ0 (fun s hs _ =>
          hstepBox s (by rw [hsp]; exact List.mem_append_left _ hs))
        have hβ'j : β' j = st.value := by
          have h1 := polyK_approxCycle_final_at_step β0 hnodup hsp (hacc st hstMem)
          rwa [hstEq] at h1
        have hclose : (β' j - z).abs ≤ εc := by
          rw [hβ'j]; have h1 := hstepErr pre st suf hsp; rwa [hstEq] at h1
        have hmoveAll : ∀ k : Fin p, (β' k - βj k).abs ≤
            if a k == .fixed1 then l0CardStopDeltaEff else 0 := fun k => by
          cases hak : a k with
          | undec => exact absurd hak (hleaf k)
          | fixed0 =>
            have h01 :=
              leafBoxFeas_supportedOn P a hleaf hβ'Box k (by unfold leafSupportMask; rw [hak]; rfl)
            have h02 :=
              leafBoxFeas_supportedOn P a hleaf hβjBox k (by unfold leafSupportMask; rw [hak]; rfl)
            dsimp only [βj] at h02 ⊢
            rw [h01, h02, Rat.sub_self, show (0 : Rat).abs = 0 by decide]
            simp only [beq_iff_eq, reduceCtorEq, ↓reduceIte]; exact Rat.le_refl
          | fixed1 =>
            simp only [beq_self_eq_true, ↓reduceIte]
            by_cases hmemS : k ∈ suf.map ApproxStep.coord
            · obtain ⟨s', hs'M, hs'Eq⟩ := List.mem_map.mp hmemS
              obtain ⟨s1, s2, hspS⟩ := List.append_of_mem hs'M
              have hpreK : approxCycle (pre ++ st :: s1) β0 k = βj k := by
                have hnotP : k ∉ (st :: s1).map ApproxStep.coord := by
                  have hnd := hnodup
                  rw [hsp, hspS, List.map_append, List.map_cons, List.map_append,
                    List.map_cons] at hnd
                  have hnd2 := List.nodup_append.mp hnd
                  have hnd3 : ((st.coord :: s1.map ApproxStep.coord) ++
                      (s'.coord :: s2.map ApproxStep.coord)).Nodup := by
                    simpa [List.cons_append] using hnd2.2.1
                  have hnd4 := List.nodup_append.mp hnd3
                  intro hinc; rw [List.map_cons] at hinc
                  exact hnd4.2.2 k hinc s'.coord (by simp) hs'Eq.symm
                rw [approxCycle_append]; exact approxCycle_apply_of_not_mem hnotP
              have hspAll : steps = (pre ++ st :: s1) ++ s' :: s2 := by
                rw [hsp, hspS, List.append_assoc]; rfl
              have hvalK := polyK_approxCycle_final_at_step β0 hnodup hspAll
                (hacc s' (by rw [hspAll]; simp))
              have hmv := hstepMove (pre ++ st :: s1) s' s2 hspAll
              rw [hs'Eq] at hvalK hmv; rw [hpreK] at hmv; dsimp only [β']; rw [hvalK]; exact hmv
            · by_cases hkj : k = j
              · subst hkj; rw [hβ'j]; have := hstepMove pre st suf hsp; rwa [hstEq] at this
              · have hnotS : k ∉ (st :: suf).map ApproxStep.coord := by
                  intro hm; simp only [List.map_cons, List.mem_cons] at hm
                  rcases hm with h1 | h2
                  · exact hkj (h1.trans hstEq)
                  · exact hmemS h2
                have hEq := approxCycle_apply_of_not_mem (β := βj) hnotS
                have hβ'Eq : β' k = βj k := by
                  dsimp only [β']; rw [hsp, approxCycle_append]; exact hEq
                rw [hβ'Eq, Rat.sub_self, show (0 : Rat).abs = 0 by decide]
                exact hδNN
        have hcorr : (B_a.corr β' j - B_a.corr (setCoord βj j z) j).abs ≤ Δv := by
          have hdiff : B_a.corr β' j - B_a.corr (setCoord βj j z) j =
              -finSum (fun k : Fin p => dot (B_a.col j) (B_a.col k) *
                (β' k - setCoord βj j z k)) := by
            unfold BwenProblem.corr dot BwenProblem.col BwenProblem.res vecSub BwenProblem.matVec
            rw [← finSum_sub]
            have h1 : finSum (fun i : Fin n => B_a.X i j * (B_a.y i - finSum fun k => B_a.X i k *
              β' k) -
                B_a.X i j * (B_a.y i - finSum fun k => B_a.X i k * setCoord βj j z k)) =
                finSum (fun i : Fin n => (-1 : Rat) * finSum (fun k : Fin p =>
                  B_a.X i j * B_a.X i k * (β' k - setCoord βj j z k))) :=
              finSum_congr fun i => by
                have hlin : ∀ a y s1 s2 : Rat,
                    a * (y - s1) - a * (y - s2) = -(a * (s1 - s2)) := fun a y s1 s2 => by
                  rw [r_mul_sub, r_mul_sub, r_mul_sub]
                  simp only [Rat.sub_eq_add_neg, Rat.neg_add, Rat.neg_neg]
                  rw [show a * y + -(a * s1) + (-(a * y) + a * s2) =
                    -(a * s1) + a * s2 + (a * y + -(a * y)) by ac_rfl,
                    Rat.add_neg_cancel, Rat.add_zero]
                rw [hlin, ← finSum_sub]
                have hf1 : finSum (fun k => B_a.X i k * β' k - B_a.X i k * setCoord βj j z k) =
                    finSum (fun k => B_a.X i k * (β' k - setCoord βj j z k)) :=
                  finSum_congr fun _ => (r_mul_sub _ _ _).symm
                rw [hf1, ← finSum_mul_left]
                have hf2 : finSum (fun k => B_a.X i j * (B_a.X i k * (β' k - setCoord βj j z k))) =
                    finSum (fun k => B_a.X i j * B_a.X i k * (β' k - setCoord βj j z k)) :=
                  finSum_congr fun _ => by ac_rfl
                rw [hf2, Rat.neg_mul, Rat.one_mul]
            rw [h1, finSum_mul_left, finSum_swap]
            have h2 : finSum (fun k : Fin p => finSum (fun i : Fin n => B_a.X i j * B_a.X i k *
                (β' k - setCoord βj j z k))) =
                finSum (fun k : Fin p => finSum (fun i : Fin n => B_a.X i j * B_a.X i k) *
                  (β' k - setCoord βj j z k)) :=
              finSum_congr fun k => by
                rw [show (fun i => B_a.X i j * B_a.X i k * (β' k - setCoord βj j z k)) =
                  (fun i => (β' k - setCoord βj j z k) * (B_a.X i j * B_a.X i k)) from
                    funext fun _ => by ac_rfl, finSum_mul_left, Rat.mul_comm]
            rw [h2, Rat.neg_mul, Rat.one_mul]
          rw [hdiff, rat_abs_neg]
          refine r_tr (finSum_abs_le_l1 _) ?_; unfold l1Norm
          have hdotBd : ∀ k : Fin p, (dot (B_a.col j) (B_a.col k)).abs ≤ (n : Rat) *
            ratSq Rg.M_X := fun k => by
            unfold dot BwenProblem.col; refine r_tr (finSum_abs_le_l1 _) ?_; unfold l1Norm
            rw [← finSum_const (n := n)]
            exact finSum_le fun i => by
              rw [rat_abs_mul]; unfold ratSq
              exact rat_mul_le_mul (rat_abs_nonneg _) (rat_abs_nonneg _) (Rg.hX i j) (Rg.hX i k)
          have hsum := finSum_le
            (f := fun k => (dot (B_a.col j) (B_a.col k) * (β' k - setCoord βj j z k)).abs)
            (g := fun k => if a k == .fixed1 then (n : Rat) * ratSq Rg.M_X * (l0CardStopDeltaEff +
              εc) else 0)
            fun k => by
              by_cases hkj : k = j
              · subst hkj; simp only [ha, beq_self_eq_true, ↓reduceIte, setCoord, rat_abs_mul]
                exact rat_mul_le_mul (rat_abs_nonneg _) (rat_abs_nonneg _) (hdotBd k)
                  (r_tr hclose (r_le_add_l hδNN))
              · cases hak : a k with
                | undec => exact absurd hak (hleaf k)
                | fixed0 =>
                  have h01 := leafBoxFeas_supportedOn P a hleaf hβ'Box k
                    (by unfold leafSupportMask; rw [hak]; rfl)
                  have h02 := leafBoxFeas_supportedOn P a hleaf hβjBox k
                    (by unfold leafSupportMask; rw [hak]; rfl)
                  dsimp only [βj] at h02 ⊢
                  rw [show setCoord (approxCycle pre β0) j z k = approxCycle pre β0 k by
                    unfold setCoord; simp only [hkj, ↓reduceIte], h01, h02, Rat.sub_self,
                    Rat.mul_zero, show (0 : Rat).abs = 0 by decide]
                  simp only [beq_iff_eq, reduceCtorEq, ↓reduceIte]; exact Rat.le_refl
                | fixed1 =>
                  simp only [beq_self_eq_true, ↓reduceIte, setCoord, hkj, rat_abs_mul]
                  have hm := hmoveAll k; simp only [hak, beq_self_eq_true, ↓reduceIte] at hm
                  exact rat_mul_le_mul (rat_abs_nonneg _) (rat_abs_nonneg _) (hdotBd k)
                    (r_tr hm (r_le_add_r hεcNN))
          rw [finSum_ite_bool_const] at hsum
          have hfacNN : 0 ≤ (n : Rat) * ratSq Rg.M_X * (l0CardStopDeltaEff + εc) :=
            r_mn (r_mn (r_nn n) (ratSq_nonneg Rg.M_X)) (r_an hδNN hεcNN)
          have hKle1 : (finCount (fun k => a k == .fixed1) : Rat) ≤ ((K + 1 : Nat) : Rat) :=
            Rat.natCast_le_natCast.mpr (Nat.le_trans hcard (Nat.le_succ K))
          have hm := r_tr hsum (r_mr hKle1 hfacNN)
          dsimp only [Δv]
          rwa [show ((K + 1 : Nat) : Rat) * ((n : Rat) * ratSq Rg.M_X * (l0CardStopDeltaEff + εc)) =
            ((K + 1 : Nat) : Rat) * (n : Rat) * ratSq Rg.M_X * (l0CardStopDeltaEff + εc) by
              ac_rfl] at hm
        have hcorr' : (B_a.corr β' j - (B_a.corr βj j + B_a.colSq j * (βj j - z))).abs ≤ Δv := by
          rw [← polyK_corr_setCoord B_a βj j z]; exact hcorr
        have hcorrBd : (B_a.corr β' j).abs ≤ M_corr := by
          unfold BwenProblem.corr dot BwenProblem.col; refine r_tr (finSum_abs_le_l1 _) ?_
          unfold l1Norm; dsimp only [M_corr]; rw [Rat.mul_assoc (n : Rat), ← finSum_const (n := n)]
          exact finSum_le fun i => by
            rw [rat_abs_mul]
            exact rat_mul_le_mul (rat_abs_nonneg _) (rat_abs_nonneg _) (Rg.hX i j)
              (leaf_res_abs_le_MrK R_a hβ'Box hβ'Supp i)
        exact polyK_stop_coord_gap B_a R_a hρPos j hβ'Box hεcNN hclose hcorr' hcorrBd
  have hsum := finSum_le hterm; rw [finSum_ite_bool_const] at hsum
  have htermNN : 0 ≤ ratSq Δv / (2 * Rg.ρMin) + L_pen * εc := by
    have h1 := rat_div_nonneg (ratSq_nonneg Δv) (rat_mul_pos (r_nlt 0 2 rfl) hρPos)
    have hLpenNN : 0 ≤ L_pen :=
      r_an (r_an Rg.hMlam (r_mn Rg.hMρ Rg.hMβ))
        (r_mn (r_mn (r_nn n) Rg.hMX) (l0LeafMrK_nonneg K Rg.hMy Rg.hMX Rg.hMβ))
    exact r_an h1 (r_mn hLpenNN hεcNN)
  have hK := r_mr (Rat.natCast_le_natCast.mpr
    (by exact hcard : finCount (fun j => a j == .fixed1) ≤ K)) htermNN
  rw [hres0] at hdec; unfold BwenProblem.dualGap at hdec
  have hcorrEq : ∀ j : Fin p, B_a.xtVec (B_a.res β') j = B_a.corr β' j := fun _ => rfl
  simp only [hcorrEq] at hdec
  rw [hdec, Rat.mul_zero, Rat.zero_add]
  exact r_tr hsum hK

/-- **Support-`K` (`ρ > 0`) Leaf Gap Closure (`<= std3`):** Closes `f64_sub_hi(U_1, D_lo) ≤ tol` at
every complete leaf (`nodeFixed1Count a ≤ K`, `0 ≤ K ≤ p`, BOTH `.atMost K` AND `.exact K`)! -/
theorem l0_card_polyK_leaf_gap_closes {n p K K_sweeps : Nat} {P : L0BwenProb n p}
    (Rg : BwenBoxRegime P.toBwenProblem) (hρPos : 0 < Rg.ρMin)
    (a : Fin p → NodeState) (hleaf : ∀ j, a j ≠ .undec) (hcard : nodeFixed1Count a ≤ K)
    {M_lam0 : Rat} (hMl0NN : 0 ≤ M_lam0) {exactCard : Bool}
    {β_ccd β' : RVec p} {θ' : RVec n} {P_hi U1 D_lo gap_hi tol : Rat}
    (hβccd : (leafBwenProb P a).BoxFeas β_ccd) (hβ' : (leafBwenProb P a).BoxFeas β')
    (hθErr : ∀ i : Fin n, (θ' i - (leafBwenProb P a).res β_ccd i).abs ≤
      l0LeafDeltaR0K K Rg.M_y Rg.M_X Rg.M_β)
    (hCcd : (∀ γ : RVec p, (leafBwenProb P a).BoxFeas γ →
        (leafBwenProb P a).obj β_ccd - (leafBwenProb P a).obj γ ≤
          ratPow (bwenCycleFactorQ K Rg.ρMin (l0LeafLipK n K Rg.M_X)) K_sweeps *
            l0LeafH0K n Rg.M_y +
          l0LeafECycK n K Rg.M_X Rg.M_y Rg.M_β Rg.M_lam Rg.M_ρ Rg.ρMin /
            (1 - bwenCycleFactorQ K Rg.ρMin (l0LeafLipK n K Rg.M_X))) ∨
      (leafBwenProb P a).obj β_ccd - (leafBwenProb P a).dualObj ((leafBwenProb P a).res β_ccd) ≤
        l0CardStopGapK n K Rg.M_X Rg.M_y Rg.M_β Rg.M_lam Rg.M_ρ Rg.ρMin)
    (hNudge : (leafBwenProb P a).obj β' - (leafBwenProb P a).obj β_ccd ≤
      (if exactCard then (3 / 8) * tol + l0CardNudgeErr Rg else 0))
    (hPHi : P_hi ≤ P.primalL0Obj β' +
      l0LeafPrimalFpErrK n K Rg.M_X Rg.M_y Rg.M_β Rg.M_lam Rg.M_ρ M_lam0)
    (hU1Le : U1 ≤ P_hi)
    (hDLo : P.nodeDualObj a θ' -
      l0CardDualFpErrK n K Rg.M_X Rg.M_y Rg.M_β Rg.M_lam Rg.M_ρ M_lam0 ≤ D_lo)
    (hGap : (U1 ≤ D_lo → gap_hi ≤ 4 * eta64) ∧
      (D_lo < U1 → gap_hi ≤ (1 + 4 * u64) * (U1 - D_lo) + 4 * eta64))
    (hFloor : l0CardPolyKFpFloor Rg K M_lam0 exactCard < tol)
    (hSweeps : l0CardPolyKIterBound Rg K M_lam0 tol exactCard ≤ K_sweeps) :
    gap_hi ≤ tol := by
  let B_a := leafBwenProb P a
  let base := l0CardPolyKBase Rg K M_lam0 exactCard
  have h1 := l0LeafCcdDualFloorK_nonneg n K Rg.hMX Rg.hMy Rg.hMβ Rg.hMlam Rg.hMρ hρPos
  have h2 := l0CardStopGapK_nonneg n K Rg.hMX Rg.hMy Rg.hMβ Rg.hMlam Rg.hMρ hρPos
  have h3 : 0 ≤ l0LeafDualThetaErrK n K Rg.M_X Rg.M_y Rg.M_β :=
    r_mn (r_mn (r_mn (r_nle 0 2 rfl) (r_nn n)) (l0LeafMrHatK_nonneg K Rg.hMy Rg.hMX Rg.hMβ))
      (l0LeafDeltaR0K_nonneg K Rg.hMy Rg.hMX Rg.hMβ)
  have h4 := l0LeafPrimalFpErrK_nonneg n K Rg.hMX Rg.hMy Rg.hMβ Rg.hMlam Rg.hMρ hMl0NN
  have h5 := l0CardDualFpErrK_nonneg n K Rg.hMX Rg.hMy Rg.hMβ Rg.hMlam Rg.hMρ hMl0NN
  have h6 : 0 ≤ (if exactCard then l0CardNudgeErr Rg else 0) := by
    cases exactCard
    · simp only [Bool.false_eq_true, ↓reduceIte]; exact Rat.le_refl
    · simp only [↓reduceIte]; exact CompleteSpecs.l0CardNudgeErr_nonneg Rg
  have h1uPos : (0 : Rat) < 1 + 4 * u64 :=
    rat_lt_of_lt_of_le (r_nlt 0 1 rfl) (r_le_add_r (r_mn (r_nle 0 4 rfl) r_u))
  have h4eBase : 4 * eta64 ≤ base :=
    r_le_add_l (r_mn (Rat.le_of_lt h1uPos) (r_an (r_an (r_an (r_an (r_an h1 h2) h3) h4) h5) h6))
  have hbNN : 0 ≤ base := r_tr (r_mn (r_nle 0 4 rfl) r_e) h4eBase
  have hbaseLt : base < tol ∧ (exactCard = true → 2 * base < tol) := by
    unfold l0CardPolyKFpFloor at hFloor
    cases exactCard
    · simp only [Bool.false_eq_true, ↓reduceIte] at hFloor
      exact ⟨hFloor, fun h => nomatch h⟩
    · simp only [↓reduceIte] at hFloor
      have h2b : 2 * base ≤ max (2 * base) (l0CardNudgeMinTol Rg) := by
        change _ ≤ if 2 * base ≤ l0CardNudgeMinTol Rg then l0CardNudgeMinTol Rg else 2 * base
        by_cases h : 2 * base ≤ l0CardNudgeMinTol Rg
        · simp only [h, ↓reduceIte]
        · simp only [h, ↓reduceIte]; exact Rat.le_refl
      have h2lt : 2 * base < tol := rat_lt_of_le_of_lt h2b hFloor
      have h12 : base ≤ 2 * base := by
        have h := r_mr (r_nle 1 2 rfl) hbNN; rwa [Rat.one_mul] at h
      exact ⟨rat_lt_of_le_of_lt h12 h2lt, fun _ => h2lt⟩
  have htolPos : 0 < tol := rat_lt_of_le_of_lt hbNN hbaseLt.1
  by_cases hle : U1 ≤ D_lo
  · exact Rat.le_of_lt (rat_lt_of_le_of_lt (r_tr (hGap.1 hle) h4eBase) hbaseLt.1)
  have hg := hGap.2 (Rat.not_le.mp hle)
  have hcurvLe : ∀ j : Fin p, a j = .fixed1 → P.curv j ≤ l0LeafCMax n Rg.M_X Rg.M_ρ := fun j _ => by
    unfold BwenProblem.curv BwenProblem.colSq normSq BwenProblem.col l0LeafCMax
    have hcs : finSum (fun i : Fin n => ratSq (P.X i j)) ≤ (n : Rat) * ratSq Rg.M_X := by
      rw [← finSum_const (n := n)]
      exact finSum_le fun i => rat_sq_le_sq_of_abs_le (a := P.X i j) (b := Rg.M_X)
        (by rw [r_abs_nn Rg.hMX]; exact Rg.hX i j)
    exact r_add hcs (Rg.hrhoHi j)
  have hcMaxPos : 0 < l0LeafCMax n Rg.M_X Rg.M_ρ := by
    unfold l0LeafCMax
    have hρM : Rg.ρMin ≤ Rg.M_ρ :=
      r_tr (Rg.hrhoLo ⟨0, Rg.hDims.2.2.1⟩) (Rg.hrhoHi ⟨0, Rg.hDims.2.2.1⟩)
    exact rat_lt_of_lt_of_le hρPos (r_tr hρM (r_le_add_l (r_mn (r_nn n) (ratSq_nonneg Rg.M_X))))
  have hMrHatLe : l0LeafMrK K Rg.M_y Rg.M_X Rg.M_β + l0LeafDeltaR0K K Rg.M_y Rg.M_X Rg.M_β ≤
      l0LeafMrHatK K Rg.M_y Rg.M_X Rg.M_β := by
    unfold l0LeafMrHatK l0LeafDeltaR0K l0LeafDeltaRMaxK
    have hmr := l0LeafMrK_nonneg K Rg.hMy Rg.hMX Rg.hMβ
    exact r_al (r_add
      (r_mr (r_nle 4 24 rfl) (r_mn (r_mn (r_nn K) r_u) hmr) |> fun h => by
        rwa [← Rat.mul_assoc 4, ← Rat.mul_assoc 4, ← Rat.mul_assoc 24, ← Rat.mul_assoc 24] at h)
      (r_mr (r_nle 4 12 rfl) (r_mn (r_nn K) r_e) |> fun h => by
        rwa [← Rat.mul_assoc 4, ← Rat.mul_assoc 12] at h))
  have hLip := bwen_leaf_dualObj_sub_le_of_res_err_K (MrHatK := l0LeafMrHatK K Rg.M_y Rg.M_X Rg.M_β)
    P a hleaf hcard Rg.hMX Rg.hMy Rg.hMβ (l0LeafDeltaR0K_nonneg K Rg.hMy Rg.hMX Rg.hMβ)
    Rg.hX Rg.hy Rg.hbox hβccd hMrHatLe hθErr
  have hL0Gap := (l0_leaf_complete_of_bwen_subproblem P a hleaf β' θ' (B_a.obj β' - B_a.dualObj θ')
    hβ' Rat.le_refl).2.2
  have havailPos : 0 < (if exactCard then tol / 2 - base else tol - base) := by
    cases exactCard
    · simp only [Bool.false_eq_true, ↓reduceIte]; exact r_sub_pos hbaseLt.1
    · simp only [↓reduceIte]
      have h2 := hbaseLt.2 rfl
      have hlt : base < tol / 2 := by
        rw [Rat.lt_div_iff (r_nlt 0 2 rfl), Rat.mul_comm]; exact h2
      exact r_sub_pos hlt
  have hCcdGap : (1 + 4 * u64) * (B_a.obj β_ccd - B_a.dualObj (B_a.res β_ccd)) ≤
      (if exactCard then tol / 2 - base else tol - base) +
        (1 + 4 * u64) * (l0LeafCcdDualFloorK n K Rg.M_X Rg.M_y Rg.M_β Rg.M_lam Rg.M_ρ Rg.ρMin +
          l0CardStopGapK n K Rg.M_X Rg.M_y Rg.M_β Rg.M_lam Rg.M_ρ Rg.ρMin) := by
    rcases hCcd with hSub | hStop
    · have hDG := bwen_leaf_primal_subopt_to_dual_gap_K P a hleaf hcard Rg.hlamNN hρPos
        (fun j _ => Rg.hrhoLo j) hcurvLe (Rat.le_of_lt hcMaxPos) hβccd hSub
      by_cases hK0 : K = 0
      · subst hK0
        have h0 : (4 * ((0 : Nat) : Rat) * l0LeafCMax n Rg.M_X Rg.M_ρ / Rg.ρMin) = 0 := by
          rw [show ((0 : Nat) : Rat) = 0 from rfl, Rat.mul_zero, Rat.zero_mul, Rat.div_def,
            Rat.zero_mul]
        rw [h0, Rat.zero_mul] at hDG
        have h12 : 0 ≤ (1 + 4 * u64) *
          (l0LeafCcdDualFloorK n 0 Rg.M_X Rg.M_y Rg.M_β Rg.M_lam Rg.M_ρ Rg.ρMin +
            l0CardStopGapK n 0 Rg.M_X Rg.M_y Rg.M_β Rg.M_lam Rg.M_ρ Rg.ρMin) :=
          r_mn (Rat.le_of_lt h1uPos) (r_an h1 h2)
        have hm := r_ml hDG (Rat.le_of_lt h1uPos); rw [Rat.mul_zero] at hm
        exact r_tr hm (r_an (Rat.le_of_lt havailPos) h12)
      · have hKpos : 1 ≤ K := Nat.succ_le_of_lt (Nat.pos_of_ne_zero hK0)
        let L_K := l0LeafLipK n K Rg.M_X
        let avail := if exactCard then tol / 2 - base else tol - base
        let scale := (1 + 4 * u64) * (4 * (K : Rat) * l0LeafCMax n Rg.M_X Rg.M_ρ / Rg.ρMin)
        have hscalePos : 0 < scale := rat_mul_pos h1uPos
          (rat_div_pos (rat_mul_pos (rat_mul_pos (r_nlt 0 4 rfl) (Rat.natCast_pos.mpr hKpos))
            hcMaxPos) hρPos)
        have hH0nn : 0 ≤ l0LeafH0K n Rg.M_y :=
          r_mn (r_mn (r_qnn 1 2 rfl) (r_nn n)) (ratSq_nonneg Rg.M_y)
        have h0div : (0 : Rat) / (1 - bwenCycleFactorQ K Rg.ρMin L_K) = 0 := by
          rw [Rat.div_def, Rat.zero_mul]
        have hhit := bwenCodeIterBound_hit (p := K) (ρMin := Rg.ρMin) (L := L_K) (E_cyc := 0)
          (H0 := l0LeafH0K n Rg.M_y) (tol := avail / scale) hρPos hH0nn
          (by rw [h0div]; exact rat_div_pos havailPos hscalePos)
          (Nat.le_trans (Nat.le_max_right 1 _) hSweeps)
        rw [h0div, Rat.add_zero] at hhit
        have hmul := r_ml hhit (Rat.le_of_lt hscalePos)
        rw [Rat.mul_comm scale (avail / scale),
          Rat.div_mul_cancel (Rat.ne_of_gt hscalePos)] at hmul
        have hDGm := r_ml hDG (Rat.le_of_lt h1uPos)
        have hStopNN := r_mn (Rat.le_of_lt h1uPos) h2
        rw [Rat.mul_add (4 * (K : Rat) * l0LeafCMax n Rg.M_X Rg.M_ρ / Rg.ρMin),
          Rat.mul_add (1 + 4 * u64), ← Rat.mul_assoc (1 + 4 * u64)] at hDGm
        have h2' := r_tr hDGm (r_ar hmul)
        rw [Rat.mul_add (1 + 4 * u64) (l0LeafCcdDualFloorK _ _ _ _ _ _ _ _)]
        unfold l0LeafCcdDualFloorK
        rw [← Rat.add_assoc]; exact r_tr h2' (r_le_add_r hStopNN)
    · have h1m := r_ml hStop (Rat.le_of_lt h1uPos)
      rw [Rat.mul_add (1 + 4 * u64)]
      exact r_tr h1m (r_tr (r_le_add_l (r_mn (Rat.le_of_lt h1uPos) h1))
        (r_le_add_l (Rat.le_of_lt havailPos)))
  have hDiff : U1 - D_lo ≤ (B_a.obj β_ccd - B_a.dualObj (B_a.res β_ccd)) +
      (if exactCard then (3 / 8) * tol + l0CardNudgeErr Rg else 0) +
      l0LeafDualThetaErrK n K Rg.M_X Rg.M_y Rg.M_β +
      l0LeafPrimalFpErrK n K Rg.M_X Rg.M_y Rg.M_β Rg.M_lam Rg.M_ρ M_lam0 +
      l0CardDualFpErrK n K Rg.M_X Rg.M_y Rg.M_β Rg.M_lam Rg.M_ρ M_lam0 := by
    have h1' := r_sub (r_tr hU1Le hPHi) hDLo
    have h2' : P.primalL0Obj β' + l0LeafPrimalFpErrK n K Rg.M_X Rg.M_y Rg.M_β Rg.M_lam Rg.M_ρ M_lam0
        - (P.nodeDualObj a θ' - l0CardDualFpErrK n K Rg.M_X Rg.M_y Rg.M_β Rg.M_lam Rg.M_ρ M_lam0) =
        (P.primalL0Obj β' - P.nodeDualObj a θ') +
        l0LeafPrimalFpErrK n K Rg.M_X Rg.M_y Rg.M_β Rg.M_lam Rg.M_ρ M_lam0 +
        l0CardDualFpErrK n K Rg.M_X Rg.M_y Rg.M_β Rg.M_lam Rg.M_ρ M_lam0 := by
      simp only [Rat.sub_eq_add_neg, Rat.neg_add, Rat.neg_neg]; ac_rfl
    have h3' : B_a.obj β' - B_a.dualObj θ' =
        (B_a.obj β_ccd - B_a.dualObj (B_a.res β_ccd)) +
        (B_a.obj β' - B_a.obj β_ccd) +
        (B_a.dualObj (B_a.res β_ccd) - B_a.dualObj θ') := by
      simp only [Rat.sub_eq_add_neg]
      rw [show B_a.obj β_ccd + -B_a.dualObj (B_a.res β_ccd) + (B_a.obj β' + -B_a.obj β_ccd) +
          (B_a.dualObj (B_a.res β_ccd) + -B_a.dualObj θ') =
          B_a.obj β' + -B_a.dualObj θ' +
          ((B_a.obj β_ccd + -B_a.obj β_ccd) +
            (-B_a.dualObj (B_a.res β_ccd) + B_a.dualObj (B_a.res β_ccd))) by ac_rfl,
        Rat.add_neg_cancel, Rat.neg_add_cancel, Rat.add_zero, Rat.add_zero]
    rw [h2'] at h1'
    have h4' := r_tr hL0Gap (by rw [h3']; exact r_add (r_al hNudge) hLip)
    exact r_tr h1' (r_ar (r_ar h4'))
  have hm := r_ml hDiff (Rat.le_of_lt h1uPos)
  have h38 : (1 + 4 * u64) * ((3 / 8) * tol) ≤ tol / 2 := by
    have hu4 : 4 * u64 ≤ 1 / 3 := by
      have h := r_ml u64_mul_32_le_quarter (r_qnn 1 8 rfl)
      rw [← Rat.mul_assoc, r_qmul_n 1 8 32 4 rfl] at h
      refine r_tr h (r_tr ?_ (r_qle 1 32 1 3 rfl))
      rw [Rat.div_def, Rat.div_def, Rat.div_def, Rat.one_mul, Rat.one_mul, Rat.one_mul,
        ← r_inv_mul_pair (by decide : (8 : Rat) ≠ 0) (by decide : (4 : Rat) ≠ 0), r_nmul 8 4 32 rfl]
      exact Rat.le_refl
    have h1u43 : 1 + 4 * u64 ≤ 4 / 3 := by
      have h := r_al (c := (1 : Rat)) hu4
      have h13 : (1 : Rat) + 1 / 3 = 4 / 3 := by
        have h' := congrArg (· + (1 / 3 : Rat)) (r_qeq_n 3 3 1 rfl).symm
        rwa [Rat.div_def 3 3, Rat.div_def 1 3, ← Rat.add_mul, r_nadd 3 1 4 rfl, ← Rat.div_def] at h'
      rwa [h13] at h
    have h := r_mr h1u43 (r_mn (r_qnn 3 8 rfl) (Rat.le_of_lt htolPos))
    rwa [show (4 / 3) * ((3 / 8) * tol) = tol / 2 by
      rw [Rat.div_def, Rat.div_def, Rat.div_def, ← r_nmul 4 2 8 rfl,
        r_inv_mul_pair (by decide : (4 : Rat) ≠ 0) (by decide : (2 : Rat) ≠ 0),
        show 4 * 3⁻¹ * (3 * (4⁻¹ * 2⁻¹) * tol) =
          (4 * 4⁻¹) * (3⁻¹ * 3) * (tol * 2⁻¹) by ac_rfl,
        Rat.mul_inv_cancel _ (by decide), Rat.inv_mul_cancel _ (by decide),
        Rat.mul_one, Rat.one_mul]] at h
  cases exactCard
  · simp only [Bool.false_eq_true, ↓reduceIte, Rat.add_zero] at hm hCcdGap ⊢
    have hgapLe := r_tr hg (r_ar hm)
    simp only [Rat.mul_add (1 + 4 * u64)] at hgapLe
    have h1' := r_tr hgapLe (r_ar (r_ar (r_ar (r_ar hCcdGap))))
    dsimp only [base] at h1'; unfold l0CardPolyKBase at h1'
    simp only [Bool.false_eq_true, ↓reduceIte, Rat.add_zero, Rat.mul_add (1 + 4 * u64)] at h1'
    rwa [show tol - ((1 + 4 * u64) * l0LeafCcdDualFloorK n K Rg.M_X Rg.M_y Rg.M_β Rg.M_lam Rg.M_ρ
          Rg.ρMin + (1 + 4 * u64) * l0CardStopGapK n K Rg.M_X Rg.M_y Rg.M_β Rg.M_lam Rg.M_ρ Rg.ρMin
          + (1 + 4 * u64) * l0LeafDualThetaErrK n K Rg.M_X Rg.M_y Rg.M_β +
          (1 + 4 * u64) * l0LeafPrimalFpErrK n K Rg.M_X Rg.M_y Rg.M_β Rg.M_lam Rg.M_ρ M_lam0 +
          (1 + 4 * u64) * l0CardDualFpErrK n K Rg.M_X Rg.M_y Rg.M_β Rg.M_lam Rg.M_ρ M_lam0 +
          4 * eta64) +
        ((1 + 4 * u64) * l0LeafCcdDualFloorK n K Rg.M_X Rg.M_y Rg.M_β Rg.M_lam Rg.M_ρ Rg.ρMin +
          (1 + 4 * u64) * l0CardStopGapK n K Rg.M_X Rg.M_y Rg.M_β Rg.M_lam Rg.M_ρ Rg.ρMin) +
        (1 + 4 * u64) * l0LeafDualThetaErrK n K Rg.M_X Rg.M_y Rg.M_β +
        (1 + 4 * u64) * l0LeafPrimalFpErrK n K Rg.M_X Rg.M_y Rg.M_β Rg.M_lam Rg.M_ρ M_lam0 +
        (1 + 4 * u64) * l0CardDualFpErrK n K Rg.M_X Rg.M_y Rg.M_β Rg.M_lam Rg.M_ρ M_lam0 +
        4 * eta64 = tol by
      rw [show tol - ((1 + 4 * u64) * l0LeafCcdDualFloorK n K Rg.M_X Rg.M_y Rg.M_β Rg.M_lam Rg.M_ρ
            Rg.ρMin + (1 + 4 * u64) * l0CardStopGapK n K Rg.M_X Rg.M_y Rg.M_β Rg.M_lam Rg.M_ρ
            Rg.ρMin + (1 + 4 * u64) * l0LeafDualThetaErrK n K Rg.M_X Rg.M_y Rg.M_β +
            (1 + 4 * u64) * l0LeafPrimalFpErrK n K Rg.M_X Rg.M_y Rg.M_β Rg.M_lam Rg.M_ρ M_lam0 +
            (1 + 4 * u64) * l0CardDualFpErrK n K Rg.M_X Rg.M_y Rg.M_β Rg.M_lam Rg.M_ρ M_lam0 +
            4 * eta64) +
          ((1 + 4 * u64) * l0LeafCcdDualFloorK n K Rg.M_X Rg.M_y Rg.M_β Rg.M_lam Rg.M_ρ Rg.ρMin +
            (1 + 4 * u64) * l0CardStopGapK n K Rg.M_X Rg.M_y Rg.M_β Rg.M_lam Rg.M_ρ Rg.ρMin) +
          (1 + 4 * u64) * l0LeafDualThetaErrK n K Rg.M_X Rg.M_y Rg.M_β +
          (1 + 4 * u64) * l0LeafPrimalFpErrK n K Rg.M_X Rg.M_y Rg.M_β Rg.M_lam Rg.M_ρ M_lam0 +
          (1 + 4 * u64) * l0CardDualFpErrK n K Rg.M_X Rg.M_y Rg.M_β Rg.M_lam Rg.M_ρ M_lam0 +
          4 * eta64 =
        tol - ((1 + 4 * u64) * l0LeafCcdDualFloorK n K Rg.M_X Rg.M_y Rg.M_β Rg.M_lam Rg.M_ρ
            Rg.ρMin + (1 + 4 * u64) * l0CardStopGapK n K Rg.M_X Rg.M_y Rg.M_β Rg.M_lam Rg.M_ρ
            Rg.ρMin + (1 + 4 * u64) * l0LeafDualThetaErrK n K Rg.M_X Rg.M_y Rg.M_β +
            (1 + 4 * u64) * l0LeafPrimalFpErrK n K Rg.M_X Rg.M_y Rg.M_β Rg.M_lam Rg.M_ρ M_lam0 +
            (1 + 4 * u64) * l0CardDualFpErrK n K Rg.M_X Rg.M_y Rg.M_β Rg.M_lam Rg.M_ρ M_lam0 +
            4 * eta64) +
          ((1 + 4 * u64) * l0LeafCcdDualFloorK n K Rg.M_X Rg.M_y Rg.M_β Rg.M_lam Rg.M_ρ Rg.ρMin +
            (1 + 4 * u64) * l0CardStopGapK n K Rg.M_X Rg.M_y Rg.M_β Rg.M_lam Rg.M_ρ Rg.ρMin +
            (1 + 4 * u64) * l0LeafDualThetaErrK n K Rg.M_X Rg.M_y Rg.M_β +
            (1 + 4 * u64) * l0LeafPrimalFpErrK n K Rg.M_X Rg.M_y Rg.M_β Rg.M_lam Rg.M_ρ M_lam0 +
            (1 + 4 * u64) * l0CardDualFpErrK n K Rg.M_X Rg.M_y Rg.M_β Rg.M_lam Rg.M_ρ M_lam0 +
            4 * eta64) by ac_rfl, r_add_sub_cancel]] at h1'
  · simp only [↓reduceIte] at hm hCcdGap ⊢
    have hgapLe := r_tr hg (r_ar hm)
    simp only [Rat.mul_add (1 + 4 * u64)] at hgapLe
    have h1' := r_tr hgapLe (r_ar (r_ar (r_ar (r_ar (r_ar hCcdGap)))))
    have hbaseEq : (1 + 4 * u64) * l0LeafCcdDualFloorK n K Rg.M_X Rg.M_y Rg.M_β Rg.M_lam Rg.M_ρ
          Rg.ρMin +
        (1 + 4 * u64) * l0CardStopGapK n K Rg.M_X Rg.M_y Rg.M_β Rg.M_lam Rg.M_ρ Rg.ρMin +
        (1 + 4 * u64) * l0CardNudgeErr Rg +
        (1 + 4 * u64) * l0LeafDualThetaErrK n K Rg.M_X Rg.M_y Rg.M_β +
        (1 + 4 * u64) * l0LeafPrimalFpErrK n K Rg.M_X Rg.M_y Rg.M_β Rg.M_lam Rg.M_ρ M_lam0 +
        (1 + 4 * u64) * l0CardDualFpErrK n K Rg.M_X Rg.M_y Rg.M_β Rg.M_lam Rg.M_ρ M_lam0 +
        4 * eta64 = base := by
      dsimp only [base]; unfold l0CardPolyKBase; simp only [↓reduceIte, Rat.mul_add (1 + 4 * u64)]
      ac_rfl
    have hre : tol / 2 - base +
        ((1 + 4 * u64) * l0LeafCcdDualFloorK n K Rg.M_X Rg.M_y Rg.M_β Rg.M_lam Rg.M_ρ Rg.ρMin +
          (1 + 4 * u64) * l0CardStopGapK n K Rg.M_X Rg.M_y Rg.M_β Rg.M_lam Rg.M_ρ Rg.ρMin) +
        ((1 + 4 * u64) * ((3 / 8) * tol) + (1 + 4 * u64) * l0CardNudgeErr Rg) +
        (1 + 4 * u64) * l0LeafDualThetaErrK n K Rg.M_X Rg.M_y Rg.M_β +
        (1 + 4 * u64) * l0LeafPrimalFpErrK n K Rg.M_X Rg.M_y Rg.M_β Rg.M_lam Rg.M_ρ M_lam0 +
        (1 + 4 * u64) * l0CardDualFpErrK n K Rg.M_X Rg.M_y Rg.M_β Rg.M_lam Rg.M_ρ M_lam0 +
        4 * eta64 =
        tol / 2 + (1 + 4 * u64) * ((3 / 8) * tol) := by
      rw [← hbaseEq,
        show tol / 2 - ((1 + 4 * u64) * l0LeafCcdDualFloorK n K Rg.M_X Rg.M_y Rg.M_β Rg.M_lam Rg.M_ρ
              Rg.ρMin +
            (1 + 4 * u64) * l0CardStopGapK n K Rg.M_X Rg.M_y Rg.M_β Rg.M_lam Rg.M_ρ Rg.ρMin +
            (1 + 4 * u64) * l0CardNudgeErr Rg +
            (1 + 4 * u64) * l0LeafDualThetaErrK n K Rg.M_X Rg.M_y Rg.M_β +
            (1 + 4 * u64) * l0LeafPrimalFpErrK n K Rg.M_X Rg.M_y Rg.M_β Rg.M_lam Rg.M_ρ M_lam0 +
            (1 + 4 * u64) * l0CardDualFpErrK n K Rg.M_X Rg.M_y Rg.M_β Rg.M_lam Rg.M_ρ M_lam0 +
            4 * eta64) +
          ((1 + 4 * u64) * l0LeafCcdDualFloorK n K Rg.M_X Rg.M_y Rg.M_β Rg.M_lam Rg.M_ρ Rg.ρMin +
            (1 + 4 * u64) * l0CardStopGapK n K Rg.M_X Rg.M_y Rg.M_β Rg.M_lam Rg.M_ρ Rg.ρMin) +
          ((1 + 4 * u64) * ((3 / 8) * tol) + (1 + 4 * u64) * l0CardNudgeErr Rg) +
          (1 + 4 * u64) * l0LeafDualThetaErrK n K Rg.M_X Rg.M_y Rg.M_β +
          (1 + 4 * u64) * l0LeafPrimalFpErrK n K Rg.M_X Rg.M_y Rg.M_β Rg.M_lam Rg.M_ρ M_lam0 +
          (1 + 4 * u64) * l0CardDualFpErrK n K Rg.M_X Rg.M_y Rg.M_β Rg.M_lam Rg.M_ρ M_lam0 +
          4 * eta64 =
        (tol / 2 - ((1 + 4 * u64) * l0LeafCcdDualFloorK n K Rg.M_X Rg.M_y Rg.M_β Rg.M_lam Rg.M_ρ
              Rg.ρMin +
            (1 + 4 * u64) * l0CardStopGapK n K Rg.M_X Rg.M_y Rg.M_β Rg.M_lam Rg.M_ρ Rg.ρMin +
            (1 + 4 * u64) * l0CardNudgeErr Rg +
            (1 + 4 * u64) * l0LeafDualThetaErrK n K Rg.M_X Rg.M_y Rg.M_β +
            (1 + 4 * u64) * l0LeafPrimalFpErrK n K Rg.M_X Rg.M_y Rg.M_β Rg.M_lam Rg.M_ρ M_lam0 +
            (1 + 4 * u64) * l0CardDualFpErrK n K Rg.M_X Rg.M_y Rg.M_β Rg.M_lam Rg.M_ρ M_lam0 +
            4 * eta64) +
          ((1 + 4 * u64) * l0LeafCcdDualFloorK n K Rg.M_X Rg.M_y Rg.M_β Rg.M_lam Rg.M_ρ Rg.ρMin +
            (1 + 4 * u64) * l0CardStopGapK n K Rg.M_X Rg.M_y Rg.M_β Rg.M_lam Rg.M_ρ Rg.ρMin +
            (1 + 4 * u64) * l0CardNudgeErr Rg +
            (1 + 4 * u64) * l0LeafDualThetaErrK n K Rg.M_X Rg.M_y Rg.M_β +
            (1 + 4 * u64) * l0LeafPrimalFpErrK n K Rg.M_X Rg.M_y Rg.M_β Rg.M_lam Rg.M_ρ M_lam0 +
            (1 + 4 * u64) * l0CardDualFpErrK n K Rg.M_X Rg.M_y Rg.M_β Rg.M_lam Rg.M_ρ M_lam0 +
            4 * eta64)) + (1 + 4 * u64) * ((3 / 8) * tol) by ac_rfl, r_add_sub_cancel]
    rw [Rat.mul_add (1 + 4 * u64) (l0LeafCcdDualFloorK _ _ _ _ _ _ _ _)] at h1'
    rw [hre] at h1'
    have hfull : tol / 2 + tol / 2 = tol := by
      rw [r_div2_eq, ← Rat.add_mul,
        show (1 / 2 : Rat) + 1 / 2 = 1 by
          rw [← Rat.mul_one (1 / 2 : Rat), ← Rat.mul_add, r_nadd 1 1 2 rfl, r_qmul_n 1 2 2 1 rfl],
        Rat.one_mul]
    have hfin := r_tr h1' (r_al h38); rwa [hfull] at hfin

#assert_std3 l0_card_polyK_cycle_contraction
#assert_std3 l0_card_polyK_early_stop_dual_gap
#assert_std3 l0_card_polyK_leaf_gap_closes

end
end LeanQbe.T.Examples.NumOpt.Proofs.L0Card.RelaxedPolyKMath
