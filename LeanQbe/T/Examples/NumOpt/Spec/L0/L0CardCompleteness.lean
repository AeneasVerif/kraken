/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.NumOpt.Spec.L0.L0Completeness
public import LeanQbe.T.Examples.NumOpt.Spec.L0.L0CardDuality
public import LeanQbe.T.Examples.NumOpt.Spec.Convex.DualGapTermination
import Init.Data.Rat.Lemmas

/-!
# `NumOpt.Spec.L0.L0CardCompleteness`: Pure Tier-0 Completeness Theory for `L0Card` BnB (`<= std3`)

Provides the complete pure rational (`Init`-only, `0` Mathlib, `<= std3`) foundation for
`bwen_l0_card_solve_arena` global completeness (`M = 1`, `atMost K` & `exactCard K`):
1. **Tight Cardinality-Aware Tree Bound & Potential (`cardSubtreeBound`, `cardTreeBound`)**:
   - `cardTreeBound p K` counts the exact worst-case nodes explored under cardinality cap `K`
     (`≤ 2^(p + 1) - 1`, and much tighter for `K ≪ p`, e.g. `2 * ∑_{j ≤ K} C(p, j) - 1`).
   - Handles all 3 `bwen_l0_card_dfs_core` transitions: prune, 2-child branch, AND single-leaf
     re-push when screening resolves all undecided coordinates (`u_post = 0`).
   - Preserves `StackDepthInv` (`sp ≤ p + 1 < p + 2 = stack_cap`) across both branching and
     single-leaf re-push!
2. **Leaf Early-Stop (`max_delta < 1e-13`) KKT Dual-Gap Bound**:
   - Proves that if a leaf Gauss-Seidel CCD sweep in `bwen_l0_card_node_propose` exits early
     because every active coordinate moved by `< 1e-13`, the leaf dual gap
     `B_leaf.obj β - B_leaf.dualObj (B_leaf.res β)` is bounded by `l0CardLeafStopGap R`.
3. **Exact-Card Nudge Perturbation Bound**:
   - Bounds the primal objective increase from nudging zero `FIXED1` coordinates by
     `e_j ≤ tol / (4 * (p + 1) * L_j)` at `≤ tol / 4` (for `tol` above the tiny `2^-900` floor).
4. **Computable `l0CardLeafFpFloor` & `l0CardLeafIterBound`**:
   - Combines CCD geometric convergence, early-stop floor, exact-card nudge margin, and
     outward-rounded primal (`bwen_primal_upper` + `lam0`) & dual (`bwen_coord_conj_hi_p`)
     floors to guarantee every leaf closes `f64_sub_hi(P_hi, D_lo) ≤ tol`!
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.NumOpt.Spec

@[expose] public section

/-! ## 1. Tight Cardinality-Aware Stack Potential & Computable Leaf Bounds -/

/-- Node potential for a partial assignment `a` under cardinality cap `K`, reusing
`cardTreeBound` from `L0CardDuality`. -/
def cardNodePotential {p : Nat} (K : Nat) (a : Fin p → NodeState) : Nat :=
  cardTreeBound (undecCount a) (K - nodeFixed1Count a)

/-- Total remaining-node potential of an open DFS stack under cardinality cap `K`. -/
def cardStackPotential {p : Nat} (K : Nat) : List (Fin p → NodeState) → Nat
  | [] => 0
  | a :: rest => cardNodePotential K a + cardStackPotential K rest

/-- Early-stopping threshold `1e-13` (exact rational upper bound `1 / 10^13`) used by
`bwen_l0_card_node_propose`. -/
def l0CardStopDelta : Rat := 1 / 10000000000000

/-- Minimum nudge floor `2^-900` (`0x07B0000000000000ULL`) used by `bwen_l0_card_node_propose`. -/
def l0CardMinNudge : Rat := pow2Z (-900)

/-- Leaf KKT dual-gap bound when a full CCD sweep terminates early with `max_delta ≤ δ_stop`. -/
def l0CardLeafStopGap {n p : Nat} {B : BwenProblem n p} (R : BwenBoxRegime B)
    (δ_stop : Rat := l0CardStopDelta) : Rat :=
  let εc := l0LeafEpsCoord R
  let Δv := ((p + 1 : Nat) : Rat) * (n : Rat) * ratSq R.M_X * (δ_stop + εc)
  let M_corr := (n : Rat) * R.M_X * R.M_r
  let L_pen := R.M_lam + R.M_ρ * R.M_β + M_corr
  (p : Rat) * (ratSq Δv / (2 * R.ρMin) + L_pen * εc)

/-- Upper bound on the local Lipschitz scale `L_j = 1 + |X_jᵀ r| + max(lp_j, ln_j) + ‖X_j‖₂² + ρ_j`
used by the exact-card leaf nudge in `bwen_l0_card_node_propose`. -/
def l0CardNudgeLMax {n p : Nat} {B : BwenProblem n p} (R : BwenBoxRegime B) : Rat :=
  1 + (n : Rat) * R.M_X * l0LeafMrHat R + R.M_lam + (n : Rat) * ratSq R.M_X + R.M_ρ

/-- Minimum tolerance needed so the exact-card nudge `tol / (4 * (p + 1) * L_j)` stays above
`2^-900` (and below `1 / (4 * (p + 1))`). -/
def l0CardNudgeMinTol {n p : Nat} {B : BwenProblem n p} (R : BwenBoxRegime B) : Rat :=
  8 * ((p + 1 : Nat) : Rat) * (l0CardNudgeLMax R + 1) * l0CardMinNudge

/-- IEEE-754 outward-rounding excess of `bwen_l0_card_primal_upper` (`bwen_primal_upper` +
`lam0` sum). -/
def l0CardPrimalFpErr {n p : Nat} {B : BwenProblem n p} (R : BwenBoxRegime B)
    (M_lam0 : Rat) : Rat :=
  let M_l0 := (p : Rat) * M_lam0
  let lam0Err := (p : Rat) * (8 * u64 * M_l0 + 8 * eta64)
  let M_tot := R.M_fit + R.M_reg + R.E_primal_hi + M_l0 + lam0Err
  R.E_primal_hi + lam0Err + 4 * u64 * M_tot + 4 * eta64

/-- IEEE-754 outward-rounding excess of `bwen_l0_card_compute_conj` +
`bwen_l0_card_node_dual_lower` at a complete leaf (`u = 0, mu = 0`). -/
def l0CardDualFpErr {n p : Nat} {B : BwenProblem n p} (R : BwenBoxRegime B)
    (M_lam0 : Rat) : Rat :=
  let M_l0 := (p : Rat) * M_lam0
  let lam0Err := (p : Rat) * (8 * u64 * M_l0 + 8 * eta64)
  let M_base := R.M_dfit + R.E_dual_lo + M_l0 + lam0Err
  R.E_dual_lo + l0LeafDualFpErr R M_lam0 + lam0Err + 4 * u64 * M_base + 4 * eta64

/-- **Computable `L0Card` Leaf Error Floor (`l0CardLeafFpFloor`):**
Any `tol > l0CardLeafFpFloor R M_lam0` strictly exceeds CCD, early-stop (`1e-13`), refresh,
outward primal/dual, and exact-card nudge floors! -/
def l0CardLeafFpFloor {n p : Nat} {B : BwenProblem n p} (R : BwenBoxRegime B)
    (M_lam0 : Rat) : Rat :=
  let base :=
    (1 + 4 * u64) *
      (l0LeafCcdDualFloor R + l0CardLeafStopGap R + l0LeafDualThetaErr R +
        l0CardPrimalFpErr R M_lam0 + l0CardDualFpErr R M_lam0) +
    4 * eta64
  max (2 * base) (l0CardNudgeMinTol R)

/-- **Computable `L0Card` Leaf Sweep Budget (`l0CardLeafIterBound`):**
Running `K ≥ l0CardLeafIterBound R M_lam0 tol` sweeps in `bwen_l0_card_node_propose` guarantees
every unpruned leaf closes `f64_sub_hi(P_hi, D_lo) ≤ tol` (`atMost K` & `exactCard K`)! -/
def l0CardLeafIterBound {n p : Nat} {B : BwenProblem n p} (R : BwenBoxRegime B)
    (M_lam0 tol : Rat) : Nat :=
  let c := bwenCycleRatioC p R.ρMin R.L
  let base :=
    (1 + 4 * u64) *
      (l0LeafCcdDualFloor R + l0CardLeafStopGap R + l0LeafDualThetaErr R +
        l0CardPrimalFpErr R M_lam0 + l0CardDualFpErr R M_lam0) +
    4 * eta64
  let scale := (1 + 4 * u64) * (4 * (p : Rat) * R.c_max / R.ρMin)
  let margin := (tol / 2 - base) / scale
  if margin ≤ 0 || l0LeafH0 R ≤ margin then 1
  else max 1 (ratCeilNat (c * (l0LeafH0 R / margin)))

end

/-! ## 1b. Private Pure-Kernel `Rat` Micro-Kit -/

private local instance : Std.Associative (α := Rat) (· + ·) := ⟨Rat.add_assoc⟩
private local instance : Std.Commutative (α := Rat) (· + ·) := ⟨Rat.add_comm⟩
private local instance : Std.Associative (α := Rat) (· * ·) := ⟨Rat.mul_assoc⟩
private local instance : Std.Commutative (α := Rat) (· * ·) := ⟨Rat.mul_comm⟩

private theorem r_tr {a b c : Rat} (h1 : a ≤ b) (h2 : b ≤ c) : a ≤ c := Rat.le_trans h1 h2
private theorem r_le_lt {a b c : Rat} (h1 : a ≤ b) (h2 : b < c) : a < c :=
  Rat.not_le.mp fun h => Rat.not_le.mpr h2 (r_tr h h1)
private theorem r_lt_le {a b c : Rat} (h1 : a < b) (h2 : b ≤ c) : a < c :=
  Rat.not_le.mp fun h => Rat.not_le.mpr h1 (r_tr h2 h)
private theorem r_ne_gt {a b : Rat} (h : b < a) : a ≠ b := Rat.ne_of_gt h
private theorem r_not_le {a b : Rat} (h : a < b) : ¬(b ≤ a) := Rat.not_le.mpr h
private theorem r_lt_of_not_le {a b : Rat} (h : ¬(b ≤ a)) : a < b := Rat.not_le.mp h
private theorem r_mn {a b : Rat} (ha : 0 ≤ a) (hb : 0 ≤ b) : 0 ≤ a * b := Rat.mul_nonneg ha hb
private theorem r_an {a b : Rat} (ha : 0 ≤ a) (hb : 0 ≤ b) : 0 ≤ a + b := Rat.add_nonneg ha hb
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
  have h := r_al (c := a) hb; rwa [Rat.add_zero] at h
private theorem r_le_add_l {a b : Rat} (ha : 0 ≤ a) : b ≤ a + b := by
  have h := r_ar (c := b) ha; rwa [Rat.zero_add] at h
private theorem r_neg_nn {a : Rat} (h : a ≤ 0) : 0 ≤ -a := by
  have h1 := Rat.neg_le_neg h; rwa [Rat.neg_zero] at h1
private theorem r_sub_pos {a b : Rat} (h : b < a) : 0 < a - b :=
  Rat.not_le.mp fun hle => Rat.not_le.mpr h (by
    have h1 := r_ar (c := b) hle
    rwa [Rat.zero_add, Rat.sub_eq_add_neg, Rat.add_assoc, Rat.neg_add_cancel, Rat.add_zero] at h1)
private theorem r_lt_of_sub_pos {a b : Rat} (h : 0 < b - a) : a < b :=
  Rat.not_le.mp fun hle => Rat.not_le.mpr h (by
    have h1 := r_sub_le hle (Rat.le_refl (a := a))
    rwa [Rat.sub_self] at h1)
private theorem r_le_of_sub_nn {a b : Rat} (h : 0 ≤ a - b) : b ≤ a := by
  have h1 := r_ar (c := b) h
  rwa [Rat.zero_add, Rat.sub_eq_add_neg, Rat.add_assoc, Rat.neg_add_cancel, Rat.add_zero] at h1
private theorem r_le_max_left (a b : Rat) : a ≤ max a b := by
  change a ≤ if a ≤ b then b else a
  split
  · assumption
  · exact Rat.le_refl
private theorem r_le_max_right (a b : Rat) : b ≤ max a b := by
  change b ≤ if a ≤ b then b else a
  split
  · exact Rat.le_refl
  · exact Rat.le_of_lt (r_lt_of_not_le ‹_›)
private theorem r_abs_le {x M : Rat} (h1 : x ≤ M) (h2 : -x ≤ M) : x.abs ≤ M := by
  rw [rat_abs_eq x]; split <;> assumption
private theorem r_lt_half_of_two_mul_lt {a b : Rat} (h : 2 * a < b) : a < b / 2 := by
  have h1 : (2 * a) / 2 < b / 2 := by
    rw [Rat.div_def, Rat.div_def]
    exact Rat.not_le.mp fun hle => Rat.not_le.mpr h (by
      have h2 := r_mr hle (by decide : (0 : Rat) ≤ 2)
      rwa [Rat.mul_assoc, Rat.mul_assoc, Rat.inv_mul_cancel _ (by decide : (2 : Rat) ≠ 0),
        Rat.mul_one, Rat.mul_one] at h2)
  rwa [Rat.mul_comm 2 a, Rat.mul_div_cancel (by decide : (2 : Rat) ≠ 0)] at h1
private theorem r_neg_sub (a b : Rat) : -(a - b) = b - a := by
  rw [Rat.sub_eq_add_neg, Rat.neg_add, Rat.neg_neg, Rat.add_comm, ← Rat.sub_eq_add_neg]
private theorem r_sub_add_cancel (a b : Rat) : a - b + b = a := by
  rw [Rat.sub_eq_add_neg, Rat.add_assoc, Rat.neg_add_cancel, Rat.add_zero]
private theorem r_sub_zero (a : Rat) : a - 0 = a := by
  rw [Rat.sub_eq_add_neg, Rat.neg_zero, Rat.add_zero]
private theorem r_sub_mul (a b c : Rat) : (a - b) * c = a * c - b * c := by
  rw [Rat.sub_eq_add_neg, Rat.add_mul, Rat.neg_mul, ← Rat.sub_eq_add_neg]
private theorem r_mul_sub (a b c : Rat) : a * (b - c) = a * b - a * c := by
  rw [Rat.sub_eq_add_neg, Rat.mul_add, Rat.mul_neg, ← Rat.sub_eq_add_neg]
private theorem r_add_sub_add (a b c d : Rat) : (a + b) - (c + d) = (a - c) + (b - d) := by
  simp only [Rat.sub_eq_add_neg, Rat.neg_add]; ac_rfl
private theorem r_sub_sub_eq (y a b : Rat) : y - b = (y - a) - (b - a) := by
  simp only [Rat.sub_eq_add_neg, Rat.neg_add, Rat.neg_neg]
  rw [show y + -a + (-b + a) = y + -b + (a + -a) by ac_rfl, Rat.add_neg_cancel, Rat.add_zero]
private theorem r_two_mul (a : Rat) : 2 * a = a + a := by
  have h2 : (2 : Rat) = 1 + 1 := by
    change ((2 : Nat) : Rat) = ((1 : Nat) : Rat) + ((1 : Nat) : Rat); rw [← Rat.natCast_add]
  rw [h2, Rat.add_mul, Rat.one_mul]
private theorem r_half_nonneg : (0 : Rat) ≤ 1 / 2 :=
  rat_div_nonneg (by decide : (0 : Rat) ≤ 1) (by decide : (0 : Rat) < 2)
private theorem r_half_le_self {a : Rat} (ha : 0 ≤ a) : a / 2 ≤ a := by
  have h := rat_div_le_div_of_nonneg_right
    (by rw [r_two_mul]; exact r_le_add_r ha : a ≤ 2 * a) (by decide : (0 : Rat) < 2)
  rwa [Rat.mul_comm 2 a, Rat.mul_div_cancel (by decide : (2 : Rat) ≠ 0)] at h
private theorem r_half_le_one : (1 / 2 : Rat) ≤ 1 :=
  r_half_le_self (by decide : (0 : Rat) ≤ 1)
private theorem r_div_mul_cancel {d : Rat} (hd : d ≠ 0) (x : Rat) : x / d * d = x := by
  rw [Rat.div_def, Rat.mul_assoc, Rat.inv_mul_cancel d hd, Rat.mul_one]
private theorem r_mul_div_cancel {d : Rat} (hd : d ≠ 0) (x : Rat) : d * (x / d) = x := by
  rw [Rat.mul_comm, r_div_mul_cancel hd]
private theorem r_half_mul_two : (1 / 2 : Rat) * 2 = 1 :=
  r_div_mul_cancel (by decide : (2 : Rat) ≠ 0) 1
private theorem r_div_two_mul_two (x : Rat) : x / 2 * 2 = x :=
  r_div_mul_cancel (by decide : (2 : Rat) ≠ 0) x
private theorem r_mul_div_mul_cancel {a b : Rat} (ha : 0 < a) (hb : 0 < b) (x : Rat) :
    b * (x / (a * b)) = x / a := by
  have hab := r_ne_gt (rat_mul_pos ha hb)
  have hm : (b * (x / (a * b))) * a = x := by
    rw [show b * (x / (a * b)) * a = x / (a * b) * (a * b) by ac_rfl, r_div_mul_cancel hab]
  exact (Rat.mul_div_cancel (a := b * (x / (a * b))) (r_ne_gt ha)).symm.trans
    (congrArg (· / a) hm)
private theorem r_one_sub_div_add {d : Rat} (hd : 1 + d ≠ 0) :
    1 - d / (1 + d) = 1 / (1 + d) := by
  have hm : (1 - d / (1 + d)) * (1 + d) = 1 := by
    rw [r_sub_mul, Rat.one_mul, r_div_mul_cancel hd,
      Rat.sub_eq_add_neg, Rat.add_assoc, Rat.add_neg_cancel, Rat.add_zero]
  exact (Rat.mul_div_cancel (a := 1 - d / (1 + d)) hd).symm.trans (congrArg (· / (1 + d)) hm)
private theorem r_div_div_eq {a b d : Rat} (hb : 0 < b) (hd : 0 < d) :
    (a / d) / (b / d) = a / b := by
  have hbd := r_ne_gt (rat_div_pos hb hd)
  have hm : (a / d) / (b / d) * b = a := by
    rw [show (a / d) / (b / d) * b = (a / d) / (b / d) * (b / d) * d by
        rw [Rat.mul_assoc, r_div_mul_cancel (r_ne_gt hd)],
      r_div_mul_cancel hbd, r_div_mul_cancel (r_ne_gt hd)]
  exact (Rat.mul_div_cancel (a := (a / d) / (b / d)) (r_ne_gt hb)).symm.trans
    (congrArg (· / b) hm)
private theorem r_one_div_div {a b : Rat} (ha : 0 < a) (hb : 0 < b) :
    1 / (a / b) = b / a := by
  have hab := r_ne_gt (rat_div_pos ha hb)
  have hm : 1 / (a / b) * a = b := by
    rw [show 1 / (a / b) * a = 1 / (a / b) * (a / b) * b by
        rw [Rat.mul_assoc, r_div_mul_cancel (r_ne_gt hb)],
      r_div_mul_cancel hab, Rat.one_mul]
  exact (Rat.mul_div_cancel (a := 1 / (a / b)) (r_ne_gt ha)).symm.trans (congrArg (· / a) hm)
private theorem r_sq_sub (a b : Rat) : ratSq (a - b) = ratSq a - 2 * a * b + ratSq b := by
  unfold ratSq
  rw [r_sub_mul, r_mul_sub, r_mul_sub, Rat.mul_comm b a]
  simp only [Rat.sub_eq_add_neg, Rat.neg_add, Rat.neg_neg]
  rw [show a * a + -(a * b) + (-(a * b) + b * b) = a * a + (-(a * b) + -(a * b)) + b * b by ac_rfl,
    ← Rat.neg_add, ← r_two_mul (a * b), ← Rat.mul_assoc]
private theorem r_sq_sub_sub_sq (a b : Rat) :
    ratSq (a - b) - ratSq a = -2 * (a * b) + ratSq b := by
  rw [r_sq_sub]
  simp only [Rat.sub_eq_add_neg, Rat.neg_mul, Rat.mul_assoc]
  rw [show ratSq a + -(2 * (a * b)) + ratSq b + -ratSq a =
      -(2 * (a * b)) + ratSq b + (ratSq a + -ratSq a) by ac_rfl,
    Rat.add_neg_cancel, Rat.add_zero]
private theorem r_sq_sub_sq (a b : Rat) : ratSq a - ratSq b = (a + b) * (a - b) := by
  unfold ratSq
  rw [Rat.add_mul, r_mul_sub, r_mul_sub, Rat.mul_comm b a]
  simp only [Rat.sub_eq_add_neg]
  rw [show a * a + -(a * b) + (a * b + -(b * b)) = a * a + -(b * b) + (a * b + -(a * b)) by ac_rfl,
    Rat.add_neg_cancel, Rat.add_zero]
private theorem r_sq_sub_sub_sq_sub (z t b : Rat) :
    ratSq (z - b) - ratSq (t - b) = ratSq (z - t) + 2 * (t - b) * (z - t) := by
  have hz : z - b = (z - t) - (-(t - b)) := by
    simp only [Rat.sub_eq_add_neg, Rat.neg_add, Rat.neg_neg]
    rw [show z + -t + (t + -b) = z + -b + (t + -t) by ac_rfl, Rat.add_neg_cancel, Rat.add_zero]
  rw [hz, r_sq_sub]
  have hsqn : ratSq (-(t - b)) = ratSq (t - b) := by
    unfold ratSq; rw [Rat.neg_mul, Rat.mul_neg, Rat.neg_neg]
  rw [hsqn, Rat.mul_neg]
  rw [Rat.sub_eq_add_neg, Rat.sub_eq_add_neg, Rat.neg_neg]
  rw [show ratSq (z - t) + 2 * (z - t) * (t - b) + ratSq (t - b) + -ratSq (t - b) =
      ratSq (z - t) + 2 * (t - b) * (z - t) + (ratSq (t - b) + -ratSq (t - b)) by ac_rfl,
    Rat.add_neg_cancel, Rat.add_zero]
private theorem r_quad_diff_id (c r z t b pz pt pb : Rat) :
    ((c / 2) * ratSq (z - b) - r * (z - b) + (pz - pb)) -
        ((c / 2) * ratSq (t - b) - r * (t - b) + (pt - pb)) =
      (c / 2) * ratSq (z - t) - (r + c * (b - t)) * (z - t) + (pz - pt) := by
  have h1 : (c / 2) * ratSq (z - b) - (c / 2) * ratSq (t - b) =
      (c / 2) * ratSq (z - t) + c * (t - b) * (z - t) := by
    rw [← r_mul_sub, r_sq_sub_sub_sq_sub, Rat.mul_add,
      show (c / 2) * (2 * (t - b) * (z - t)) = (c / 2 * 2) * (t - b) * (z - t) by ac_rfl,
      r_div_two_mul_two]
  have h2 : r * (z - b) - r * (t - b) = r * (z - t) := by
    rw [← r_mul_sub]
    congr 1
    simp only [Rat.sub_eq_add_neg, Rat.neg_add, Rat.neg_neg]
    rw [show z + -b + (-t + b) = z + -t + (b + -b) by ac_rfl, Rat.add_neg_cancel, Rat.add_zero]
  have h3 : (pz - pb) - (pt - pb) = pz - pt := by
    simp only [Rat.sub_eq_add_neg, Rat.neg_add, Rat.neg_neg]
    rw [show pz + -pb + (-pt + pb) = pz + -pt + (pb + -pb) by ac_rfl,
      Rat.add_neg_cancel, Rat.add_zero]
  have hsplit : ((c / 2) * ratSq (z - b) - r * (z - b) + (pz - pb)) -
        ((c / 2) * ratSq (t - b) - r * (t - b) + (pt - pb)) =
      ((c / 2) * ratSq (z - b) - (c / 2) * ratSq (t - b)) -
        (r * (z - b) - r * (t - b)) + ((pz - pb) - (pt - pb)) := by
    simp only [Rat.sub_eq_add_neg, Rat.neg_add, Rat.neg_neg]; ac_rfl
  rw [hsplit, h1, h2, h3, Rat.add_mul, ← r_neg_sub b t, Rat.mul_neg, Rat.neg_mul]
  simp only [Rat.sub_eq_add_neg, Rat.neg_add]; ac_rfl
private theorem r_quad_rearrange {c ρ s w z t pz pt : Rat}
    (hq : (c + ρ) / 2 * s ≤ (c / 2) * s - w * (z - t) + (pz - pt)) :
    w * z - pz ≤ w * t - pt - (ρ / 2) * s := by
  have hlhs : (c + ρ) / 2 * s = (c / 2) * s + (ρ / 2) * s := by
    rw [Rat.div_def, Rat.add_mul, Rat.add_mul, ← Rat.div_def, ← Rat.div_def]
  rw [hlhs] at hq
  have h1 := r_ar (c := -((c / 2) * s)) hq
  rw [show (c / 2) * s + (ρ / 2) * s + -((c / 2) * s) =
      (ρ / 2) * s + ((c / 2) * s + -((c / 2) * s)) by ac_rfl,
    Rat.add_neg_cancel, Rat.add_zero] at h1
  have h2 : (c / 2) * s - w * (z - t) + (pz - pt) + -((c / 2) * s) =
      (w * t - pt) - (w * z - pz) := by
    rw [r_mul_sub]
    simp only [Rat.sub_eq_add_neg, Rat.neg_add, Rat.neg_neg]
    rw [show (c / 2) * s + (-(w * z) + w * t) + (pz + -pt) + -((c / 2) * s) =
        w * t + -pt + (-(w * z) + pz) + ((c / 2) * s + -((c / 2) * s)) by ac_rfl,
      Rat.add_neg_cancel, Rat.add_zero]
  rw [h2] at h1
  have h3 := r_ar (c := (w * z - pz) - (ρ / 2) * s) h1
  have hl : (ρ / 2) * s + ((w * z - pz) - (ρ / 2) * s) = w * z - pz := by
    simp only [Rat.sub_eq_add_neg]
    rw [show (ρ / 2) * s + (w * z + -pz + -((ρ / 2) * s)) =
        w * z + -pz + ((ρ / 2) * s + -((ρ / 2) * s)) by ac_rfl,
      Rat.add_neg_cancel, Rat.add_zero]
  have hr : (w * t - pt) - (w * z - pz) + ((w * z - pz) - (ρ / 2) * s) =
      w * t - pt - (ρ / 2) * s := by
    simp only [Rat.sub_eq_add_neg, Rat.neg_add, Rat.neg_neg]
    rw [show w * t + -pt + (-(w * z) + pz) + (w * z + -pz + -((ρ / 2) * s)) =
        w * t + -pt + -((ρ / 2) * s) + (w * z + -(w * z)) + (pz + -pz) by ac_rfl,
      Rat.add_neg_cancel, Rat.add_zero, Rat.add_neg_cancel, Rat.add_zero]
  rwa [hl, hr] at h3
private theorem r_young_sub {d : Rat} (hd : 0 < d) (r x : Rat) :
    r * x - (d / 2) * ratSq x ≤ ratSq r / (2 * d) := by
  have h2d : 0 < 2 * d := rat_mul_pos (by decide) hd
  have hdiv := rat_div_nonneg (ratSq_nonneg (r - d * x)) h2d
  have halg : ratSq (r - d * x) / (2 * d) = ratSq r / (2 * d) - r * x + (d / 2) * ratSq x := by
    rw [r_sq_sub, Rat.div_def, Rat.add_mul, r_sub_mul, ← Rat.div_def, ← Rat.div_def, ← Rat.div_def]
    have h2 : 2 * r * (d * x) / (2 * d) = r * x := by
      rw [show 2 * r * (d * x) = (r * x) * (2 * d) by ac_rfl, Rat.mul_div_cancel (r_ne_gt h2d)]
    have h3 : ratSq (d * x) / (2 * d) = (d / 2) * ratSq x := by
      have hm : (d / 2) * ratSq x * (2 * d) = ratSq (d * x) := by
        unfold ratSq
        rw [show d / 2 * (x * x) * (2 * d) = (d / 2 * 2) * (d * x * x) by ac_rfl,
          r_div_two_mul_two]; ac_rfl
      exact (Rat.mul_div_cancel (a := (d / 2) * ratSq x) (r_ne_gt h2d)).symm.trans
        (congrArg (· / (2 * d)) hm) |>.symm
    rw [h2, h3]
  rw [halg, show ratSq r / (2 * d) - r * x + (d / 2) * ratSq x =
      ratSq r / (2 * d) - (r * x - (d / 2) * ratSq x) by
      simp only [Rat.sub_eq_add_neg, Rat.neg_add, Rat.neg_neg]; ac_rfl] at hdiv
  exact r_le_of_sub_nn hdiv
private theorem r_posPart_nn {x : Rat} (h : 0 ≤ x) : ratPosPart x = x := by
  unfold ratPosPart; simp [h]
private theorem r_posPart_np {x : Rat} (h : x ≤ 0) : ratPosPart x = 0 := by
  unfold ratPosPart; by_cases h0 : 0 ≤ x
  · simp [Rat.le_antisymm h h0]
  · simp [h0]
private theorem r_negPart_nn {x : Rat} (h : 0 ≤ x) : ratNegPart x = 0 := by
  unfold ratNegPart; by_cases h0 : x ≤ 0
  · simp [Rat.le_antisymm h0 h]
  · simp [h0]
private theorem r_negPart_np {x : Rat} (h : x ≤ 0) : ratNegPart x = -x := by
  unfold ratNegPart; simp [h]
private theorem r_asym_l1_lip {lp ln M x y : Rat}
    (hlp0 : 0 ≤ lp) (hln0 : 0 ≤ ln) (hlpM : lp ≤ M) (hlnM : ln ≤ M) :
    (lp * ratPosPart x + ln * ratNegPart x - (lp * ratPosPart y + ln * ratNegPart y)).abs ≤
      M * (x - y).abs := by
  have hcross : ∀ {u v : Rat}, 0 ≤ u → v ≤ 0 →
      (lp * u - ln * (-v)).abs ≤ M * (u - v).abs := fun {u v} hu hv => by
    have hnv : 0 ≤ -v := r_neg_nn hv
    have huv : 0 ≤ u - v := by rw [Rat.sub_eq_add_neg]; exact r_an hu hnv
    have hM0 : 0 ≤ M := r_tr hlp0 hlpM
    have ha0 : 0 ≤ lp * u := r_mn hlp0 hu
    have hb0 : 0 ≤ ln * (-v) := r_mn hln0 hnv
    have haM : lp * u ≤ M * u := r_mr hlpM hu
    have hbM : ln * (-v) ≤ M * (-v) := r_mr hlnM hnv
    have hRHS : M * (u - v).abs = M * u + M * (-v) := by
      rw [rat_abs_eq (u - v), ite_eq_left huv, Rat.sub_eq_add_neg, Rat.mul_add]
    rw [hRHS]
    refine r_abs_le ?_ ?_
    · have h1 : lp * u - ln * (-v) ≤ lp * u := by
        rw [Rat.sub_eq_add_neg]
        have := r_al (c := lp * u) (Rat.neg_le_neg hb0)
        rwa [Rat.neg_zero, Rat.add_zero] at this
      exact r_tr h1 (r_tr haM (r_le_add_r (r_mn hM0 hnv)))
    · rw [r_neg_sub]
      have h1 : ln * (-v) - lp * u ≤ ln * (-v) := by
        rw [Rat.sub_eq_add_neg]
        have := r_al (c := ln * (-v)) (Rat.neg_le_neg ha0)
        rwa [Rat.neg_zero, Rat.add_zero] at this
      exact r_tr h1 (r_tr hbM (r_le_add_l (r_mn hM0 hu)))
  by_cases hx : 0 ≤ x <;> by_cases hy : 0 ≤ y
  · rw [r_posPart_nn hx, r_negPart_nn hx, r_posPart_nn hy, r_negPart_nn hy,
      Rat.mul_zero, Rat.add_zero, Rat.add_zero, ← r_mul_sub, rat_abs_mul,
      rat_abs_eq lp, ite_eq_left hlp0]
    exact r_mr hlpM (rat_abs_nonneg _)
  · have hy' : y ≤ 0 := Rat.le_of_lt (r_lt_of_not_le hy)
    rw [r_posPart_nn hx, r_negPart_nn hx, r_posPart_np hy', r_negPart_np hy',
      Rat.mul_zero, Rat.mul_zero, Rat.add_zero, Rat.zero_add]
    exact hcross hx hy'
  · have hx' : x ≤ 0 := Rat.le_of_lt (r_lt_of_not_le hx)
    rw [r_posPart_np hx', r_negPart_np hx', r_posPart_nn hy, r_negPart_nn hy,
      Rat.mul_zero, Rat.mul_zero, Rat.zero_add, Rat.add_zero,
      ← rat_abs_neg, r_neg_sub, ← rat_abs_neg (x - y), r_neg_sub]
    exact hcross hy hx'
  · have hx' : x ≤ 0 := Rat.le_of_lt (r_lt_of_not_le hx)
    have hy' : y ≤ 0 := Rat.le_of_lt (r_lt_of_not_le hy)
    rw [r_posPart_np hx', r_negPart_np hx', r_posPart_np hy', r_negPart_np hy',
      Rat.mul_zero, Rat.zero_add, Rat.zero_add, ← r_mul_sub,
      show -x - -y = -(x - y) by simp only [Rat.sub_eq_add_neg, Rat.neg_add, Rat.neg_neg],
      rat_abs_mul, rat_abs_neg, rat_abs_eq ln, ite_eq_left hln0]
    exact r_mr hlnM (rat_abs_nonneg _)
private theorem r_add_cancel2 (a b c d : Rat) : (a - b - c) + (b - a + d) = d - c := by
  simp only [Rat.sub_eq_add_neg]
  rw [show a + -b + -c + (b + -a + d) = d + -c + (a + -a) + (b + -b) by ac_rfl,
    Rat.add_neg_cancel, Rat.add_zero, Rat.add_neg_cancel, Rat.add_zero]

/-! ## 2. Tree-Bound & Stack-Potential Theorems (`<= std3`) -/

public section

theorem cardTreeBound_le_pow2 (u r : Nat) :
    cardTreeBound u r ≤ 2 ^ (u + 1) - 1 := by
  induction u generalizing r with
  | zero => simp [cardTreeBound]
  | succ u ih =>
    have hp : 1 ≤ 2 ^ (u + 1) := Nat.one_le_two_pow
    have hpow : 2 ^ (u + 1 + 1) = 2 ^ (u + 1) + 2 ^ (u + 1) := by
      rw [Nat.pow_succ, Nat.mul_two]
    cases r with
    | zero =>
      simp only [cardTreeBound]
      exact Nat.le_sub_of_add_le (by rw [hpow]; exact Nat.add_le_add hp hp)
    | succ r' =>
      simp only [cardTreeBound]
      have h1 : cardTreeBound u (r' + 1) + 1 ≤ 2 ^ (u + 1) :=
        Nat.add_le_of_le_sub hp (ih (r' + 1))
      have h2 : cardTreeBound u r' + 1 ≤ 2 ^ (u + 1) :=
        Nat.add_le_of_le_sub hp (ih r')
      refine Nat.le_sub_of_add_le ?_
      rw [hpow, show 1 + cardTreeBound u (r' + 1) + cardTreeBound u r' + 1 =
          (cardTreeBound u (r' + 1) + 1) + (cardTreeBound u r' + 1) by
          rw [Nat.add_comm 1 (cardTreeBound u (r' + 1)), Nat.add_assoc]]
      exact Nat.add_le_add h1 h2

theorem cardTreeBound_repush_leaf {u r : Nat} (hu : 1 ≤ u) (hr : 1 ≤ r) (r' : Nat) :
    1 + cardTreeBound 0 r' ≤ cardTreeBound u r := by
  cases u with
  | zero => exact absurd hu (by decide)
  | succ u' =>
    cases r with
    | zero => exact absurd hr (by decide)
    | succ r₁ =>
      simp only [cardTreeBound]
      exact Nat.le_trans (Nat.add_le_add_left (cardTreeBound_ge_one u' (r₁ + 1)) 1)
        (Nat.le_add_right _ _)

theorem nodeFixed1Count_le_of_screen {p : Nat} {a a' : Fin p → NodeState}
    (_hscr : ∀ j : Fin p, a j = .fixed0 → a' j = .fixed0)
    (hscr1 : ∀ j : Fin p, a j = .fixed1 → a' j = .fixed1) :
    nodeFixed1Count a ≤ nodeFixed1Count a' := by
  unfold nodeFixed1Count finCount
  have aux : ∀ (l : List (Fin p)) (acc1 acc2 : Nat), acc1 ≤ acc2 →
      l.foldl (fun acc j => if (a j == .fixed1) then acc + 1 else acc) acc1 ≤
      l.foldl (fun acc j => if (a' j == .fixed1) then acc + 1 else acc) acc2 := fun l => by
    induction l with
    | nil => intro _ _ h; exact h
    | cons x xs ih =>
      intro acc1 acc2 h
      simp only [List.foldl_cons]
      cases h1 : (a x == .fixed1)
      · cases h2 : (a' x == .fixed1) <;> simp only [Bool.false_eq_true, ↓reduceIte]
        · exact ih _ _ h
        · exact ih _ _ (Nat.le_succ_of_le h)
      · have hax : a x = .fixed1 := beq_iff_eq.mp h1
        have ha'x : (a' x == .fixed1) = true := beq_iff_eq.mpr (hscr1 x hax)
        simp only [ha'x, ↓reduceIte]; exact ih _ _ (Nat.add_le_add_right h 1)
  exact aux (List.finRange p) 0 0 (Nat.le_refl 0)

theorem cardNodePotential_pos {p : Nat} (K : Nat) (a : Fin p → NodeState) :
    1 ≤ cardNodePotential K a :=
  cardTreeBound_ge_one _ _

theorem cardNodePotential_le_of_screen {p : Nat} (K : Nat) {a a' : Fin p → NodeState}
    (h0 : ∀ j : Fin p, a j = .fixed0 → a' j = .fixed0)
    (h1 : ∀ j : Fin p, a j = .fixed1 → a' j = .fixed1) :
    cardNodePotential K a' ≤ cardNodePotential K a := by
  unfold cardNodePotential
  have hu : undecCount a' ≤ undecCount a :=
    undecCount_le_of_screen fun j hne => by
      cases ha : a j with
      | fixed0 => exact absurd (hne.symm.trans (h0 j ha)) (by decide)
      | fixed1 => exact absurd (hne.symm.trans (h1 j ha)) (by decide)
      | undec => rfl
  have hf : nodeFixed1Count a ≤ nodeFixed1Count a' := nodeFixed1Count_le_of_screen h0 h1
  exact Nat.le_trans (cardTreeBound_mono_left hu _)
    (cardTreeBound_mono_right _ (Nat.sub_le_sub_left hf K))

theorem cardNodePotential_branch_le {p : Nat} (K : Nat) {a : Fin p → NodeState} {j : Fin p}
    (hj : a j = .undec) (hk : nodeFixed1Count a < K) :
    1 + cardNodePotential K (setAssign a j .fixed0) +
        cardNodePotential K (setAssign a j .fixed1) ≤ cardNodePotential K a := by
  unfold cardNodePotential
  have huPos := undecCount_pos_of_undec hj
  have hu0 := undecCount_setAssign_nonundec (s := .fixed0) hj (by decide)
  have hu1 := undecCount_setAssign_nonundec (s := .fixed1) hj (by decide)
  have hf0 := nodeFixed1Count_setAssign_fixed0 a j (by rw [hj])
  have hf1 := nodeFixed1Count_setAssign_fixed1 a j (by rw [hj])
  rw [hf0, hf1]
  cases hu : undecCount a with
  | zero => rw [hu] at huPos; exact absurd huPos (by decide)
  | succ u' =>
    have hu0' : undecCount (setAssign a j .fixed0) = u' := Nat.add_right_cancel (hu0.trans hu)
    have hu1' : undecCount (setAssign a j .fixed1) = u' := Nat.add_right_cancel (hu1.trans hu)
    rw [hu0', hu1']
    cases hr : K - nodeFixed1Count a with
    | zero => exact absurd (Nat.sub_pos_of_lt hk) (by rw [hr]; decide)
    | succ r' =>
      have hr1 : K - (nodeFixed1Count a + 1) = r' := by
        rw [← Nat.sub_sub, hr, Nat.add_sub_cancel]
      rw [hr1]
      simp [cardTreeBound]

theorem cardStackPotential_pos_of_ne_nil {p : Nat} (K : Nat)
    {stk : List (Fin p → NodeState)} (hne : stk ≠ []) :
    1 ≤ cardStackPotential K stk := by
  cases stk with
  | nil => exact absurd rfl hne
  | cons a rest =>
    simp only [cardStackPotential]
    exact Nat.le_trans (cardNodePotential_pos K a) (Nat.le_add_right _ _)

theorem cardStackPotential_root (p K : Nat) :
    cardStackPotential K [fun _ : Fin p => NodeState.undec] = cardTreeBound p K := by
  simp [cardStackPotential, cardNodePotential, undecCount_all_undec,
    nodeFixed1Count_all_undec]

theorem cardStackPotential_prune_le {p : Nat} (K : Nat) (a : Fin p → NodeState)
    (rest : List (Fin p → NodeState)) :
    1 + cardStackPotential K rest ≤ cardStackPotential K (a :: rest) := by
  simp only [cardStackPotential]
  exact Nat.add_le_add_right (cardNodePotential_pos K a) _

theorem cardStackPotential_repush_leaf_le {p : Nat} (K : Nat) {a a' : Fin p → NodeState}
    (hu : 1 ≤ undecCount a) (hk : nodeFixed1Count a < K) (hu' : undecCount a' = 0)
    (rest : List (Fin p → NodeState)) :
    1 + cardStackPotential K (a' :: rest) ≤ cardStackPotential K (a :: rest) := by
  simp only [cardStackPotential, cardNodePotential, hu']
  have h := cardTreeBound_repush_leaf hu (Nat.sub_pos_of_lt hk) (K - nodeFixed1Count a')
  rw [← Nat.add_assoc]
  exact Nat.add_le_add_right h _

theorem cardStackPotential_screen_branch_le {p : Nat} (K : Nat) {a a' : Fin p → NodeState}
    {j : Fin p}
    (h0 : ∀ k : Fin p, a k = .fixed0 → a' k = .fixed0)
    (h1 : ∀ k : Fin p, a k = .fixed1 → a' k = .fixed1)
    (hj : a' j = .undec) (hk : nodeFixed1Count a' < K)
    (rest : List (Fin p → NodeState)) :
    1 + cardStackPotential K (setAssign a' j .fixed0 :: setAssign a' j .fixed1 :: rest) ≤
      cardStackPotential K (a :: rest) := by
  simp only [cardStackPotential]
  have hscr := cardNodePotential_le_of_screen K h0 h1
  have hbr := cardNodePotential_branch_le K hj hk
  rw [← Nat.add_assoc, ← Nat.add_assoc]
  exact Nat.add_le_add_right (Nat.le_trans hbr hscr) _

theorem l0Card_bnb_nodes_lt_budget_of_open {p K nodes maxNodes : Nat}
    {stk : List (Fin p → NodeState)}
    (hInv : nodes + cardStackPotential K stk ≤ cardTreeBound p K)
    (hOpen : stk ≠ []) (hBudget : cardTreeBound p K ≤ maxNodes) :
    nodes < maxNodes :=
  Nat.le_trans (Nat.add_le_add_left (cardStackPotential_pos_of_ne_nil K hOpen) nodes)
    (Nat.le_trans hInv hBudget)

theorem stackDepthInv_repush_leaf {p : Nat} {slot slot' : Nat → Fin p → NodeState} {sp : Nat}
    (hInv : StackDepthInv slot sp) (hSpLe : sp ≤ p)
    (hKeep : ∀ k : Nat, k < sp → slot' k = slot k)
    (hLeaf : undecCount (slot' sp) = 0) :
    StackDepthInv slot' (sp + 1) := by
  intro k hk
  by_cases hlt : k < sp
  · rw [hKeep k hlt]; exact hInv k hlt
  · have hkeq : k = sp := Nat.le_antisymm (Nat.le_of_lt_succ hk) (Nat.not_lt.mp hlt)
    subst hkeq
    rw [hLeaf, Nat.zero_add]
    exact hSpLe

/-! ## 3. Leaf Early-Stop (`max_delta < 1e-13`) Dual-Gap Bound & Exact-Card Nudge -/

private theorem bwen_coord_conj_quad_gap {n p : Nat} (B : BwenProblem n p) (j : Fin p)
    {ρMin : Rat} (hρPos : 0 < ρMin) (hρ : ρMin ≤ B.rho j)
    {t w' v : Rat} (_ht : B.lo j ≤ t ∧ t ≤ B.hi j)
    (hmax : ∀ z : Rat, B.lo j ≤ z → z ≤ B.hi j →
      w' * z - B.penCoord j z ≤ w' * t - B.penCoord j t - (B.rho j / 2) * ratSq (z - t)) :
    B.penCoord j t + B.conjCoord j v - v * t ≤ ratSq (v - w') / (2 * ρMin) := by
  obtain ⟨z, hz, hcz⟩ := B.conjCoord_attained j v
  rw [hcz]
  have h1 := hmax z hz.1 hz.2
  have h2 : B.penCoord j t + (v * z - B.penCoord j z) - v * t ≤
      (v - w') * (z - t) - (B.rho j / 2) * ratSq (z - t) := by
    have hadd := r_ar (c := B.penCoord j t - w' * t + (v - w') * (z - t)) h1
    have hl : (w' * z - B.penCoord j z) + (B.penCoord j t - w' * t + (v - w') * (z - t)) =
        B.penCoord j t + (v * z - B.penCoord j z) - v * t := by
      rw [r_sub_mul, r_mul_sub, r_mul_sub]
      simp only [Rat.sub_eq_add_neg, Rat.neg_add, Rat.neg_neg]
      rw [show w' * z + -B.penCoord j z +
            (B.penCoord j t + -(w' * t) + (v * z + -(v * t) + (-(w' * z) + w' * t))) =
            B.penCoord j t + (v * z + -B.penCoord j z) + -(v * t) +
            (w' * z + -(w' * z)) + (w' * t + -(w' * t)) by ac_rfl,
        Rat.add_neg_cancel, Rat.add_zero, Rat.add_neg_cancel, Rat.add_zero]
    have hr : (w' * t - B.penCoord j t - (B.rho j / 2) * ratSq (z - t)) +
          (B.penCoord j t - w' * t + (v - w') * (z - t)) =
        (v - w') * (z - t) - (B.rho j / 2) * ratSq (z - t) :=
      r_add_cancel2 _ _ _ _
    rwa [hl, hr] at hadd
  have h3 : (ρMin / 2) * ratSq (z - t) ≤ (B.rho j / 2) * ratSq (z - t) :=
    r_mr (rat_div_le_div_of_nonneg_right hρ (by decide)) (ratSq_nonneg _)
  exact r_tr h2 (r_tr (r_sub_le Rat.le_refl h3) (r_young_sub hρPos (v - w') (z - t)))

/-- **1D Early-Stop Coordinate Dual-Gap Bound (`<= std3`):**
If coordinate `j` is within `εc` of `B.coordTarget β_j j` and `|B.corr β j - w'_j| ≤ Δv`, then
the coordinate duality gap `penCoord j (β j) + conjCoord j (B.corr β j) - B.corr β j * β j` is
bounded by `Δv² / (2 * ρMin) + L_pen * εc`! -/
public theorem bwen_leaf_stop_coord_gap {n p : Nat} (B : BwenProblem n p)
    (R : BwenBoxRegime B) (hρPos : 0 < R.ρMin) (j : Fin p)
    {β β_j : RVec p} {εc Δv : Rat}
    (hβ : B.BoxFeas β) (_hεc : 0 ≤ εc)
    (hclose : (β j - B.coordTarget β_j j).abs ≤ εc)
    (hcorr : (B.corr β j - (B.corr β_j j + B.colSq j * (β_j j - B.coordTarget β_j j))).abs ≤ Δv)
    (hcorrBd : (B.corr β j).abs ≤ (n : Rat) * R.M_X * R.M_r) :
    let M_corr := (n : Rat) * R.M_X * R.M_r
    let L_pen := R.M_lam + R.M_ρ * R.M_β + M_corr
    B.penCoord j (β j) + B.conjCoord j (B.corr β j) - B.corr β j * β j ≤
      ratSq Δv / (2 * R.ρMin) + L_pen * εc := by
  let t := B.coordTarget β_j j
  let w' := B.corr β_j j + B.colSq j * (β_j j - t)
  have ht : B.lo j ≤ t ∧ t ≤ B.hi j := B.coordTarget_boxFeas β_j j
  have hmax : ∀ z : Rat, B.lo j ≤ z → z ≤ B.hi j →
      w' * z - B.penCoord j z ≤ w' * t - B.penCoord j t - (B.rho j / 2) * ratSq (z - t) := by
    intro z hlo hhi
    have hq := B.coord_quadratic_excess β_j j ⟨hlo, hhi⟩
    have hex : B.obj (setCoord β_j j z) - B.obj (setCoord β_j j t) =
        (B.colSq j / 2) * ratSq (z - t) - w' * (z - t) + (B.penCoord j z - B.penCoord j t) := by
      have h1 := B.obj_setCoord_sub β_j j z
      have h2 := B.obj_setCoord_sub β_j j t
      have hdiff : B.obj (setCoord β_j j z) - B.obj (setCoord β_j j t) =
          (B.obj (setCoord β_j j z) - B.obj β_j) - (B.obj (setCoord β_j j t) - B.obj β_j) := by
        simp only [Rat.sub_eq_add_neg, Rat.neg_add, Rat.neg_neg]
        rw [show B.obj (setCoord β_j j z) + -B.obj β_j +
              (-B.obj (setCoord β_j j t) + B.obj β_j) =
              B.obj (setCoord β_j j z) + -B.obj (setCoord β_j j t) +
              (B.obj β_j + -B.obj β_j) by ac_rfl,
          Rat.add_neg_cancel, Rat.add_zero]
      rw [hdiff, h1, h2]
      exact r_quad_diff_id _ _ _ _ _ _ _ _
    rw [hex] at hq
    unfold BwenProblem.curv at hq
    exact r_quad_rearrange hq
  have hgapT := bwen_coord_conj_quad_gap B j hρPos (R.hrhoLo j) (v := B.corr β j) ht hmax
  have hsq_le : ratSq (B.corr β j - w') ≤ ratSq Δv := by
    rw [← rat_abs_sq (B.corr β j - w')]
    have hnn := rat_abs_nonneg (B.corr β j - w')
    have hΔnn : 0 ≤ Δv := r_tr hnn hcorr
    exact rat_sq_le_sq_of_abs_le (by
      rw [rat_abs_eq (B.corr β j - w').abs, rat_abs_eq Δv, ite_eq_left hnn, ite_eq_left hΔnn]
      exact hcorr)
  have hqLe : ratSq (B.corr β j - w') / (2 * R.ρMin) ≤ ratSq Δv / (2 * R.ρMin) :=
    rat_div_le_div_of_nonneg_right hsq_le (rat_mul_pos (by decide) hρPos)
  have hbox_abs : ∀ z : Rat, B.lo j ≤ z → z ≤ B.hi j → z.abs ≤ R.M_β := fun z h1 h2 => by
    have ⟨hl, hh⟩ := R.hbox j
    exact r_abs_le (r_tr h2 (r_tr (rat_le_abs _) hh))
      (r_tr (Rat.neg_le_neg h1) (r_tr (rat_neg_le_abs _) hl))
  have hβBd : (β j).abs ≤ R.M_β := hbox_abs (β j) (hβ j).1 (hβ j).2
  have htBd : t.abs ≤ R.M_β := hbox_abs t ht.1 ht.2
  have hpenShift : (B.penCoord j (β j) - B.penCoord j t).abs ≤
      (R.M_lam + R.M_ρ * R.M_β) * (β j - t).abs := by
    unfold BwenProblem.penCoord
    have hsq1 : (ratSq (β j) - ratSq t).abs ≤ 2 * R.M_β * (β j - t).abs := by
      rw [r_sq_sub_sq, rat_abs_mul]
      have hsum : (β j + t).abs ≤ 2 * R.M_β :=
        r_tr (rat_abs_add_le (β j) t) (by rw [r_two_mul]; exact r_add_le hβBd htBd)
      exact r_mr hsum (rat_abs_nonneg _)
    have hl1 : (B.lamPos j * ratPosPart (β j) + B.lamNeg j * ratNegPart (β j) -
        (B.lamPos j * ratPosPart t + B.lamNeg j * ratNegPart t)).abs ≤
        R.M_lam * (β j - t).abs :=
      r_asym_l1_lip (R.hlamNN j).1 (R.hlamNN j).2 (R.hlam j).1 (R.hlam j).2
    have hrhoM : ((B.rho j / 2) * ratSq (β j) - (B.rho j / 2) * ratSq t).abs ≤
        R.M_ρ * R.M_β * (β j - t).abs := by
      have hr2nn : 0 ≤ B.rho j / 2 := rat_div_nonneg (B.hrho j) (by decide : (0 : Rat) < 2)
      rw [← r_mul_sub, rat_abs_mul, rat_abs_eq (B.rho j / 2), ite_eq_left hr2nn]
      have h1 := r_ml hsq1 hr2nn
      rw [show (B.rho j / 2) * (2 * R.M_β * (β j - t).abs) =
          (B.rho j / 2 * 2) * (R.M_β * (β j - t).abs) by ac_rfl, r_div_two_mul_two] at h1
      have h2 := r_mr (R.hrhoHi j) (r_mn R.hMβ (rat_abs_nonneg (β j - t)))
      rw [Rat.mul_assoc R.M_ρ]
      exact r_tr h1 h2
    rw [r_add_sub_add]
    exact r_tr (rat_abs_add_le _ _) (by rw [Rat.add_mul]; exact r_add_le hl1 hrhoM)
  have hlinShift : (B.corr β j * (β j - t)).abs ≤ (n : Rat) * R.M_X * R.M_r * (β j - t).abs := by
    rw [rat_abs_mul]; exact r_mr hcorrBd (rat_abs_nonneg _)
  have hMrNN : 0 ≤ R.M_r := by
    unfold BwenBoxRegime.M_r
    exact r_an R.hMy (r_mn (r_mn r_nn R.hMX) R.hMβ)
  have hLnn : 0 ≤ R.M_lam + R.M_ρ * R.M_β + (n : Rat) * R.M_X * R.M_r :=
    r_an (r_an R.hMlam (r_mn R.hMρ R.hMβ)) (r_mn (r_mn r_nn R.hMX) hMrNN)
  have hsh := r_ml hclose hLnn
  have hle1 := rat_le_abs (B.penCoord j (β j) - B.penCoord j t)
  have hle2 := rat_neg_le_abs (B.corr β j * (β j - t))
  have hdecomp : B.penCoord j (β j) + B.conjCoord j (B.corr β j) - B.corr β j * β j =
      (B.penCoord j t + B.conjCoord j (B.corr β j) - B.corr β j * t) +
        ((B.penCoord j (β j) - B.penCoord j t) + -(B.corr β j * (β j - t))) := by
    rw [r_mul_sub]
    simp only [Rat.sub_eq_add_neg, Rat.neg_add, Rat.neg_neg]
    rw [show B.penCoord j t + B.conjCoord j (B.corr β j) + -(B.corr β j * t) +
          (B.penCoord j (β j) + -B.penCoord j t + (-(B.corr β j * β j) + B.corr β j * t)) =
          B.penCoord j (β j) + B.conjCoord j (B.corr β j) + -(B.corr β j * β j) +
          (B.penCoord j t + -B.penCoord j t) + (B.corr β j * t + -(B.corr β j * t)) by ac_rfl,
      Rat.add_neg_cancel, Rat.add_zero, Rat.add_neg_cancel, Rat.add_zero]
  rw [hdecomp]
  have hshift : (B.penCoord j (β j) - B.penCoord j t) + -(B.corr β j * (β j - t)) ≤
      (R.M_lam + R.M_ρ * R.M_β + (n : Rat) * R.M_X * R.M_r) * εc := by
    have hcomb := r_add_le (r_tr hle1 hpenShift) (r_tr hle2 hlinShift)
    rw [← Rat.add_mul] at hcomb
    exact r_tr hcomb hsh
  exact r_add_le (r_tr hgapT hqLe) hshift

/-- **Exact-Card Leaf Nudge Objective Perturbation Bound (`<= std3`):**
Nudging any subset of zero coordinates `β j = 0` by `|Δβ j| ≤ tol / (4 * (p + 1) * L_j)`
(with `p * |Δβ j| ≤ 1` and `L_j ≥ |X_jᵀ r| + max(lp_j, ln_j) + ‖X_j‖₂² + ρ_j`) increases the
primal objective by at most `tol / 4`! -/
public theorem bwen_nudge_obj_increase_le {n p : Nat} (B : BwenProblem n p)
    {β β' : RVec p} {tol : Rat}
    (htol : 0 ≤ tol)
    (hZeroOrEq : ∀ j : Fin p, β' j = β j ∨ β j = 0)
    (hBound : ∀ j : Fin p, β' j ≠ β j →
      let L_j := (B.corr β j).abs + max (B.lamPos j) (B.lamNeg j) + B.colSq j + B.rho j
      (β' j).abs ≤ 1 ∧ (p : Rat) * (β' j).abs ≤ 1 ∧
      L_j * (β' j).abs ≤ tol / (4 * ((p + 1 : Nat) : Rat))) :
    B.obj β' - B.obj β ≤ tol / 4 := by
  let δ : RVec p := vecSub β' β
  have hres : ∀ i : Fin n, B.res β' i = B.res β i - B.matVec δ i := fun i => by
    unfold BwenProblem.res BwenProblem.matVec vecSub
    have hc : finSum (fun j => B.X i j * (β' j - β j)) =
        finSum (fun j => B.X i j * β' j) - finSum (fun j => B.X i j * β j) := by
      rw [← finSum_sub]; exact finSum_congr fun j => r_mul_sub _ _ _
    dsimp only [δ, vecSub]; rw [hc]; exact r_sub_sub_eq _ _ _
  have hfit : (1 / 2) * normSq (B.res β') - (1 / 2) * normSq (B.res β) =
      -finSum (fun j => B.corr β j * δ j) + (1 / 2) * normSq (B.matVec δ) := by
    have hns : normSq (B.res β') - normSq (B.res β) =
        -2 * dot (B.res β) (B.matVec δ) + normSq (B.matVec δ) := by
      unfold normSq dot
      rw [← finSum_sub, ← finSum_mul_left, ← finSum_add]
      exact finSum_congr fun i => by rw [hres i]; exact r_sq_sub_sub_sq _ _
    have hadj : dot (B.res β) (B.matVec δ) = finSum (fun j => B.corr β j * δ j) := by
      have hc : dot (B.res β) (B.matVec δ) = dot (B.matVec δ) (B.res β) := by
        unfold dot; exact finSum_congr fun _ => Rat.mul_comm _ _
      rw [hc, B.dot_matVec]
      exact finSum_congr fun j => by
        unfold BwenProblem.corr BwenProblem.xtVec; exact Rat.mul_comm _ _
    rw [hadj] at hns
    rw [← r_mul_sub, hns, Rat.mul_add, ← Rat.mul_assoc, Rat.mul_neg, r_half_mul_two,
      Rat.neg_mul, Rat.one_mul]
  have hmvSq : normSq (B.matVec δ) ≤ (p : Rat) * finSum (fun j => B.colSq j * ratSq (δ j)) := by
    have hrow : ∀ i : Fin n, ratSq (B.matVec δ i) ≤
        (p : Rat) * finSum (fun j => ratSq (B.X i j) * ratSq (δ j)) := fun i => by
      have hcs := cauchy_schwarz_sq (fun (_ : Fin p) => (1 : Rat)) (fun j => B.X i j * δ j)
      have h1 : dot (fun (_ : Fin p) => (1 : Rat)) (fun j => B.X i j * δ j) = B.matVec δ i := by
        unfold dot BwenProblem.matVec; exact finSum_congr fun j => Rat.one_mul _
      have h2 : normSq (fun (_ : Fin p) => (1 : Rat)) = (p : Rat) := by
        unfold normSq ratSq
        rw [finSum_congr (g := fun _ => (1 : Rat)) (fun _ => Rat.one_mul 1),
          finSum_const, Rat.mul_one]
      have h3 : normSq (fun j => B.X i j * δ j) =
          finSum (fun j => ratSq (B.X i j) * ratSq (δ j)) := by
        unfold normSq ratSq; exact finSum_congr fun j => by dsimp only; ac_rfl
      rw [h1, h2, h3] at hcs; exact hcs
    unfold normSq
    refine r_tr (finSum_le hrow) ?_
    rw [finSum_mul_left, finSum_swap]
    have heq : finSum (fun j => finSum (fun i => ratSq (B.X i j) * ratSq (δ j))) =
        finSum (fun j => B.colSq j * ratSq (δ j)) :=
      finSum_congr fun j => by
        unfold BwenProblem.colSq normSq BwenProblem.col
        rw [Rat.mul_comm, ← finSum_mul_left]
        exact finSum_congr fun i => Rat.mul_comm _ _
    rw [heq]
    exact Rat.le_refl
  have htot : B.obj β' - B.obj β ≤
      finSum (fun j => -B.corr β j * δ j + (1 / 2) * (p : Rat) * B.colSq j * ratSq (δ j) +
        (B.penCoord j (β' j) - B.penCoord j (β j))) := by
    unfold BwenProblem.obj
    have hsum : finSum (fun j => -B.corr β j * δ j +
          (1 / 2) * (p : Rat) * B.colSq j * ratSq (δ j) +
          (B.penCoord j (β' j) - B.penCoord j (β j))) =
        -finSum (fun j => B.corr β j * δ j) +
          (1 / 2) * ((p : Rat) * finSum (fun j => B.colSq j * ratSq (δ j))) +
          (finSum (fun j => B.penCoord j (β' j)) - finSum (fun j => B.penCoord j (β j))) := by
      rw [finSum_add, finSum_add, finSum_sub]
      have h1 : finSum (fun j => -B.corr β j * δ j) = -finSum (fun j => B.corr β j * δ j) := by
        have := finSum_mul_left (-1 : Rat) (fun j => B.corr β j * δ j)
        have hc : finSum (fun j => (-1 : Rat) * (B.corr β j * δ j)) =
            finSum (fun j => -B.corr β j * δ j) :=
          finSum_congr fun _ => by rw [Rat.neg_mul, Rat.one_mul, ← Rat.neg_mul]
        rw [hc, Rat.neg_mul, Rat.one_mul] at this
        exact this
      have h2 : finSum (fun j => (1 / 2) * (p : Rat) * B.colSq j * ratSq (δ j)) =
          (1 / 2) * ((p : Rat) * finSum (fun j => B.colSq j * ratSq (δ j))) := by
        have := finSum_mul_left ((1 / 2) * (p : Rat)) (fun j => B.colSq j * ratSq (δ j))
        have hc : finSum (fun j => (1 / 2) * (p : Rat) * (B.colSq j * ratSq (δ j))) =
            finSum (fun j => (1 / 2) * (p : Rat) * B.colSq j * ratSq (δ j)) :=
          finSum_congr fun _ => (Rat.mul_assoc _ _ _).symm
        rw [hc, Rat.mul_assoc] at this
        exact this
      rw [h1, h2]
    rw [hsum, r_add_sub_add, hfit]
    exact r_ar (r_al (r_ml hmvSq r_half_nonneg))
  have hterm : ∀ j : Fin p,
      -B.corr β j * δ j + (1 / 2) * (p : Rat) * B.colSq j * ratSq (δ j) +
        (B.penCoord j (β' j) - B.penCoord j (β j)) ≤ tol / (4 * ((p + 1 : Nat) : Rat)) := by
    intro j
    by_cases heq : β' j = β j
    · have hδ0 : δ j = 0 := by dsimp only [δ, vecSub]; rw [heq, Rat.sub_self]
      rw [heq, hδ0]; unfold ratSq
      simp only [Rat.mul_zero, Rat.add_zero, Rat.sub_self]
      exact rat_div_nonneg htol
        (rat_mul_pos (by decide : (0 : Rat) < 4) (Rat.natCast_pos.mpr (Nat.succ_pos p)))
    · have hβ0 : β j = 0 := (hZeroOrEq j).resolve_left heq
      have hδeq : δ j = β' j := by dsimp only [δ, vecSub]; rw [hβ0, r_sub_zero]
      obtain ⟨h1, hp1, hL⟩ := hBound j heq
      rw [hδeq]
      have hpen0 : B.penCoord j (β j) = 0 := by
        rw [hβ0]; unfold BwenProblem.penCoord ratSq
        rw [r_posPart_nn Rat.le_refl, r_negPart_nn Rat.le_refl]
        simp only [Rat.mul_zero, Rat.add_zero]
      rw [hpen0, r_sub_zero]
      have hpen1 : B.penCoord j (β' j) ≤
          max (B.lamPos j) (B.lamNeg j) * (β' j).abs + (B.rho j / 2) * (β' j).abs := by
        unfold BwenProblem.penCoord
        have hsqLe : ratSq (β' j) ≤ (β' j).abs := by
          rw [← rat_abs_sq]; unfold ratSq
          have h := r_ml h1 (rat_abs_nonneg (β' j))
          rwa [Rat.mul_one] at h
        have hr := r_ml hsqLe (rat_div_nonneg (B.hrho j) (by decide : (0 : Rat) < 2))
        have hlin : B.lamPos j * ratPosPart (β' j) + B.lamNeg j * ratNegPart (β' j) ≤
            max (B.lamPos j) (B.lamNeg j) * (β' j).abs := by
          by_cases hpos : 0 ≤ β' j
          · rw [r_posPart_nn hpos, r_negPart_nn hpos, Rat.mul_zero, Rat.add_zero,
              rat_abs_eq, ite_eq_left hpos]
            exact r_mr (r_le_max_left _ _) hpos
          · have hneg : β' j ≤ 0 := Rat.le_of_lt (r_lt_of_not_le hpos)
            rw [r_posPart_np hneg, r_negPart_np hneg, Rat.mul_zero, Rat.zero_add,
              rat_abs_eq, ite_eq_right hpos]
            exact r_mr (r_le_max_right _ _) (r_neg_nn hneg)
        exact r_add_le hlin hr
      have hcol : (1 / 2) * (p : Rat) * B.colSq j * ratSq (β' j) ≤
          B.colSq j * (β' j).abs := by
        have hcsq_nn : 0 ≤ B.colSq j := normSq_nonneg _
        have hsq : (p : Rat) * ratSq (β' j) ≤ (β' j).abs := by
          rw [← rat_abs_sq]; unfold ratSq; rw [← Rat.mul_assoc]
          have h := r_mr hp1 (rat_abs_nonneg (β' j))
          rwa [Rat.one_mul] at h
        have h1' := r_ml hsq hcsq_nn
        rw [show (1 / 2) * (p : Rat) * B.colSq j * ratSq (β' j) =
            (1 / 2) * (B.colSq j * ((p : Rat) * ratSq (β' j))) by ac_rfl]
        exact r_tr (r_mr r_half_le_one
            (r_mn hcsq_nn (r_mn r_nn (ratSq_nonneg _))))
          (by rw [Rat.one_mul]; exact h1')
      have hcorr : -B.corr β j * β' j ≤ (B.corr β j).abs * (β' j).abs := by
        have := rat_le_abs (-B.corr β j * β' j)
        rw [rat_abs_mul, rat_abs_neg] at this; exact this
      have hrhoHalf : (B.rho j / 2) * (β' j).abs ≤ B.rho j * (β' j).abs :=
        r_mr (r_half_le_self (B.hrho j)) (rat_abs_nonneg _)
      have hsum := r_add_le (r_add_le hcorr hcol) (r_tr hpen1 (r_al hrhoHalf))
      have hfact : (B.corr β j).abs * (β' j).abs + B.colSq j * (β' j).abs +
            (max (B.lamPos j) (B.lamNeg j) * (β' j).abs + B.rho j * (β' j).abs) =
          ((B.corr β j).abs + max (B.lamPos j) (B.lamNeg j) + B.colSq j + B.rho j) *
            (β' j).abs := by
        rw [Rat.add_mul, Rat.add_mul, Rat.add_mul]; ac_rfl
      rw [hfact] at hsum
      exact r_tr hsum hL
  have hsumLe := r_tr htot (finSum_le hterm)
  rw [finSum_const] at hsumLe
  have hp1Pos : (0 : Rat) < ((p + 1 : Nat) : Rat) := Rat.natCast_pos.mpr (Nat.succ_pos _)
  have hdenPos : (0 : Rat) < 4 * ((p + 1 : Nat) : Rat) := rat_mul_pos (by decide) hp1Pos
  have hfrac : (p : Rat) * (tol / (4 * ((p + 1 : Nat) : Rat))) ≤ tol / 4 := by
    have hleP : (p : Rat) ≤ ((p + 1 : Nat) : Rat) := Rat.natCast_le_natCast.mpr (Nat.le_succ p)
    have hmul := r_mr hleP (rat_div_nonneg htol hdenPos)
    have hcancel := r_mul_div_mul_cancel (by decide : (0 : Rat) < 4) hp1Pos tol
    rwa [hcancel] at hmul
  exact r_tr hsumLe hfrac

theorem l0CardLeafIterBound_hit {n p : Nat} {B : BwenProblem n p}
    (R : BwenBoxRegime B) (hρPos : 0 < R.ρMin) (hcMaxPos : 0 < R.c_max)
    {M_lam0 tol : Rat} {K : Nat}
    (hFloor : l0CardLeafFpFloor R M_lam0 < tol)
    (hK : l0CardLeafIterBound R M_lam0 tol ≤ K) :
    let base :=
      (1 + 4 * u64) *
        (l0LeafCcdDualFloor R + l0CardLeafStopGap R + l0LeafDualThetaErr R +
          l0CardPrimalFpErr R M_lam0 + l0CardDualFpErr R M_lam0) +
      4 * eta64
    let scale := (1 + 4 * u64) * (4 * (p : Rat) * R.c_max / R.ρMin)
    scale * (ratPow (bwenCycleFactorQ p R.ρMin R.L) K * l0LeafH0 R) + base ≤ tol / 2 := by
  intro base scale
  have h2base : 2 * base < tol := by
    unfold l0CardLeafFpFloor at hFloor
    exact r_le_lt (r_le_max_left _ _) hFloor
  have hpPos : (0 : Rat) < (p : Rat) :=
    Rat.natCast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one R.hDims.2.2.1)
  have h1uPos : (0 : Rat) < 1 + 4 * u64 :=
    r_lt_le (by decide : (0 : Rat) < 1)
      (r_le_add_r (Rat.le_of_lt (rat_mul_pos (by decide) u64_pos)))
  have hscalePos : 0 < scale :=
    rat_mul_pos h1uPos (rat_div_pos (rat_mul_pos (rat_mul_pos (by decide) hpPos) hcMaxPos) hρPos)
  let c := bwenCycleRatioC p R.ρMin R.L
  let q := bwenCycleFactorQ p R.ρMin R.L
  let margin := (tol / 2 - base) / scale
  have hMarginPos : 0 < margin :=
    rat_div_pos (r_sub_pos (r_lt_half_of_two_mul_lt h2base)) hscalePos
  have hH0nn := l0LeafH0_nonneg R
  have hcNN : 0 ≤ c := by
    dsimp only [c, bwenCycleRatioC]
    exact rat_div_nonneg
      (r_mn (r_mn (by decide : (0 : Rat) ≤ 4) r_nn) (ratSq_nonneg R.L))
      (rat_mul_pos hρPos hρPos)
  have h1cPos : 0 < 1 + c := r_lt_le (by decide : (0 : Rat) < 1) (r_le_add_r hcNN)
  have hq0 : 0 ≤ q := rat_div_nonneg hcNN h1cPos
  have hq1 : q < 1 :=
    r_lt_of_sub_pos (by
      dsimp only [q, bwenCycleFactorQ]
      rw [r_one_sub_div_add (r_ne_gt h1cPos)]
      exact rat_div_pos (by decide) h1cPos)
  have hpowLe : ratPow q K * l0LeafH0 R ≤ margin := by
    by_cases hH0le : l0LeafH0 R ≤ margin
    · have h1 := r_mr (ratPow_le_one hq0 (Rat.le_of_lt hq1) K) hH0nn
      rw [Rat.one_mul] at h1
      exact r_tr h1 hH0le
    · have hKge : max 1 (ratCeilNat (c * (l0LeafH0 R / margin))) ≤ K := by
        unfold l0CardLeafIterBound at hK
        have hnot1 : ¬(margin ≤ 0) := r_not_le hMarginPos
        have hnot2 : ¬(l0LeafH0 R ≤ margin) := hH0le
        change (if decide (margin ≤ 0) || decide (l0LeafH0 R ≤ margin) then 1
          else max 1 (ratCeilNat (c * (l0LeafH0 R / margin)))) ≤ K at hK
        simp only [decide_eq_false hnot1, decide_eq_false hnot2, Bool.false_or,
          Bool.false_eq_true, ↓reduceIte] at hK
        exact hK
      by_cases hc0 : c = 0
      · have hq0' : q = 0 := by
          change c / (1 + c) = 0
          rw [hc0, Rat.div_def, Rat.zero_mul]
        cases K with
        | zero => exact absurd (Nat.le_trans (Nat.le_max_left _ _) hKge) (by decide)
        | succ K' =>
          rw [hq0', ratPow_succ, Rat.zero_mul, Rat.zero_mul]
          exact Rat.le_of_lt hMarginPos
      · have hcPos : 0 < c := r_lt_of_not_le fun hle => hc0 (Rat.le_antisymm hle hcNN)
        have hqPos : 0 < q := rat_div_pos hcPos h1cPos
        have hBern := ratPow_le_inv_bernoulli hqPos hq1 K
        have h1q_q : (1 - q) / q = 1 / c := by
          dsimp only [q, bwenCycleFactorQ]
          rw [r_one_sub_div_add (r_ne_gt h1cPos)]
          exact r_div_div_eq hcPos h1cPos
        rw [h1q_q] at hBern
        have hKrat : c * (l0LeafH0 R / margin) ≤ (K : Rat) :=
          r_tr (rat_le_ratCeilNat _)
            (Rat.natCast_le_natCast.mpr (Nat.le_trans (Nat.le_max_right _ _) hKge))
        have hdenGe : l0LeafH0 R / margin ≤ 1 + (K : Rat) * (1 / c) := by
          have h1 := rat_div_le_div_of_nonneg_right hKrat hcPos
          have heq1 : c * (l0LeafH0 R / margin) / c = l0LeafH0 R / margin := by
            rw [Rat.mul_comm, Rat.mul_div_cancel (r_ne_gt hcPos)]
          have heq2 : (K : Rat) / c = (K : Rat) * (1 / c) := by
            rw [Rat.div_def, Rat.div_def, Rat.one_mul]
          rw [heq1, heq2] at h1
          exact r_tr h1 (r_le_add_l (by decide : (0 : Rat) ≤ 1))
        have hH0pos : 0 < l0LeafH0 R := r_lt_le hMarginPos (Rat.le_of_lt (r_lt_of_not_le hH0le))
        have hinv := rat_one_div_le_one_div (rat_div_pos hH0pos hMarginPos) hdenGe
        rw [r_one_div_div hH0pos hMarginPos] at hinv
        have hqLe : ratPow q K ≤ margin / l0LeafH0 R := r_tr hBern hinv
        have hmul := r_mr hqLe hH0nn
        rwa [r_div_mul_cancel (r_ne_gt hH0pos)] at hmul
  have hmul := r_ml hpowLe (Rat.le_of_lt hscalePos)
  have hcancel : scale * margin = tol / 2 - base := r_mul_div_cancel (r_ne_gt hscalePos) _
  rw [hcancel] at hmul
  have hfinal := r_ar (c := base) hmul
  rwa [r_sub_add_cancel] at hfinal

end

end LeanQbe.T.Examples.NumOpt.Spec
