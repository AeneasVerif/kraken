/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.NumOpt.Spec.L0.L0Completeness
public import LeanQbe.T.Examples.NumOpt.Spec.L0.L0CardDuality
public import LeanQbe.T.Examples.NumOpt.Spec.Convex.DualGapTermination
import Init.Grind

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

/-! ## 2. Tree-Bound & Stack-Potential Theorems (`<= std3`) -/

public section

theorem cardTreeBound_le_pow2 (u r : Nat) :
    cardTreeBound u r ≤ 2 ^ (u + 1) - 1 := by
  induction u generalizing r with
  | zero => simp [cardTreeBound]
  | succ u ih =>
    cases r with
    | zero =>
      simp only [cardTreeBound]
      have : 2 ^ (u + 1) ≥ 1 := Nat.one_le_two_pow
      rw [Nat.pow_succ]; omega
    | succ r' =>
      simp only [cardTreeBound]
      have h1 := ih (r' + 1)
      have h2 := ih r'
      have hp : 1 ≤ 2 ^ (u + 1) := Nat.one_le_two_pow
      have hpow : 2 ^ (u + 1 + 1) = 2 ^ (u + 1) + 2 ^ (u + 1) := by
        rw [Nat.pow_succ]; omega
      omega

theorem cardTreeBound_repush_leaf {u r : Nat} (hu : 1 ≤ u) (hr : 1 ≤ r) (r' : Nat) :
    1 + cardTreeBound 0 r' ≤ cardTreeBound u r := by
  cases u with
  | zero => omega
  | succ u' =>
    cases r with
    | zero => omega
    | succ r₁ =>
      simp only [cardTreeBound]
      have h1 := cardTreeBound_ge_one u' (r₁ + 1)
      have h2 := cardTreeBound_ge_one u' r₁
      omega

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
      · cases h2 : (a' x == .fixed1) <;> simp only [Bool.false_eq_true, ↓reduceIte] <;>
          exact ih _ _ (by omega)
      · have hax : a x = .fixed1 := beq_iff_eq.mp h1
        have ha'x : (a' x == .fixed1) = true := beq_iff_eq.mpr (hscr1 x hax)
        simp only [ha'x, ↓reduceIte]; exact ih _ _ (by omega)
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
  exact Nat.le_trans (cardTreeBound_mono_left hu _) (cardTreeBound_mono_right _ (by omega))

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
  | zero => omega
  | succ u' =>
    have hu0' : undecCount (setAssign a j .fixed0) = u' := by omega
    have hu1' : undecCount (setAssign a j .fixed1) = u' := by omega
    rw [hu0', hu1']
    cases hr : K - nodeFixed1Count a with
    | zero => omega
    | succ r' =>
      have hr1 : K - (nodeFixed1Count a + 1) = r' := by omega
      rw [hr1]
      simp [cardTreeBound]

theorem cardStackPotential_pos_of_ne_nil {p : Nat} (K : Nat)
    {stk : List (Fin p → NodeState)} (hne : stk ≠ []) :
    1 ≤ cardStackPotential K stk := by
  cases stk with
  | nil => exact absurd rfl hne
  | cons a rest =>
    simp only [cardStackPotential]
    have := cardNodePotential_pos K a
    omega

theorem cardStackPotential_root (p K : Nat) :
    cardStackPotential K [fun _ : Fin p => NodeState.undec] = cardTreeBound p K := by
  simp [cardStackPotential, cardNodePotential, undecCount_all_undec,
    nodeFixed1Count_all_undec]

theorem cardStackPotential_prune_le {p : Nat} (K : Nat) (a : Fin p → NodeState)
    (rest : List (Fin p → NodeState)) :
    1 + cardStackPotential K rest ≤ cardStackPotential K (a :: rest) := by
  simp only [cardStackPotential]
  have := cardNodePotential_pos K a
  omega

theorem cardStackPotential_repush_leaf_le {p : Nat} (K : Nat) {a a' : Fin p → NodeState}
    (hu : 1 ≤ undecCount a) (hk : nodeFixed1Count a < K) (hu' : undecCount a' = 0)
    (rest : List (Fin p → NodeState)) :
    1 + cardStackPotential K (a' :: rest) ≤ cardStackPotential K (a :: rest) := by
  simp only [cardStackPotential, cardNodePotential, hu']
  have h := cardTreeBound_repush_leaf hu (by omega : 1 ≤ K - nodeFixed1Count a)
    (K - nodeFixed1Count a')
  omega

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
  omega

theorem l0Card_bnb_nodes_lt_budget_of_open {p K nodes maxNodes : Nat}
    {stk : List (Fin p → NodeState)}
    (hInv : nodes + cardStackPotential K stk ≤ cardTreeBound p K)
    (hOpen : stk ≠ []) (hBudget : cardTreeBound p K ≤ maxNodes) :
    nodes < maxNodes := by
  have hpos := cardStackPotential_pos_of_ne_nil K hOpen
  omega

theorem stackDepthInv_repush_leaf {p : Nat} {slot slot' : Nat → Fin p → NodeState} {sp : Nat}
    (hInv : StackDepthInv slot sp) (hSpLe : sp ≤ p)
    (hKeep : ∀ k : Nat, k < sp → slot' k = slot k)
    (hLeaf : undecCount (slot' sp) = 0) :
    StackDepthInv slot' (sp + 1) := by
  intro k hk
  by_cases hlt : k < sp
  · rw [hKeep k hlt]; exact hInv k hlt
  · have hkeq : k = sp := by omega
    subst hkeq; rw [hLeaf]; omega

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
  have h2 : (v * z - B.penCoord j z) - (v * t - B.penCoord j t) ≤
      (v - w') * (z - t) - (B.rho j / 2) * ratSq (z - t) := by grind
  have h3 : (ρMin / 2) * ratSq (z - t) ≤ (B.rho j / 2) * ratSq (z - t) :=
    Rat.mul_le_mul_of_nonneg_right (rat_div_le_div_of_nonneg_right hρ (by decide)) (ratSq_nonneg _)
  have hcsq : (v - w') * (z - t) - (ρMin / 2) * ratSq (z - t) ≤ ratSq (v - w') / (2 * ρMin) := by
    have hsq : 0 ≤ ratSq ((v - w') - ρMin * (z - t)) := ratSq_nonneg _
    have hdiv := rat_div_nonneg hsq (by grind : (0 : Rat) < 2 * ρMin)
    have hne : 2 * ρMin ≠ 0 := by grind
    have hid : ratSq ((v - w') - ρMin * (z - t)) / (2 * ρMin) =
        ratSq (v - w') / (2 * ρMin) - ((v - w') * (z - t) - (ρMin / 2) * ratSq (z - t)) := by
      unfold ratSq; grind
    grind
  grind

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
      have hsq : ratSq (z - β_j j) - ratSq (t - β_j j) =
          ratSq (z - t) + 2 * (t - β_j j) * (z - t) := by unfold ratSq; grind
      dsimp only [w']; grind
    rw [hex] at hq; unfold BwenProblem.curv at hq; grind
  have hgapT := bwen_coord_conj_quad_gap B j hρPos (R.hrhoLo j) (v := B.corr β j) ht hmax
  have hsq_le : ratSq (B.corr β j - w') ≤ ratSq Δv := by
    rw [← rat_abs_sq (B.corr β j - w')]
    have hnn := rat_abs_nonneg (B.corr β j - w')
    have hΔnn : 0 ≤ Δv := Rat.le_trans hnn hcorr
    exact rat_sq_le_sq_of_abs_le (by
      rw [rat_abs_eq (B.corr β j - w').abs, rat_abs_eq Δv, ite_eq_left hnn, ite_eq_left hΔnn]
      exact hcorr)
  have hqLe : ratSq (B.corr β j - w') / (2 * R.ρMin) ≤ ratSq Δv / (2 * R.ρMin) :=
    rat_div_le_div_of_nonneg_right hsq_le (by grind)
  have hbox_abs : ∀ z : Rat, B.lo j ≤ z → z ≤ B.hi j → z.abs ≤ R.M_β := fun z h1 h2 => by
    have ⟨hl, hh⟩ := R.hbox j
    have := rat_le_abs (B.hi j); have := rat_neg_le_abs (B.lo j)
    rw [rat_abs_eq z]; split <;> grind
  have hβBd : (β j).abs ≤ R.M_β := hbox_abs (β j) (hβ j).1 (hβ j).2
  have htBd : t.abs ≤ R.M_β := hbox_abs t ht.1 ht.2
  have hpenShift : (B.penCoord j (β j) - B.penCoord j t).abs ≤
      (R.M_lam + R.M_ρ * R.M_β) * (β j - t).abs := by
    unfold BwenProblem.penCoord
    have hsq1 : (ratSq (β j) - ratSq t).abs ≤ 2 * R.M_β * (β j - t).abs := by
      have heq : ratSq (β j) - ratSq t = (β j + t) * (β j - t) := by unfold ratSq; grind
      rw [heq, rat_abs_mul]
      have hsum : (β j + t).abs ≤ 2 * R.M_β := by
        have := rat_abs_add_le (β j) t; grind
      exact Rat.mul_le_mul_of_nonneg_right hsum (rat_abs_nonneg _)
    have hl1 : (B.lamPos j * ratPosPart (β j) + B.lamNeg j * ratNegPart (β j) -
        (B.lamPos j * ratPosPart t + B.lamNeg j * ratNegPart t)).abs ≤
        R.M_lam * (β j - t).abs := by
      have hlpNN := (R.hlamNN j).1; have hlnNN := (R.hlamNN j).2
      have hlpB := (R.hlam j).1; have hlnB := (R.hlam j).2
      have h1m := Rat.mul_le_mul_of_nonneg_right hlpB (rat_abs_nonneg (β j - t))
      have h2m := Rat.mul_le_mul_of_nonneg_right hlnB (rat_abs_nonneg (β j - t))
      unfold ratPosPart ratNegPart
      by_cases hb : 0 ≤ β j <;> by_cases ht' : 0 ≤ t
      · have hbn : (if β j ≤ 0 then -β j else 0) = 0 := by split <;> grind
        have htn : (if t ≤ 0 then -t else 0) = 0 := by split <;> grind
        simp only [hb, ht', ↓reduceIte, hbn, htn]
        have heq : B.lamPos j * β j + B.lamNeg j * 0 - (B.lamPos j * t + B.lamNeg j * 0) =
            B.lamPos j * (β j - t) := by grind
        rw [heq, rat_abs_mul, rat_abs_eq (B.lamPos j), ite_eq_left hlpNN]; exact h1m
      · have hbn : (if β j ≤ 0 then -β j else 0) = 0 := by split <;> grind
        have htn : t ≤ 0 := by grind
        simp only [hb, ht', ↓reduceIte, hbn, htn]
        have hdiff_nn : 0 ≤ β j - t := by grind
        have ha_nn : 0 ≤ B.lamPos j * β j := Rat.mul_nonneg hlpNN hb
        have hb_nn : 0 ≤ B.lamNeg j * (-t) := Rat.mul_nonneg hlnNN (by grind)
        have heq : B.lamPos j * β j + B.lamNeg j * 0 - (B.lamPos j * 0 + B.lamNeg j * -t) =
            B.lamPos j * β j - B.lamNeg j * (-t) := by grind
        rw [heq, rat_abs_eq (B.lamPos j * β j - B.lamNeg j * (-t)),
          rat_abs_eq (β j - t), ite_eq_left hdiff_nn]
        have ha := Rat.mul_le_mul_of_nonneg_right hlpB hb
        have hb' := Rat.mul_le_mul_of_nonneg_right hlnB (by grind : 0 ≤ -t)
        split <;> grind
      · have hbn : β j ≤ 0 := by grind
        have htn : (if t ≤ 0 then -t else 0) = 0 := by split <;> grind
        simp only [hb, ht', ↓reduceIte, hbn, htn]
        have ha_nn : 0 ≤ B.lamPos j * t := Rat.mul_nonneg hlpNN ht'
        have hb_nn : 0 ≤ B.lamNeg j * (-β j) := Rat.mul_nonneg hlnNN (by grind)
        have heq : B.lamPos j * 0 + B.lamNeg j * -β j - (B.lamPos j * t + B.lamNeg j * 0) =
            B.lamNeg j * (-β j) - B.lamPos j * t := by grind
        rw [heq, rat_abs_eq (B.lamNeg j * (-β j) - B.lamPos j * t),
          rat_abs_eq (β j - t), ite_eq_right (by grind : ¬(0 ≤ β j - t))]
        have ha := Rat.mul_le_mul_of_nonneg_right hlpB ht'
        have hb' := Rat.mul_le_mul_of_nonneg_right hlnB (by grind : 0 ≤ -β j)
        split <;> grind
      · have hbn : β j ≤ 0 := by grind
        have htn : t ≤ 0 := by grind
        simp only [hb, ht', ↓reduceIte, hbn, htn]
        have heq : B.lamPos j * 0 + B.lamNeg j * -β j - (B.lamPos j * 0 + B.lamNeg j * -t) =
            B.lamNeg j * (-(β j - t)) := by grind
        rw [heq, rat_abs_mul, rat_abs_neg, rat_abs_eq (B.lamNeg j), ite_eq_left hlnNN]; exact h2m
    have hrhoM : ((B.rho j / 2) * ratSq (β j) - (B.rho j / 2) * ratSq t).abs ≤
        R.M_ρ * R.M_β * (β j - t).abs := by
      have heq : (B.rho j / 2) * ratSq (β j) - (B.rho j / 2) * ratSq t =
          (B.rho j / 2) * (ratSq (β j) - ratSq t) := by grind
      have hr2nn : 0 ≤ B.rho j / 2 := rat_div_nonneg (B.hrho j) (by decide : (0 : Rat) < 2)
      rw [heq, rat_abs_mul, rat_abs_eq (B.rho j / 2), ite_eq_left hr2nn]
      have h1 := Rat.mul_le_mul_of_nonneg_left hsq1 hr2nn
      have h2 := Rat.mul_le_mul_of_nonneg_right (R.hrhoHi j)
        (Rat.mul_nonneg R.hMβ (rat_abs_nonneg (β j - t)))
      grind
    have htri := rat_abs_add_le
      (B.lamPos j * ratPosPart (β j) + B.lamNeg j * ratNegPart (β j) -
        (B.lamPos j * ratPosPart t + B.lamNeg j * ratNegPart t))
      ((B.rho j / 2) * ratSq (β j) - (B.rho j / 2) * ratSq t)
    grind
  have hlinShift : (B.corr β j * (β j - t)).abs ≤ (n : Rat) * R.M_X * R.M_r * (β j - t).abs := by
    rw [rat_abs_mul]; exact Rat.mul_le_mul_of_nonneg_right hcorrBd (rat_abs_nonneg _)
  have hMrNN : 0 ≤ R.M_r := by
    unfold BwenBoxRegime.M_r
    have := Rat.mul_nonneg (Rat.mul_nonneg (Rat.natCast_nonneg (a := p)) R.hMX) R.hMβ
    have := R.hMy; grind
  have hLnn : 0 ≤ R.M_lam + R.M_ρ * R.M_β + (n : Rat) * R.M_X * R.M_r := by
    have := Rat.mul_nonneg R.hMρ R.hMβ
    have := Rat.mul_nonneg (Rat.mul_nonneg (Rat.natCast_nonneg (a := n)) R.hMX) hMrNN
    have := R.hMlam; grind
  have hsh := Rat.mul_le_mul_of_nonneg_left hclose hLnn
  have hle1 := rat_le_abs (B.penCoord j (β j) - B.penCoord j t)
  have hle2 := rat_neg_le_abs (B.corr β j * (β j - t))
  grind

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
      rw [← finSum_sub]; exact finSum_congr fun j => by grind
    dsimp only [δ, vecSub]; rw [hc]; grind
  have hfit : (1 / 2) * normSq (B.res β') - (1 / 2) * normSq (B.res β) =
      -finSum (fun j => B.corr β j * δ j) + (1 / 2) * normSq (B.matVec δ) := by
    have hns : normSq (B.res β') - normSq (B.res β) =
        -2 * dot (B.res β) (B.matVec δ) + normSq (B.matVec δ) := by
      unfold normSq dot
      rw [← finSum_sub, ← finSum_mul_left, ← finSum_add]
      exact finSum_congr fun i => by rw [hres i]; unfold ratSq; grind
    have hadj : dot (B.res β) (B.matVec δ) = finSum (fun j => B.corr β j * δ j) := by
      have hc : dot (B.res β) (B.matVec δ) = dot (B.matVec δ) (B.res β) := by
        unfold dot; exact finSum_congr fun _ => by grind
      rw [hc, B.dot_matVec]
      exact finSum_congr fun j => by unfold BwenProblem.corr BwenProblem.xtVec; grind
    rw [hadj] at hns; grind
  have hmvSq : normSq (B.matVec δ) ≤ (p : Rat) * finSum (fun j => B.colSq j * ratSq (δ j)) := by
    have hrow : ∀ i : Fin n, ratSq (B.matVec δ i) ≤
        (p : Rat) * finSum (fun j => ratSq (B.X i j) * ratSq (δ j)) := fun i => by
      have hcs := cauchy_schwarz_sq (fun (_ : Fin p) => (1 : Rat)) (fun j => B.X i j * δ j)
      have h1 : dot (fun (_ : Fin p) => (1 : Rat)) (fun j => B.X i j * δ j) = B.matVec δ i := by
        unfold dot BwenProblem.matVec; exact finSum_congr fun j => by grind
      have h2 : normSq (fun (_ : Fin p) => (1 : Rat)) = (p : Rat) := by
        unfold normSq ratSq; rw [finSum_congr (g := fun _ => (1 : Rat)) (fun _ => by grind),
          finSum_const]; grind
      have h3 : normSq (fun j => B.X i j * δ j) =
          finSum (fun j => ratSq (B.X i j) * ratSq (δ j)) := by
        unfold normSq ratSq; exact finSum_congr fun j => by grind
      rw [h1, h2, h3] at hcs; exact hcs
    unfold normSq
    refine Rat.le_trans (finSum_le hrow) ?_
    rw [finSum_mul_left, finSum_swap]
    have heq : finSum (fun j => finSum (fun i => ratSq (B.X i j) * ratSq (δ j))) =
        finSum (fun j => B.colSq j * ratSq (δ j)) :=
      finSum_congr fun j => by
        unfold BwenProblem.colSq normSq BwenProblem.col
        rw [Rat.mul_comm, ← finSum_mul_left]
        exact finSum_congr fun i => by grind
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
            finSum (fun j => -B.corr β j * δ j) := finSum_congr fun _ => by grind
        rw [hc] at this; grind
      have h2 : finSum (fun j => (1 / 2) * (p : Rat) * B.colSq j * ratSq (δ j)) =
          (1 / 2) * ((p : Rat) * finSum (fun j => B.colSq j * ratSq (δ j))) := by
        have := finSum_mul_left ((1 / 2) * (p : Rat)) (fun j => B.colSq j * ratSq (δ j))
        have hc : finSum (fun j => (1 / 2) * (p : Rat) * (B.colSq j * ratSq (δ j))) =
            finSum (fun j => (1 / 2) * (p : Rat) * B.colSq j * ratSq (δ j)) :=
          finSum_congr fun _ => by grind
        rw [hc] at this; grind
      rw [h1, h2]
    rw [hsum]; grind
  have hterm : ∀ j : Fin p,
      -B.corr β j * δ j + (1 / 2) * (p : Rat) * B.colSq j * ratSq (δ j) +
        (B.penCoord j (β' j) - B.penCoord j (β j)) ≤ tol / (4 * ((p + 1 : Nat) : Rat)) := by
    intro j
    by_cases heq : β' j = β j
    · have hδ0 : δ j = 0 := by dsimp only [δ, vecSub]; rw [heq]; grind
      rw [heq, hδ0]; unfold ratSq
      have hp1pos : (0 : Rat) < ((p + 1 : Nat) : Rat) :=
        Rat.natCast_pos.mpr (Nat.succ_pos p)
      have hnn : 0 ≤ tol / (4 * ((p + 1 : Nat) : Rat)) :=
        rat_div_nonneg htol (by grind)
      grind
    · have hβ0 : β j = 0 := (hZeroOrEq j).resolve_left heq
      have hδeq : δ j = β' j := by dsimp only [δ, vecSub]; rw [hβ0]; grind
      obtain ⟨h1, hp1, hL⟩ := hBound j heq
      rw [hδeq]
      have hpen0 : B.penCoord j (β j) = 0 := by
        rw [hβ0]; unfold BwenProblem.penCoord ratPosPart ratNegPart ratSq; simp; grind
      rw [hpen0]
      have hpen1 : B.penCoord j (β' j) ≤
          max (B.lamPos j) (B.lamNeg j) * (β' j).abs + (B.rho j / 2) * (β' j).abs := by
        unfold BwenProblem.penCoord ratPosPart ratNegPart
        have hsqLe : ratSq (β' j) ≤ (β' j).abs := by
          rw [← rat_abs_sq]; unfold ratSq
          have := Rat.mul_le_mul_of_nonneg_left h1 (rat_abs_nonneg (β' j)); grind
        have hr := Rat.mul_le_mul_of_nonneg_left hsqLe
          (rat_div_nonneg (B.hrho j) (by decide : (0 : Rat) < 2))
        by_cases hpos : 0 ≤ β' j
        · have habs : (β' j).abs = β' j := by rw [rat_abs_eq]; simp [hpos]
          have hleM : B.lamPos j ≤ max (B.lamPos j) (B.lamNeg j) := by
            change B.lamPos j ≤ if B.lamPos j ≤ B.lamNeg j then B.lamNeg j else B.lamPos j
            split <;> grind
          have hm := Rat.mul_le_mul_of_nonneg_right hleM hpos
          by_cases hz : β' j ≤ 0
          · have h0 : β' j = 0 := by grind
            rw [h0, show (0 : Rat).abs = 0 by decide]; unfold ratSq; simp; grind
          · simp only [hpos, hz, ↓reduceIte]; rw [habs] at hr ⊢; grind
        · have hneg : β' j ≤ 0 := by grind
          have habs : (β' j).abs = -β' j := by rw [rat_abs_eq]; simp [hpos]
          have hleM : B.lamNeg j ≤ max (B.lamPos j) (B.lamNeg j) := by
            change B.lamNeg j ≤ if B.lamPos j ≤ B.lamNeg j then B.lamNeg j else B.lamPos j
            split <;> grind
          have hm := Rat.mul_le_mul_of_nonneg_right hleM (by grind : 0 ≤ -β' j)
          simp only [hpos, hneg, ↓reduceIte]; rw [habs] at hr ⊢; grind
      have hcol : (1 / 2) * (p : Rat) * B.colSq j * ratSq (β' j) ≤
          B.colSq j * (β' j).abs := by
        have hcsq_nn : 0 ≤ B.colSq j := normSq_nonneg _
        have hsq : (p : Rat) * ratSq (β' j) ≤ (β' j).abs := by
          rw [← rat_abs_sq]; unfold ratSq
          have := Rat.mul_le_mul_of_nonneg_right hp1 (rat_abs_nonneg (β' j)); grind
        have h1' := Rat.mul_le_mul_of_nonneg_left hsq hcsq_nn
        have h2' := Rat.mul_nonneg hcsq_nn (rat_abs_nonneg (β' j))
        grind
      have hcorr : -B.corr β j * β' j ≤ (B.corr β j).abs * (β' j).abs := by
        have := rat_le_abs (-B.corr β j * β' j)
        rw [rat_abs_mul, rat_abs_neg] at this; exact this
      have hrho_nn : 0 ≤ B.rho j * (β' j).abs := Rat.mul_nonneg (B.hrho j) (rat_abs_nonneg _)
      grind
  have hsumLe := Rat.le_trans htot (finSum_le hterm)
  rw [finSum_const] at hsumLe
  have hdenPos : (0 : Rat) < 4 * ((p + 1 : Nat) : Rat) := by
    have : (0 : Rat) < ((p + 1 : Nat) : Rat) := Rat.natCast_pos.mpr (Nat.succ_pos _); grind
  have hfrac : (p : Rat) * (tol / (4 * ((p + 1 : Nat) : Rat))) ≤ tol / 4 := by
    have hleP : (p : Rat) ≤ ((p + 1 : Nat) : Rat) := by
      rw [Rat.natCast_add]; grind
    have hmul := Rat.mul_le_mul_of_nonneg_right hleP (rat_div_nonneg htol hdenPos)
    have hne : ((p + 1 : Nat) : Rat) ≠ 0 := by
      have : (0 : Rat) < ((p + 1 : Nat) : Rat) := Rat.natCast_pos.mpr (Nat.succ_pos _); grind
    have hcancel : ((p + 1 : Nat) : Rat) * (tol / (4 * ((p + 1 : Nat) : Rat))) = tol / 4 := by
      grind
    grind
  grind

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
    have : 2 * base ≤ max (2 * base) (l0CardNudgeMinTol R) := by
      change 2 * base ≤ if 2 * base ≤ l0CardNudgeMinTol R then l0CardNudgeMinTol R else 2 * base
      split <;> grind
    grind
  have hpPos : (0 : Rat) < (p : Rat) := Rat.natCast_pos.mpr (by have := R.hDims; omega)
  have h1uPos : (0 : Rat) < 1 + 4 * u64 := by have := u64_pos; grind
  have hscalePos : 0 < scale :=
    rat_mul_pos h1uPos (rat_div_pos (rat_mul_pos (rat_mul_pos (by decide) hpPos) hcMaxPos) hρPos)
  let c := bwenCycleRatioC p R.ρMin R.L
  let q := bwenCycleFactorQ p R.ρMin R.L
  let margin := (tol / 2 - base) / scale
  have hMarginPos : 0 < margin := rat_div_pos (by grind) hscalePos
  have hH0nn := l0LeafH0_nonneg R
  have hcNN : 0 ≤ c := by
    dsimp only [c, bwenCycleRatioC]
    exact rat_div_nonneg
      (Rat.mul_nonneg (by have := Rat.natCast_nonneg (a := p); grind) (ratSq_nonneg R.L))
      (rat_mul_pos hρPos hρPos)
  have h1cPos : 0 < 1 + c := by grind
  have hq0 : 0 ≤ q := rat_div_nonneg hcNN h1cPos
  have hq1 : q < 1 := by
    dsimp only [q, bwenCycleFactorQ]
    have hdiv := rat_div_le_div_of_nonneg_right (show c ≤ 1 + c by grind) h1cPos
    have hne : c / (1 + c) ≠ 1 := fun h => by
      have := congrArg (· * (1 + c)) h; grind
    have h1 : (1 + c) / (1 + c) = 1 := by grind
    rw [h1] at hdiv; grind
  have hpowLe : ratPow q K * l0LeafH0 R ≤ margin := by
    by_cases hH0le : l0LeafH0 R ≤ margin
    · have h1 := Rat.mul_le_mul_of_nonneg_right (ratPow_le_one hq0 (Rat.le_of_lt hq1) K) hH0nn
      grind
    · have hKge : max 1 (ratCeilNat (c * (l0LeafH0 R / margin))) ≤ K := by
        unfold l0CardLeafIterBound at hK
        have hnot1 : ¬(margin ≤ 0) := by grind
        have hnot2 : ¬(l0LeafH0 R ≤ margin) := hH0le
        change (if decide (margin ≤ 0) || decide (l0LeafH0 R ≤ margin) then 1
          else max 1 (ratCeilNat (c * (l0LeafH0 R / margin)))) ≤ K at hK
        simp only [decide_eq_false hnot1, decide_eq_false hnot2, Bool.false_or,
          Bool.false_eq_true, ↓reduceIte] at hK
        exact hK
      by_cases hc0 : c = 0
      · have hq0' : q = 0 := by
          have hqe : q = c / (1 + c) := rfl
          rw [hqe, hc0]; grind
        cases K with
        | zero => omega
        | succ K' =>
          rw [hq0', ratPow_succ, show (0 : Rat) * ratPow 0 K' = 0 by grind,
            show (0 : Rat) * l0LeafH0 R = 0 by grind]
          exact Rat.le_of_lt hMarginPos
      · have hcPos : 0 < c := by grind
        have hqPos : 0 < q := rat_div_pos hcPos h1cPos
        have hBern := ratPow_le_inv_bernoulli hqPos hq1 K
        have h1q_q : (1 - q) / q = 1 / c := by
          dsimp only [q, bwenCycleFactorQ]; grind
        rw [h1q_q] at hBern
        have hKrat : c * (l0LeafH0 R / margin) ≤ (K : Rat) :=
          Rat.le_trans (rat_le_ratCeilNat _)
            (Rat.natCast_le_natCast.mpr (Nat.le_trans (Nat.le_max_right _ _) hKge))
        have hdenGe : l0LeafH0 R / margin ≤ 1 + (K : Rat) * (1 / c) := by
          have h1 := rat_div_le_div_of_nonneg_right hKrat hcPos
          have heq1 : c * (l0LeafH0 R / margin) / c = l0LeafH0 R / margin := by grind
          have heq2 : (K : Rat) / c = (K : Rat) * (1 / c) := by grind
          rw [heq1, heq2] at h1; grind
        have hinv := rat_one_div_le_one_div (rat_div_pos (by grind) hMarginPos) hdenGe
        have hinvEq : 1 / (l0LeafH0 R / margin) = margin / l0LeafH0 R := by grind
        rw [hinvEq] at hinv
        have hqLe : ratPow q K ≤ margin / l0LeafH0 R := Rat.le_trans hBern hinv
        have hmul := Rat.mul_le_mul_of_nonneg_right hqLe hH0nn
        have hne : l0LeafH0 R ≠ 0 := by grind
        grind
  have hmul := Rat.mul_le_mul_of_nonneg_left hpowLe (Rat.le_of_lt hscalePos)
  have hcancel : scale * margin = tol / 2 - base := by
    dsimp only [margin]; grind
  grind

end

end LeanQbe.T.Examples.NumOpt.Spec
