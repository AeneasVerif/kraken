/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.NumOpt.Spec.L0.L0CardTreeBound
public import LeanQbe.T.Examples.NumOpt.Spec.L0.L0RscAndCoercive
public import LeanQbe.T.Examples.NumOpt.Spec.L0.L0CardCompleteness
public import LeanQbe.T.Examples.NumOpt.Spec.ArchimedeanLifts
import Init.Grind
meta import LeanQbe.T.Native.Std3Guard

/-!
# `NumOpt.Proofs.L0Card.RelaxedTreeCoercive`: Polynomial/`p_surv` Tree & Unbounded Coercive Lifts

Pure (`<= std3`, zero `sorry`, zero legacy tactics) composition of `CR-1`'s `L0CardTreeBound` and
`L0RscAndCoercive` for `L0Card` completeness:
1. **Polynomial & Root-Screened `p_surv` Tree-Bound Bridges**:
   - `cardTreeBound_eq_binom_and_le_pow`: `cardTreeBound p K = 2 * binomSum p K - 1 ≤
     2 * (p + 1)^K - 1`.
   - `cardStackPotential_eq_stackCardPotential`: exact equivalence with `Spec.stackCardPotential`.
   - `cardStackPotential_root_screen_le`: for any root-screened `ν_root` with
     `nodeUndecCount ν_root ≤ p_surv`, `cardStackPotential K [ν_root] ≤
     cardSubtreeBound p_surv (K - nodeFixed1Count ν_root) ≤ 2 * binomSum p_surv K - 1 ≤
     2 * (p_surv + 1)^K - 1`.
2. **Coercive Unbounded-Box (`[-∞, +∞]`) Global Cardinality-Constrained Optimality over ANY
   `[ArchimedeanField R]`** (BOTH `.atMost K` AND `.exact K`, zero minimizer existence!):
   - `l0_card_coercive_unbounded_opt_of_box_R` (master lift)
   - `l0_card_coercive_l2_unbounded_opt_R` (`ρMin > 0`, `‖y‖₂² / ρMin ≤ B²`)
   - `l0_card_coercive_rsc_unbounded_opt_R` (`ρ = 0` Pure BSS!, `RestrictedStrongConvex L K μK`,
     `4 * ‖y‖₂² / μK ≤ B²`)
   - `l0_card_coercive_l1_unbounded_opt_R` (`lamMin > 0`, `‖y‖₂² / (2 * lamMin) ≤ B`)
-/

set_option autoImplicit false

universe u

namespace LeanQbe.T.Examples.NumOpt.Proofs.L0Card.RelaxedTreeCoercive

open LeanQbe.T LeanQbe.T.Examples.NumOpt.Spec
open LeanQbe.T.Examples.NumOpt.Spec.ArchimedeanField

/-! ## 1. Polynomial & Root-Screened `p_surv` Tree-Bound Bridges (`<= std3`) -/

public section

/-- Exact polynomial binomial-sum form and `(p + 1)^K` upper bound for `cardTreeBound p K`. -/
public theorem cardTreeBound_eq_binom_and_le_pow (p K : Nat) :
    cardTreeBound p K = 2 * binomSum p K - 1 ∧
    cardTreeBound p K ≤ 2 * (p + 1) ^ K - 1 := by
  have h1 := cardSubtreeBound_eq_two_mul_binomSum_sub_one p K
  have h2 := cardSubtreeBound_le_two_mul_pow p K
  exact ⟨h1, h2⟩

/-- `cardStackPotential` (`DfsCompCore`) equals `CR-1`'s `stackCardPotential` identically. -/
public theorem cardStackPotential_eq_stackCardPotential {p : Nat} (K : Nat)
    (stk : List (Fin p → NodeState)) :
    cardStackPotential K stk = stackCardPotential K stk := by
  induction stk with
  | nil => rfl
  | cons a rest ih =>
    change cardNodePotential K a + cardStackPotential K rest =
      cardSubtreeBound (nodeUndecCount a) (K - nodeFixed1Count a) + stackCardPotential K rest
    have hu : undecCount a = nodeUndecCount a := by
      unfold undecCount nodeUndecCount finCount
      have hgen : ∀ (l : List (Fin p)) (acc : Nat),
          l.foldl (fun c j => if (a j == .undec) = true then c + 1 else c) acc =
            acc + (l.filter fun j => decide (a j = .undec)).length := by
        intro l; induction l with
        | nil => intro acc; simp
        | cons x xs ih =>
          intro acc; simp only [List.foldl_cons, List.filter_cons]
          have hbeq : (a x == .undec) = decide (a x = .undec) := by cases a x <;> rfl
          rw [hbeq]
          cases decide (a x = .undec) with
          | true => simp only [↓reduceIte, List.length_cons]; rw [ih]; omega
          | false => simp only [Bool.false_eq_true, ↓reduceIte]; exact ih acc
      simpa using (hgen (List.finRange p) 0).symm
    rw [ih]; unfold cardNodePotential cardSubtreeBound; rw [hu]

/-- Root-screened `p_surv` potential bound in `cardStackPotential` form: fixing `≥ p - p_surv`
variables at the root yields potential `≤ cardSubtreeBound p_surv (K - k1_root) ≤
2 * binomSum p_surv K - 1 ≤ 2 * (p_surv + 1) ^ K - 1` (completely independent of ambient `p`). -/
public theorem cardStackPotential_root_screen_le {p K p_surv : Nat}
    (ν_root : Fin p → NodeState) (hsurv : nodeUndecCount ν_root ≤ p_surv) :
    cardStackPotential K [ν_root] ≤ cardSubtreeBound p_surv (K - nodeFixed1Count ν_root) ∧
    cardSubtreeBound p_surv (K - nodeFixed1Count ν_root) ≤ 2 * binomSum p_surv K - 1 ∧
    2 * binomSum p_surv K - 1 ≤ 2 * (p_surv + 1) ^ K - 1 := by
  rw [cardStackPotential_eq_stackCardPotential]
  exact root_screened_subtree_bound (K := K) ν_root hsurv

end

/-! ## 2. Coercive Unbounded-Box (`[-∞, +∞]`) Global Cardinality Optimality (`<= std3`) -/

section ArchUnbounded
variable {R : Type u} [ArchimedeanField R]

private def powRR (a : R) : Nat → R | 0 => ofRat 1 | n + 1 => powRR a n * a

private theorem archOfNatR_eq (n : Nat) :
    @OfNat.ofNat R n (match n with | 0 => inferInstance | k + 1 => ⟨ofRat ((k + 1 : Nat) : Rat)⟩) =
      ofRat (n : Rat) := by
  cases n with | zero => exact ofRat_zero.symm | succ _ => rfl

private instance (priority := low) instGrindCommRingR : Lean.Grind.CommRing R where
  ofNat := fun | 0 => inferInstance | n + 1 => ⟨ofRat ((n + 1 : Nat) : Rat)⟩
  natCast := ⟨fun n => ofRat (n : Rat)⟩; intCast := ⟨fun z => ofRat (z : Rat)⟩
  npow := ⟨powRR⟩; nsmul := ⟨fun n a => ofRat (n : Rat) * a⟩
  zsmul := ⟨fun z a => ofRat (z : Rat) * a⟩
  add_assoc := add_assoc; add_comm := add_comm; add_zero := add_zero
  neg_add_cancel := neg_add_cancel; sub_eq_add_neg := sub_eq_add_neg
  mul_assoc := mul_assoc; mul_comm := mul_comm; mul_one := mul_one; one_mul := one_mul
  left_distrib := left_distrib; right_distrib := right_distrib
  zero_mul := zero_mul; mul_zero := mul_zero; pow_zero _ := rfl; pow_succ _ _ := rfl
  ofNat_succ n := by
    change ofRat ((n + 1 : Nat) : Rat) =
      @OfNat.ofNat R n (match n with | 0 => inferInstance | k + 1 => ⟨ofRat ((k + 1 : Nat) : Rat)⟩)
        + ofRat ((1 : Nat) : Rat)
    rw [archOfNatR_eq n, Rat.natCast_add, ofRat_add]
  ofNat_eq_natCast n := archOfNatR_eq n
  intCast_neg i := by
    change ofRat ((-i : Int) : Rat) = -ofRat (i : Rat); rw [Rat.intCast_neg, ofRat_neg]
  neg_zsmul i a := by
    change ofRat ((-i : Int) : Rat) * a = -(ofRat (i : Rat) * a)
    rw [Rat.intCast_neg, ofRat_neg, neg_mul]
  intCast_ofNat n := by
    rw [archOfNatR_eq n]; change ofRat ((n : Int) : Rat) = ofRat (n : Rat); rw [Rat.intCast_natCast]

private instance (priority := low) instStdLinearOrderR : Std.IsLinearOrder R where
  le_refl := le_refl; le_trans _ _ _ := le_trans; le_antisymm _ _ := le_antisymm
  le_total := le_total

private instance (priority := low) instStdLawfulLTR : Std.LawfulOrderLT R where
  lt_iff _ _ := lt_iff_le_not_le

private instance (priority := low) instGrindOrderedAddR : Lean.Grind.OrderedAdd R where
  add_le_left_iff c := ⟨fun h => add_le_add_right h c, le_of_add_le_add_right⟩

private instance (priority := low) instGrindOrderedRingR : Lean.Grind.OrderedRing R where
  add_le_left_iff c := ⟨fun h => add_le_add_right h c, le_of_add_le_add_right⟩
  zero_lt_one := zero_lt_one
  mul_lt_mul_of_pos_left h hc := mul_lt_mul_of_pos_left h hc
  mul_lt_mul_of_pos_right h hc := mul_lt_mul_of_pos_right h hc

@[local grind =] private theorem ofRat_zero_gr : ofRat (R := R) 0 = (0 : R) := ofRat_zero
@[local grind =] private theorem ofRat_one_mul_gr (x : R) : ofRat (R := R) 1 * x = x := one_mul x

private theorem bwenObjR_zero_eq {m p : Nat} (L : L0BwenProb m p) :
    L.toBwenProblem.objR (fun _ : Fin p => (0 : R)) = ofRat ((1 / 2) * normSq L.y) := by
  have hz : (fun _ : Fin p => (0 : R)) =
      (fun j => ofRat (R := R) ((fun _ : Fin p => (0 : Rat)) j)) :=
    funext fun _ => ofRat_zero.symm
  rw [hz, L.toBwenProblem.objR_ofRat, bwenProblem_obj_eq_unconstrained, bwenUnconstrainedObj_zero]

private theorem l0ObjR_zero_eq {m p : Nat} (L : L0BwenProb m p) :
    L.objR (fun _ : Fin p => (0 : R)) = ofRat ((1 / 2) * normSq L.y) := by
  rw [L.objR_eq_bwen_add_l0, bwenObjR_zero_eq]
  have h0 : finSumR (fun j : Fin p => open Classical in
      if (0 : R) = 0 then (0 : R) else ofRat (L.lam0 j)) = 0 := by
    rw [finSumR_congr (g := fun _ => (0 : R)) (fun _ => by simp), finSumR_zero]
  rw [h0]; grind

private theorem supportMaskR_count_eq {p : Nat} (γ : Fin p → R) :
    let S : Fin p → Bool := fun j => open Classical in decide (γ j ≠ 0)
    finCount S = supportSizeR γ ∧ SupportedOnR S γ := by
  intro S
  refine ⟨?_, fun j hj => ?_⟩
  · unfold supportSizeR
    refine finCount_congr fun j => ?_
    dsimp only [S]
    open Classical in
    by_cases h0 : γ j = 0 <;> simp [h0]
  · dsimp only [S] at hj
    open Classical in
    by_cases h0 : γ j = 0
    · exact h0
    · simp [h0] at hj

private theorem l0_card_sublevel_l1_R {m p : Nat} (L : L0BwenProb m p) (S : Fin p → Bool)
    {lamMin : Rat} (hlamPos : 0 < lamMin)
    (hlamS : ∀ j, S j = true → lamMin ≤ L.lamPos j ∧ lamMin ≤ L.lamNeg j)
    {γ : Fin p → R} (hsupp : SupportedOnR S γ)
    (hsub : L.toBwenProblem.objR γ ≤ ofRat ((1 / 2) * normSq L.y)) :
    ∀ j : Fin p, absR (γ j) ≤ ofRat (normSq L.y / (2 * lamMin)) := by
  have hfit : (0 : R) ≤ ofRat (1 / 2) * normSqR (L.toBwenProblem.resR γ) :=
    mul_nonneg (le_of_lt ofRat_half_pos) (normSqR_nonneg _)
  have hl1 : ofRat (R := R) lamMin * finSumR (fun k => absR (γ k)) ≤
      finSumR (fun k => L.toBwenProblem.penCoordR k (γ k)) := by
    rw [← finSumR_mul_left]; refine finSumR_le fun k => ?_
    cases hSk : S k with
    | false =>
      rw [hsupp k hSk, absR_zero]; unfold BwenProblem.penCoordR posPartR negPartR sqR; simp; grind
    | true =>
      unfold BwenProblem.penCoordR
      have hpNN : (0 : R) ≤ posPartR (γ k) := by unfold posPartR; split <;> grind
      have hnNN : (0 : R) ≤ negPartR (γ k) := by unfold negPartR; split <;> grind
      have h1 := mul_le_mul_of_nonneg_right (ofRat_le (R := R) (hlamS k hSk).1) hpNN
      have h2 := mul_le_mul_of_nonneg_right (ofRat_le (R := R) (hlamS k hSk).2) hnNN
      have h3 := mul_nonneg (ofRat_nonneg (R := R) (rat_div_nonneg (L.hrho k)
        (by decide : (0 : Rat) < 2))) (sq_nonneg (γ k))
      rw [← posPartR_add_negPartR (γ k)]; grind
  unfold BwenProblem.objR at hsub
  have hmul2 := mul_le_mul_of_nonneg_left (by grind :
    ofRat (R := R) lamMin * finSumR (fun k => absR (γ k)) ≤ ofRat ((1 / 2) * normSq L.y))
    (le_of_lt (ofRat_two_pos (R := R)))
  rw [← mul_assoc, ← ofRat_mul, ← ofRat_mul,
    show (2 : Rat) * ((1 / 2) * normSq L.y) = normSq L.y by grind] at hmul2
  intro j; rw [ofRat_div (normSq L.y) (2 * lamMin) (by grind), le_div_iff (ofRat_pos (by grind))]
  have hsingle := finSumR_le_of_nonneg_single (fun k => absR_nonneg (γ k)) j
  have hm := mul_le_mul_of_nonneg_left hsingle
    (le_of_lt (ofRat_pos (R := R) (by grind : 0 < 2 * lamMin))); grind

public section

/-- **Master Coercive Unbounded-Box (`[-∞, +∞]`) Global Cardinality-Constrained Optimality Lift
(`<= std3`, ZERO minimizer existence, BOTH `.atMost K` AND `.exact K`):**
Given a box-constrained cardinality-`tol`-optimal rational vector `βOut` on `L`, a wide box
`[-B, B] ⊆ [lo j, hi j]` (`0 < B`), and ANY sublevel-box inclusion (L2, Pure-BSS RSC `ρ = 0`, or
L1), `βOut` is globally `tol`-optimal over **ALL** cardinality-feasible vectors `γ : Fin p → R`
in `R^p` (NO `BoxFeasR γ` hypothesis!). -/
public theorem l0_card_coercive_unbounded_opt_of_box_R {m p : Nat} (L : L0BwenProb m p)
    (mode : CardMode) {B tol : Rat} (hBpos : 0 < B)
    (hBoxWide : ∀ j : Fin p, L.lo j ≤ -B ∧ B ≤ L.hi j)
    {βOut : RVec p}
    (hBoxOpt : ∀ γ : Fin p → R, L.toBwenProblem.BoxFeasR γ → CardFeasR mode γ →
      L.objR (fun j => ofRat (R := R) (βOut j)) - L.objR γ ≤ ofRat tol)
    (hSubBox : ∀ γ : Fin p → R, CardFeasR mode γ →
      L.toBwenProblem.objR γ ≤ ofRat ((1 / 2) * normSq L.y) →
      ∀ j : Fin p, absR (γ j) ≤ ofRat B) :
    ∀ γ : Fin p → R, CardFeasR mode γ →
      L.objR (fun j => ofRat (R := R) (βOut j)) - L.objR γ ≤ ofRat tol := by
  intro γ hCard
  by_cases hsub : L.toBwenProblem.objR γ ≤ ofRat ((1 / 2) * normSq L.y)
  · have hbox : L.toBwenProblem.BoxFeasR γ := fun j => by
      have hab := absR_le_iff.mp (hSubBox γ hCard hsub j)
      exact ⟨le_trans (by rw [← ofRat_neg]; exact ofRat_le (hBoxWide j).1) hab.1,
        le_trans hab.2 (ofRat_le (hBoxWide j).2)⟩
    exact hBoxOpt γ hbox hCard
  · have hgapPos : (0 : R) < L.toBwenProblem.objR γ - ofRat ((1 / 2) * normSq L.y) := by grind
    cases mode with
    | atMost K =>
      have h0box : L.toBwenProblem.BoxFeasR (fun _ : Fin p => (0 : R)) := fun j =>
        ⟨by rw [← ofRat_zero (R := R)]; exact ofRat_le (L.hzero j).1,
         by rw [← ofRat_zero (R := R)]; exact ofRat_le (L.hzero j).2⟩
      have h0card : CardFeasR (.atMost K) (fun _ : Fin p => (0 : R)) := by
        unfold CardFeasR supportSizeR
        rw [finCount_congr (g := fun _ => false) (fun _ => by simp), finCount_false]
        exact Nat.zero_le K
      have hl0NN : (0 : R) ≤ finSumR (fun j : Fin p => open Classical in
          if γ j = 0 then (0 : R) else ofRat (L.lam0 j)) :=
        finSumR_nonneg fun j => by
          open Classical in
          by_cases h0 : γ j = 0 <;> simp [h0, ofRat_nonneg (L.hlam0 j)]
      have hle : L.objR (fun _ : Fin p => (0 : R)) ≤ L.objR γ := by
        rw [l0ObjR_zero_eq, L.objR_eq_bwen_add_l0]; grind
      have hopt0 := hBoxOpt (fun _ => 0) h0box h0card
      grind
    | exact K =>
      rcases L.toBwenProblem.objR_continuous (fun _ : Fin p => (0 : R)) hgapPos with
        ⟨δ, hδPos, hcont⟩
      let ε : R := minR (ofRat B) (δ / ofRat 2)
      have hεPos : (0 : R) < ε := lt_minR (ofRat_pos hBpos) (div_pos hδPos ofRat_two_pos)
      have hεNe0 : ε ≠ 0 := by grind
      have hεLeB : ε ≤ ofRat B := minR_le_left _ _
      have hεLtδ : ε < δ := by
        have h1 : ε ≤ δ / ofRat 2 := minR_le_right _ _
        have h2 : δ / ofRat 2 < δ := by
          rw [div_lt_iff ofRat_two_pos]
          have h2eq : δ * ofRat (R := R) 2 = δ + δ := by
            have : ofRat (R := R) 2 = ofRat 1 + ofRat 1 := by
              rw [← ofRat_add]; exact congrArg ofRat (by grind)
            rw [this, left_distrib, mul_one]
          grind
        grind
      let w : Fin p → R := fun j => open Classical in if γ j = 0 then 0 else ε
      have hsuppW : suppEqR w γ := fun j => by
        dsimp only [w]
        open Classical in
        by_cases h0 : γ j = 0
        · simp [h0]
        · simp [h0, hεNe0]
      have hCardW : CardFeasR (.exact K) w := by
        unfold CardFeasR at hCard ⊢
        rw [L0BwenProb.supportSizeR_eq_of_suppEq w γ hsuppW]; exact hCard
      have hBoxW : L.toBwenProblem.BoxFeasR w := fun j => by
        have hab : absR (w j) ≤ ofRat B := by
          dsimp only [w]
          open Classical in
          by_cases h0 : γ j = 0
          · simp [h0, absR_zero, ofRat_nonneg (Rat.le_of_lt hBpos)]
          · simp [h0, absR_of_nonneg (le_of_lt hεPos), hεLeB]
        have hab2 := absR_le_iff.mp hab
        exact ⟨le_trans (by rw [← ofRat_neg]; exact ofRat_le (hBoxWide j).1) hab2.1,
          le_trans hab2.2 (ofRat_le (hBoxWide j).2)⟩
      have hNear : absR (L.toBwenProblem.objR w - L.toBwenProblem.objR (fun _ => 0)) <
          L.toBwenProblem.objR γ - ofRat ((1 / 2) * normSq L.y) :=
        hcont w fun j => by
          rw [show w j - (0 : R) = w j by grind]
          dsimp only [w]
          open Classical in
          by_cases h0 : γ j = 0
          · simp [h0, absR_zero, hδPos]
          · simp [h0, absR_of_nonneg (le_of_lt hεPos), hεLtδ]
      rw [bwenObjR_zero_eq] at hNear
      have hl0Same :
          finSumR (fun j : Fin p => open Classical in
            if w j = 0 then (0 : R) else ofRat (L.lam0 j)) =
          finSumR (fun j : Fin p => open Classical in
            if γ j = 0 then (0 : R) else ofRat (L.lam0 j)) :=
        finSumR_congr fun j => by
          open Classical in
          by_cases h0 : γ j = 0
          · simp [h0, (hsuppW j).mpr h0]
          · have h0w : w j ≠ 0 := fun hw => h0 ((hsuppW j).mp hw)
            simp [h0, h0w]
      have hWleγ : L.objR w ≤ L.objR γ := by
        rw [L.objR_eq_bwen_add_l0, L.objR_eq_bwen_add_l0, hl0Same]
        have := le_absR (L.toBwenProblem.objR w - ofRat ((1 / 2) * normSq L.y))
        grind
      have hoptW := hBoxOpt w hBoxW hCardW
      grind

/-- **L2-Coercive Unbounded `[-∞, +∞]` Global Cardinality-Constrained Optimality (`<= std3`):** -/
public theorem l0_card_coercive_l2_unbounded_opt_R {m p : Nat} (L : L0BwenProb m p)
    (mode : CardMode) {ρMin B tol : Rat} (hρPos : 0 < ρMin) (hBpos : 0 < B)
    (hBsq : normSq L.y / ρMin ≤ ratSq B)
    (hlamNN : ∀ j, 0 ≤ L.lamPos j ∧ 0 ≤ L.lamNeg j)
    (hρLo : ∀ j, ρMin ≤ L.rho j) (hBoxWide : ∀ j, L.lo j ≤ -B ∧ B ≤ L.hi j)
    {βOut : RVec p}
    (hBoxOpt : ∀ γ : Fin p → R, L.toBwenProblem.BoxFeasR γ → CardFeasR mode γ →
      L.objR (fun j => ofRat (R := R) (βOut j)) - L.objR γ ≤ ofRat tol) :
    ∀ γ : Fin p → R, CardFeasR mode γ →
      L.objR (fun j => ofRat (R := R) (βOut j)) - L.objR γ ≤ ofRat tol :=
  l0_card_coercive_unbounded_opt_of_box_R L mode hBpos hBoxWide hBoxOpt fun γ _ hsub j => by
    have ⟨_, hsupp⟩ := supportMaskR_count_eq γ
    have hcoord := (l0_leaf_coercive_l2_sublevel_R (R := R) L
      (fun k => open Classical in decide (γ k ≠ 0)) hρPos hlamNN (fun k _ => hρLo k) hsupp hsub).2 j
    exact le_of_sqR_le (ofRat_nonneg (Rat.le_of_lt hBpos))
      (by rw [absR_sq, ← ofRat_sq]; exact le_trans hcoord (ofRat_le hBsq))

/-- **Pure-BSS (`ρ = 0`) RSC Coercive Unbounded `[-∞, +∞]` Global Cardinality-Constrained
Optimality (`<= std3`):** Even when `∀ j, L.rho j = 0` AND `∀ j, L.lamPos j = L.lamNeg j = 0`,
under `RestrictedStrongConvex L K μK` with `4 * ‖y‖₂² / μK ≤ B²`, box-constrained optimality
certifies GLOBAL unbounded `R^p` cardinality-constrained optimality! -/
public theorem l0_card_coercive_rsc_unbounded_opt_R {m p K : Nat} (L : L0BwenProb m p)
    (mode : CardMode) (hmodeK : match mode with | .atMost k => k ≤ K | .exact k => k ≤ K)
    {μK B tol : Rat} (hrsc : RestrictedStrongConvex L K μK) (hBpos : 0 < B)
    (hBsq : 4 * normSq L.y / μK ≤ ratSq B)
    (hlamNN : ∀ j, 0 ≤ L.lamPos j ∧ 0 ≤ L.lamNeg j)
    (hBoxWide : ∀ j, L.lo j ≤ -B ∧ B ≤ L.hi j)
    {βOut : RVec p}
    (hBoxOpt : ∀ γ : Fin p → R, L.toBwenProblem.BoxFeasR γ → CardFeasR mode γ →
      L.objR (fun j => ofRat (R := R) (βOut j)) - L.objR γ ≤ ofRat tol) :
    ∀ γ : Fin p → R, CardFeasR mode γ →
      L.objR (fun j => ofRat (R := R) (βOut j)) - L.objR γ ≤ ofRat tol :=
  l0_card_coercive_unbounded_opt_of_box_R L mode hBpos hBoxWide hBoxOpt fun γ hCard hsub j => by
    have ⟨hcnt, hsupp⟩ := supportMaskR_count_eq γ
    have hS : finCount (fun k : Fin p => open Classical in decide (γ k ≠ 0)) ≤ K := by
      rw [hcnt]
      cases mode with
      | atMost k => unfold CardFeasR at hCard; dsimp only at hmodeK; omega
      | exact k => unfold CardFeasR at hCard; dsimp only at hmodeK; omega
    have hcoord := (l0_leaf_coercive_rsc_sublevel_R (R := R) L hrsc hlamNN hS hsupp hsub).2.2 j
    exact le_of_sqR_le (ofRat_nonneg (Rat.le_of_lt hBpos))
      (by rw [absR_sq, ← ofRat_sq]; exact le_trans hcoord (ofRat_le hBsq))

/-- **L1-Coercive Unbounded `[-∞, +∞]` Global Cardinality-Constrained Optimality (`<= std3`):** -/
public theorem l0_card_coercive_l1_unbounded_opt_R {m p : Nat} (L : L0BwenProb m p)
    (mode : CardMode) {lamMin B tol : Rat} (hlamPos : 0 < lamMin) (hBpos : 0 < B)
    (hBge : normSq L.y / (2 * lamMin) ≤ B)
    (hlamLo : ∀ j, lamMin ≤ L.lamPos j ∧ lamMin ≤ L.lamNeg j)
    (hBoxWide : ∀ j, L.lo j ≤ -B ∧ B ≤ L.hi j)
    {βOut : RVec p}
    (hBoxOpt : ∀ γ : Fin p → R, L.toBwenProblem.BoxFeasR γ → CardFeasR mode γ →
      L.objR (fun j => ofRat (R := R) (βOut j)) - L.objR γ ≤ ofRat tol) :
    ∀ γ : Fin p → R, CardFeasR mode γ →
      L.objR (fun j => ofRat (R := R) (βOut j)) - L.objR γ ≤ ofRat tol :=
  l0_card_coercive_unbounded_opt_of_box_R L mode hBpos hBoxWide hBoxOpt fun γ _ hsub j => by
    have ⟨_, hsupp⟩ := supportMaskR_count_eq γ
    have hab := l0_card_sublevel_l1_R (R := R) L
      (fun k => open Classical in decide (γ k ≠ 0)) hlamPos (fun k _ => hlamLo k) hsupp hsub j
    exact le_trans hab (ofRat_le hBge)

end
end ArchUnbounded

#assert_std3 cardTreeBound_eq_binom_and_le_pow
#assert_std3 cardStackPotential_eq_stackCardPotential
#assert_std3 cardStackPotential_root_screen_le
#assert_std3 l0_card_coercive_unbounded_opt_of_box_R
#assert_std3 l0_card_coercive_l2_unbounded_opt_R
#assert_std3 l0_card_coercive_rsc_unbounded_opt_R
#assert_std3 l0_card_coercive_l1_unbounded_opt_R

end LeanQbe.T.Examples.NumOpt.Proofs.L0Card.RelaxedTreeCoercive
