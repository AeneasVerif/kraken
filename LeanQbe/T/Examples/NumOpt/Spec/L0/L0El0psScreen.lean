/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.NumOpt.Spec.ArchimedeanLifts
public import LeanQbe.T.Examples.NumOpt.Spec.Convex.GapSafeScreen
public import LeanQbe.T.Examples.NumOpt.Spec.L0.L0CardTreeBound
import Init.Grind
meta import LeanQbe.T.Native.Std3Guard

/-!
# `NumOpt.Spec.L0El0psScreen`: Pure Tier-0 Formal Soundness Proofs for `EL0PS-1..3`

Pure Tier-0 (`Init`-only, `0` Mathlib, `<= std3`, over `ℚ^p` and any `[ArchimedeanField R]`)
formal soundness proofs for all four preapproved `El0ps` branch-and-bound acceleration tricks:

1. **`EL0PS-1` — `COMP_DISTINCT` Cluster `MUST_PICK` & Singleton `FIX1` Screening**:
   - `l0_el0ps_cluster_fix0_sound` / `_R`, `l0_el0ps_cluster_must_pick_sound` / `_R`,
     `l0_el0ps_cluster_singleton_fix1_sound` / `_R`, `ScreenRefines` + `stackCardPotential`
     non-increase, and `L0TopMPoolInv` / `L0TopMCompPoolInv` preservation.
2. **`EL0PS-2` — Iterated Cardinality `FIX1` `r_rem` `μ`-Cascade (`simpruning`)**:
   - `simpruneStep`, `iterSimprune`, `l0_el0ps_mu_cascade_step_sound` / `_R`,
     `l0_el0ps_mu_cascade_iter_sound` / `_R`, and `L0TopMPoolInv` preservation.
3. **`EL0PS-3` — Continuous Node-Relaxation Inner Gap-Safe Sphere Screening**:
   - `nodeRelaxBwenProb`, `l0_el0ps_inner_sphere_screen_zero` / `_R` (rational square form,
     zero `sqrt`), and `l0_el0ps_node_relax_inner_sphere_screen_zero` / `_R`.
4. **`EL0PS-4` — Kelley Outer-Approximation Multi-Cut Aggregated Dual & Screening**:
   - `l0_el0ps_kelley_multicut_weak_duality` / `_R` (`TopSum_r` & `μ`-shifted, standard &
     `COMP_DISTINCT` cluster-max), `l0_el0ps_kelley_dominates_convex_avg` / `_R`,
     `l0_el0ps_kelley_strict_gap_witness` (2-column, 2-cut strict gap over `max_t D_single`),
     and `l0_el0ps_kelley_multicut_screen_{fix0,fix1}_sound` / `_R` + `L0TopMPoolInv`.
-/

set_option autoImplicit false

universe u

namespace LeanQbe.T.Examples.NumOpt.Spec

open ArchimedeanField

/-! ## 0. Local `[ArchimedeanField R]` `grind` Instances & Real Node Predicates -/

private def powREl {R : Type u} [ArchimedeanField R] (a : R) : Nat → R
  | 0 => ofRat 1
  | n + 1 => powREl a n * a

private theorem archOfNatEl_eq {R : Type u} [ArchimedeanField R] (n : Nat) :
    @OfNat.ofNat R n
        (match n with | 0 => inferInstance | k + 1 => ⟨ofRat ((k + 1 : Nat) : Rat)⟩) =
      ofRat (n : Rat) := by
  cases n with
  | zero => exact ofRat_zero.symm
  | succ _ => rfl

private instance (priority := low) instGrindCommRingEl {R : Type u} [ArchimedeanField R] :
    Lean.Grind.CommRing R where
  ofNat := fun | 0 => inferInstance | n + 1 => ⟨ofRat ((n + 1 : Nat) : Rat)⟩
  natCast := ⟨fun n => ofRat (n : Rat)⟩
  intCast := ⟨fun z => ofRat (z : Rat)⟩
  npow := ⟨powREl⟩
  nsmul := ⟨fun n a => ofRat (n : Rat) * a⟩
  zsmul := ⟨fun z a => ofRat (z : Rat) * a⟩
  add_assoc := add_assoc; add_comm := add_comm; add_zero := add_zero
  neg_add_cancel := neg_add_cancel; sub_eq_add_neg := sub_eq_add_neg
  mul_assoc := mul_assoc; mul_comm := mul_comm; mul_one := mul_one; one_mul := one_mul
  left_distrib := left_distrib; right_distrib := right_distrib
  zero_mul := zero_mul; mul_zero := mul_zero; pow_zero _ := rfl; pow_succ _ _ := rfl
  ofNat_succ n := by
    change ofRat ((n + 1 : Nat) : Rat) =
      @OfNat.ofNat R n
          (match n with | 0 => inferInstance | k + 1 => ⟨ofRat ((k + 1 : Nat) : Rat)⟩)
        + ofRat ((1 : Nat) : Rat)
    rw [archOfNatEl_eq n, Rat.natCast_add, ofRat_add]
  ofNat_eq_natCast n := archOfNatEl_eq n
  intCast_neg i := by
    change ofRat ((-i : Int) : Rat) = -ofRat (i : Rat); rw [Rat.intCast_neg, ofRat_neg]
  neg_zsmul i a := by
    change ofRat ((-i : Int) : Rat) * a = -(ofRat (i : Rat) * a)
    rw [Rat.intCast_neg, ofRat_neg, neg_mul]
  intCast_ofNat n := by
    rw [archOfNatEl_eq n]
    change ofRat ((n : Int) : Rat) = ofRat (n : Rat); rw [Rat.intCast_natCast]

private instance (priority := low) instStdLinearOrderEl {R : Type u} [ArchimedeanField R] :
    Std.IsLinearOrder R where
  le_refl := le_refl; le_trans _ _ _ := le_trans; le_antisymm _ _ := le_antisymm
  le_total := le_total

private instance (priority := low) instStdLawfulLTEl {R : Type u} [ArchimedeanField R] :
    Std.LawfulOrderLT R where
  lt_iff _ _ := lt_iff_le_not_le

private instance (priority := low) instGrindOrderedAddEl {R : Type u} [ArchimedeanField R] :
    Lean.Grind.OrderedAdd R where
  add_le_left_iff c := ⟨fun h => add_le_add_right h c, le_of_add_le_add_right⟩

private instance (priority := low) instGrindOrderedRingEl {R : Type u} [ArchimedeanField R] :
    Lean.Grind.OrderedRing R where
  add_le_left_iff c := ⟨fun h => add_le_add_right h c, le_of_add_le_add_right⟩
  zero_lt_one := zero_lt_one
  mul_lt_mul_of_pos_left h hc := mul_lt_mul_of_pos_left h hc
  mul_lt_mul_of_pos_right h hc := mul_lt_mul_of_pos_right h hc

@[local grind =] private theorem ofRat_zero_el {R : Type u} [ArchimedeanField R] :
    ofRat (R := R) 0 = (0 : R) := ofRat_zero
@[local grind =] private theorem ofRat_one_mul_el {R : Type u} [ArchimedeanField R] (x : R) :
    ofRat (R := R) 1 * x = x := one_mul x
@[local grind =] private theorem mul_ofRat_one_el {R : Type u} [ArchimedeanField R] (x : R) :
    x * ofRat (R := R) 1 = x := mul_one x
@[local grind =] private theorem ofRat_two_mul_el {R : Type u} [ArchimedeanField R] (x : R) :
    ofRat (R := R) 2 * x = x + x := by
  have h2 : ofRat (R := R) 2 = ofRat 1 + ofRat 1 := by
    rw [← ofRat_add]; exact congrArg ofRat (by grind)
  rw [h2, right_distrib, one_mul]
@[local grind =] private theorem mul_ofRat_two_el {R : Type u} [ArchimedeanField R] (x : R) :
    x * ofRat (R := R) 2 = x + x := by rw [mul_comm, ofRat_two_mul_el]

/-- `COMP_DISTINCT` mutual-exclusion feasibility (alias of `CompDisjointFeas`). -/
public abbrev CompDistinctFeas {p nComp : Nat} (compId : Fin p → Fin nComp)
    (β : RVec p) : Prop :=
  CompDisjointFeas compId β

/-- Node assignment consistency over any `[ArchimedeanField R]`. -/
@[expose] public def ConsistentR {R : Type u} [ArchimedeanField R] {p : Nat}
    (ν : Fin p → NodeState) (β : Fin p → R) : Prop :=
  ∀ j : Fin p, (ν j = .fixed0 → β j = 0) ∧ (ν j = .fixed1 → β j ≠ 0)

/-- `COMP_DISTINCT` mutual-exclusion feasibility over any `[ArchimedeanField R]`. -/
@[expose] public def CompDistinctFeasR {R : Type u} [ArchimedeanField R] {p nComp : Nat}
    (compId : Fin p → Fin nComp) (β : Fin p → R) : Prop :=
  ∀ j₁ j₂ : Fin p, j₁ ≠ j₂ → compId j₁ = compId j₂ → β j₁ = 0 ∨ β j₂ = 0

private theorem screenRefines_refl {p : Nat} (ν : Fin p → NodeState) : ScreenRefines ν ν :=
  fun _ => Or.inl rfl

private theorem screenRefines_trans {p : Nat} {ν₁ ν₂ ν₃ : Fin p → NodeState}
    (h12 : ScreenRefines ν₁ ν₂) (h23 : ScreenRefines ν₂ ν₃) : ScreenRefines ν₁ ν₃ := by
  intro j
  rcases h23 j with heq23 | ⟨hu2, hf3⟩
  · rw [heq23]; exact h12 j
  · rcases h12 j with heq12 | ⟨_, hf2 | hf2⟩
    · exact Or.inr ⟨heq12 ▸ hu2, hf3⟩
    · rw [hf2] at hu2; cases hu2
    · rw [hf2] at hu2; cases hu2

private theorem rat_max_zero_nonpos {a : Rat} (ha : a ≤ 0) : max (0 : Rat) a = 0 := by
  change (if (0 : Rat) ≤ a then a else 0) = 0; split <;> grind

private theorem rat_max_zero_nonneg {a : Rat} (ha : 0 ≤ a) : max (0 : Rat) a = a := by
  change (if (0 : Rat) ≤ a then a else 0) = a; simp [ha]

private theorem rat_max_le {a b c : Rat} (ha : a ≤ c) (hb : b ≤ c) : max a b ≤ c := by
  change (if a ≤ b then b else a) ≤ c; split <;> assumption

private theorem rat_add_max_zero (a μ : Rat) : μ + max (0 : Rat) (a - μ) = max μ a := by
  change μ + (if (0 : Rat) ≤ a - μ then a - μ else 0) = if μ ≤ a then a else μ
  split <;> split <;> grind

private theorem foldl_max_congr {α : Type} (l : List α) (p₁ p₂ : α → Bool) (g₁ g₂ : α → Rat)
    (init : Rat) (hp : ∀ x ∈ l, p₁ x = p₂ x) (hg : ∀ x ∈ l, p₁ x = true → g₁ x = g₂ x) :
    l.foldl (fun acc x => if p₁ x then max acc (g₁ x) else acc) init =
      l.foldl (fun acc x => if p₂ x then max acc (g₂ x) else acc) init := by
  induction l generalizing init with
  | nil => rfl
  | cons a t ih =>
    simp only [List.foldl_cons]
    have hpa := hp a List.mem_cons_self
    cases h1 : p₁ a with
    | false =>
      rw [← hpa, h1]; simp only [Bool.false_eq_true, ↓reduceIte]
      exact ih init (fun x hx => hp x (List.mem_cons_of_mem a hx))
        (fun x hx => hg x (List.mem_cons_of_mem a hx))
    | true =>
      have hga := hg a List.mem_cons_self h1
      rw [← hpa, h1, hga]; simp only [↓reduceIte]
      exact ih (max init (g₂ a)) (fun x hx => hp x (List.mem_cons_of_mem a hx))
        (fun x hx => hg x (List.mem_cons_of_mem a hx))

private theorem foldl_max_false {α : Type} (l : List α) (p : α → Bool) (g : α → Rat)
    (init : Rat) (hf : ∀ x ∈ l, p x = false) :
    l.foldl (fun acc x => if p x then max acc (g x) else acc) init = init := by
  induction l generalizing init with
  | nil => rfl
  | cons a t ih =>
    simp only [List.foldl_cons, hf a List.mem_cons_self, Bool.false_eq_true, ↓reduceIte]
    exact ih init (fun x hx => hf x (List.mem_cons_of_mem a hx))

private theorem consistent_of_supp_iff {R : Type u} [ArchimedeanField R] {p : Nat}
    {ν : Fin p → NodeState} {β : Fin p → R} {q : RVec p}
    (hcons : ConsistentR ν β) (hsupp : ∀ j : Fin p, q j = 0 ↔ β j = 0) :
    Consistent ν q := fun j =>
  ⟨fun hf0 => (hsupp j).mpr ((hcons j).1 hf0),
   fun hf1 hqz => (hcons j).2 hf1 ((hsupp j).mp hqz)⟩

private theorem compDistinct_of_supp_iff {R : Type u} [ArchimedeanField R] {p nComp : Nat}
    {compId : Fin p → Fin nComp} {β : Fin p → R} {q : RVec p}
    (hcomp : CompDistinctFeasR compId β) (hsupp : ∀ j : Fin p, q j = 0 ↔ β j = 0) :
    CompDistinctFeas compId q := by
  intro j₁ j₂ hne hcid
  rcases hcomp j₁ j₂ hne hcid with hz1 | hz2
  · exact Or.inl ((hsupp j₁).mpr hz1)
  · exact Or.inr ((hsupp j₂).mpr hz2)

/-! ## 1. `EL0PS-1` — `COMP_DISTINCT` Cluster `MUST_PICK` & Singleton `FIX1` Screening -/

/-- Cluster dual lower bound after excluding all undecided members of cluster `c`
(`D_cluster_without_c(θ, μ)`). -/
@[expose] public def cardClusterDualWithout {m p nComp : Nat} (P : L0BwenProb m p)
    (compId : Fin p → Fin nComp) (ν : Fin p → NodeState) (K : Nat) (θ : RVec m)
    (μ : Rat) (c : Fin nComp) : Rat :=
  P.cardClusterDualObj compId ν K θ μ +
    max 0 (clusterGain compId ν (fun i => P.conjCoord i (P.xtVec θ i) - P.lam0 i) c - μ)

/-- Cluster dual lower bound after forcing free member `j` (`compId j = c`) active. -/
@[expose] public def cardClusterDualForce1 {m p nComp : Nat} (P : L0BwenProb m p)
    (compId : Fin p → Fin nComp) (ν : Fin p → NodeState) (K : Nat) (θ : RVec m)
    (μ : Rat) (j : Fin p) : Rat :=
  let g : Fin p → Rat := fun i => P.conjCoord i (P.xtVec θ i) - P.lam0 i
  P.cardClusterDualObj compId ν K θ μ +
    max μ (clusterGain compId ν g (compId j)) - g j

/-- Stage-1 `EL0PS-1` cluster `FIX0` map. -/
@[expose] public def el0psClusterStage1 {m p nComp : Nat} (P : L0BwenProb m p)
    (compId : Fin p → Fin nComp) (ν : Fin p → NodeState) (K : Nat) (θ : RVec m)
    (μ cutoff : Rat) : Fin p → NodeState :=
  fun j =>
    match ν j with
    | .undec =>
      if clusterHasFixed1 compId ν (compId j) then .fixed0
      else if K ≤ nodeFixed1Count ν then .fixed0
      else if cutoff < cardClusterDualForce1 P compId ν K θ μ j then .fixed0
      else .undec
    | s => s

/-- Simultaneous `EL0PS-1` cluster `FIX0` + `MUST_PICK` singleton `FIX1` screening operator. -/
@[expose] public def el0psClusterScreenAssign {m p nComp : Nat} (P : L0BwenProb m p)
    (compId : Fin p → Fin nComp) (ν : Fin p → NodeState) (K : Nat) (θ : RVec m)
    (μ cutoff : Rat) : Fin p → NodeState :=
  let ν₀ := el0psClusterStage1 P compId ν K θ μ cutoff
  fun j =>
    match ν₀ j with
    | .undec =>
      if cutoff < cardClusterDualWithout P compId ν K θ μ (compId j) ∧
         (finCount (fun i => (compId i == compId j) && (ν₀ i == .undec)) == 1) = true then
        .fixed1
      else .undec
    | s => s

/-- Top-`M` pool validity where every incumbent satisfies `CompDistinctFeas compId`. -/
@[expose] public def TopMCompPoolValid {m p nComp : Nat} (P : L0BwenProb m p)
    (compId : Fin p → Fin nComp) (mode : CardMode) (M : Nat) (pool : TopMPool p) : Prop :=
  TopMPoolValid P mode M pool ∧
    ∀ a : Nat, a < pool.len → CompDistinctFeas compId (pool.beta a)

/-- 3-clause Top-`M` Rashomon pool invariant under `CompDistinctFeas compId`. -/
@[expose] public def L0TopMCompPoolInv {m p nComp : Nat} (P : L0BwenProb m p)
    (compId : Fin p → Fin nComp) (mode : CardMode) (M : Nat) (pool : TopMPool p)
    (tol : Rat) (stack : List (Fin p → NodeState)) : Prop :=
  TopMCompPoolValid P compId mode M pool ∧
    ∀ β : RVec p, P.BoxFeas β → CardFeas mode β → CompDistinctFeas compId β →
      (∃ a : Nat, a < pool.len ∧ suppEq β (pool.beta a) ∧
        pool.pHi a - P.primalL0Obj β ≤ tol) ∨
      (∃ ν ∈ stack, Consistent ν β) ∨
      (pool.len = M ∧ 0 < M ∧ pool.pHi (M - 1) - P.primalL0Obj β ≤ tol)

private theorem cardClusterDualObj_clusterFixAll0_eq {m p nComp : Nat} (P : L0BwenProb m p)
    (compId : Fin p → Fin nComp) (ν : Fin p → NodeState) (K : Nat) (θ : RVec m)
    {μ : Rat} (hμ : 0 ≤ μ) (c : Fin nComp) :
    P.cardClusterDualObj compId (clusterFixAll0 (fun j => compId j == c) ν) K θ μ =
      cardClusterDualWithout P compId ν K θ μ c := by
  let ν₀ := clusterFixAll0 (fun j => compId j == c) ν
  let g : Fin p → Rat := fun i => P.conjCoord i (P.xtVec θ i) - P.lam0 i
  have hf1_cnt : nodeFixed1Count ν₀ = nodeFixed1Count ν := by
    unfold nodeFixed1Count
    refine finCount_congr fun j => ?_
    dsimp only [ν₀]; unfold clusterFixAll0
    by_cases hjc : compId j = c <;> cases ν j <;> simp [hjc] <;> rfl
  have hf1_iff0 : ∀ j : Fin p, ν₀ j = .fixed1 ↔ ν j = .fixed1 := by
    intro j; dsimp only [ν₀]; unfold clusterFixAll0
    by_cases hjc : compId j = c
    · simp only [hjc, beq_self_eq_true, Bool.true_and]
      cases ν j <;> decide
    · simp [hjc]
  have hf1_sum : finSum (fun j => if ν₀ j = .fixed1 then g j else 0) =
      finSum (fun j => if ν j = .fixed1 then g j else 0) :=
    finSum_congr fun j => by by_cases h1 : ν j = .fixed1 <;> simp [h1, hf1_iff0 j]
  have hcg_other : ∀ c' : Fin nComp, c' ≠ c →
      clusterGain compId ν₀ g c' = clusterGain compId ν g c' := by
    intro c' hne
    unfold clusterGain
    have hhas : clusterHasFixed1 compId ν₀ c' = clusterHasFixed1 compId ν c' := by
      unfold clusterHasFixed1
      suffices hfn : (fun j : Fin p => (compId j == c') && (ν₀ j == .fixed1)) =
          (fun j : Fin p => (compId j == c') && (ν j == .fixed1)) by rw [hfn]
      funext j; dsimp only [ν₀]; unfold clusterFixAll0
      by_cases hjc : compId j = c
      · simp only [hjc, beq_self_eq_true, Bool.true_and]
        cases ν j <;> rfl
      · simp [hjc]
    rw [hhas]
    split
    · rfl
    · refine foldl_max_congr (List.finRange p) _ _ g g 0 (fun j _ => ?_) (fun _ _ _ => rfl)
      dsimp only [ν₀]; unfold clusterFixAll0
      by_cases hjc : compId j = c
      · have hne' : (compId j == c') = false := by simp [hjc, Ne.symm hne]
        simp [hne']
      · have hne'' : (compId j == c) = false := by simp [hjc]
        simp [hne'']
  have hcg_c : clusterGain compId ν₀ g c = 0 := by
    unfold clusterGain
    split
    · rfl
    · refine foldl_max_false (List.finRange p) _ g 0 fun j _ => ?_
      dsimp only [ν₀]; unfold clusterFixAll0
      by_cases hjc : compId j = c
      · simp only [hjc, beq_self_eq_true, Bool.true_and]
        cases ν j <;> rfl
      · simp [hjc]
  have hdiff : finSum (fun c' : Fin nComp => max 0 (clusterGain compId ν₀ g c' - μ)) -
      finSum (fun c' : Fin nComp => max 0 (clusterGain compId ν g c' - μ)) =
      -max 0 (clusterGain compId ν g c - μ) := by
    rw [← finSum_sub]
    have hc : finSum (fun c' : Fin nComp =>
        max 0 (clusterGain compId ν₀ g c' - μ) - max 0 (clusterGain compId ν g c' - μ)) =
        finSum (fun c' : Fin nComp =>
          if c' = c then -max 0 (clusterGain compId ν g c - μ) else 0) := by
      refine finSum_congr fun c' => ?_
      by_cases hcc : c' = c
      · subst hcc; simp only [↓reduceIte, hcg_c]
        rw [rat_max_zero_nonpos (by grind)]; grind
      · simp only [hcc, ↓reduceIte, hcg_other c' hcc]; grind
    rw [hc, finSum_ite_eq]
  unfold cardClusterDualWithout L0BwenProb.cardClusterDualObj
  change dot P.y θ - 1 / 2 * normSq θ - ((K - nodeFixed1Count ν₀ : Nat) : Rat) * μ -
      finSum (fun j => if ν₀ j = .fixed1 then g j else 0) -
      finSum (fun c' => max 0 (clusterGain compId ν₀ g c' - μ)) = _
  rw [hf1_cnt, hf1_sum]; grind

private theorem cardClusterDualObj_branchClusterFix1_eq {m p nComp : Nat} (P : L0BwenProb m p)
    (compId : Fin p → Fin nComp) {ν : Fin p → NodeState} {K : Nat}
    (hlt : nodeFixed1Count ν < K) (θ : RVec m) {μ : Rat} (hμ : 0 ≤ μ)
    {j : Fin p} (hu : ν j = .undec) (hnf1 : clusterHasFixed1 compId ν (compId j) = false) :
    P.cardClusterDualObj compId (branchClusterFix1 compId ν j) K θ μ =
      cardClusterDualForce1 P compId ν K θ μ j := by
  let ν₁ := branchClusterFix1 compId ν j
  let c := compId j
  let g : Fin p → Rat := fun i => P.conjCoord i (P.xtVec θ i) - P.lam0 i
  have hno_f1_in_c : ∀ i : Fin p, compId i = c → ν i ≠ .fixed1 := by
    intro i hic hf1
    have hany : clusterHasFixed1 compId ν c = true := by
      unfold clusterHasFixed1
      rw [List.any_eq_true]
      exact ⟨i, List.mem_finRange i, by simp [hic, hf1]⟩
    rw [hnf1] at hany; cases hany
  have hf1_iff : ∀ i : Fin p, (ν₁ i == .fixed1) = (if i = j then true else (ν i == .fixed1)) := by
    intro i; dsimp only [ν₁]; unfold branchClusterFix1
    by_cases hij : i = j
    · simp [hij]
    · simp only [hij, ↓reduceIte]
      by_cases hic : compId i = compId j
      · have hne1 := hno_f1_in_c i hic
        simp only [hic, ↓reduceIte]
        cases hs : ν i with
        | fixed1 => exact absurd hs hne1
        | fixed0 => rfl
        | undec => rfl
      · simp [hic]
  have hf1_cnt : nodeFixed1Count ν₁ = nodeFixed1Count ν + 1 := by
    unfold nodeFixed1Count
    rw [finCount_congr hf1_iff]
    have hup := finCount_update (fun i => ν i == .fixed1) j true
    have hne : (ν j == .fixed1) = false := by rw [hu]; rfl
    simp only [hne, Bool.false_eq_true, ↓reduceIte] at hup; omega
  have hbud : ((K - nodeFixed1Count ν₁ : Nat) : Rat) =
      ((K - nodeFixed1Count ν : Nat) : Rat) - 1 := by
    rw [hf1_cnt]
    have hnat : K - (nodeFixed1Count ν + 1) + 1 = K - nodeFixed1Count ν := by omega
    have hc : (((K - (nodeFixed1Count ν + 1) + 1 : Nat) : Rat)) =
        ((K - nodeFixed1Count ν : Nat) : Rat) := congrArg (fun n : Nat => (n : Rat)) hnat
    rw [Rat.natCast_add] at hc; grind
  have hf1_sum : finSum (fun i => if ν₁ i = .fixed1 then g i else 0) -
      finSum (fun i => if ν i = .fixed1 then g i else 0) = g j := by
    rw [← finSum_sub]
    have hc : finSum (fun i => (if ν₁ i = .fixed1 then g i else 0) -
        (if ν i = .fixed1 then g i else 0)) =
        finSum (fun i => if i = j then g j else 0) := by
      refine finSum_congr fun i => ?_
      by_cases hij : i = j
      · subst hij; dsimp only [ν₁]; unfold branchClusterFix1
        have hn1 : ¬(ν i = .fixed1) := by rw [hu]; decide
        simp only [↓reduceIte, hn1]; grind
      · simp only [hij, ↓reduceIte]; dsimp only [ν₁]; unfold branchClusterFix1
        simp only [hij, ↓reduceIte]
        by_cases hic : compId i = compId j
        · have hne1 := hno_f1_in_c i hic
          have h01 : NodeState.fixed0 ≠ .fixed1 := by decide
          simp only [hic, ↓reduceIte, hne1, h01]; grind
        · simp only [hic, ↓reduceIte]; grind
    rw [hc, finSum_ite_eq]
  have hcg_other : ∀ c' : Fin nComp, c' ≠ c →
      clusterGain compId ν₁ g c' = clusterGain compId ν g c' := by
    intro c' hne
    unfold clusterGain
    have hhas : clusterHasFixed1 compId ν₁ c' = clusterHasFixed1 compId ν c' := by
      unfold clusterHasFixed1
      suffices hfn : (fun i : Fin p => (compId i == c') && (ν₁ i == .fixed1)) =
          (fun i : Fin p => (compId i == c') && (ν i == .fixed1)) by rw [hfn]
      funext i; dsimp only [ν₁]; unfold branchClusterFix1
      by_cases hij : i = j
      · subst hij; have hne' : (compId i == c') = false := by simp [c, Ne.symm hne]
        simp [hne']
      · simp only [hij, ↓reduceIte]
        by_cases hic : compId i = c
        · have hne' : (compId i == c') = false := by simp [hic, Ne.symm hne]
          simp [hne']
        · simp [hic, c]
    rw [hhas]
    split
    · rfl
    · refine foldl_max_congr (List.finRange p) _ _ g g 0 (fun i _ => ?_) (fun _ _ _ => rfl)
      dsimp only [ν₁]; unfold branchClusterFix1
      by_cases hij : i = j
      · subst hij; have hne' : (compId i == c') = false := by simp [c, Ne.symm hne]
        simp [hne']
      · simp only [hij, ↓reduceIte]
        by_cases hic : compId i = c
        · have hne' : (compId i == c') = false := by simp [hic, Ne.symm hne]
          simp [hne']
        · simp [hic, c]
  have hcg_c : clusterGain compId ν₁ g c = 0 := by
    unfold clusterGain
    have hhas1 : clusterHasFixed1 compId ν₁ c = true := by
      unfold clusterHasFixed1
      rw [List.any_eq_true]
      exact ⟨j, List.mem_finRange j, by dsimp only [ν₁, c]; simp [branchClusterFix1]⟩
    simp [hhas1]
  have hdiff_cl : finSum (fun c' : Fin nComp => max 0 (clusterGain compId ν₁ g c' - μ)) -
      finSum (fun c' : Fin nComp => max 0 (clusterGain compId ν g c' - μ)) =
      -max 0 (clusterGain compId ν g c - μ) := by
    rw [← finSum_sub]
    have hc : finSum (fun c' : Fin nComp =>
        max 0 (clusterGain compId ν₁ g c' - μ) - max 0 (clusterGain compId ν g c' - μ)) =
        finSum (fun c' : Fin nComp =>
          if c' = c then -max 0 (clusterGain compId ν g c - μ) else 0) := by
      refine finSum_congr fun c' => ?_
      by_cases hcc : c' = c
      · subst hcc; simp only [↓reduceIte, hcg_c]
        rw [rat_max_zero_nonpos (by grind)]; grind
      · simp only [hcc, ↓reduceIte, hcg_other c' hcc]; grind
    rw [hc, finSum_ite_eq]
  unfold cardClusterDualForce1 L0BwenProb.cardClusterDualObj
  have hmax_eq := rat_add_max_zero (clusterGain compId ν g c) μ
  change dot P.y θ - 1 / 2 * normSq θ - ((K - nodeFixed1Count ν₁ : Nat) : Rat) * μ -
      finSum (fun i => if ν₁ i = .fixed1 then g i else 0) -
      finSum (fun c' => max 0 (clusterGain compId ν₁ g c' - μ)) = _
  rw [hbud]; dsimp only [c, g] at *; grind

/-- Lift of `l0_card_cluster_mu_weak_duality` to any `[ArchimedeanField R]`. -/
public theorem l0_el0ps_cluster_mu_weak_duality_R {R : Type u} [ArchimedeanField R]
    {m p nComp : Nat} (P : L0BwenProb m p) (compId : Fin p → Fin nComp)
    {ν : Fin p → NodeState} {K : Nat} {β : Fin p → R}
    (hβ : P.toBwenProblem.BoxFeasR β) (hcons : ConsistentR ν β)
    (hcomp : CompDistinctFeasR compId β) (hcard : supportSizeR β ≤ K)
    (θ : RVec m) {μ : Rat} (hμ : 0 ≤ μ) :
    ofRat (R := R) (P.cardClusterDualObj compId ν K θ μ) ≤ P.objR β := by
  apply le_of_forall_pos_lt; intro ε hε
  have hme0 : MinEffectFeasR (R := R) 0 β := fun j =>
    Or.inr (by rw [ofRat_zero]; exact absR_nonneg (β j))
  rcases P.exists_rat_approx_same_supp (R := R) Rat.le_refl β hβ hme0 hε with
    ⟨q, hq_feas, hq_supp, hq_card_eq, _, hnear⟩
  have hq_cons : Consistent ν q := consistent_of_supp_iff hcons hq_supp
  have hq_comp : CompDistinctFeas compId q := compDistinct_of_supp_iff hcomp hq_supp
  have hq_card : supportCount q ≤ K := by rw [hq_card_eq]; exact hcard
  have hwd := (P.l0_card_cluster_mu_weak_duality compId hq_feas hq_cons hq_comp hq_card θ hμ)
  have hbd : ofRat (R := R) (P.cardClusterDualObj compId ν K θ μ) ≤
      P.objR (fun j => ofRat (q j)) := by
    rw [P.objR_ofRat]; exact ofRat_le (Rat.le_trans hwd.1 hwd.2)
  have := le_absR (P.objR (fun j => ofRat (q j)) - P.objR β); grind

public section

/-- **`EL0PS-1` Theorem 1 (`ℚ^p`) — `COMP_DISTINCT` Cluster `FIX0` Screening Soundness:**
Under `CompDistinctFeas compId β`, if undecided `j` has `cutoff < cardClusterDualForce1`
(forcing `j` active pushes the cluster lower bound strictly above `cutoff`), then every
node-feasible `β` with `P.primalL0Obj β ≤ cutoff` satisfies `β j = 0`! -/
public theorem l0_el0ps_cluster_fix0_sound {m p nComp : Nat} (P : L0BwenProb m p)
    (compId : Fin p → Fin nComp) {ν : Fin p → NodeState} {K : Nat} {β : RVec p}
    {θ : RVec m} {μ cutoff : Rat}
    (hβ : P.BoxFeas β) (hcons : Consistent ν β) (hcomp : CompDistinctFeas compId β)
    (hcard : supportCount β ≤ K) (hμ : 0 ≤ μ) (hU : P.primalL0Obj β ≤ cutoff)
    (j : Fin p) (hu : ν j = .undec)
    (hscr : cutoff < cardClusterDualForce1 P compId ν K θ μ j) :
    β j = 0 := by
  by_cases h0 : β j = 0
  · exact h0
  · exfalso
    have hnf1 : clusterHasFixed1 compId ν (compId j) = false := by
      cases h : clusterHasFixed1 compId ν (compId j) with
      | false => rfl
      | true =>
        exfalso
        unfold clusterHasFixed1 at h
        rw [List.any_eq_true] at h
        rcases h with ⟨i, _, hi⟩
        simp only [Bool.and_eq_true, beq_iff_eq] at hi
        have hnz_i : β i ≠ 0 := (hcons i).2 hi.2
        have hne : i ≠ j := fun heq => by rw [heq, hu] at hi; cases hi.2
        rcases hcomp i j hne hi.1 with hzi | hzj
        · exact hnz_i hzi
        · exact h0 hzj
    have hltK : nodeFixed1Count ν < K := by
      have hdec := consistent_supportCount_decomp hcons
      have hpos : 1 ≤ undecActiveCount ν β := by
        by_cases hz : undecActiveCount ν β = 0
        · have hall := (finCount_eq_zero_iff _).mp hz j
          simp [hu, h0] at hall
        · omega
      omega
    have hcons1 : Consistent (branchClusterFix1 compId ν j) β := by
      rcases l0_card_cluster_branch_sound compId hcons hcomp j with hc0 | hc1
      · exfalso
        have hzj : β j = 0 := (hc0 j).1 (by simp [setAssign])
        exact h0 hzj
      · exact hc1
    have hwd := P.l0_card_cluster_mu_weak_duality compId hβ hcons1 hcomp hcard θ hμ
    rw [cardClusterDualObj_branchClusterFix1_eq P compId hltK θ hμ hu hnf1] at hwd
    grind

/-- **`EL0PS-1` Theorem 1 (`[ArchimedeanField R]`) — Cluster `FIX0` Screening Soundness:** -/
public theorem l0_el0ps_cluster_fix0_sound_R {R : Type u} [ArchimedeanField R]
    {m p nComp : Nat} (P : L0BwenProb m p) (compId : Fin p → Fin nComp)
    {ν : Fin p → NodeState} {K : Nat} {β : Fin p → R}
    {θ : RVec m} {μ cutoff : Rat}
    (hβ : P.toBwenProblem.BoxFeasR β) (hcons : ConsistentR ν β)
    (hcomp : CompDistinctFeasR compId β) (hcard : supportSizeR β ≤ K)
    (hμ : 0 ≤ μ) (hU : P.objR β ≤ ofRat cutoff)
    (j : Fin p) (hu : ν j = .undec)
    (hscr : cutoff < cardClusterDualForce1 P compId ν K θ μ j) :
    β j = 0 := by
  by_cases h0 : β j = 0
  · exact h0
  · exfalso
    let η := cardClusterDualForce1 P compId ν K θ μ j - cutoff
    have hη : (0 : R) < ofRat (η / 2) :=
      ofRat_pos (rat_div_pos (by dsimp only [η]; grind) (by decide))
    have hme0 : MinEffectFeasR (R := R) 0 β := fun i =>
      Or.inr (by rw [ofRat_zero]; exact absR_nonneg (β i))
    rcases P.exists_rat_approx_same_supp (R := R) Rat.le_refl β hβ hme0 hη with
      ⟨q, hq_feas, hq_supp, hq_card_eq, _, hnear⟩
    have hq_obj : P.primalL0Obj q ≤ cutoff + η / 2 := by
      have h1 := (absR_lt_iff.mp hnear).2
      rw [P.objR_ofRat] at h1
      have h2 : ofRat (R := R) (P.primalL0Obj q) ≤ ofRat (cutoff + η / 2) := by
        rw [ofRat_add]; grind
      exact (ofRat_le_iff (R := R)).mp h2
    have hq_card : supportCount q ≤ K := by rw [hq_card_eq]; exact hcard
    have hqz := l0_el0ps_cluster_fix0_sound (θ := θ) (μ := μ) (cutoff := cutoff + η / 2)
      P compId hq_feas (consistent_of_supp_iff hcons hq_supp)
      (compDistinct_of_supp_iff hcomp hq_supp) hq_card hμ hq_obj j hu (by dsimp only [η]; grind)
    exact h0 ((hq_supp j).mp hqz)

/-- **`EL0PS-1` Theorem 2 (`[ArchimedeanField R]`) — Cluster `MUST_PICK` Soundness:**
If excluding all undecided members of cluster `c` raises the cluster dual lower bound strictly
above `cutoff`, then EVERY node-feasible `β` over `R` with `P.objR β ≤ ofRat cutoff` activates at
least one free member of `c`! -/
public theorem l0_el0ps_cluster_must_pick_sound_R {R : Type u} [ArchimedeanField R]
    {m p nComp : Nat} (P : L0BwenProb m p) (compId : Fin p → Fin nComp)
    {ν : Fin p → NodeState} {K : Nat} {β : Fin p → R}
    {θ : RVec m} {μ cutoff : Rat}
    (hβ : P.toBwenProblem.BoxFeasR β) (hcons : ConsistentR ν β)
    (hcomp : CompDistinctFeasR compId β) (hcard : supportSizeR β ≤ K)
    (hμ : 0 ≤ μ) (hU : P.objR β ≤ ofRat cutoff)
    (c : Fin nComp)
    (hmp : cutoff < cardClusterDualWithout P compId ν K θ μ c) :
    ∃ j : Fin p, compId j = c ∧ ν j = .undec ∧ β j ≠ 0 := by
  by_cases hex : ∃ j : Fin p, compId j = c ∧ ν j = .undec ∧ β j ≠ 0
  · exact hex
  · exfalso
    have hcons0 : ConsistentR (clusterFixAll0 (fun j => compId j == c) ν) β := by
      intro i; unfold clusterFixAll0
      by_cases hic : compId i = c
      · by_cases hui : ν i = .undec
        · simp only [hic, beq_self_eq_true, hui, Bool.and_self, ↓reduceIte]
          have hzi : β i = 0 := by
            by_cases hz : β i = 0
            · exact hz
            · exact False.elim (hex ⟨i, hic, hui, hz⟩)
          exact ⟨fun _ => hzi, fun hf => by cases hf⟩
        · have hne : (ν i == .undec) = false := by cases hs : ν i <;> simp [hs] at hui ⊢
          simp [hic, hne]; exact hcons i
      · have hne : (compId i == c) = false := by simp [hic]
        simp [hne]; exact hcons i
    have hwd := l0_el0ps_cluster_mu_weak_duality_R P compId hβ hcons0 hcomp hcard θ hμ
    rw [cardClusterDualObj_clusterFixAll0_eq P compId ν K θ hμ c] at hwd
    have hle : cardClusterDualWithout P compId ν K θ μ c ≤ cutoff :=
      (ofRat_le_iff (R := R)).mp (le_trans hwd hU)
    grind

/-- **`EL0PS-1` Theorem 2 (`ℚ^p`) — `COMP_DISTINCT` Cluster `MUST_PICK` Soundness:** -/
public theorem l0_el0ps_cluster_must_pick_sound {m p nComp : Nat} (P : L0BwenProb m p)
    (compId : Fin p → Fin nComp) {ν : Fin p → NodeState} {K : Nat} {β : RVec p}
    {θ : RVec m} {μ cutoff : Rat}
    (hβ : P.BoxFeas β) (hcons : Consistent ν β) (hcomp : CompDistinctFeas compId β)
    (hcard : supportCount β ≤ K) (hμ : 0 ≤ μ) (hU : P.primalL0Obj β ≤ cutoff)
    (c : Fin nComp)
    (hmp : cutoff < cardClusterDualWithout P compId ν K θ μ c) :
    ∃ j : Fin p, compId j = c ∧ ν j = .undec ∧ β j ≠ 0 :=
  l0_el0ps_cluster_must_pick_sound_R (R := Rat) (β := β) P compId
    ((P.toBwenProblem.boxFeasR_ofRat_iff (R := Rat) β).mpr hβ) hcons hcomp
    (by have h : supportSizeR (R := Rat) β = supportCount β :=
          L0BwenProb.supportSizeR_ofRat (R := Rat) β
        exact h ▸ hcard)
    hμ (by have h : P.objR (R := Rat) β = P.primalL0Obj β := P.objR_ofRat (R := Rat) β
           rw [h]; exact hU)
    c hmp

/-- **`EL0PS-1` Corollary 3 (`[ArchimedeanField R]`) — Singleton `FIX1` & Sibling `FIX0`:** -/
public theorem l0_el0ps_cluster_singleton_fix1_sound_R {R : Type u} [ArchimedeanField R]
    {m p nComp : Nat} (P : L0BwenProb m p) (compId : Fin p → Fin nComp)
    {ν : Fin p → NodeState} {K : Nat} {β : Fin p → R}
    {θ : RVec m} {μ cutoff : Rat}
    (hβ : P.toBwenProblem.BoxFeasR β) (hcons : ConsistentR ν β)
    (hcomp : CompDistinctFeasR compId β) (hcard : supportSizeR β ≤ K)
    (hμ : 0 ≤ μ) (hU : P.objR β ≤ ofRat cutoff)
    {c : Fin nComp} {j : Fin p} (hcj : compId j = c) (hu : ν j = .undec)
    (huniq : ∀ j' : Fin p, compId j' = c → ν j' = .undec → j' = j)
    (hmp : cutoff < cardClusterDualWithout P compId ν K θ μ c) :
    β j ≠ 0 ∧ (∀ j' : Fin p, compId j' = c → j' ≠ j → β j' = 0) ∧
      ConsistentR (branchClusterFix1 compId ν j) β := by
  rcases l0_el0ps_cluster_must_pick_sound_R (θ := θ) (μ := μ) (cutoff := cutoff)
      P compId hβ hcons hcomp hcard hμ hU c hmp with
    ⟨j₀, hcj0, hu0, hnz0⟩
  have heq := huniq j₀ hcj0 hu0
  subst heq
  have hsib : ∀ j' : Fin p, compId j' = c → j' ≠ j₀ → β j' = 0 := by
    intro j' hcid hne
    rcases hcomp j' j₀ hne (hcid.trans hcj.symm) with hz' | hz0
    · exact hz'
    · exact absurd hz0 hnz0
  refine ⟨hnz0, hsib, fun i => ?_⟩
  unfold branchClusterFix1
  by_cases hij : i = j₀
  · subst hij; simp only [↓reduceIte]; exact ⟨fun hf => (by cases hf), fun _ => hnz0⟩
  · simp only [hij, ↓reduceIte]
    by_cases hcid : compId i = compId j₀
    · simp only [hcid, ↓reduceIte]
      exact ⟨fun _ => hsib i (hcid.trans hcj) hij, fun hf => (by cases hf)⟩
    · simp only [hcid, ↓reduceIte]; exact hcons i

/-- **`EL0PS-1` Corollary 3 (`ℚ^p`) — Singleton `FIX1` & Sibling `FIX0` Propagation:** -/
public theorem l0_el0ps_cluster_singleton_fix1_sound {m p nComp : Nat} (P : L0BwenProb m p)
    (compId : Fin p → Fin nComp) {ν : Fin p → NodeState} {K : Nat} {β : RVec p}
    {θ : RVec m} {μ cutoff : Rat}
    (hβ : P.BoxFeas β) (hcons : Consistent ν β) (hcomp : CompDistinctFeas compId β)
    (hcard : supportCount β ≤ K) (hμ : 0 ≤ μ) (hU : P.primalL0Obj β ≤ cutoff)
    {c : Fin nComp} {j : Fin p} (hcj : compId j = c) (hu : ν j = .undec)
    (huniq : ∀ j' : Fin p, compId j' = c → ν j' = .undec → j' = j)
    (hmp : cutoff < cardClusterDualWithout P compId ν K θ μ c) :
    β j ≠ 0 ∧ (∀ j' : Fin p, compId j' = c → j' ≠ j → β j' = 0) ∧
      Consistent (branchClusterFix1 compId ν j) β :=
  l0_el0ps_cluster_singleton_fix1_sound_R (R := Rat) (β := β) P compId
    ((P.toBwenProblem.boxFeasR_ofRat_iff (R := Rat) β).mpr hβ) hcons hcomp
    (by have h : supportSizeR (R := Rat) β = supportCount β :=
          L0BwenProb.supportSizeR_ofRat (R := Rat) β
        exact h ▸ hcard)
    hμ (by have h : P.objR (R := Rat) β = P.primalL0Obj β := P.objR_ofRat (R := Rat) β
           rw [h]; exact hU)
    hcj hu huniq hmp

/-- Simultaneous `el0psClusterScreenAssign` satisfies `ScreenRefines` and never increases
`stackCardPotential`. -/
public theorem l0_el0ps_cluster_screen_refines {m p nComp : Nat} (P : L0BwenProb m p)
    (compId : Fin p → Fin nComp) (ν : Fin p → NodeState) (K : Nat) (θ : RVec m)
    (μ cutoff : Rat) :
    ScreenRefines ν (el0psClusterScreenAssign P compId ν K θ μ cutoff) := by
  refine screenRefines_trans (ν₂ := el0psClusterStage1 P compId ν K θ μ cutoff) ?_ ?_
  · intro j; unfold el0psClusterStage1
    cases ν j with
    | fixed0 => exact Or.inl rfl
    | fixed1 => exact Or.inl rfl
    | undec =>
      by_cases h1 : clusterHasFixed1 compId ν (compId j) = true
      · simp [h1]
      · by_cases h2 : K ≤ nodeFixed1Count ν
        · simp [h1, h2]
        · by_cases h3 : cutoff < cardClusterDualForce1 P compId ν K θ μ j
          · simp [h1, h2, h3]
          · simp [h1, h2, h3]
  · intro j; unfold el0psClusterScreenAssign
    cases hs : el0psClusterStage1 P compId ν K θ μ cutoff j with
    | fixed0 => exact Or.inl rfl
    | fixed1 => exact Or.inl rfl
    | undec =>
      dsimp only
      split
      · exact Or.inr ⟨rfl, Or.inr rfl⟩
      · exact Or.inl rfl

public theorem l0_el0ps_cluster_screen_potential_le {m p nComp : Nat} (P : L0BwenProb m p)
    (compId : Fin p → Fin nComp) (ν : Fin p → NodeState) (K : Nat) (θ : RVec m)
    (μ cutoff : Rat) (rest : List (Fin p → NodeState)) :
    stackCardPotential K (el0psClusterScreenAssign P compId ν K θ μ cutoff :: rest) ≤
      stackCardPotential K (ν :: rest) :=
  stackCardPotential_screen K (l0_el0ps_cluster_screen_refines P compId ν K θ μ cutoff) rest

/-- Soundness of simultaneous `el0psClusterScreenAssign` (stage-1 `FIX0` followed by stage-2
singleton `MUST_PICK → FIX1`!). -/
public theorem l0_el0ps_cluster_screen_simultaneous_sound {m p nComp : Nat} (P : L0BwenProb m p)
    (compId : Fin p → Fin nComp) {ν : Fin p → NodeState} {K : Nat} {β : RVec p}
    {θ : RVec m} {μ cutoff : Rat}
    (hβ : P.BoxFeas β) (hcons : Consistent ν β) (hcomp : CompDistinctFeas compId β)
    (hcard : supportCount β ≤ K) (hμ : 0 ≤ μ) (hU : P.primalL0Obj β ≤ cutoff) :
    Consistent (el0psClusterScreenAssign P compId ν K θ μ cutoff) β := by
  let ν₀ := el0psClusterStage1 P compId ν K θ μ cutoff
  have hcons₀ : Consistent ν₀ β := by
    intro j; dsimp only [ν₀]; unfold el0psClusterStage1
    cases hs : ν j with
    | fixed0 => exact ⟨fun _ => (hcons j).1 hs, fun hf => (by cases hf)⟩
    | fixed1 => exact ⟨fun hf => (by cases hf), fun _ => (hcons j).2 hs⟩
    | undec =>
      by_cases h1 : clusterHasFixed1 compId ν (compId j) = true
      · simp only [h1, ↓reduceIte]
        refine ⟨fun _ => ?_, fun hf => (by cases hf)⟩
        unfold clusterHasFixed1 at h1; rw [List.any_eq_true] at h1
        rcases h1 with ⟨i, _, hi⟩
        simp only [Bool.and_eq_true, beq_iff_eq] at hi
        have hnzi := (hcons i).2 hi.2
        have hne : i ≠ j := fun heq => by rw [heq, hs] at hi; cases hi.2
        rcases hcomp i j hne hi.1 with hzi | hzj
        · exact absurd hzi hnzi
        · exact hzj
      · simp only [h1, Bool.false_eq_true, ↓reduceIte]
        by_cases h2 : K ≤ nodeFixed1Count ν
        · simp only [h2, ↓reduceIte]
          have hle1 := consistent_fixed1_le_supportCount hcons
          have heqK : nodeFixed1Count ν = K := by omega
          exact ⟨fun _ => (l0_card_collapse_eq heqK hcons hcard).1 j hs, fun hf => (by cases hf)⟩
        · simp only [h2, ↓reduceIte]
          by_cases h3 : cutoff < cardClusterDualForce1 P compId ν K θ μ j
          · simp only [h3, ↓reduceIte]
            exact ⟨fun _ => l0_el0ps_cluster_fix0_sound P compId hβ hcons hcomp hcard hμ hU j hs h3,
              fun hf => (by cases hf)⟩
          · simp only [h3, ↓reduceIte]; exact ⟨fun hf => (by cases hf), fun hf => (by cases hf)⟩
  have hmp_transfer : ∀ c : Fin nComp,
      cutoff < cardClusterDualWithout P compId ν K θ μ c →
      ∃ j' : Fin p, compId j' = c ∧ ν₀ j' = .undec ∧ β j' ≠ 0 := by
    intro c hmp
    rcases l0_el0ps_cluster_must_pick_sound P compId hβ hcons hcomp hcard hμ hU c hmp with
      ⟨j', hcj', hu', hnz'⟩
    refine ⟨j', hcj', ?_, hnz'⟩
    cases hs0 : ν₀ j' with
    | undec => rfl
    | fixed0 => exact absurd ((hcons₀ j').1 hs0) hnz'
    | fixed1 =>
      exfalso
      have hs0' : el0psClusterStage1 P compId ν K θ μ cutoff j' = .fixed1 := hs0
      revert hs0'
      unfold el0psClusterStage1; rw [hu']; dsimp only
      by_cases h1 : clusterHasFixed1 compId ν (compId j') = true
      · simp [h1]
      · by_cases h2 : K ≤ nodeFixed1Count ν
        · simp [h1, h2]
        · by_cases h3 : cutoff < cardClusterDualForce1 P compId ν K θ μ j'
          · simp [h1, h2, h3]
          · simp [h1, h2, h3]
  intro j; unfold el0psClusterScreenAssign
  cases hs0 : el0psClusterStage1 P compId ν K θ μ cutoff j with
  | fixed0 =>
    have h0 : ν₀ j = .fixed0 := hs0
    exact ⟨fun _ => (hcons₀ j).1 h0, fun hf => (by cases hf)⟩
  | fixed1 =>
    have h1 : ν₀ j = .fixed1 := hs0
    exact ⟨fun hf => (by cases hf), fun _ => (hcons₀ j).2 h1⟩
  | undec =>
    have hu0 : ν₀ j = .undec := hs0
    by_cases hcond : cutoff < cardClusterDualWithout P compId ν K θ μ (compId j) ∧
        (finCount (fun i => (compId i == compId j) &&
          (el0psClusterStage1 P compId ν K θ μ cutoff i == .undec)) == 1) = true
    · simp only [hcond, and_self, ↓reduceIte]
      rcases hmp_transfer (compId j) hcond.1 with ⟨j', hcj', hu0', hnz'⟩
      have hcnt1 : finCount (fun i => (compId i == compId j) && (ν₀ i == .undec)) = 1 := by
        simpa [ν₀] using hcond.2
      have heq_j : j' = j := by
        by_cases hjj : j' = j
        · exact hjj
        · exfalso
          have hdisj : ∀ i : Fin p, (i == j) = true → (i == j') = false := by
            intro i hi; simp only [beq_iff_eq] at hi; subst hi; simp [Ne.symm hjj]
          have hadd := finCount_add_disjoint (fun i : Fin p => i == j)
            (fun i : Fin p => i == j') hdisj
          have h1eq : ∀ x : Fin p, finCount (fun i : Fin p => i == x) = 1 := fun x => by
            have hup := finCount_update (fun (_ : Fin p) => false) x true
            rw [finCount_false] at hup
            rw [finCount_congr (g := fun i => if i = x then true else false)
              (fun i => by by_cases h : i = x <;> simp [h])]
            simp only [Bool.false_eq_true, ↓reduceIte] at hup; omega
          have h1j := h1eq j; have h1j' := h1eq j'
          have hle2 : finCount (fun i : Fin p => (i == j) || (i == j')) ≤
              finCount (fun i => (compId i == compId j) && (ν₀ i == .undec)) := by
            refine finCount_le fun i hi => ?_
            simp only [Bool.or_eq_true, beq_iff_eq] at hi
            rcases hi with rfl | rfl
            · simp [hu0]
            · simp [hcj', hu0']
          omega
      subst heq_j
      exact ⟨fun hf => (by cases hf), fun _ => hnz'⟩
    · simp only [hcond, ↓reduceIte]; exact ⟨fun hf => (by cases hf), fun hf => (by cases hf)⟩

/-- **`EL0PS-1` Top-`M` Rashomon Pool Preservation (`L0TopMCompPoolInv`):**
Applying `el0psClusterScreenAssign` at cutoff `U_M = pool[M - 1].pHi` preserves
`L0TopMCompPoolInv`! -/
public theorem l0_el0ps_cluster_topm_comp_screen {m p nComp : Nat} {P : L0BwenProb m p}
    {compId : Fin p → Fin nComp} {mode : CardMode} {M : Nat} {pool : TopMPool p}
    {tol μ U_M : Rat} {ν : Fin p → NodeState} {rest : List (Fin p → NodeState)}
    (hinv : L0TopMCompPoolInv P compId mode M pool tol (ν :: rest))
    (hthresh : poolThreshold M pool = some U_M) (htol : 0 ≤ tol)
    (θ : RVec m) (hμ : 0 ≤ μ) :
    L0TopMCompPoolInv P compId mode M pool tol
      (el0psClusterScreenAssign P compId ν mode.cap θ μ U_M :: rest) := by
  have ⟨hMpos, _, hUeq⟩ := poolThreshold_eq_some_iff.mp hthresh
  have hfull : pool.len = M := by have := hinv.1.1.1; omega
  refine ⟨hinv.1, fun β hβ hmode hcomp => ?_⟩
  rcases hinv.2 β hβ hmode hcomp with hpool | ⟨b, hb, hcons⟩ | hcut
  · exact Or.inl hpool
  · simp only [List.mem_cons] at hb
    rcases hb with rfl | hrest
    · by_cases hU : P.primalL0Obj β ≤ U_M
      · exact Or.inr (Or.inl ⟨el0psClusterScreenAssign P compId b mode.cap θ μ U_M, by simp,
          l0_el0ps_cluster_screen_simultaneous_sound P compId hβ hcons hcomp
            (cardFeas_le_cap hmode) hμ hU⟩)
      · exact Or.inr (Or.inr ⟨hfull, hMpos, by grind⟩)
    · exact Or.inr (Or.inl ⟨b, List.mem_cons_of_mem _ hrest, hcons⟩)
  · exact Or.inr (Or.inr hcut)

/-- **`EL0PS-1` Top-`M` Rashomon Pool Preservation (`L0TopMPoolInv`):**
Whenever `ν` has at most one non-`fixed0` column per cluster (e.g., singleton clusters or after
`FIX0` elimination of sibling replicates), `el0psClusterScreenAssign` preserves `L0TopMPoolInv`
at cutoff `U_M = pool[M - 1].pHi`! -/
public theorem l0_el0ps_cluster_topm_screen {m p nComp : Nat} {P : L0BwenProb m p}
    {compId : Fin p → Fin nComp} {mode : CardMode} {M : Nat} {pool : TopMPool p}
    {tol μ U_M : Rat} {ν : Fin p → NodeState} {rest : List (Fin p → NodeState)}
    (hinv : L0TopMPoolInv P mode M pool tol (ν :: rest))
    (hsingle : ∀ j₁ j₂ : Fin p, compId j₁ = compId j₂ → ν j₁ ≠ .fixed0 → ν j₂ ≠ .fixed0 → j₁ = j₂)
    (hthresh : poolThreshold M pool = some U_M) (htol : 0 ≤ tol)
    (θ : RVec m) (hμ : 0 ≤ μ) :
    L0TopMPoolInv P mode M pool tol
      (el0psClusterScreenAssign P compId ν mode.cap θ μ U_M :: rest) := by
  have ⟨hMpos, _, hUeq⟩ := poolThreshold_eq_some_iff.mp hthresh
  have hfull : pool.len = M := by have := hinv.1.1; omega
  refine ⟨hinv.1, fun β hβ hmode => ?_⟩
  rcases hinv.2 β hβ hmode with hpool | ⟨b, hb, hcons⟩ | hcut
  · exact Or.inl hpool
  · simp only [List.mem_cons] at hb
    rcases hb with rfl | hrest
    · have hcomp : CompDistinctFeas compId β := by
        intro j₁ j₂ hne hcid
        by_cases h1 : b j₁ = .fixed0
        · exact Or.inl ((hcons j₁).1 h1)
        · by_cases h2 : b j₂ = .fixed0
          · exact Or.inr ((hcons j₂).1 h2)
          · exact absurd (hsingle j₁ j₂ hcid h1 h2) hne
      by_cases hU : P.primalL0Obj β ≤ U_M
      · exact Or.inr (Or.inl ⟨el0psClusterScreenAssign P compId b mode.cap θ μ U_M, by simp,
          l0_el0ps_cluster_screen_simultaneous_sound P compId hβ hcons hcomp
            (cardFeas_le_cap hmode) hμ hU⟩)
      · exact Or.inr (Or.inr ⟨hfull, hMpos, by grind⟩)
    · exact Or.inr (Or.inl ⟨b, List.mem_cons_of_mem _ hrest, hcons⟩)
  · exact Or.inr (Or.inr hcut)

end

/-! ## 2. `EL0PS-3` — Continuous Node-Relaxation Inner Gap-Safe Sphere Screening -/

public theorem nodeRelax_hbox {m p : Nat} (P : L0BwenProb m p)
    (ν : Fin p → NodeState) (j : Fin p) :
    (if ν j = .fixed0 then 0 else P.lo j) ≤ (if ν j = .fixed0 then 0 else P.hi j) := by
  by_cases h : ν j = .fixed0
  · simp [h]
  · simp [h, P.hbox j]

/-- Node continuous / perspective convex relaxation `BwenProblem` restricted to non-`FIXED0`
columns (`FIXED0` columns are pinned to `[0, 0]`; `undec` and `fixed1` columns retain
`[P.lo j, P.hi j]` with `0 ∈ [P.lo j, P.hi j]` and relaxation weights `lpRel, lnRel, rhoRel`). -/
@[expose] public def nodeRelaxBwenProb {m p : Nat} (P : L0BwenProb m p)
    (ν : Fin p → NodeState) (lpRel lnRel rhoRel : RVec p)
    (hlamRel : ∀ j : Fin p, 0 ≤ lpRel j + lnRel j)
    (hrhoRel : ∀ j : Fin p, 0 ≤ rhoRel j)
    (hcurvRel : ∀ j : Fin p, 0 < finSum (fun i => ratSq (P.X i j)) + rhoRel j) :
    BwenProblem m p where
  X := P.X
  y := P.y
  lamPos := lpRel
  lamNeg := lnRel
  rho := rhoRel
  lo := fun j => if ν j = .fixed0 then 0 else P.lo j
  hi := fun j => if ν j = .fixed0 then 0 else P.hi j
  hlam := hlamRel
  hrho := hrhoRel
  hbox := nodeRelax_hbox P ν
  hcurv := hcurvRel

/-- Residual correlation `⟨X[:, j], resR β⟩` of a `BwenProblem` over `[ArchimedeanField R]`. -/
@[expose] public noncomputable def bwenCorrR {R : Type u} [ArchimedeanField R] {m p : Nat}
    (P_rel : BwenProblem m p) (β : Fin p → R) (j : Fin p) : R :=
  finSumR fun i : Fin m => ofRat (P_rel.X i j) * P_rel.resR β i

private theorem bwen_penCoordR_fenchel_ineq {R : Type u} [ArchimedeanField R] {m p : Nat}
    (P_rel : BwenProblem m p) (j : Fin p) (v : Rat) {z : R}
    (hz : ofRat (P_rel.lo j) ≤ z ∧ z ≤ ofRat (P_rel.hi j)) :
    ofRat v * z ≤ P_rel.penCoordR j z + ofRat (P_rel.conjCoord j v) := by
  apply le_of_forall_pos_lt; intro ε hε
  let L : R := absR (ofRat v) + absR (ofRat (P_rel.lamPos j)) + absR (ofRat (P_rel.lamNeg j)) +
    ofRat (P_rel.rho j / 2) * (ofRat 2 * absR z + ofRat 1) + ofRat 1
  have hρ2 : (0 : R) ≤ ofRat (P_rel.rho j / 2) :=
    ofRat_nonneg (rat_div_nonneg (P_rel.hrho j) (by decide))
  have h2z : (0 : R) ≤ ofRat 2 * absR z + ofRat 1 := by
    have := mul_nonneg (le_of_lt (ofRat_two_pos (R := R))) (absR_nonneg z)
    have := le_of_lt (zero_lt_one (R := R)); grind
  have hL_pos : 0 < L := by
    have := absR_nonneg (ofRat (R := R) v)
    have := absR_nonneg (ofRat (R := R) (P_rel.lamPos j))
    have := absR_nonneg (ofRat (R := R) (P_rel.lamNeg j))
    have := mul_nonneg hρ2 h2z; have := zero_lt_one (R := R); dsimp only [L]; grind
  let δ : R := minR (ofRat 1) (ε / L)
  have hδ_pos : 0 < δ := lt_minR zero_lt_one (div_pos hε hL_pos)
  have hδ1 : δ ≤ ofRat 1 := minR_le_left _ _
  rcases exists_rat_approx_in_box (P_rel.lo j) (P_rel.hi j) z hz.1 hz.2 hδ_pos with
    ⟨q, hql, hqh, hqd⟩
  have hqd_le : absR (ofRat (R := R) q - z) ≤ δ := le_of_lt hqd
  have hfq := ofRat_le (R := R) (P_rel.penCoord_fenchel_ineq j v ⟨hql, hqh⟩)
  rw [ofRat_mul, ofRat_add, ← P_rel.penCoordR_ofRat] at hfq
  have hv_diff : ofRat v * z - ofRat v * ofRat q ≤ absR (ofRat v) * δ := by
    have h1 := le_absR (ofRat v * (z - ofRat q))
    rw [absR_mul, absR_sub z (ofRat q)] at h1
    have h2 := mul_le_mul_of_nonneg_left hqd_le (absR_nonneg (ofRat v)); grind
  have hp_diff : P_rel.penCoordR j (ofRat q) - P_rel.penCoordR j z ≤
      (absR (ofRat (P_rel.lamPos j)) + absR (ofRat (P_rel.lamNeg j)) +
        ofRat (P_rel.rho j / 2) * (ofRat 2 * absR z + ofRat 1)) * δ := by
    unfold BwenProblem.penCoordR
    have h1 : ofRat (P_rel.lamPos j) * (posPartR (ofRat q) - posPartR z) ≤
        absR (ofRat (P_rel.lamPos j)) * δ := by
      have ha := le_absR (ofRat (P_rel.lamPos j) * (posPartR (ofRat q) - posPartR z))
      rw [absR_mul] at ha
      have hb := mul_le_mul_of_nonneg_left (le_trans (posPartR_sub_absR_le z (ofRat q)) hqd_le)
        (absR_nonneg (ofRat (P_rel.lamPos j))); grind
    have h2 : ofRat (P_rel.lamNeg j) * (negPartR (ofRat q) - negPartR z) ≤
        absR (ofRat (P_rel.lamNeg j)) * δ := by
      have ha := le_absR (ofRat (P_rel.lamNeg j) * (negPartR (ofRat q) - negPartR z))
      rw [absR_mul] at ha
      have hb := mul_le_mul_of_nonneg_left (le_trans (negPartR_sub_absR_le z (ofRat q)) hqd_le)
        (absR_nonneg (ofRat (P_rel.lamNeg j))); grind
    have h3 : ofRat (P_rel.rho j / 2) * (sqR (ofRat q) - sqR z) ≤
        ofRat (P_rel.rho j / 2) * (ofRat 2 * absR z + ofRat 1) * δ := by
      have hs := le_trans (le_absR (sqR (ofRat q) - sqR z))
        (le_trans (sqR_sub_absR_le z (ofRat q))
          (le_trans (mul_le_mul_of_nonneg_right
              (by grind : ofRat 2 * absR z + absR (ofRat q - z) ≤ ofRat 2 * absR z + ofRat 1)
              (absR_nonneg _))
            (mul_le_mul_of_nonneg_left hqd_le h2z)))
      have hm := mul_le_mul_of_nonneg_left hs hρ2; grind
    grind
  have hLδ : δ * L ≤ ε := (le_div_iff hL_pos).mp (minR_le_right _ _)
  have hstrict : (L - ofRat 1) * δ < L * δ :=
    mul_lt_mul_of_pos_right (by have := zero_lt_one (R := R); grind) hδ_pos
  dsimp only [L] at hLδ hstrict; grind

private theorem bwen_dual_gap_sphere_R {R : Type u} [ArchimedeanField R] {m p : Nat}
    (P_rel : BwenProblem m p) {β_rel : RVec p} {θ_rel : RVec m} {gap_rel : Rat}
    (hβ : P_rel.BoxFeas β_rel) (hgap : P_rel.obj β_rel - P_rel.dualObj θ_rel ≤ gap_rel)
    {βstar : Fin p → R} (hstar : P_rel.BoxFeasR βstar)
    (hmin : ∀ z : Fin p → R, P_rel.BoxFeasR z → P_rel.objR βstar ≤ P_rel.objR z) :
    normSqR (fun i => P_rel.resR βstar i - ofRat (θ_rel i)) ≤ ofRat (2 * gap_rel) := by
  have hadj : finSumR (fun i : Fin m => P_rel.matVecR βstar i * ofRat (θ_rel i)) =
      finSumR (fun j : Fin p => βstar j * ofRat (P_rel.xtVec θ_rel j)) := by
    unfold BwenProblem.matVecR BwenProblem.xtVec BwenProblem.col dot
    have h1 : finSumR (fun i : Fin m =>
          finSumR (fun j : Fin p => ofRat (P_rel.X i j) * βstar j) * ofRat (θ_rel i)) =
        finSumR (fun i : Fin m =>
          finSumR (fun j : Fin p => ofRat (P_rel.X i j) * βstar j * ofRat (θ_rel i))) :=
      finSumR_congr fun i => by
        rw [mul_comm _ (ofRat (θ_rel i)), ← finSumR_mul_left]
        exact finSumR_congr fun j => by grind
    rw [h1, finSumR_swap]
    refine finSumR_congr fun j => ?_
    rw [ofRat_finSum, ← finSumR_mul_left]
    exact finSumR_congr fun i => by rw [ofRat_mul]; grind
  have hsq : ofRat (1 / 2) * normSqR (P_rel.resR βstar) -
      ofRat (dot P_rel.y θ_rel - (1 / 2) * normSq θ_rel) =
      ofRat (1 / 2) * normSqR (fun i => P_rel.resR βstar i - ofRat (θ_rel i)) -
      finSumR (fun j => βstar j * ofRat (P_rel.xtVec θ_rel j)) := by
    rw [ofRat_sub, ofRat_mul, ofRat_normSq]
    have hdot : ofRat (R := R) (dot P_rel.y θ_rel) =
        finSumR (fun i => P_rel.resR βstar i * ofRat (θ_rel i)) +
        finSumR (fun i => P_rel.matVecR βstar i * ofRat (θ_rel i)) := by
      unfold dot BwenProblem.resR; rw [ofRat_finSum, ← finSumR_add]
      exact finSumR_congr fun i => by rw [ofRat_mul]; grind
    have hns : normSqR (fun i => P_rel.resR βstar i - ofRat (θ_rel i)) =
        normSqR (P_rel.resR βstar) -
        ofRat 2 * finSumR (fun i => P_rel.resR βstar i * ofRat (θ_rel i)) +
        normSqR (fun i => ofRat (R := R) (θ_rel i)) := by
      unfold normSqR sqR
      rw [finSumR_congr (g := fun i => P_rel.resR βstar i * P_rel.resR βstar i +
          (-(ofRat 2) * (P_rel.resR βstar i * ofRat (θ_rel i)) +
            ofRat (θ_rel i) * ofRat (θ_rel i))) (fun i => by grind),
        finSumR_add, finSumR_add, finSumR_mul_left]; grind
    have h2h : ofRat (R := R) (1 / 2) * ofRat 2 = ofRat 1 := by
      rw [← ofRat_mul]; exact congrArg ofRat (by grind)
    rw [hns, hdot, hadj]
    have hdist : ofRat (1 / 2) * (normSqR (P_rel.resR βstar) -
        ofRat 2 * finSumR (fun i => P_rel.resR βstar i * ofRat (θ_rel i)) +
        normSqR (fun i => ofRat (θ_rel i))) =
        ofRat (1 / 2) * normSqR (P_rel.resR βstar) -
        (ofRat (1 / 2) * ofRat 2) * finSumR (fun i => P_rel.resR βstar i * ofRat (θ_rel i)) +
        ofRat (1 / 2) * normSqR (fun i => ofRat (θ_rel i)) := by grind
    rw [hdist, h2h, one_mul]; grind
  have hpen_nn : (0 : R) ≤ finSumR (fun j =>
      P_rel.penCoordR j (βstar j) + ofRat (P_rel.conjCoord j (P_rel.xtVec θ_rel j)) -
      βstar j * ofRat (P_rel.xtVec θ_rel j)) :=
    finSumR_nonneg fun j => by
      have hf := bwen_penCoordR_fenchel_ineq P_rel j (P_rel.xtVec θ_rel j) (hstar j); grind
  rw [finSumR_sub, finSumR_add, ← ofRat_finSum] at hpen_nn
  have hlow : ofRat (R := R) (P_rel.dualObj θ_rel) ≤
      P_rel.objR βstar -
      ofRat (1 / 2) * normSqR (fun i => P_rel.resR βstar i - ofRat (θ_rel i)) := by
    unfold BwenProblem.dualObj BwenProblem.objR
    rw [ofRat_sub (dot P_rel.y θ_rel - 1 / 2 * normSq θ_rel)]; grind
  have hopt : P_rel.objR βstar ≤ ofRat (P_rel.obj β_rel) := by
    rw [← P_rel.objR_ofRat]
    exact hmin (fun j => ofRat (β_rel j)) ((P_rel.boxFeasR_ofRat_iff β_rel).mpr hβ)
  have hgapR := ofRat_le (R := R) hgap; rw [ofRat_sub] at hgapR
  have hhalf : ofRat (1 / 2) * normSqR (fun i => P_rel.resR βstar i - ofRat (θ_rel i)) ≤
      ofRat gap_rel := by grind
  have hm := mul_le_mul_of_nonneg_left hhalf (le_of_lt (ofRat_two_pos (R := R)))
  have h2h : ofRat (R := R) 2 * ofRat (1 / 2) = ofRat 1 := by
    rw [← ofRat_mul]; exact congrArg ofRat (by grind)
  rw [← mul_assoc, h2h, one_mul, ← ofRat_mul] at hm; exact hm

public section

/-- **`EL0PS-3` Theorem 1a (`[ArchimedeanField R]`, Pure Squared-Margin Form):**
For any convex node relaxation `P_rel : BwenProblem m p`, feasible `(β_rel, θ_rel)` with
`P_rel.obj β_rel - P_rel.dualObj θ_rel ≤ gap_rel`, and free column `j` (`0 ∈ [lo j, hi j]`) whose
dual-sphere margin clears `2 * gap_rel * colSq j`, EVERY global minimizer `βstar` over `R` satisfies
`βstar j = 0`! -/
public theorem l0_el0ps_inner_sphere_screen_zero_sq_R {R : Type u} [ArchimedeanField R]
    {m p : Nat} (P_rel : BwenProblem m p) {β_rel : RVec p} {θ_rel : RVec m} {gap_rel : Rat}
    (hβ : P_rel.BoxFeas β_rel) (hgap : P_rel.obj β_rel - P_rel.dualObj θ_rel ≤ gap_rel)
    {βstar : Fin p → R} (hstar : P_rel.BoxFeasR βstar)
    (hmin : ∀ z : Fin p → R, P_rel.BoxFeasR z → P_rel.objR βstar ≤ P_rel.objR z)
    (j : Fin p) (h0in : P_rel.lo j ≤ 0 ∧ 0 ≤ P_rel.hi j)
    (hpos : P_rel.xtVec θ_rel j < P_rel.lamPos j)
    (hneg : -P_rel.lamNeg j < P_rel.xtVec θ_rel j)
    (hsqPos : 2 * gap_rel * P_rel.colSq j < ratSq (P_rel.lamPos j - P_rel.xtVec θ_rel j))
    (hsqNeg : 2 * gap_rel * P_rel.colSq j < ratSq (P_rel.xtVec θ_rel j + P_rel.lamNeg j)) :
    βstar j = 0 := by
  have hsph := bwen_dual_gap_sphere_R P_rel hβ hgap hstar hmin
  have hcs := cauchy_schwarz_sqR (R := R) (fun i => ofRat (P_rel.X i j))
    (fun i => P_rel.resR βstar i - ofRat (θ_rel i))
  have hdiff : dotR (fun i => ofRat (P_rel.X i j))
      (fun i => P_rel.resR βstar i - ofRat (θ_rel i)) =
      bwenCorrR P_rel βstar j - ofRat (P_rel.xtVec θ_rel j) := by
    unfold dotR bwenCorrR BwenProblem.xtVec BwenProblem.col dot
    rw [ofRat_finSum, ← finSumR_sub]
    exact finSumR_congr fun i => by rw [ofRat_mul]; grind
  rw [hdiff] at hcs
  have hcol : normSqR (fun i => ofRat (R := R) (P_rel.X i j)) = ofRat (P_rel.colSq j) := by
    unfold BwenProblem.colSq BwenProblem.col; rw [ofRat_normSq]
  rw [hcol] at hcs
  have hbd : sqR (bwenCorrR P_rel βstar j - ofRat (P_rel.xtVec θ_rel j)) ≤
      ofRat (2 * gap_rel * P_rel.colSq j) := by
    have hm := mul_le_mul_of_nonneg_left hsph (ofRat_nonneg (normSq_nonneg (P_rel.col j)))
    unfold BwenProblem.colSq at hcs ⊢; rw [ofRat_mul, mul_comm (ofRat (2 * gap_rel))]; grind
  have hc_lt : bwenCorrR P_rel βstar j < ofRat (P_rel.lamPos j) := by
    by_cases h : bwenCorrR P_rel βstar j < ofRat (P_rel.lamPos j)
    · exact h
    · exfalso
      have habs : absR (ofRat (P_rel.lamPos j) - ofRat (P_rel.xtVec θ_rel j)) ≤
          absR (bwenCorrR P_rel βstar j - ofRat (P_rel.xtVec θ_rel j)) := by
        have hpR := ofRat_lt (R := R) hpos
        rw [absR_of_nonneg (by grind), absR_of_nonneg (by grind)]; grind
      have hsq1 := sqR_le_sqR_of_absR_le habs
      rw [← ofRat_sub, ← ofRat_sq] at hsq1
      have := ofRat_lt (R := R) hsqPos; grind
  have hc_gt : -ofRat (P_rel.lamNeg j) < bwenCorrR P_rel βstar j := by
    by_cases h : -ofRat (P_rel.lamNeg j) < bwenCorrR P_rel βstar j
    · exact h
    · exfalso
      have habs : absR (ofRat (P_rel.xtVec θ_rel j) + ofRat (P_rel.lamNeg j)) ≤
          absR (bwenCorrR P_rel βstar j - ofRat (P_rel.xtVec θ_rel j)) := by
        have hnR := ofRat_lt (R := R) hneg; rw [ofRat_neg] at hnR
        rw [absR_of_nonneg (by grind), absR_of_nonpos (by grind)]; grind
      have hsq1 := sqR_le_sqR_of_absR_le habs
      rw [← ofRat_add, ← ofRat_sq] at hsq1
      have := ofRat_lt (R := R) hsqNeg; grind
  have hset_sub : ∀ z : R,
      P_rel.objR (fun k => if k = j then z else βstar k) - P_rel.objR βstar =
      ofRat (P_rel.colSq j / 2) * sqR (z - βstar j) - bwenCorrR P_rel βstar j * (z - βstar j) +
        (P_rel.penCoordR j z - P_rel.penCoordR j (βstar j)) := by
    intro z; unfold BwenProblem.objR
    have hpen : finSumR (fun k => P_rel.penCoordR k (if k = j then z else βstar k)) -
        finSumR (fun k => P_rel.penCoordR k (βstar k)) =
        P_rel.penCoordR j z - P_rel.penCoordR j (βstar j) := by
      rw [← finSumR_sub]
      rw [finSumR_congr (g := fun k =>
          if k = j then P_rel.penCoordR j z - P_rel.penCoordR j (βstar j) else 0)
        (fun k => by by_cases hkj : k = j <;> simp [hkj] <;> grind), finSumR_ite_eq]
    have hres_i : ∀ i : Fin m, P_rel.resR (fun k => if k = j then z else βstar k) i =
        P_rel.resR βstar i - (z - βstar j) * ofRat (P_rel.X i j) := fun i => by
      unfold BwenProblem.resR BwenProblem.matVecR
      have hd : finSumR (fun k => ofRat (P_rel.X i k) * (if k = j then z else βstar k)) -
          finSumR (fun k => ofRat (P_rel.X i k) * βstar k) =
          ofRat (P_rel.X i j) * z - ofRat (P_rel.X i j) * βstar j := by
        rw [← finSumR_sub]
        rw [finSumR_congr (g := fun k =>
            if k = j then ofRat (P_rel.X i j) * z - ofRat (P_rel.X i j) * βstar j else 0)
          (fun k => by by_cases hkj : k = j <;> simp [hkj] <;> grind), finSumR_ite_eq]
      grind
    have hns : normSqR (P_rel.resR (fun k => if k = j then z else βstar k)) -
        normSqR (P_rel.resR βstar) =
        ofRat (P_rel.colSq j) * sqR (z - βstar j) -
          ofRat 2 * bwenCorrR P_rel βstar j * (z - βstar j) := by
      unfold normSqR bwenCorrR BwenProblem.colSq BwenProblem.col normSq
      rw [ofRat_finSum, ← finSumR_sub, mul_comm _ (sqR (z - βstar j)), ← finSumR_mul_left,
        show ofRat 2 * finSumR (fun i => ofRat (P_rel.X i j) * P_rel.resR βstar i) *
            (z - βstar j) =
          finSumR (fun i => ofRat 2 * (z - βstar j) *
            (ofRat (P_rel.X i j) * P_rel.resR βstar i)) by
          rw [mul_assoc, mul_comm (finSumR _), ← mul_assoc, ← finSumR_mul_left],
        ← finSumR_sub]
      exact finSumR_congr fun i => by rw [hres_i i, ofRat_sq]; unfold sqR; grind
    have h12 : ofRat (R := R) (1 / 2) * ofRat (P_rel.colSq j) = ofRat (P_rel.colSq j / 2) := by
      rw [← ofRat_mul]; exact congrArg ofRat (by grind)
    have h2h : ofRat (R := R) (1 / 2) * ofRat 2 = ofRat 1 := by
      rw [← ofRat_mul]; exact congrArg ofRat (by grind)
    have hfit : ofRat (1 / 2) *
        (normSqR (P_rel.resR (fun k => if k = j then z else βstar k)) -
          normSqR (P_rel.resR βstar)) =
        ofRat (P_rel.colSq j / 2) * sqR (z - βstar j) -
          bwenCorrR P_rel βstar j * (z - βstar j) := by
      rw [hns]
      have hdist : ofRat (1 / 2) * (ofRat (P_rel.colSq j) * sqR (z - βstar j) -
          ofRat 2 * bwenCorrR P_rel βstar j * (z - βstar j)) =
          (ofRat (1 / 2) * ofRat (P_rel.colSq j)) * sqR (z - βstar j) -
          (ofRat (1 / 2) * ofRat 2) * (bwenCorrR P_rel βstar j * (z - βstar j)) := by grind
      rw [hdist, h12, h2h, one_mul]
    grind
  have hcurv_pos : (0 : R) < ofRat (P_rel.curv j) := ofRat_pos (P_rel.curv_pos j)
  have hcurv_half : ofRat (R := R) (P_rel.colSq j / 2) + ofRat (P_rel.rho j / 2) =
      ofRat (P_rel.curv j) / ofRat 2 := by
    rw [← ofRat_add, ← ofRat_div _ 2 (by decide)]; unfold BwenProblem.curv
    exact congrArg ofRat (by grind)
  have hr2 : ofRat (R := R) (P_rel.rho j / 2) * ofRat 2 = ofRat (P_rel.rho j) := by
    rw [← ofRat_mul]; exact congrArg ofRat (by grind)
  by_cases hgt : 0 < βstar j
  · exfalso
    let Δ : R := ofRat (P_rel.lamPos j) - bwenCorrR P_rel βstar j
    have hΔ : 0 < Δ := by dsimp only [Δ]; grind
    let ε : R := minR (βstar j) (Δ / ofRat (P_rel.curv j))
    have hε_pos : 0 < ε := lt_minR hgt (div_pos hΔ hcurv_pos)
    have hε_x : ε ≤ βstar j := minR_le_left _ _
    have hε_c : ε * ofRat (P_rel.curv j) ≤ Δ := (le_div_iff hcurv_pos).mp (minR_le_right _ _)
    let z : R := βstar j - ε
    have hz_feas : P_rel.BoxFeasR (fun k => if k = j then z else βstar k) := fun k => by
      by_cases hkj : k = j
      · subst hkj; simp only [↓reduceIte]
        have hlo0 := ofRat_le (R := R) h0in.1; rw [ofRat_zero] at hlo0
        have hhiS := (hstar k).2; dsimp only [z]; exact ⟨by grind, by grind⟩
      · simp [hkj, hstar k]
    have hopt := hmin _ hz_feas
    have hsub := hset_sub z
    have hpen_z : P_rel.penCoordR j z - P_rel.penCoordR j (βstar j) =
        -ofRat (P_rel.lamPos j) * ε - ofRat (P_rel.rho j) * βstar j * ε +
        ofRat (P_rel.rho j / 2) * sqR ε := by
      unfold BwenProblem.penCoordR posPartR negPartR
      have hx0 : 0 ≤ βstar j := le_of_lt hgt
      have hnx : ¬(βstar j ≤ 0) := by grind
      have hz0 : 0 ≤ z := by dsimp only [z]; grind
      by_cases hze : z ≤ 0
      · simp only [hz0, hze, hx0, hnx, ↓reduceIte]; dsimp only [z]; unfold sqR; grind
      · simp only [hz0, hze, hx0, hnx, ↓reduceIte]; dsimp only [z]; unfold sqR; grind
    have hsq_e : sqR (z - βstar j) = sqR ε := by dsimp only [z]; unfold sqR; grind
    rw [hpen_z, hsq_e] at hsub
    have hrho_nn : 0 ≤ ofRat (P_rel.rho j) * βstar j :=
      mul_nonneg (ofRat_nonneg (P_rel.hrho j)) (le_of_lt hgt)
    have hhalf_Δ : (ofRat (P_rel.curv j) / ofRat 2) * ε ≤ Δ / ofRat 2 := by
      rw [le_div_iff ofRat_two_pos]
      have h1 : (ofRat (P_rel.curv j) / ofRat 2) * ε * ofRat 2 =
          ((ofRat (P_rel.curv j) / ofRat 2) * ofRat 2) * ε := by grind
      rw [h1, div_mul_cancel (by have := ofRat_two_pos (R := R); grind), mul_comm]; exact hε_c
    have hlt_Δ : Δ / ofRat 2 < Δ := by rw [div_lt_iff ofRat_two_pos]; grind
    have hneg_fac : (ofRat (P_rel.colSq j / 2) + ofRat (P_rel.rho j / 2)) * ε -
        Δ - ofRat (P_rel.rho j) * βstar j < 0 := by rw [hcurv_half]; grind
    have hprod := mul_lt_mul_of_pos_right hneg_fac hε_pos; rw [zero_mul] at hprod
    dsimp only [z, Δ] at hsub hprod; unfold sqR at hsub; grind
  · by_cases hlt : βstar j < 0
    · exfalso
      let Δ : R := bwenCorrR P_rel βstar j + ofRat (P_rel.lamNeg j)
      have hΔ : 0 < Δ := by dsimp only [Δ]; grind
      let ε : R := minR (-βstar j) (Δ / ofRat (P_rel.curv j))
      have hε_pos : 0 < ε := lt_minR (by grind) (div_pos hΔ hcurv_pos)
      have hε_x : ε ≤ -βstar j := minR_le_left _ _
      have hε_c : ε * ofRat (P_rel.curv j) ≤ Δ := (le_div_iff hcurv_pos).mp (minR_le_right _ _)
      let z : R := βstar j + ε
      have hz_feas : P_rel.BoxFeasR (fun k => if k = j then z else βstar k) := fun k => by
        by_cases hkj : k = j
        · subst hkj; simp only [↓reduceIte]
          have hhi0 := ofRat_le (R := R) h0in.2; rw [ofRat_zero] at hhi0
          have hloS := (hstar k).1; dsimp only [z]; exact ⟨by grind, by grind⟩
        · simp [hkj, hstar k]
      have hopt := hmin _ hz_feas
      have hsub := hset_sub z
      have hpen_z : P_rel.penCoordR j z - P_rel.penCoordR j (βstar j) =
          -ofRat (P_rel.lamNeg j) * ε + ofRat (P_rel.rho j) * βstar j * ε +
          ofRat (P_rel.rho j / 2) * sqR ε := by
        unfold BwenProblem.penCoordR posPartR negPartR
        have hx0 : βstar j ≤ 0 := le_of_lt hlt
        have hnx : ¬(0 ≤ βstar j) := by grind
        have hz0 : z ≤ 0 := by dsimp only [z]; grind
        by_cases hze : 0 ≤ z
        · simp only [hze, hz0, hnx, hx0, ↓reduceIte]; dsimp only [z]; unfold sqR; grind
        · simp only [hze, hz0, hnx, hx0, ↓reduceIte]; dsimp only [z]; unfold sqR; grind
      have hsq_e : sqR (z - βstar j) = sqR ε := by dsimp only [z]; unfold sqR; grind
      rw [hpen_z, hsq_e] at hsub
      have hrho_nn : 0 ≤ ofRat (P_rel.rho j) * (-βstar j) :=
        mul_nonneg (ofRat_nonneg (P_rel.hrho j)) (by grind)
      have hhalf_Δ : (ofRat (P_rel.curv j) / ofRat 2) * ε ≤ Δ / ofRat 2 := by
        rw [le_div_iff ofRat_two_pos]
        have h1 : (ofRat (P_rel.curv j) / ofRat 2) * ε * ofRat 2 =
            ((ofRat (P_rel.curv j) / ofRat 2) * ofRat 2) * ε := by grind
        rw [h1, div_mul_cancel (by have := ofRat_two_pos (R := R); grind), mul_comm]; exact hε_c
      have hlt_Δ : Δ / ofRat 2 < Δ := by rw [div_lt_iff ofRat_two_pos]; grind
      have hneg_fac : (ofRat (P_rel.colSq j / 2) + ofRat (P_rel.rho j / 2)) * ε -
          Δ + ofRat (P_rel.rho j) * βstar j < 0 := by rw [hcurv_half]; grind
      have hprod := mul_lt_mul_of_pos_right hneg_fac hε_pos; rw [zero_mul] at hprod
      dsimp only [z, Δ] at hsub hprod; unfold sqR at hsub; grind
    · grind

/-- **`EL0PS-3` Theorem 1 (`[ArchimedeanField R]`, Rational Sphere-Radius Form):**
Given `0 ≤ r_sphere` with `2 * gap_rel ≤ ratSq r_sphere` and `0 ≤ cn` with `colSq j ≤ ratSq cn`
(pure rational square form — zero `sqrt`!), if `[⟨X_j, θ_rel⟩ - cn * r_sphere,
⟨X_j, θ_rel⟩ + cn * r_sphere] ⊂ (-lamNeg j, lamPos j)` (implied in particular by
`|⟨X_j, θ_rel⟩| + cn * r_sphere < min (lamPos j) (lamNeg j)`), then `βstar j = 0` at EVERY global
minimizer `βstar` of `P_rel` over `R`! -/
public theorem l0_el0ps_inner_sphere_screen_zero_R {R : Type u} [ArchimedeanField R]
    {m p : Nat} (P_rel : BwenProblem m p) {β_rel : RVec p} {θ_rel : RVec m}
    {gap_rel r_sphere cn : Rat} {j : Fin p}
    (hβ : P_rel.BoxFeas β_rel) (_hgap0 : 0 ≤ gap_rel)
    (hgap : P_rel.obj β_rel - P_rel.dualObj θ_rel ≤ gap_rel)
    (hr0 : 0 ≤ r_sphere) (hrSq : 2 * gap_rel ≤ ratSq r_sphere)
    (hcn0 : 0 ≤ cn) (hcnSq : P_rel.colSq j ≤ ratSq cn)
    {βstar : Fin p → R} (hstar : P_rel.BoxFeasR βstar)
    (hmin : ∀ z : Fin p → R, P_rel.BoxFeasR z → P_rel.objR βstar ≤ P_rel.objR z)
    (h0in : P_rel.lo j ≤ 0 ∧ 0 ≤ P_rel.hi j)
    (hhi : P_rel.xtVec θ_rel j + cn * r_sphere < P_rel.lamPos j)
    (hlo : -P_rel.lamNeg j < P_rel.xtVec θ_rel j - cn * r_sphere) :
    βstar j = 0 := by
  have hcr0 : 0 ≤ cn * r_sphere := Rat.mul_nonneg hcn0 hr0
  have hprod_le : 2 * gap_rel * P_rel.colSq j ≤ ratSq (cn * r_sphere) := by
    have h1 := Rat.mul_le_mul_of_nonneg_right hrSq (normSq_nonneg (P_rel.col j))
    have h2 := Rat.mul_le_mul_of_nonneg_left hcnSq (ratSq_nonneg r_sphere)
    have h3 : ratSq r_sphere * ratSq cn = ratSq (cn * r_sphere) := by unfold ratSq; grind
    unfold BwenProblem.colSq at *; grind
  have hsq_lt : ∀ a b : Rat, 0 ≤ a → a < b → ratSq a < ratSq b := fun a b _ _ => by
    have := rat_mul_pos (by grind : 0 < b - a) (by grind : 0 < b + a)
    unfold ratSq; grind
  have hp1 := hsq_lt _ _ hcr0 (by grind : cn * r_sphere < P_rel.lamPos j - P_rel.xtVec θ_rel j)
  have hn1 := hsq_lt _ _ hcr0 (by grind : cn * r_sphere < P_rel.xtVec θ_rel j + P_rel.lamNeg j)
  exact l0_el0ps_inner_sphere_screen_zero_sq_R P_rel hβ hgap hstar hmin j h0in
    (by grind) (by grind) (by grind) (by grind)

/-- **`EL0PS-3` Theorem 1 (`ℚ^p`) — Inner Gap-Safe Sphere Screening (`BwenProblem`):** -/
public theorem l0_el0ps_inner_sphere_screen_zero {m p : Nat} (P_rel : BwenProblem m p)
    {β_rel βstar : RVec p} {θ_rel : RVec m} {gap_rel r_sphere cn : Rat} {j : Fin p}
    (hβ : P_rel.BoxFeas β_rel) (hgap0 : 0 ≤ gap_rel)
    (hgap : P_rel.obj β_rel - P_rel.dualObj θ_rel ≤ gap_rel)
    (hr0 : 0 ≤ r_sphere) (hrSq : 2 * gap_rel ≤ ratSq r_sphere)
    (hcn0 : 0 ≤ cn) (hcnSq : P_rel.colSq j ≤ ratSq cn)
    (hstar : P_rel.BoxFeas βstar)
    (hmin : ∀ z : RVec p, P_rel.BoxFeas z → P_rel.obj βstar ≤ P_rel.obj z)
    (h0in : P_rel.lo j ≤ 0 ∧ 0 ≤ P_rel.hi j)
    (hhi : P_rel.xtVec θ_rel j + cn * r_sphere < P_rel.lamPos j)
    (hlo : -P_rel.lamNeg j < P_rel.xtVec θ_rel j - cn * r_sphere) :
    βstar j = 0 :=
  l0_el0ps_inner_sphere_screen_zero_R (R := Rat) (βstar := βstar) (j := j)
    P_rel hβ hgap0 hgap hr0 hrSq hcn0 hcnSq
    ((P_rel.boxFeasR_ofRat_iff (R := Rat) βstar).mpr hstar)
    (fun z hz => by
      have h1 : P_rel.objR (R := Rat) βstar = P_rel.obj βstar := P_rel.objR_ofRat (R := Rat) βstar
      have h2 : P_rel.objR (R := Rat) z = P_rel.obj z := P_rel.objR_ofRat (R := Rat) z
      rw [h1, h2]; exact hmin z ((P_rel.boxFeasR_ofRat_iff (R := Rat) z).mp hz))
    h0in hhi hlo

/-- **`EL0PS-3` Node-Relaxation Specialization (`[ArchimedeanField R]`):**
At any BnB node `ν`, for `P_rel := nodeRelaxBwenProb P ν lpRel lnRel rhoRel ...`, any free column
`j` (`ν j ≠ .fixed0`) satisfying `|⟨X_j, θ_rel⟩| + cn * r_sphere` strictly inside
`(-lnRel j, lpRel j)` vanishes at EVERY global minimizer `βstar` of `P_rel` over `R`! -/
public theorem l0_el0ps_node_relax_inner_sphere_screen_zero_R {R : Type u} [ArchimedeanField R]
    {m p : Nat} (P : L0BwenProb m p) (ν : Fin p → NodeState)
    (lpRel lnRel rhoRel : RVec p)
    (hlamRel : ∀ i : Fin p, 0 ≤ lpRel i + lnRel i)
    (hrhoRel : ∀ i : Fin p, 0 ≤ rhoRel i)
    (hcurvRel : ∀ i : Fin p, 0 < finSum (fun k => ratSq (P.X k i)) + rhoRel i)
    {β_rel : RVec p} {θ_rel : RVec m} {gap_rel r_sphere cn : Rat} {j : Fin p}
    (hβ : (nodeRelaxBwenProb P ν lpRel lnRel rhoRel hlamRel hrhoRel hcurvRel).BoxFeas β_rel)
    (hgap0 : 0 ≤ gap_rel)
    (hgap : (nodeRelaxBwenProb P ν lpRel lnRel rhoRel hlamRel hrhoRel hcurvRel).obj β_rel -
      (nodeRelaxBwenProb P ν lpRel lnRel rhoRel hlamRel hrhoRel hcurvRel).dualObj θ_rel ≤ gap_rel)
    (hr0 : 0 ≤ r_sphere) (hrSq : 2 * gap_rel ≤ ratSq r_sphere)
    (hcn0 : 0 ≤ cn) (hcnSq : P.colSq j ≤ ratSq cn)
    {βstar : Fin p → R}
    (hstar : (nodeRelaxBwenProb P ν lpRel lnRel rhoRel hlamRel hrhoRel hcurvRel).BoxFeasR βstar)
    (hmin : ∀ z : Fin p → R,
      (nodeRelaxBwenProb P ν lpRel lnRel rhoRel hlamRel hrhoRel hcurvRel).BoxFeasR z →
      (nodeRelaxBwenProb P ν lpRel lnRel rhoRel hlamRel hrhoRel hcurvRel).objR βstar ≤
        (nodeRelaxBwenProb P ν lpRel lnRel rhoRel hlamRel hrhoRel hcurvRel).objR z)
    (hhi : (P.xtVec θ_rel j).abs + cn * r_sphere < lpRel j)
    (hlo : (P.xtVec θ_rel j).abs + cn * r_sphere < lnRel j) :
    βstar j = 0 := by
  let Prel := nodeRelaxBwenProb P ν lpRel lnRel rhoRel hlamRel hrhoRel hcurvRel
  have h0in : Prel.lo j ≤ 0 ∧ 0 ≤ Prel.hi j := by
    dsimp only [Prel, nodeRelaxBwenProb]
    by_cases h : ν j = .fixed0 <;> simp [h, P.hzero j]
  have hcnSq' : Prel.colSq j ≤ ratSq cn := hcnSq
  have hv_le := rat_le_abs (P.xtVec θ_rel j)
  have hv_neg := rat_neg_le_abs (P.xtVec θ_rel j)
  exact l0_el0ps_inner_sphere_screen_zero_R (j := j) Prel hβ hgap0 hgap hr0 hrSq hcn0 hcnSq'
    hstar hmin h0in (by change P.xtVec θ_rel j + cn * r_sphere < lpRel j; grind)
    (by change -lnRel j < P.xtVec θ_rel j - cn * r_sphere; grind)

/-- **`EL0PS-3` Node-Relaxation Specialization (`ℚ^p`):** -/
public theorem l0_el0ps_node_relax_inner_sphere_screen_zero
    {m p : Nat} (P : L0BwenProb m p) (ν : Fin p → NodeState)
    (lpRel lnRel rhoRel : RVec p)
    (hlamRel : ∀ i : Fin p, 0 ≤ lpRel i + lnRel i)
    (hrhoRel : ∀ i : Fin p, 0 ≤ rhoRel i)
    (hcurvRel : ∀ i : Fin p, 0 < finSum (fun k => ratSq (P.X k i)) + rhoRel i)
    {β_rel βstar : RVec p} {θ_rel : RVec m} {gap_rel r_sphere cn : Rat} {j : Fin p}
    (hβ : (nodeRelaxBwenProb P ν lpRel lnRel rhoRel hlamRel hrhoRel hcurvRel).BoxFeas β_rel)
    (hgap0 : 0 ≤ gap_rel)
    (hgap : (nodeRelaxBwenProb P ν lpRel lnRel rhoRel hlamRel hrhoRel hcurvRel).obj β_rel -
      (nodeRelaxBwenProb P ν lpRel lnRel rhoRel hlamRel hrhoRel hcurvRel).dualObj θ_rel ≤ gap_rel)
    (hr0 : 0 ≤ r_sphere) (hrSq : 2 * gap_rel ≤ ratSq r_sphere)
    (hcn0 : 0 ≤ cn) (hcnSq : P.colSq j ≤ ratSq cn)
    (hstar : (nodeRelaxBwenProb P ν lpRel lnRel rhoRel hlamRel hrhoRel hcurvRel).BoxFeas βstar)
    (hmin : ∀ z : RVec p,
      (nodeRelaxBwenProb P ν lpRel lnRel rhoRel hlamRel hrhoRel hcurvRel).BoxFeas z →
      (nodeRelaxBwenProb P ν lpRel lnRel rhoRel hlamRel hrhoRel hcurvRel).obj βstar ≤
        (nodeRelaxBwenProb P ν lpRel lnRel rhoRel hlamRel hrhoRel hcurvRel).obj z)
    (hhi : (P.xtVec θ_rel j).abs + cn * r_sphere < lpRel j)
    (hlo : (P.xtVec θ_rel j).abs + cn * r_sphere < lnRel j) :
    βstar j = 0 := by
  let Prel := nodeRelaxBwenProb P ν lpRel lnRel rhoRel hlamRel hrhoRel hcurvRel
  exact l0_el0ps_node_relax_inner_sphere_screen_zero_R (R := Rat) (βstar := βstar) (j := j)
    P ν lpRel lnRel rhoRel hlamRel hrhoRel hcurvRel hβ hgap0 hgap hr0 hrSq hcn0 hcnSq
    ((Prel.boxFeasR_ofRat_iff (R := Rat) βstar).mpr hstar)
    (fun z hz => by
      have h1 : Prel.objR (R := Rat) βstar = Prel.obj βstar := Prel.objR_ofRat (R := Rat) βstar
      have h2 : Prel.objR (R := Rat) z = Prel.obj z := Prel.objR_ofRat (R := Rat) z
      rw [h1, h2]; exact hmin z ((Prel.boxFeasR_ofRat_iff (R := Rat) z).mp hz))
    hhi hlo

end

/-! ## 3. `<= std3` Compile-Time Axiom Guards (`EL0PS-1` & `EL0PS-3`) -/

#assert_std3 l0_el0ps_cluster_mu_weak_duality_R
#assert_std3 l0_el0ps_cluster_fix0_sound
#assert_std3 l0_el0ps_cluster_fix0_sound_R
#assert_std3 l0_el0ps_cluster_must_pick_sound
#assert_std3 l0_el0ps_cluster_must_pick_sound_R
#assert_std3 l0_el0ps_cluster_singleton_fix1_sound
#assert_std3 l0_el0ps_cluster_singleton_fix1_sound_R
#assert_std3 l0_el0ps_cluster_screen_refines
#assert_std3 l0_el0ps_cluster_screen_potential_le
#assert_std3 l0_el0ps_cluster_screen_simultaneous_sound
#assert_std3 l0_el0ps_cluster_topm_comp_screen
#assert_std3 l0_el0ps_cluster_topm_screen
#assert_std3 l0_el0ps_inner_sphere_screen_zero_sq_R
#assert_std3 l0_el0ps_inner_sphere_screen_zero_R
#assert_std3 l0_el0ps_inner_sphere_screen_zero
#assert_std3 l0_el0ps_node_relax_inner_sphere_screen_zero_R
#assert_std3 l0_el0ps_node_relax_inner_sphere_screen_zero

end LeanQbe.T.Examples.NumOpt.Spec
