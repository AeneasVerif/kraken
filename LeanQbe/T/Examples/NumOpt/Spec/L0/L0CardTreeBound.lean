/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.NumOpt.Spec.L0.L0CardDuality
import Init.Grind
meta import LeanQbe.T.Native.Std3Guard

/-!
# `NumOpt.Spec.L0CardTreeBound`: Depth-Collapsed Cardinality Subtree Potential & `p_surv` Bounds

Pure Tier-0 (`Init`-only, `0` Mathlib, `<= std3`) combinatorial complexity & termination theory for
cardinality-capped `ℓ₀` Branch-and-Bound (`‖β‖₀ ≤ K`):
1. **Depth-Collapsed Subtree Potential (`cardSubtreeBound u r`)**:
   - Exact base cases `cardSubtreeBound u 0 = 1`, `cardSubtreeBound 0 r = 1`, and Pascal recurrence
     `cardSubtreeBound (u + 1) (r + 1) = 1 + cardSubtreeBound u (r + 1) + cardSubtreeBound u r`.
   - Exact closed form `cardSubtreeBound u r = 2 * binomSum u r - 1`, monotonicity in `(u, r)`,
     strict monotonicity when `r > 0`, and explicit polynomial upper bound
     `binomSum p K ≤ (p + 1) ^ K` (replacing `2 ^ (p + 1) - 1` with polynomial `O(p ^ K)`).
2. **Stack Cardinality Potential (`stackCardPotential`)**:
   - Strict decrease by `≥ 1` on every BnB transition (`pop`, `screen`, exact `-1` on binary
     `branch`, and strictly sharper `≥ 3` decrease on SOS1 whole-cluster branching when `c > 1`).
   - Finite termination within `Φ₀` node expansions (`card_bnb_terminates_within_bound`).
3. **Root-Screened Surviving-Variable Bound (`p_surv`)**:
   - When root screening fixes `p - p_surv` variables via `l0_card_screen_fix0_sound` or
     `l0_card_screen_fix1_sound`, the surviving open-stack invariant holds and every valid BnB
     trace terminates in `≤ cardSubtreeBound p_surv (K - k1_root) ≤ 2 * binomSum p_surv K - 1`
     node expansions (completely independent of ambient dimension `p`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.NumOpt.Spec

/-! ## 1. Depth-Collapsed Cardinality Subtree Potential & Polynomial Bounds -/

/-- Depth-collapsed cardinality subtree potential for `u` undecided variables and remaining
`fixed1` budget `r = K - |S₁|`. -/
@[expose] public def cardSubtreeBound (u r : Nat) : Nat :=
  cardTreeBound u r

public section

public theorem cardSubtreeBound_zero_right (u : Nat) : cardSubtreeBound u 0 = 1 := by
  unfold cardSubtreeBound
  cases u <;> rfl

public theorem cardSubtreeBound_zero_left (r : Nat) : cardSubtreeBound 0 r = 1 := rfl

public theorem cardSubtreeBound_succ_succ (u r : Nat) :
    cardSubtreeBound (u + 1) (r + 1) =
      1 + cardSubtreeBound u (r + 1) + cardSubtreeBound u r := rfl

/-- Exact closed form: `cardSubtreeBound u r = 2 * binomSum u r - 1`. -/
public theorem cardSubtreeBound_eq_two_mul_binomSum_sub_one (u r : Nat) :
    cardSubtreeBound u r = 2 * binomSum u r - 1 :=
  cardTreeBound_eq_two_mul_binomSum_sub_one u r

public theorem cardSubtreeBound_le_two_mul_binomSum (u r : Nat) :
    cardSubtreeBound u r ≤ 2 * binomSum u r := by
  rw [cardSubtreeBound_eq_two_mul_binomSum_sub_one]; omega

public theorem cardSubtreeBound_pos (u r : Nat) : 1 ≤ cardSubtreeBound u r :=
  cardTreeBound_ge_one u r

public theorem cardSubtreeBound_mono_u {u₁ u₂ : Nat} (h : u₁ ≤ u₂) (r : Nat) :
    cardSubtreeBound u₁ r ≤ cardSubtreeBound u₂ r :=
  cardTreeBound_mono_left h r

public theorem cardSubtreeBound_mono_r (u : Nat) {r₁ r₂ : Nat} (h : r₁ ≤ r₂) :
    cardSubtreeBound u r₁ ≤ cardSubtreeBound u r₂ :=
  cardTreeBound_mono_right u h

/-- Strict monotonicity in `u` when `0 < r`: increasing `u` by at least `1` increases
`cardSubtreeBound` by at least `2`. -/
public theorem cardSubtreeBound_strict_mono_u {u₁ u₂ r : Nat} (hu : u₁ < u₂) (hr : 0 < r) :
    cardSubtreeBound u₁ r + 2 ≤ cardSubtreeBound u₂ r := by
  obtain ⟨r', rfl⟩ : ∃ r', r = r' + 1 := ⟨r - 1, by omega⟩
  have hstep : cardSubtreeBound (u₁ + 1) (r' + 1) ≤ cardSubtreeBound u₂ (r' + 1) :=
    cardSubtreeBound_mono_u (by omega) (r' + 1)
  have hrec := cardSubtreeBound_succ_succ u₁ r'
  have hpos := cardSubtreeBound_pos u₁ r'
  omega

/-- Absorption identity `(k + 1) * C(p + 1, k + 1) = (p + 1) * C(p, k)`. -/
public theorem natChoose_mul_succ (p k : Nat) :
    natChoose (p + 1) (k + 1) * (k + 1) = (p + 1) * natChoose p k := by
  induction p generalizing k with
  | zero =>
    cases k with
    | zero => rfl
    | succ k => simp [natChoose]
  | succ p ih =>
    change (natChoose (p + 1) k + natChoose (p + 1) (k + 1)) * (k + 1) =
      (p + 2) * natChoose (p + 1) k
    rw [Nat.add_mul, ih k]
    cases k with
    | zero =>
      simp [natChoose]; omega
    | succ k =>
      have h1 : natChoose (p + 1) (k + 1) * (k + 2) =
          natChoose (p + 1) (k + 1) * (k + 1) + natChoose (p + 1) (k + 1) := by
        rw [Nat.mul_succ]
      rw [h1, ih k]
      change (p + 1) * natChoose p k + natChoose (p + 1) (k + 1) +
          (p + 1) * natChoose p (k + 1) =
        (p + 2) * (natChoose p k + natChoose p (k + 1))
      have hdef : natChoose (p + 1) (k + 1) = natChoose p k + natChoose p (k + 1) := rfl
      rw [hdef]; grind

/-- Elementary polynomial upper bound `C(p, k) ≤ p ^ k`. -/
public theorem natChoose_le_pow (p k : Nat) : natChoose p k ≤ p ^ k := by
  induction k generalizing p with
  | zero => simp [natChoose]
  | succ k ih =>
    cases p with
    | zero => simp [natChoose]
    | succ p =>
      have habs := natChoose_mul_succ p k
      have hle1 : natChoose (p + 1) (k + 1) ≤ natChoose (p + 1) (k + 1) * (k + 1) :=
        Nat.le_mul_of_pos_right _ (Nat.succ_pos k)
      have hih : natChoose p k ≤ p ^ k := ih p
      have hpow : p ^ k ≤ (p + 1) ^ k := Nat.pow_le_pow_left (Nat.le_succ p) k
      have hmul : (p + 1) * natChoose p k ≤ (p + 1) * (p + 1) ^ k :=
        Nat.mul_le_mul_left (p + 1) (Nat.le_trans hih hpow)
      rw [Nat.pow_succ, Nat.mul_comm ((p + 1) ^ k) (p + 1)]
      omega

/-- Explicit polynomial-in-`p` upper bound on the partial binomial sum:
`binomSum p K ≤ (p + 1) ^ K`. -/
public theorem binomSum_le_pow (p K : Nat) : binomSum p K ≤ (p + 1) ^ K := by
  induction K with
  | zero => simp [binomSum]
  | succ K ih =>
    change binomSum p K + natChoose p (K + 1) ≤ (p + 1) ^ (K + 1)
    have hch : natChoose p (K + 1) ≤ p ^ (K + 1) := natChoose_le_pow p (K + 1)
    have hpow : p ^ (K + 1) ≤ p * (p + 1) ^ K := by
      rw [Nat.pow_succ, Nat.mul_comm (p ^ K) p]
      exact Nat.mul_le_mul_left p (Nat.pow_le_pow_left (Nat.le_succ p) K)
    have hexp : (p + 1) ^ (K + 1) = (p + 1) ^ K + p * (p + 1) ^ K := by
      rw [Nat.pow_succ, Nat.mul_add, Nat.mul_one, Nat.mul_comm ((p + 1) ^ K) p]
      omega
    omega

/-- Binomial sum is always bounded by `2 ^ p`. -/
public theorem binomSum_le_two_pow (p K : Nat) : binomSum p K ≤ 2 ^ p := by
  induction p generalizing K with
  | zero =>
    rw [binomSum_zero_left]; decide
  | succ p ih =>
    cases K with
    | zero =>
      simp only [binomSum]
      exact Nat.one_le_pow (p + 1) 2 (by decide)
    | succ K =>
      rw [binomSum_pascal, Nat.pow_succ]
      have h1 := ih (K + 1)
      have h2 := ih K
      omega

/-- Polynomial-in-`p` upper bound on `cardSubtreeBound p K` for fixed cardinality cap `K`:
`cardSubtreeBound p K ≤ 2 * (p + 1) ^ K - 1` (and `≤ 2 * (p + 1) ^ K`). -/
public theorem cardSubtreeBound_le_two_mul_pow (p K : Nat) :
    cardSubtreeBound p K ≤ 2 * (p + 1) ^ K - 1 := by
  rw [cardSubtreeBound_eq_two_mul_binomSum_sub_one]
  have h := binomSum_le_pow p K
  omega

/-- Cardinality subtree bound is always at least as tight as the full binary bound
`2 ^ (p + 1) - 1`. -/
public theorem cardSubtreeBound_le_two_pow_succ_sub_one (p K : Nat) :
    cardSubtreeBound p K ≤ 2 ^ (p + 1) - 1 := by
  rw [cardSubtreeBound_eq_two_mul_binomSum_sub_one, Nat.pow_succ, Nat.mul_comm (2 ^ p) 2]
  have h := binomSum_le_two_pow p K
  omega

end

/-! ## 2. Stack Cardinality Potential & Strict Descent Across All BnB Transitions -/

/-- Remaining cardinality-capped subtree potential for a single BnB node assignment `ν`. -/
@[expose] public def nodeCardPotential {p : Nat} (K : Nat) (ν : Fin p → NodeState) : Nat :=
  cardSubtreeBound (nodeUndecCount ν) (K - nodeFixed1Count ν)

/-- Total remaining cardinality-capped subtree potential across an open DFS stack. -/
@[expose] public def stackCardPotential {p : Nat} (K : Nat)
    (stack : List (Fin p → NodeState)) : Nat :=
  (stack.map (nodeCardPotential K)).sum

/-- Monotone screening refinement: `ν'` leaves fixed variables unchanged and may fix any subset
of undecided variables of `ν` to `fixed0` or `fixed1`. -/
@[expose] public def ScreenRefines {p : Nat} (ν ν' : Fin p → NodeState) : Prop :=
  ∀ j : Fin p, ν' j = ν j ∨ (ν j = .undec ∧ (ν' j = .fixed0 ∨ ν' j = .fixed1))

/-- Whole-cluster SOS1 `fixed0` child: fixes every undecided variable in cluster `C` to `fixed0`. -/
@[expose] public def clusterFixAll0 {p : Nat} (C : Fin p → Bool)
    (ν : Fin p → NodeState) : Fin p → NodeState :=
  fun j => if C j && (ν j == .undec) then .fixed0 else ν j

/-- Whole-cluster SOS1 `fixed1` child: fixes `jStar` to `fixed1` and every other undecided
variable in cluster `C` to `fixed0`. -/
@[expose] public def clusterFixOne1 {p : Nat} (C : Fin p → Bool)
    (ν : Fin p → NodeState) (jStar : Fin p) : Fin p → NodeState :=
  fun j => if j = jStar then .fixed1 else if C j && (ν j == .undec) then .fixed0 else ν j

public section

public theorem stackCardPotential_nil {p : Nat} (K : Nat) :
    stackCardPotential K ([] : List (Fin p → NodeState)) = 0 := rfl

public theorem stackCardPotential_cons {p : Nat} (K : Nat) (ν : Fin p → NodeState)
    (rest : List (Fin p → NodeState)) :
    stackCardPotential K (ν :: rest) =
      cardSubtreeBound (nodeUndecCount ν) (K - nodeFixed1Count ν) +
        stackCardPotential K rest := rfl

public theorem stackCardPotential_root (p K : Nat) :
    stackCardPotential K [fun (_ : Fin p) => NodeState.undec] = cardSubtreeBound p K := by
  simp only [stackCardPotential, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    Nat.add_zero, nodeCardPotential, nodeUndecCount_all_undec, nodeFixed1Count_all_undec,
    Nat.sub_zero]

public theorem stackCardPotential_pos_of_ne_nil {p : Nat} (K : Nat)
    {stack : List (Fin p → NodeState)} (hne : stack ≠ []) :
    1 ≤ stackCardPotential K stack := by
  cases stack with
  | nil => exact absurd rfl hne
  | cons ν rest =>
    rw [stackCardPotential_cons]
    have hpos := cardSubtreeBound_pos (nodeUndecCount ν) (K - nodeFixed1Count ν)
    omega

/-- Popping the top node (`prune`, `infeasible`, `collapse`-and-close, or leaf close) strictly
decreases `stackCardPotential` by at least `1`. -/
public theorem stackCardPotential_pop {p : Nat} (K : Nat) (ν : Fin p → NodeState)
    (rest : List (Fin p → NodeState)) :
    stackCardPotential K rest + 1 ≤ stackCardPotential K (ν :: rest) := by
  rw [stackCardPotential_cons]
  have hpos := cardSubtreeBound_pos (nodeUndecCount ν) (K - nodeFixed1Count ν)
  omega

/-- Collapsing remaining undecided coordinates to `fixed0` never increases `stackCardPotential`. -/
public theorem stackCardPotential_collapse0 {p : Nat} (K : Nat) (ν : Fin p → NodeState)
    (rest : List (Fin p → NodeState)) :
    stackCardPotential K (collapseUndecTo0 ν :: rest) ≤ stackCardPotential K (ν :: rest) := by
  rw [stackCardPotential_cons, stackCardPotential_cons]
  have hu0 : nodeUndecCount (collapseUndecTo0 ν) = 0 := by
    unfold nodeUndecCount
    rw [finCount_eq_zero_iff]
    intro j
    unfold collapseUndecTo0
    cases ν j <;> rfl
  rw [hu0, cardSubtreeBound_zero_left]
  have hpos := cardSubtreeBound_pos (nodeUndecCount ν) (K - nodeFixed1Count ν)
  omega

/-- Collapsing remaining undecided coordinates to `fixed1` never increases `stackCardPotential`. -/
public theorem stackCardPotential_collapse1 {p : Nat} (K : Nat) (ν : Fin p → NodeState)
    (rest : List (Fin p → NodeState)) :
    stackCardPotential K (collapseUndecTo1 ν :: rest) ≤ stackCardPotential K (ν :: rest) := by
  rw [stackCardPotential_cons, stackCardPotential_cons]
  have hu0 : nodeUndecCount (collapseUndecTo1 ν) = 0 := by
    unfold nodeUndecCount
    rw [finCount_eq_zero_iff]
    intro j
    unfold collapseUndecTo1
    cases ν j <;> rfl
  rw [hu0, cardSubtreeBound_zero_left]
  have hpos := cardSubtreeBound_pos (nodeUndecCount ν) (K - nodeFixed1Count ν)
  omega

/-- **Exact Binary Branch Potential Identity (`<= std3`):**
Popping `(u + 1, r + 1)` (i.e., `ν j = .undec` and `nodeFixed1Count ν < K`) and pushing its
`fixed0` child `(u, r + 1)` and `fixed1` child `(u, r)` decreases `stackCardPotential` by
**EXACTLY `1`**. -/
public theorem stackCardPotential_branch {p : Nat} (K : Nat) {ν : Fin p → NodeState}
    {j : Fin p} (hu : ν j = .undec) (hlt : nodeFixed1Count ν < K)
    (rest : List (Fin p → NodeState)) :
    stackCardPotential K (setAssign ν j .fixed0 :: setAssign ν j .fixed1 :: rest) + 1 =
      stackCardPotential K (ν :: rest) := by
  rw [stackCardPotential_cons, stackCardPotential_cons, stackCardPotential_cons]
  have hu0 := nodeUndecCount_setAssign_fixed0 ν j hu
  have hu1 := nodeUndecCount_setAssign_fixed1 ν j hu
  have hf0 := nodeFixed1Count_setAssign_fixed0 ν j hu
  have hf1 := nodeFixed1Count_setAssign_fixed1 ν j hu
  obtain ⟨u', hu'⟩ : ∃ u', nodeUndecCount ν = u' + 1 := ⟨nodeUndecCount ν - 1, by omega⟩
  obtain ⟨r', hr'⟩ : ∃ r', K - nodeFixed1Count ν = r' + 1 :=
    ⟨K - nodeFixed1Count ν - 1, by omega⟩
  have hu0' : nodeUndecCount (setAssign ν j .fixed0) = u' := by omega
  have hu1' : nodeUndecCount (setAssign ν j .fixed1) = u' := by omega
  have hr0' : K - nodeFixed1Count (setAssign ν j .fixed0) = r' + 1 := by omega
  have hr1' : K - nodeFixed1Count (setAssign ν j .fixed1) = r' := by omega
  rw [hu0', hu1', hr0', hr1', hu', hr', cardSubtreeBound_succ_succ]
  omega

/-- Helper: `ScreenRefines` shrinks `nodeUndecCount` and grows `nodeFixed1Count`, with strict
shrinkage whenever at least one undecided variable is fixed. -/
public theorem screenRefines_counts {p : Nat} {ν ν' : Fin p → NodeState}
    (hscr : ScreenRefines ν ν') :
    nodeUndecCount ν' ≤ nodeUndecCount ν ∧
    nodeFixed1Count ν ≤ nodeFixed1Count ν' ∧
    ((∃ j : Fin p, ν j = .undec ∧ ν' j ≠ .undec) → nodeUndecCount ν' < nodeUndecCount ν) ∧
    ((∃ j : Fin p, ν j = .undec ∧ ν' j = .fixed1) → nodeFixed1Count ν < nodeFixed1Count ν') := by
  have hu_le : nodeUndecCount ν' ≤ nodeUndecCount ν := by
    unfold nodeUndecCount
    refine finCount_le fun j hj => ?_
    rcases hscr j with heq | ⟨hu, hf | hf⟩
    · rw [← heq]; exact hj
    · rw [hf] at hj; cases hj
    · rw [hf] at hj; cases hj
  have hf1_le : nodeFixed1Count ν ≤ nodeFixed1Count ν' := by
    unfold nodeFixed1Count
    refine finCount_le fun j hj => ?_
    rcases hscr j with heq | ⟨hu, _⟩
    · rw [heq]; exact hj
    · rw [hu] at hj; cases hj
  refine ⟨hu_le, hf1_le, ?_, ?_⟩
  · rintro ⟨j₀, hu0, hne0⟩
    have hdisj : ∀ j : Fin p, (ν' j == .undec) = true → (j == j₀) = false := by
      intro j hj
      by_cases hjj : j = j₀
      · subst hjj
        have : ν' j = .undec := by simpa using hj
        exact absurd this hne0
      · simp [hjj]
    have hadd := finCount_add_disjoint (fun j => ν' j == .undec) (fun j => j == j₀) hdisj
    have h1 : finCount (fun j : Fin p => j == j₀) = 1 := by
      have hu' := finCount_update (fun (_ : Fin p) => false) j₀ true
      rw [finCount_false] at hu'
      have hc : finCount (fun j : Fin p => j == j₀) =
          finCount (fun i : Fin p => if i = j₀ then true else false) :=
        finCount_congr fun i => by by_cases h : i = j₀ <;> simp [h]
      rw [hc]
      simp only [Bool.false_eq_true, ↓reduceIte] at hu'
      omega
    have hle_or : finCount (fun j => (ν' j == .undec) || (j == j₀)) ≤ nodeUndecCount ν := by
      unfold nodeUndecCount
      refine finCount_le fun j hj => ?_
      simp only [Bool.or_eq_true, beq_iff_eq] at hj ⊢
      rcases hj with hju | rfl
      · rcases hscr j with heq | ⟨hu, hf | hf⟩
        · rw [← heq]; exact hju
        · rw [hf] at hju; cases hju
        · rw [hf] at hju; cases hju
      · exact hu0
    unfold nodeUndecCount at *
    omega
  · rintro ⟨j₀, hu0, hf1⟩
    have hdisj : ∀ j : Fin p, (ν j == .fixed1) = true → (j == j₀) = false := by
      intro j hj
      by_cases hjj : j = j₀
      · subst hjj; rw [hu0] at hj; cases hj
      · simp [hjj]
    have hadd := finCount_add_disjoint (fun j => ν j == .fixed1) (fun j => j == j₀) hdisj
    have h1 : finCount (fun j : Fin p => j == j₀) = 1 := by
      have hu' := finCount_update (fun (_ : Fin p) => false) j₀ true
      rw [finCount_false] at hu'
      have hc : finCount (fun j : Fin p => j == j₀) =
          finCount (fun i : Fin p => if i = j₀ then true else false) :=
        finCount_congr fun i => by by_cases h : i = j₀ <;> simp [h]
      rw [hc]
      simp only [Bool.false_eq_true, ↓reduceIte] at hu'
      omega
    have hle_or : finCount (fun j => (ν j == .fixed1) || (j == j₀)) ≤ nodeFixed1Count ν' := by
      unfold nodeFixed1Count
      refine finCount_le fun j hj => ?_
      simp only [Bool.or_eq_true, beq_iff_eq] at hj ⊢
      rcases hj with hj1 | rfl
      · rcases hscr j with heq | ⟨hu, _⟩
        · rw [heq]; exact hj1
        · rw [hu] at hj1; cases hj1
      · exact hf1
    unfold nodeFixed1Count at *
    omega

/-- **Screening Non-Increase (`<= std3`):**
Screening `s ≥ 0` undecided variables to `fixed0` or `fixed1` never increases `stackCardPotential`
(and strictly shrinks `u` and/or `r` whenever at least one variable is screened). -/
public theorem stackCardPotential_screen {p : Nat} (K : Nat) {ν ν' : Fin p → NodeState}
    (hscr : ScreenRefines ν ν') (rest : List (Fin p → NodeState)) :
    stackCardPotential K (ν' :: rest) ≤ stackCardPotential K (ν :: rest) := by
  rw [stackCardPotential_cons, stackCardPotential_cons]
  have ⟨hu_le, hf1_le, _, _⟩ := screenRefines_counts hscr
  have h1 := cardSubtreeBound_mono_u hu_le (K - nodeFixed1Count ν')
  have h2 := cardSubtreeBound_mono_r (nodeUndecCount ν) (show K - nodeFixed1Count ν' ≤
    K - nodeFixed1Count ν by omega)
  omega

/-- Simultaneous `μ`-shifted cardinality screening (`cardScreenAssign`) satisfies `ScreenRefines`
and never increases `stackCardPotential`. -/
public theorem cardScreenAssign_refines {m p : Nat} (P : L0BwenProb m p)
    (ν : Fin p → NodeState) (θ : RVec m) (μ G : Rat) :
    ScreenRefines ν (P.cardScreenAssign ν θ μ G) := by
  intro j
  unfold L0BwenProb.cardScreenAssign
  cases hs : ν j with
  | fixed0 => exact Or.inl rfl
  | fixed1 => exact Or.inl rfl
  | undec =>
    by_cases h0 : P.conjCoord j (P.xtVec θ j) + G < P.lam0 j + μ
    · simp [h0]
    · by_cases h1 : P.lam0 j + μ + G < P.conjCoord j (P.xtVec θ j)
      · simp [h0, h1]
      · simp [h0, h1]

public theorem stackCardPotential_cardScreenAssign {m p : Nat} (P : L0BwenProb m p)
    (K : Nat) (ν : Fin p → NodeState) (θ : RVec m) (μ G : Rat)
    (rest : List (Fin p → NodeState)) :
    stackCardPotential K (P.cardScreenAssign ν θ μ G :: rest) ≤
      stackCardPotential K (ν :: rest) :=
  stackCardPotential_screen K (cardScreenAssign_refines P ν θ μ G) rest

/-- Screening followed by binary branching decreases `stackCardPotential` by at least `1`. -/
public theorem stackCardPotential_screen_branch {p : Nat} (K : Nat)
    {ν ν' : Fin p → NodeState} {j : Fin p}
    (hscr : ScreenRefines ν ν') (hu : ν' j = .undec) (hlt : nodeFixed1Count ν' < K)
    (rest : List (Fin p → NodeState)) :
    stackCardPotential K (setAssign ν' j .fixed0 :: setAssign ν' j .fixed1 :: rest) + 1 ≤
      stackCardPotential K (ν :: rest) := by
  have h1 := stackCardPotential_branch K hu hlt rest
  have h2 := stackCardPotential_screen K hscr rest
  omega

/-- **SOS1 Whole-Cluster Branch Potential Theorem (`<= std3`):**
For a cluster `C : Fin p → Bool` containing an undecided representative `jStar` (`C jStar = true`,
`ν jStar = .undec`) with `nodeFixed1Count ν < K`, let `c` be the number of undecided variables in
`C`. Fixing all `c` to `fixed0` on one child (`clusterFixAll0`) and `jStar → fixed1` plus the
other `c - 1` to `fixed0` on the other child (`clusterFixOne1`):
1. shrinks `nodeUndecCount` by `c ≥ 1` on BOTH children,
2. decreases `stackCardPotential` by at least `1`, and
3. is **strictly sharper** when `c ≥ 2`: decreases `stackCardPotential` by at least `3`! -/
public theorem stackCardPotential_cluster_branch {p : Nat} (K : Nat) (C : Fin p → Bool)
    {ν : Fin p → NodeState} {jStar : Fin p}
    (hC : C jStar = true) (hu : ν jStar = .undec) (hlt : nodeFixed1Count ν < K)
    (rest : List (Fin p → NodeState)) :
    let c := finCount (fun j => C j && (ν j == .undec))
    1 ≤ c ∧
    nodeUndecCount (clusterFixAll0 C ν) + c = nodeUndecCount ν ∧
    nodeFixed1Count (clusterFixAll0 C ν) = nodeFixed1Count ν ∧
    nodeUndecCount (clusterFixOne1 C ν jStar) + c = nodeUndecCount ν ∧
    nodeFixed1Count (clusterFixOne1 C ν jStar) = nodeFixed1Count ν + 1 ∧
    stackCardPotential K (clusterFixAll0 C ν :: clusterFixOne1 C ν jStar :: rest) + 1 ≤
      stackCardPotential K (ν :: rest) ∧
    (2 ≤ c →
      stackCardPotential K (clusterFixAll0 C ν :: clusterFixOne1 C ν jStar :: rest) + 3 ≤
        stackCardPotential K (ν :: rest)) := by
  intro c
  have hc_ge1 : 1 ≤ c := by
    by_cases h0 : c = 0
    · exfalso
      have hall := (finCount_eq_zero_iff _).mp h0 jStar
      simp [hC, hu] at hall
    · omega
  have hu_all0 : nodeUndecCount (clusterFixAll0 C ν) + c = nodeUndecCount ν := by
    have hdisj : ∀ j : Fin p,
        (clusterFixAll0 C ν j == .undec) = true → (C j && (ν j == .undec)) = false := by
      intro j hj
      unfold clusterFixAll0 at hj
      cases hcj : C j <;> cases hnj : ν j <;> simp [hcj, hnj] at hj ⊢
    have hadd := finCount_add_disjoint (fun j => clusterFixAll0 C ν j == .undec)
      (fun j => C j && (ν j == .undec)) hdisj
    have hor : finCount (fun j => (clusterFixAll0 C ν j == .undec) ||
        (C j && (ν j == .undec))) = nodeUndecCount ν := by
      unfold nodeUndecCount
      refine finCount_congr fun j => ?_
      unfold clusterFixAll0
      cases C j <;> cases ν j <;> rfl
    unfold nodeUndecCount at *; dsimp only [c] at *; omega
  have hf1_all0 : nodeFixed1Count (clusterFixAll0 C ν) = nodeFixed1Count ν := by
    unfold nodeFixed1Count
    refine finCount_congr fun j => ?_
    unfold clusterFixAll0
    cases C j <;> cases ν j <;> rfl
  have hu_one1 : nodeUndecCount (clusterFixOne1 C ν jStar) =
      nodeUndecCount (clusterFixAll0 C ν) := by
    unfold nodeUndecCount
    refine finCount_congr fun j => ?_
    unfold clusterFixOne1 clusterFixAll0
    by_cases hjj : j = jStar
    · subst hjj; simp [hC, hu]; rfl
    · simp [hjj]
  have hf1_one1 : nodeFixed1Count (clusterFixOne1 C ν jStar) = nodeFixed1Count ν + 1 := by
    have hc : finCount (fun j => clusterFixOne1 C ν jStar j == .fixed1) =
        finCount (fun j => if j = jStar then true else (ν j == .fixed1)) := by
      refine finCount_congr fun j => ?_
      unfold clusterFixOne1
      by_cases hjj : j = jStar
      · simp [hjj]
      · simp only [hjj, ↓reduceIte]
        cases C j <;> cases ν j <;> rfl
    unfold nodeFixed1Count
    rw [hc]
    have hup := finCount_update (fun j => ν j == .fixed1) jStar true
    have hne : (ν jStar == .fixed1) = false := by rw [hu]; rfl
    simp only [hne, Bool.false_eq_true, ↓reduceIte] at hup
    omega
  obtain ⟨r', hr'⟩ : ∃ r', K - nodeFixed1Count ν = r' + 1 :=
    ⟨K - nodeFixed1Count ν - 1, by omega⟩
  obtain ⟨u', hu'⟩ : ∃ u', nodeUndecCount ν = u' + 1 := ⟨nodeUndecCount ν - 1, by omega⟩
  have hpot_par : cardSubtreeBound (nodeUndecCount ν) (K - nodeFixed1Count ν) =
      1 + cardSubtreeBound u' (r' + 1) + cardSubtreeBound u' r' := by
    rw [hu', hr', cardSubtreeBound_succ_succ]
  have hr0 : K - nodeFixed1Count (clusterFixAll0 C ν) = r' + 1 := by omega
  have hr1 : K - nodeFixed1Count (clusterFixOne1 C ν jStar) = r' := by omega
  have hle_u : nodeUndecCount (clusterFixAll0 C ν) ≤ u' := by omega
  have h0_le : cardSubtreeBound (nodeUndecCount (clusterFixAll0 C ν)) (r' + 1) ≤
      cardSubtreeBound u' (r' + 1) := cardSubtreeBound_mono_u hle_u (r' + 1)
  have h1_le : cardSubtreeBound (nodeUndecCount (clusterFixOne1 C ν jStar)) r' ≤
      cardSubtreeBound u' r' := by
    rw [hu_one1]; exact cardSubtreeBound_mono_u hle_u r'
  refine ⟨hc_ge1, hu_all0, hf1_all0, by omega, hf1_one1, ?_, ?_⟩
  · rw [stackCardPotential_cons, stackCardPotential_cons, stackCardPotential_cons,
      hr0, hr1, hpot_par]
    omega
  · intro hc2
    have hlt_u : nodeUndecCount (clusterFixAll0 C ν) < u' := by omega
    have hstrict := cardSubtreeBound_strict_mono_u hlt_u (show 0 < r' + 1 by omega)
    rw [stackCardPotential_cons, stackCardPotential_cons, stackCardPotential_cons,
      hr0, hr1, hpot_par]
    omega

/-- Compound-replicate branch (`setAssign fixed0` + `branchClusterFix1` from `L0CardDuality`)
decreases `stackCardPotential` by at least `1` whenever cluster `compId j` has no existing
`fixed1` coordinate. -/
public theorem stackCardPotential_branchClusterFix1 {p nComp : Nat}
    (compId : Fin p → Fin nComp) (K : Nat) {ν : Fin p → NodeState} {j : Fin p}
    (hu : ν j = .undec) (hlt : nodeFixed1Count ν < K)
    (hnf1 : clusterHasFixed1 compId ν (compId j) = false)
    (rest : List (Fin p → NodeState)) :
    stackCardPotential K (setAssign ν j .fixed0 :: branchClusterFix1 compId ν j :: rest) + 1 ≤
      stackCardPotential K (ν :: rest) := by
  have hscr : ScreenRefines (setAssign ν j .fixed1) (branchClusterFix1 compId ν j) := by
    intro i
    unfold setAssign branchClusterFix1
    by_cases hij : i = j
    · subst hij; simp
    · simp only [hij, ↓reduceIte]
      by_cases hcid : compId i = compId j
      · simp only [hcid, ↓reduceIte]
        cases hi : ν i with
        | fixed0 => exact Or.inl rfl
        | undec => simp
        | fixed1 =>
          exfalso
          have hany : clusterHasFixed1 compId ν (compId j) = true := by
            unfold clusterHasFixed1
            rw [List.any_eq_true]
            exact ⟨i, List.mem_finRange i, by simp [hcid, hi]⟩
          rw [hnf1] at hany; cases hany
      · simp [hcid]
  have hbr := stackCardPotential_branch K hu hlt rest
  have h1 := stackCardPotential_screen K hscr rest
  rw [stackCardPotential_cons, stackCardPotential_cons] at h1
  rw [stackCardPotential_cons, stackCardPotential_cons, stackCardPotential_cons] at hbr ⊢
  omega

end

/-! ## 3. Abstract BnB Transition Relation & Finite Termination Theorem -/

/-- Valid single-node-expansion transition of a cardinality-capped `ℓ₀` BnB solver. -/
public inductive CardBnbStep {p : Nat} (K : Nat) :
    List (Fin p → NodeState) → List (Fin p → NodeState) → Prop where
  | pop {ν : Fin p → NodeState} {rest : List (Fin p → NodeState)} :
      CardBnbStep K (ν :: rest) rest
  | screenBranch {ν ν' : Fin p → NodeState} {j : Fin p} {rest : List (Fin p → NodeState)}
      (hscr : ScreenRefines ν ν') (hu : ν' j = .undec) (hlt : nodeFixed1Count ν' < K) :
      CardBnbStep K (ν :: rest) (setAssign ν' j .fixed0 :: setAssign ν' j .fixed1 :: rest)
  | clusterBranch {ν ν' : Fin p → NodeState} (C : Fin p → Bool) {jStar : Fin p}
      {rest : List (Fin p → NodeState)}
      (hscr : ScreenRefines ν ν') (hC : C jStar = true)
      (hu : ν' jStar = .undec) (hlt : nodeFixed1Count ν' < K) :
      CardBnbStep K (ν :: rest) (clusterFixAll0 C ν' :: clusterFixOne1 C ν' jStar :: rest)
  | replicateBranch {nComp : Nat} (compId : Fin p → Fin nComp)
      {ν ν' : Fin p → NodeState} {j : Fin p} {rest : List (Fin p → NodeState)}
      (hscr : ScreenRefines ν ν') (hu : ν' j = .undec) (hlt : nodeFixed1Count ν' < K)
      (hnf1 : clusterHasFixed1 compId ν' (compId j) = false) :
      CardBnbStep K (ν :: rest) (setAssign ν' j .fixed0 :: branchClusterFix1 compId ν' j :: rest)

public section

/-- Every valid `CardBnbStep` strictly decreases `stackCardPotential` by at least `1`. -/
public theorem cardBnbStep_potential_lt {p K : Nat} {s₁ s₂ : List (Fin p → NodeState)}
    (hstep : CardBnbStep K s₁ s₂) :
    stackCardPotential K s₂ + 1 ≤ stackCardPotential K s₁ := by
  cases hstep with
  | pop => exact stackCardPotential_pop K _ _
  | screenBranch hscr hu hlt =>
    exact stackCardPotential_screen_branch K hscr hu hlt _
  | @clusterBranch _ _ C _ rest hscr hC hu hlt =>
    have h1 := (stackCardPotential_cluster_branch K C hC hu hlt rest).2.2.2.2.2.1
    have h2 := stackCardPotential_screen K hscr rest
    omega
  | @replicateBranch _ compId _ _ _ rest hscr hu hlt hnf1 =>
    have h1 := stackCardPotential_branchClusterFix1 compId K hu hlt hnf1 rest
    have h2 := stackCardPotential_screen K hscr rest
    omega

/-- Accounting invariant along any `t`-step sequence of valid BnB expansions:
`t + stackCardPotential K (trace t) ≤ stackCardPotential K (trace 0)`. -/
public theorem cardBnb_nodes_add_potential_le {p K : Nat}
    (trace : Nat → List (Fin p → NodeState)) (t : Nat)
    (hsteps : ∀ k < t, CardBnbStep K (trace k) (trace (k + 1))) :
    t + stackCardPotential K (trace t) ≤ stackCardPotential K (trace 0) := by
  induction t with
  | zero => simp
  | succ t ih =>
    have hprev := ih (fun k hk => hsteps k (Nat.lt_trans hk (Nat.lt_succ_self t)))
    have hlast := cardBnbStep_potential_lt (hsteps t (Nat.lt_succ_self t))
    omega

/-- Budget-never-exhausted corollary (cardinality-capped analogue of
`L0Completeness.bnb_nodes_lt_budget_of_open`): while the stack is open and `Φ₀ ≤ maxNodes`,
`nodes < maxNodes` ALWAYS holds. -/
public theorem card_bnb_nodes_lt_budget_of_open {p K nodes maxNodes Φ₀ : Nat}
    {stk : List (Fin p → NodeState)}
    (hinv : nodes + stackCardPotential K stk ≤ Φ₀)
    (hopen : stk ≠ []) (hbud : Φ₀ ≤ maxNodes) :
    nodes < maxNodes := by
  have hpos := stackCardPotential_pos_of_ne_nil K hopen
  omega

/-- **Cardinality BnB Finite Termination Theorem (`<= std3`):**
Starting from ANY initial stack `trace 0` with potential `Φ₀ := stackCardPotential K (trace 0)`,
ANY sequence of valid `CardBnbStep` transitions (staying `[]` once empty) terminates with
empty stack (`[]`) in at most `Φ₀` node expansions! -/
public theorem card_bnb_terminates_within_bound {p K : Nat}
    (trace : Nat → List (Fin p → NodeState))
    (hstep : ∀ t, trace t ≠ [] → CardBnbStep K (trace t) (trace (t + 1)))
    (hdone : ∀ t, trace t = [] → trace (t + 1) = []) :
    trace (stackCardPotential K (trace 0)) = [] ∧
      ∃ t ≤ stackCardPotential K (trace 0), trace t = [] := by
  have hstay : ∀ {a b : Nat}, a ≤ b → trace a = [] → trace b = [] := by
    intro a b hab ha
    induction hab with
    | refl => exact ha
    | @step m _ ih => exact hdone m ih
  suffices hnil : trace (stackCardPotential K (trace 0)) = [] from
    ⟨hnil, stackCardPotential K (trace 0), Nat.le_refl _, hnil⟩
  by_cases hne : trace (stackCardPotential K (trace 0)) = []
  · exact hne
  · exfalso
    have hall : ∀ k < stackCardPotential K (trace 0), trace k ≠ [] := fun k hk h0 =>
      hne (hstay (Nat.le_of_lt hk) h0)
    have hacc := cardBnb_nodes_add_potential_le trace (stackCardPotential K (trace 0))
      (fun k hk => hstep k (hall k hk))
    have hpos := stackCardPotential_pos_of_ne_nil K hne
    omega

/-- Root termination corollary: starting from `[fun _ => .undec]`, ANY valid cardinality BnB trace
terminates in at most `2 * binomSum p K - 1` (`≤ 2 * (p + 1) ^ K`) node expansions. -/
public theorem card_bnb_root_terminates_within_bound {p K : Nat}
    (trace : Nat → List (Fin p → NodeState))
    (hinit : trace 0 = [fun (_ : Fin p) => NodeState.undec])
    (hstep : ∀ t, trace t ≠ [] → CardBnbStep K (trace t) (trace (t + 1)))
    (hdone : ∀ t, trace t = [] → trace (t + 1) = []) :
    trace (2 * binomSum p K - 1) = [] ∧
      (∃ t ≤ 2 * binomSum p K - 1, trace t = []) ∧
      2 * binomSum p K - 1 ≤ 2 * (p + 1) ^ K - 1 := by
  have hpot : stackCardPotential K (trace 0) = 2 * binomSum p K - 1 := by
    rw [hinit, stackCardPotential_root, cardSubtreeBound_eq_two_mul_binomSum_sub_one]
  have hterm := card_bnb_terminates_within_bound trace hstep hdone
  rw [hpot] at hterm
  have hpoly := cardSubtreeBound_le_two_mul_pow p K
  rw [cardSubtreeBound_eq_two_mul_binomSum_sub_one] at hpoly
  exact ⟨hterm.1, hterm.2, hpoly⟩

end

/-! ## 4. Root-Screened Surviving-Variable Bound (`p_surv`) -/

public section

/-- **Combinatorial Root-Screened Surviving-Variable Bound (`<= std3`):**
If a root-screening pass leaves at most `p_surv` undecided variables (`nodeUndecCount ν_root ≤
p_surv`, equivalently `p - p_surv ≤ nodeFixed0Count ν_root + nodeFixed1Count ν_root`), then the
remaining subtree potential is bounded by
`cardSubtreeBound p_surv (K - k1_root) ≤ 2 * binomSum p_surv K - 1 ≤ 2 * (p_surv + 1) ^ K`,
completely independent of the ambient dimension `p`! -/
public theorem root_screened_subtree_bound {p K p_surv : Nat}
    (ν_root : Fin p → NodeState) (hsurv : nodeUndecCount ν_root ≤ p_surv) :
    stackCardPotential K [ν_root] ≤ cardSubtreeBound p_surv (K - nodeFixed1Count ν_root) ∧
    cardSubtreeBound p_surv (K - nodeFixed1Count ν_root) ≤ 2 * binomSum p_surv K - 1 ∧
    2 * binomSum p_surv K - 1 ≤ 2 * (p_surv + 1) ^ K - 1 := by
  have hpot : stackCardPotential K [ν_root] =
      cardSubtreeBound (nodeUndecCount ν_root) (K - nodeFixed1Count ν_root) := by
    simp [stackCardPotential, nodeCardPotential]
  have h1 : cardSubtreeBound (nodeUndecCount ν_root) (K - nodeFixed1Count ν_root) ≤
      cardSubtreeBound p_surv (K - nodeFixed1Count ν_root) :=
    cardSubtreeBound_mono_u hsurv _
  have h2 : cardSubtreeBound p_surv (K - nodeFixed1Count ν_root) ≤
      cardSubtreeBound p_surv K :=
    cardSubtreeBound_mono_r p_surv (Nat.sub_le K (nodeFixed1Count ν_root))
  have h3 := cardSubtreeBound_eq_two_mul_binomSum_sub_one p_surv K
  have h4 := cardSubtreeBound_le_two_mul_pow p_surv K
  rw [hpot]; rw [h3] at h2 h4
  exact ⟨h1, h2, h4⟩

/-- Equivalent fixed-count hypothesis: fixing at least `p - p_surv` variables to `fixed0` or
`fixed1` guarantees `nodeUndecCount ν_root ≤ p_surv`. -/
public theorem nodeUndecCount_le_of_fixed_ge {p p_surv : Nat} (ν_root : Fin p → NodeState)
    (hfixed : p - p_surv ≤ nodeFixed0Count ν_root + nodeFixed1Count ν_root) :
    nodeUndecCount ν_root ≤ p_surv := by
  have hsum := node_counts_sum ν_root
  omega

/-- Exact count of surviving undecided variables after full root `μ`-shifted screening
`P.cardScreenAssign (fun _ => .undec) θ μ G`. -/
public theorem cardScreenAssign_root_undecCount {m p : Nat} (P : L0BwenProb m p)
    (θ : RVec m) (μ G : Rat) :
    nodeUndecCount (P.cardScreenAssign (fun _ => .undec) θ μ G) =
      finCount (fun j : Fin p =>
        !(decide (P.conjCoord j (P.xtVec θ j) + G < P.lam0 j + μ) ||
          decide (P.lam0 j + μ + G < P.conjCoord j (P.xtVec θ j)))) := by
  unfold nodeUndecCount
  refine finCount_congr fun j => ?_
  unfold L0BwenProb.cardScreenAssign
  by_cases h0 : P.conjCoord j (P.xtVec θ j) + G < P.lam0 j + μ
  · simp [h0]
  · by_cases h1 : P.lam0 j + μ + G < P.conjCoord j (P.xtVec θ j)
    · simp [h0, h1]
    · simp [h0, h1]

/-- **End-to-End Root-Screened Soundness & `p_surv` Termination Theorem (`<= std3`):**
Suppose at the root `(fun _ => .undec)` a sound partial screening pass `ν_root` fixes `p - p_surv`
variables via `l0_card_screen_fix0_sound` or `l0_card_screen_fix1_sound` (with `0 ≤ μ`, `0 ≤ tol`,
and `P_hi - D_card(root, K, θ, μ) ≤ G`). Then:
1. `L0CardOpenStackInv P K β_best P_hi tol [ν_root]` holds (zero optimal solutions lost),
2. `stackCardPotential K [ν_root] ≤ cardSubtreeBound p_surv (K - nodeFixed1Count ν_root) ≤
   2 * binomSum p_surv K - 1`, and
3. ANY valid `CardBnbStep` trace from `[ν_root]` terminates with empty stack in at most
   `2 * binomSum p_surv K - 1` (`≤ 2 * (p_surv + 1) ^ K`) node expansions — completely independent
   of full ambient dimension `p`! -/
public theorem l0_card_root_screen_bound_and_terminates {m p K p_surv : Nat}
    (P : L0BwenProb m p) (β_best : RVec p) {P_hi tol μ G : Rat}
    (hfeas : P.BoxFeas β_best) (hcard : supportCount β_best ≤ K)
    (hP : P.primalL0Obj β_best ≤ P_hi) (htol : 0 ≤ tol)
    (θ : RVec m) (hμ : 0 ≤ μ)
    (hG : P_hi - P.cardNodeDualObj (fun _ => .undec) K θ μ ≤ G)
    (ν_root : Fin p → NodeState)
    (hstep : ∀ j : Fin p, ν_root j = .undec ∨
      (ν_root j = .fixed0 ∧ P.conjCoord j (P.xtVec θ j) + G < P.lam0 j + μ) ∨
      (ν_root j = .fixed1 ∧ P.lam0 j + μ + G < P.conjCoord j (P.xtVec θ j)))
    (hfixed : p - p_surv ≤ nodeFixed0Count ν_root + nodeFixed1Count ν_root)
    (trace : Nat → List (Fin p → NodeState))
    (hinit : trace 0 = [ν_root])
    (hbnb : ∀ t, trace t ≠ [] → CardBnbStep K (trace t) (trace (t + 1)))
    (hdone : ∀ t, trace t = [] → trace (t + 1) = []) :
    L0CardOpenStackInv P K β_best P_hi tol [ν_root] ∧
    stackCardPotential K [ν_root] ≤ cardSubtreeBound p_surv (K - nodeFixed1Count ν_root) ∧
    cardSubtreeBound p_surv (K - nodeFixed1Count ν_root) ≤ 2 * binomSum p_surv K - 1 ∧
    trace (2 * binomSum p_surv K - 1) = [] ∧
    (∃ t ≤ 2 * binomSum p_surv K - 1, trace t = []) := by
  have hinv0 := l0_card_stack_init P K β_best P_hi tol hfeas hcard hP
  have hinv := l0_card_stack_screen_partial hinv0 htol θ hμ hG (ν' := ν_root) fun j => by
    rcases hstep j with hu | ⟨hf0, hsc⟩ | ⟨hf1, hsc⟩
    · exact Or.inl hu
    · exact Or.inr (Or.inl ⟨rfl, hf0, hsc⟩)
    · exact Or.inr (Or.inr ⟨rfl, hf1, hsc⟩)
  have hsurv : nodeUndecCount ν_root ≤ p_surv := nodeUndecCount_le_of_fixed_ge ν_root hfixed
  have ⟨hb1, hb2, _⟩ := root_screened_subtree_bound (K := K) ν_root hsurv
  have hterm := card_bnb_terminates_within_bound trace hbnb hdone
  have hstay : ∀ {a b : Nat}, a ≤ b → trace a = [] → trace b = [] := by
    intro a b hab ha
    induction hab with
    | refl => exact ha
    | @step k _ ih => exact hdone k ih
  have hpot_le : stackCardPotential K (trace 0) ≤ 2 * binomSum p_surv K - 1 := by
    rw [hinit]; omega
  rcases hterm.2 with ⟨t, ht_le, ht_nil⟩
  exact ⟨hinv, hb1, hb2, hstay hpot_le hterm.1, ⟨t, Nat.le_trans ht_le hpot_le, ht_nil⟩⟩

end

/-! ## 5. `<= std3` Compile-Time Axiom Guards -/

#assert_std3 cardSubtreeBound_zero_right
#assert_std3 cardSubtreeBound_zero_left
#assert_std3 cardSubtreeBound_succ_succ
#assert_std3 cardSubtreeBound_eq_two_mul_binomSum_sub_one
#assert_std3 cardSubtreeBound_le_two_mul_binomSum
#assert_std3 cardSubtreeBound_mono_u
#assert_std3 cardSubtreeBound_mono_r
#assert_std3 natChoose_le_pow
#assert_std3 binomSum_le_pow
#assert_std3 cardSubtreeBound_le_two_mul_pow
#assert_std3 stackCardPotential_pop
#assert_std3 stackCardPotential_branch
#assert_std3 stackCardPotential_screen
#assert_std3 stackCardPotential_cluster_branch
#assert_std3 stackCardPotential_branchClusterFix1
#assert_std3 cardBnbStep_potential_lt
#assert_std3 card_bnb_nodes_lt_budget_of_open
#assert_std3 card_bnb_terminates_within_bound
#assert_std3 card_bnb_root_terminates_within_bound
#assert_std3 root_screened_subtree_bound
#assert_std3 l0_card_root_screen_bound_and_terminates

end LeanQbe.T.Examples.NumOpt.Spec
