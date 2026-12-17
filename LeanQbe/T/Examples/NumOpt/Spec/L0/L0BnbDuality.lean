/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.NumOpt.Spec.Convex.BwenDuality
meta import LeanQbe.T.Native.Std3Guard

/-!
# `NumOpt.Spec.L0BnbDuality`: Verified Exact `ℓ₀` Branch-and-Bound Duality & Proof-Tree Optimality

Pure Tier-0 (`Init`-only, `0` Mathlib, `<= std3`) exact theory for `ℓ₀`-regularized Box-Constrained
Per-Index-Weighted Elastic Net (`L0BwenProb`) and exhaustive Branch-and-Bound (`L0B1`) proof trees:
1. **Universal `ℓ₀` Fenchel Conjugate Inequality (`l0_fenchel_conj_le`)**:
   For `z ∈ [lo j, hi j]` with `0 ∈ [lo j, hi j]`,
   `v * z - (if z = 0 then 0 else lam0 j) - penCoord j z ≤ max 0 (conjCoord j v - lam0 j)`.
2. **Node Weak Duality (`l0_node_weak_duality`) & Exact Gap Decomposition**:
   For any node partition `assign : Fin p → NodeState` (`undec | fixed0 | fixed1`),
   `nodeDualObj assign θ ≤ primalL0Obj β` for every box-feasible `β` consistent with `assign`,
   with `1`-strong-concavity dual sphere
   `‖res(β) - θ‖₂² ≤ 2 (primalL0Obj β - nodeDualObj assign θ)`.
3. **Simultaneous Node Screening Soundness (`l0_screen_fix0_sound`, `l0_screen_fix1_sound`,
   `l0_screen_simultaneous_sound`, `l0_node_gap_safe_zero`)**:
   Sound simultaneous fixing of undecided coordinates to `fixed0` or `fixed1` from the node gap
   decomposition and `1`-strong-concavity dual sphere.
4. **Exhaustive BnB Proof-Tree Global `ℓ₀`-Optimality (`l0_bnb_tree_global_opt`)**:
   If node `0` is certified under `fun _ => .undec` with `P_hi ≥ primalL0Obj β_best`, then for
   EVERY box-feasible `β`, `primalL0Obj β_best - primalL0Obj β ≤ tol`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.NumOpt.Spec

private local instance : Std.Associative (α := Rat) (· + ·) := ⟨Rat.add_assoc⟩
private local instance : Std.Commutative (α := Rat) (· + ·) := ⟨Rat.add_comm⟩
private local instance : Std.Associative (α := Rat) (· * ·) := ⟨Rat.mul_assoc⟩
private local instance : Std.Commutative (α := Rat) (· * ·) := ⟨Rat.mul_comm⟩

private theorem r_sub_self (a : Rat) : a - a = 0 := by
  rw [Rat.sub_eq_add_neg, Rat.add_neg_cancel]

private theorem r_sub_zero (a : Rat) : a - 0 = a := by
  rw [Rat.sub_eq_add_neg, Rat.neg_zero, Rat.add_zero]

private theorem r_zero_sub (a : Rat) : 0 - a = -a := by
  rw [Rat.sub_eq_add_neg, Rat.zero_add]

private theorem r_neg_sub (a b : Rat) : -(a - b) = b - a := by
  rw [Rat.sub_eq_add_neg, Rat.neg_add, Rat.neg_neg, Rat.add_comm, ← Rat.sub_eq_add_neg]

private theorem r_sub_add_cancel (a b : Rat) : a - b + b = a := by
  rw [Rat.sub_eq_add_neg, Rat.add_assoc, Rat.neg_add_cancel, Rat.add_zero]

private theorem r_add_sub_cancel (a b : Rat) : a + b - b = a := by
  rw [Rat.sub_eq_add_neg, Rat.add_assoc, Rat.add_neg_cancel, Rat.add_zero]

private theorem r_add_le_right {a b : Rat} (h : a ≤ b) (c : Rat) : a + c ≤ b + c :=
  Rat.add_le_add_right.mpr h

private theorem r_add_le_left {a b : Rat} (h : a ≤ b) (c : Rat) : c + a ≤ c + b :=
  Rat.add_le_add_left.mpr h

private theorem r_add_le {a b c d : Rat} (h1 : a ≤ b) (h2 : c ≤ d) : a + c ≤ b + d :=
  Rat.le_trans (r_add_le_right h1 c) (r_add_le_left h2 b)

private theorem r_add_lt_right {a b : Rat} (h : a < b) (c : Rat) : a + c < b + c :=
  Rat.add_lt_add_right.mpr h

private theorem r_sub_nonneg_of_le {a b : Rat} (h : a ≤ b) : 0 ≤ b - a := by
  have := r_add_le_right h (-a)
  rwa [Rat.add_neg_cancel, ← Rat.sub_eq_add_neg] at this

private theorem r_sub_nonpos_of_le {a b : Rat} (h : a ≤ b) : a - b ≤ 0 := by
  have := r_add_le_right h (-b)
  rwa [Rat.add_neg_cancel, ← Rat.sub_eq_add_neg] at this

private theorem r_le_of_sub_nonneg {a b : Rat} (h : 0 ≤ b - a) : a ≤ b := by
  have := r_add_le_right h a
  rwa [Rat.zero_add, r_sub_add_cancel] at this

private theorem r_sub_le {a b c d : Rat} (h1 : a ≤ b) (h2 : d ≤ c) : a - c ≤ b - d := by
  rw [Rat.sub_eq_add_neg, Rat.sub_eq_add_neg]
  exact r_add_le h1 (Rat.neg_le_neg h2)

private theorem r_le_add_of_sub_le {a b c : Rat} (h : a - b ≤ c) : a ≤ c + b := by
  have := r_add_le_right h b; rwa [r_sub_add_cancel] at this

private theorem r_sub_le_of_le_add {a b c : Rat} (h : a ≤ c + b) : a - b ≤ c := by
  have := r_add_le_right h (-b)
  rwa [← Rat.sub_eq_add_neg, ← Rat.sub_eq_add_neg, r_add_sub_cancel] at this

private theorem r_le_add_of_nn_right {a b : Rat} (hb : 0 ≤ b) : a ≤ a + b := by
  have := r_add_le_left hb a; rwa [Rat.add_zero] at this

private theorem r_le_add_of_nn_left {a b : Rat} (ha : 0 ≤ a) : b ≤ a + b := by
  have := r_add_le_right ha b; rwa [Rat.zero_add] at this

private theorem r_sub_mul (a b c : Rat) : (a - b) * c = a * c - b * c := by
  rw [Rat.sub_eq_add_neg, Rat.add_mul, Rat.neg_mul, ← Rat.sub_eq_add_neg]

private theorem r_mul_sub (a b c : Rat) : a * (b - c) = a * b - a * c := by
  rw [Rat.sub_eq_add_neg, Rat.mul_add, Rat.mul_neg, ← Rat.sub_eq_add_neg]

private theorem r_neg_pos {a : Rat} (h : a < 0) : 0 < -a := by
  have := Rat.neg_lt_neg h; rwa [Rat.neg_zero] at this

private theorem r_neg_nonneg {a : Rat} (h : a ≤ 0) : 0 ≤ -a := by
  have := Rat.neg_le_neg h; rwa [Rat.neg_zero] at this

private theorem r_neg_nonpos {a : Rat} (h : 0 ≤ a) : -a ≤ 0 := by
  have := Rat.neg_le_neg h; rwa [Rat.neg_zero] at this

private theorem r_lt_of_le_of_ne {a b : Rat} (hle : a ≤ b) (hne : a ≠ b) : a < b :=
  Rat.not_le.mp fun h => hne (Rat.le_antisymm hle h)

private theorem r_not_le_of_lt {a b : Rat} (h : a < b) : ¬(b ≤ a) := Rat.not_le.mpr h

private theorem r_lt_of_le_lt {a b c : Rat} (h1 : a ≤ b) (h2 : b < c) : a < c :=
  Rat.not_le.mp fun h => Rat.not_le.mpr h2 (Rat.le_trans h h1)

private theorem r_lt_of_lt_le {a b c : Rat} (h1 : a < b) (h2 : b ≤ c) : a < c :=
  Rat.not_le.mp fun h => Rat.not_le.mpr h1 (Rat.le_trans h2 h)

private theorem r_lt_trans {a b c : Rat} (h1 : a < b) (h2 : b < c) : a < c :=
  r_lt_of_lt_le h1 (Rat.le_of_lt h2)

private theorem r_le_of_eq {a b : Rat} (h : a = b) : a ≤ b := h ▸ Rat.le_refl

private theorem r_half_two : (2 : Rat) * (1 / 2) = 1 := by
  rw [Rat.div_def, Rat.one_mul, Rat.mul_inv_cancel 2 (by decide)]

private theorem r_two_eq : (2 : Rat) = 1 + 1 := by
  change ((2 : Nat) : Rat) = ((1 : Nat) : Rat) + ((1 : Nat) : Rat)
  rw [← Rat.natCast_add]

private theorem r_sq_sub_expand (a b : Rat) :
    (a - b) * (a - b) = a * a + ((-2) * (a * b) + b * b) := by
  rw [r_sub_mul, r_mul_sub, r_mul_sub, Rat.mul_comm b a, r_two_eq, Rat.neg_add,
    Rat.add_mul, Rat.neg_mul, Rat.one_mul]
  simp only [Rat.sub_eq_add_neg, Rat.neg_add, Rat.neg_neg]; ac_rfl

/-! ## 1. `L0BwenProb` & Coordinate `ℓ₀` Fenchel Conjugate -/

/-- `ℓ₀`-regularized Box-Constrained Per-Index-Weighted Elastic Net over `Rat`. -/
public structure L0BwenProb (m p : Nat) extends BwenProblem m p where
  lam0 : RVec p
  hlam0 : ∀ j, 0 ≤ lam0 j
  hzero : ∀ j, lo j ≤ 0 ∧ 0 ≤ hi j

/-- Branch-and-Bound node state for a single coordinate. -/
public inductive NodeState where
  | undec
  | fixed0
  | fixed1
  deriving DecidableEq, Repr

/-- Update a single coordinate of a node assignment. -/
@[expose] public def setAssign {p : Nat} (assign : Fin p → NodeState) (j : Fin p)
    (s : NodeState) : Fin p → NodeState :=
  fun i => if i = j then s else assign i

/-- A vector `β` is consistent with a BnB node assignment `assign`. -/
@[expose] public def Consistent {p : Nat} (assign : Fin p → NodeState) (β : RVec p) : Prop :=
  ∀ j, (assign j = .fixed0 → β j = 0) ∧ (assign j = .fixed1 → β j ≠ 0)

namespace L0BwenProb

variable {m p : Nat} (P : L0BwenProb m p)

/-- Per-coordinate `ℓ₀ + BWEN` penalty `(if z = 0 then 0 else lam0 j) + penCoord j z`. -/
@[expose] public def primalL0Coord (j : Fin p) (z : Rat) : Rat :=
  (if z = 0 then 0 else P.lam0 j) + P.penCoord j z

/-- Full `ℓ₀ + BWEN` primal objective:
`0.5 * ‖y - Xβ‖₂² + ∑_j ((if β j = 0 then 0 else lam0 j) + h_j(β j))`. -/
@[expose] public def primalL0Obj (β : RVec p) : Rat :=
  (1 / 2) * normSq (P.res β) + finSum (fun j => P.primalL0Coord j (β j))

/-- Per-coordinate node Fenchel conjugate under `NodeState`:
- `fixed0`: `0` (coordinate fixed to `0`)
- `fixed1`: `conjCoord j v - lam0 j` (`lam0 j` paid unconditionally)
- `undec`:  `max 0 (conjCoord j v - lam0 j)` (tight perspective envelope) -/
@[expose] public def nodeConjCoord (j : Fin p) (s : NodeState) (v : Rat) : Rat :=
  match s with
  | .fixed0 => 0
  | .fixed1 => P.conjCoord j v - P.lam0 j
  | .undec => max 0 (P.conjCoord j v - P.lam0 j)

/-- Node dual lower bound `D_node(assign, θ)`. -/
@[expose] public def nodeDualObj (assign : Fin p → NodeState) (θ : RVec m) : Rat :=
  dot P.y θ - (1 / 2) * normSq θ -
    finSum (fun j => P.nodeConjCoord j (assign j) (P.xtVec θ j))

/-- Node primal-dual gap `primalL0Obj P β - nodeDualObj P assign θ`. -/
@[expose] public def nodeDualGap (assign : Fin p → NodeState) (β : RVec p) (θ : RVec m) : Rat :=
  P.primalL0Obj β - P.nodeDualObj assign θ

/-- Simultaneous node screening map: fixes undecided coordinates whose conjugate gap
strictly certifies `β j = 0` (`fixed0`) or `β j ≠ 0` (`fixed1`). -/
@[expose] public def screenAssign (assign : Fin p → NodeState) (θ : RVec m) (G : Rat) :
    Fin p → NodeState :=
  fun j =>
    match assign j with
    | .undec =>
      if P.conjCoord j (P.xtVec θ j) + G < P.lam0 j then .fixed0
      else if P.lam0 j + G < P.conjCoord j (P.xtVec θ j) then .fixed1
      else .undec
    | s => s

public section

theorem penCoord_zero (j : Fin p) : P.penCoord j 0 = 0 := by
  unfold BwenProblem.penCoord ratPosPart ratNegPart ratSq
  simp only [Rat.le_refl, ↓reduceIte, Rat.neg_zero, Rat.mul_zero, Rat.add_zero]

theorem rat_max_ge_left (a b : Rat) : a ≤ max a b := by
  change a ≤ if a ≤ b then b else a
  by_cases h : a ≤ b
  · simp only [h, ↓reduceIte]
  · simp only [h, ↓reduceIte]; exact Rat.le_refl

theorem rat_max_ge_right (a b : Rat) : b ≤ max a b := by
  change b ≤ if a ≤ b then b else a
  by_cases h : a ≤ b
  · simp only [h, ↓reduceIte]; exact Rat.le_refl
  · simp only [h, ↓reduceIte]; exact Rat.le_of_lt (Rat.not_le.mp h)

/-- **Universal `ℓ₀` Fenchel Conjugate Inequality (`<= std3`):**
For any `z ∈ [lo j, hi j]` (with `0 ∈ [lo j, hi j]` and `h_j(0) = 0`),
`v * z - (if z = 0 then 0 else lam0 j) - penCoord j z ≤ max 0 (conjCoord j v - lam0 j)`. -/
public theorem l0_fenchel_conj_le (j : Fin p) (v z : Rat)
    (hz : P.lo j ≤ z ∧ z ≤ P.hi j) :
    v * z - (if z = 0 then 0 else P.lam0 j) - P.penCoord j z ≤
      max 0 (P.conjCoord j v - P.lam0 j) := by
  by_cases h0 : z = 0
  · subst h0
    rw [P.penCoord_zero j]
    simp only [↓reduceIte, Rat.mul_zero, r_sub_zero]
    exact rat_max_ge_left 0 (P.conjCoord j v - P.lam0 j)
  · simp only [h0, ↓reduceIte]
    have hf := P.toBwenProblem.penCoord_fenchel_ineq j v hz
    have h1 : v * z - P.penCoord j z ≤ P.conjCoord j v :=
      r_sub_le_of_le_add (by rwa [Rat.add_comm] at hf)
    have h2 : v * z - P.lam0 j - P.penCoord j z = v * z - P.penCoord j z - P.lam0 j := by
      simp only [Rat.sub_eq_add_neg]; ac_rfl
    rw [h2]
    exact Rat.le_trans (r_sub_le h1 Rat.le_refl) (rat_max_ge_right 0 (P.conjCoord j v - P.lam0 j))

/-- Per-coordinate node Fenchel inequality under any `NodeState`. -/
public theorem l0_node_coord_fenchel_ineq (j : Fin p) (s : NodeState) (v z : Rat)
    (hz : P.lo j ≤ z ∧ z ≤ P.hi j)
    (hs : (s = .fixed0 → z = 0) ∧ (s = .fixed1 → z ≠ 0)) :
    0 ≤ P.primalL0Coord j z + P.nodeConjCoord j s v - z * v := by
  unfold primalL0Coord nodeConjCoord
  cases s with
  | fixed0 =>
    have hz0 : z = 0 := hs.1 rfl
    subst hz0
    rw [P.penCoord_zero j]
    simp only [↓reduceIte, Rat.add_zero, Rat.zero_mul, r_sub_zero]
    exact Rat.le_refl
  | fixed1 =>
    have hzne : z ≠ 0 := hs.2 rfl
    simp only [hzne, ↓reduceIte]
    have hf := P.toBwenProblem.penCoord_fenchel_ineq j v hz
    have heq : P.lam0 j + P.penCoord j z + (P.conjCoord j v - P.lam0 j) =
        P.penCoord j z + P.conjCoord j v := by
      rw [Rat.sub_eq_add_neg,
        show P.lam0 j + P.penCoord j z + (P.conjCoord j v + -P.lam0 j) =
          (P.lam0 j + -P.lam0 j) + (P.penCoord j z + P.conjCoord j v) by ac_rfl,
        Rat.add_neg_cancel, Rat.zero_add]
    rw [heq, Rat.mul_comm z v]
    exact r_sub_nonneg_of_le hf
  | undec =>
    have hf := P.l0_fenchel_conj_le j v z hz
    have h1 := r_add_le_right hf ((if z = 0 then 0 else P.lam0 j) + P.penCoord j z)
    have hlhs : v * z - (if z = 0 then 0 else P.lam0 j) - P.penCoord j z +
        ((if z = 0 then 0 else P.lam0 j) + P.penCoord j z) = z * v := by
      simp only [Rat.sub_eq_add_neg]
      rw [show v * z + -(if z = 0 then 0 else P.lam0 j) + -P.penCoord j z +
            ((if z = 0 then 0 else P.lam0 j) + P.penCoord j z) =
          z * v + ((-(if z = 0 then 0 else P.lam0 j) + (if z = 0 then 0 else P.lam0 j)) +
            (-P.penCoord j z + P.penCoord j z)) by ac_rfl,
        Rat.neg_add_cancel, Rat.neg_add_cancel, Rat.add_zero, Rat.add_zero]
    rw [hlhs, Rat.add_comm (max 0 _)] at h1
    exact r_sub_nonneg_of_le h1

/-- **Exact Node Primal-Dual Gap Decomposition (`<= std3`):**
`primalL0Obj P β - nodeDualObj P assign θ = ½ ‖res(β) - θ‖₂² + ∑_j Δ_j(β_j, X_jᵀ θ)`. -/
public theorem l0_node_dual_gap_decomp (assign : Fin p → NodeState) (β : RVec p) (θ : RVec m) :
    P.nodeDualGap assign β θ =
      (1 / 2) * normSq (vecSub (P.res β) θ) +
      finSum (fun j => P.primalL0Coord j (β j) +
        P.nodeConjCoord j (assign j) (P.xtVec θ j) - β j * P.xtVec θ j) := by
  unfold nodeDualGap primalL0Obj nodeDualObj
  have hsq : (1 / 2) * normSq (P.res β) - (dot P.y θ - (1 / 2) * normSq θ) =
      (1 / 2) * normSq (vecSub (P.res β) θ) - dot (P.matVec β) θ := by
    have hdot : dot (P.res β) θ = dot P.y θ - dot (P.matVec β) θ := by
      unfold dot BwenProblem.res vecSub
      rw [← finSum_sub]
      exact finSum_congr fun i => r_sub_mul _ _ _
    have hns : normSq (vecSub (P.res β) θ) =
        normSq (P.res β) - 2 * dot (P.res β) θ + normSq θ := by
      unfold normSq dot vecSub ratSq
      have h1 : finSum (fun i => (P.res β i - θ i) * (P.res β i - θ i)) =
          finSum (fun i => P.res β i * P.res β i + ((-2) * (P.res β i * θ i) + θ i * θ i)) :=
        finSum_congr fun i => r_sq_sub_expand _ _
      rw [h1, finSum_add, finSum_add, finSum_mul_left, Rat.neg_mul, ← Rat.add_assoc,
        ← Rat.sub_eq_add_neg]
    rw [hns, hdot, Rat.mul_add, r_mul_sub, r_mul_sub 2, r_mul_sub (1 / 2),
      ← Rat.mul_assoc (1 / 2) 2, ← Rat.mul_assoc (1 / 2) 2,
      Rat.mul_comm (1 / 2) 2, r_half_two, Rat.one_mul, Rat.one_mul]
    simp only [Rat.sub_eq_add_neg, Rat.neg_add, Rat.neg_neg]
    rw [show (1 / 2) * normSq (P.res β) + (-dot P.y θ + dot (P.matVec β) θ) +
          (1 / 2) * normSq θ + -dot (P.matVec β) θ =
        (1 / 2) * normSq (P.res β) + (-dot P.y θ + (1 / 2) * normSq θ) +
          (dot (P.matVec β) θ + -dot (P.matVec β) θ) by ac_rfl,
      Rat.add_neg_cancel, Rat.add_zero]
  rw [P.toBwenProblem.dot_matVec β θ] at hsq
  have hsum : finSum (fun j => P.primalL0Coord j (β j)) +
      finSum (fun j => P.nodeConjCoord j (assign j) (P.xtVec θ j)) -
      finSum (fun j => β j * P.xtVec θ j) =
      finSum (fun j => P.primalL0Coord j (β j) +
        P.nodeConjCoord j (assign j) (P.xtVec θ j) - β j * P.xtVec θ j) := by
    rw [← finSum_add, ← finSum_sub]
  rw [← hsum]
  have hstep : (1 / 2) * normSq (P.res β) + finSum (fun j => P.primalL0Coord j (β j)) -
      (dot P.y θ - (1 / 2) * normSq θ -
        finSum (fun j => P.nodeConjCoord j (assign j) (P.xtVec θ j))) =
      ((1 / 2) * normSq (P.res β) - (dot P.y θ - (1 / 2) * normSq θ)) +
      (finSum (fun j => P.primalL0Coord j (β j)) +
        finSum (fun j => P.nodeConjCoord j (assign j) (P.xtVec θ j))) := by
    simp only [Rat.sub_eq_add_neg, Rat.neg_add, Rat.neg_neg]; ac_rfl
  rw [hstep, hsq]
  simp only [Rat.sub_eq_add_neg]; ac_rfl

/-- **Node Weak Duality (`<= std3`):**
For any node partition `assign`, any box-feasible `β` consistent with `assign`, and any `θ`:
`nodeDualObj P assign θ ≤ primalL0Obj P β`. -/
public theorem l0_node_weak_duality {assign : Fin p → NodeState} {β : RVec p}
    (hβ : P.BoxFeas β) (hcons : Consistent assign β) (θ : RVec m) :
    P.nodeDualObj assign θ ≤ P.primalL0Obj β := by
  have hdec := P.l0_node_dual_gap_decomp assign β θ
  have h1 : 0 ≤ (1 / 2) * normSq (vecSub (P.res β) θ) :=
    Rat.mul_nonneg (rat_div_nonneg (by decide) (by decide)) (normSq_nonneg _)
  have h2 : 0 ≤ finSum (fun j => P.primalL0Coord j (β j) +
      P.nodeConjCoord j (assign j) (P.xtVec θ j) - β j * P.xtVec θ j) :=
    finSum_nonneg fun j =>
      P.l0_node_coord_fenchel_ineq j (assign j) (P.xtVec θ j) (β j) (hβ j) (hcons j)
  unfold nodeDualGap at hdec
  exact r_le_of_sub_nonneg (hdec ▸ Rat.add_nonneg h1 h2)

/-- **Node `1`-Strong-Concavity Dual Sphere (`<= std3`):**
For any box-feasible `β` consistent with `assign` and any `θ`:
`‖res(β) - θ‖₂² ≤ 2 * (primalL0Obj P β - nodeDualObj P assign θ)`. -/
public theorem l0_node_dual_sphere {assign : Fin p → NodeState} {β : RVec p}
    (hβ : P.BoxFeas β) (hcons : Consistent assign β) (θ : RVec m) :
    normSq (vecSub (P.res β) θ) ≤ 2 * P.nodeDualGap assign β θ := by
  have hdec := P.l0_node_dual_gap_decomp assign β θ
  have h2 : 0 ≤ finSum (fun j => P.primalL0Coord j (β j) +
      P.nodeConjCoord j (assign j) (P.xtVec θ j) - β j * P.xtVec θ j) :=
    finSum_nonneg fun j =>
      P.l0_node_coord_fenchel_ineq j (assign j) (P.xtVec θ j) (β j) (hβ j) (hcons j)
  have hle : (1 / 2) * normSq (vecSub (P.res β) θ) ≤ P.nodeDualGap assign β θ := by
    rw [hdec]; exact r_le_add_of_nn_right h2
  have hm := Rat.mul_le_mul_of_nonneg_left hle (by decide : (0 : Rat) ≤ 2)
  rwa [← Rat.mul_assoc, r_half_two, Rat.one_mul] at hm

/-- Helper: a single non-negative summand is bounded by the full `finSum`. -/
theorem finSum_single_le {k : Nat} (f : Fin k → Rat) (hf : ∀ i, 0 ≤ f i) (j : Fin k) :
    f j ≤ finSum f := by
  have h1 : finSum (fun i => if i = j then f j else 0) ≤ finSum f :=
    finSum_le fun i => by
      by_cases hij : i = j
      · subst hij; simp
      · simp [hij, hf i]
  rw [finSum_ite_eq] at h1
  exact h1

/-- **Simultaneous Node Screening to `fixed0` (`<= std3`):**
If `assign j = .undec` and `conjCoord j (X_jᵀ θ) + G < lam0 j` where `G ≥ U - D_node(assign, θ)`,
then EVERY box-feasible `β` consistent with `assign` and `primalL0Obj P β ≤ U` satisfies
`β j = 0`! -/
public theorem l0_screen_fix0_sound {assign : Fin p → NodeState} {β : RVec p}
    {θ : RVec m} {U G : Rat}
    (hβ : P.BoxFeas β) (hcons : Consistent assign β)
    (hU : P.primalL0Obj β ≤ U) (hG : U - P.nodeDualObj assign θ ≤ G)
    (j : Fin p) (hundec : assign j = .undec)
    (hscr : P.conjCoord j (P.xtVec θ j) + G < P.lam0 j) :
    β j = 0 := by
  have hdec := P.l0_node_dual_gap_decomp assign β θ
  have h1 : 0 ≤ (1 / 2) * normSq (vecSub (P.res β) θ) :=
    Rat.mul_nonneg (rat_div_nonneg (by decide) (by decide)) (normSq_nonneg _)
  have hterm_le := finSum_single_le
    (fun k => P.primalL0Coord k (β k) +
      P.nodeConjCoord k (assign k) (P.xtVec θ k) - β k * P.xtVec θ k)
    (fun k => P.l0_node_coord_fenchel_ineq k (assign k) (P.xtVec θ k) (β k) (hβ k) (hcons k)) j
  have hgap_le : P.nodeDualGap assign β θ ≤ G :=
    Rat.le_trans (r_sub_le hU Rat.le_refl) hG
  have hΔ : P.primalL0Coord j (β j) +
      P.nodeConjCoord j .undec (P.xtVec θ j) - β j * P.xtVec θ j ≤ G := by
    rw [hundec] at hterm_le
    exact Rat.le_trans hterm_le (Rat.le_trans (r_le_add_of_nn_left h1) (hdec ▸ hgap_le))
  by_cases h0 : β j = 0
  · exact h0
  · exfalso
    unfold primalL0Coord nodeConjCoord at hΔ
    simp only [h0, ↓reduceIte] at hΔ
    have hf := P.toBwenProblem.penCoord_fenchel_ineq j (P.xtVec θ j) (hβ j)
    have hmax := rat_max_ge_left 0 (P.conjCoord j (P.xtVec θ j) - P.lam0 j)
    have hnn1 : 0 ≤ P.penCoord j (β j) + P.conjCoord j (P.xtVec θ j) - β j * P.xtVec θ j := by
      rw [Rat.mul_comm (β j)]; exact r_sub_nonneg_of_le hf
    have hsum_nn : 0 ≤ (P.penCoord j (β j) + P.conjCoord j (P.xtVec θ j) - β j * P.xtVec θ j) +
        max 0 (P.conjCoord j (P.xtVec θ j) - P.lam0 j) := Rat.add_nonneg hnn1 hmax
    have hlt := r_lt_of_le_lt (r_add_le_left hΔ (P.conjCoord j (P.xtVec θ j))) hscr
    have hlt' : (P.penCoord j (β j) + P.conjCoord j (P.xtVec θ j) - β j * P.xtVec θ j) +
        max 0 (P.conjCoord j (P.xtVec θ j) - P.lam0 j) + P.lam0 j < 0 + P.lam0 j := by
      rw [Rat.zero_add]
      rwa [show P.conjCoord j (P.xtVec θ j) +
            (P.lam0 j + P.penCoord j (β j) +
              max 0 (P.conjCoord j (P.xtVec θ j) - P.lam0 j) - β j * P.xtVec θ j) =
          (P.penCoord j (β j) + P.conjCoord j (P.xtVec θ j) - β j * P.xtVec θ j) +
            max 0 (P.conjCoord j (P.xtVec θ j) - P.lam0 j) + P.lam0 j by
        simp only [Rat.sub_eq_add_neg]; ac_rfl] at hlt
    exact r_not_le_of_lt (r_add_lt_right hlt' (-P.lam0 j))
      (by rwa [Rat.add_assoc, Rat.add_neg_cancel, Rat.add_zero, Rat.add_assoc,
        Rat.add_neg_cancel, Rat.add_zero])

/-- **Simultaneous Node Screening to `fixed1` (`<= std3`):**
If `assign j = .undec` and `lam0 j + G < conjCoord j (X_jᵀ θ)` where `G ≥ U - D_node(assign, θ)`,
then EVERY box-feasible `β` consistent with `assign` and `primalL0Obj P β ≤ U` satisfies
`β j ≠ 0`! -/
public theorem l0_screen_fix1_sound {assign : Fin p → NodeState} {β : RVec p}
    {θ : RVec m} {U G : Rat}
    (hβ : P.BoxFeas β) (hcons : Consistent assign β)
    (hU : P.primalL0Obj β ≤ U) (hG : U - P.nodeDualObj assign θ ≤ G)
    (j : Fin p) (hundec : assign j = .undec)
    (hscr : P.lam0 j + G < P.conjCoord j (P.xtVec θ j)) :
    β j ≠ 0 := by
  have hdec := P.l0_node_dual_gap_decomp assign β θ
  have h1 : 0 ≤ (1 / 2) * normSq (vecSub (P.res β) θ) :=
    Rat.mul_nonneg (rat_div_nonneg (by decide) (by decide)) (normSq_nonneg _)
  have hterm_le := finSum_single_le
    (fun k => P.primalL0Coord k (β k) +
      P.nodeConjCoord k (assign k) (P.xtVec θ k) - β k * P.xtVec θ k)
    (fun k => P.l0_node_coord_fenchel_ineq k (assign k) (P.xtVec θ k) (β k) (hβ k) (hcons k)) j
  have hgap_le : P.nodeDualGap assign β θ ≤ G :=
    Rat.le_trans (r_sub_le hU Rat.le_refl) hG
  have hΔ : P.primalL0Coord j (β j) +
      P.nodeConjCoord j .undec (P.xtVec θ j) - β j * P.xtVec θ j ≤ G := by
    rw [hundec] at hterm_le
    exact Rat.le_trans hterm_le (Rat.le_trans (r_le_add_of_nn_left h1) (hdec ▸ hgap_le))
  intro h0
  unfold primalL0Coord nodeConjCoord at hΔ
  rw [h0, P.penCoord_zero j] at hΔ
  simp only [↓reduceIte, Rat.add_zero, Rat.zero_add, Rat.zero_mul, r_sub_zero] at hΔ
  have hmax := rat_max_ge_right 0 (P.conjCoord j (P.xtVec θ j) - P.lam0 j)
  have hle := r_le_add_of_sub_le (Rat.le_trans hmax hΔ)
  rw [Rat.add_comm] at hle
  exact r_not_le_of_lt hscr hle

/-- **Simultaneous Multi-Coordinate Screening Soundness (`<= std3`):**
Applying `screenAssign` simultaneously across all coordinates preserves consistency of EVERY
box-feasible `β` with `primalL0Obj P β ≤ U`. -/
public theorem l0_screen_simultaneous_sound {assign : Fin p → NodeState} {β : RVec p}
    {θ : RVec m} {U G : Rat}
    (hβ : P.BoxFeas β) (hcons : Consistent assign β)
    (hU : P.primalL0Obj β ≤ U) (hG : U - P.nodeDualObj assign θ ≤ G) :
    Consistent (P.screenAssign assign θ G) β := by
  intro j
  unfold screenAssign
  cases h : assign j with
  | fixed0 =>
    have hc := (hcons j).1 h
    exact ⟨fun _ => hc, fun hne => (by cases hne)⟩
  | fixed1 =>
    have hc := (hcons j).2 h
    exact ⟨fun h0 => (by cases h0), fun _ => hc⟩
  | undec =>
    by_cases h0 : P.conjCoord j (P.xtVec θ j) + G < P.lam0 j
    · simp only [h0, ↓reduceIte]
      have hz := P.l0_screen_fix0_sound hβ hcons hU hG j h h0
      exact ⟨fun _ => hz, fun hne => (by cases hne)⟩
    · simp only [h0, ↓reduceIte]
      by_cases h1 : P.lam0 j + G < P.conjCoord j (P.xtVec θ j)
      · simp only [h1, ↓reduceIte]
        have hnz := P.l0_screen_fix1_sound hβ hcons hU hG j h h1
        exact ⟨fun hf => (by cases hf), fun _ => hnz⟩
      · simp only [h1, ↓reduceIte]
        exact ⟨fun hf => (by cases hf), fun hf => (by cases hf)⟩

/-- **Node Gap-Safe Zero-Support Screening via `1`-Strong-Concavity Dual Sphere (`<= std3`):**
Using `l0_node_dual_sphere`, if `βstar` minimizes `primalL0Obj` over box-feasible vectors
consistent with `assign` and `primalL0Obj P βstar ≤ U`, and an undecided coordinate `j` satisfies
the Gap-Safe dual-sphere margin `2 * G * colSq j < (lamPos j - X_jᵀ θ)²` and
`2 * G * colSq j < (X_jᵀ θ + lamNeg j)²` with `X_jᵀ θ ∈ (-lamNeg j, lamPos j)`,
then `βstar j = 0`! -/
public theorem l0_node_gap_safe_zero {assign : Fin p → NodeState} {βstar : RVec p}
    {θ : RVec m} {U G : Rat}
    (hstar : P.BoxFeas βstar) (hcons : Consistent assign βstar)
    (hmin : ∀ γ, P.BoxFeas γ → Consistent assign γ → P.primalL0Obj βstar ≤ P.primalL0Obj γ)
    (hU : P.primalL0Obj βstar ≤ U) (hG : U - P.nodeDualObj assign θ ≤ G)
    (j : Fin p) (hundec : assign j = .undec)
    (hpos : P.xtVec θ j < P.lamPos j) (hneg : -P.lamNeg j < P.xtVec θ j)
    (hsqPos : 2 * G * P.colSq j < ratSq (P.lamPos j - P.xtVec θ j))
    (hsqNeg : 2 * G * P.colSq j < ratSq (P.xtVec θ j + P.lamNeg j)) :
    βstar j = 0 := by
  have hsph := P.l0_node_dual_sphere hstar hcons θ
  have hgap_le : P.nodeDualGap assign βstar θ ≤ G :=
    Rat.le_trans (r_sub_le hU Rat.le_refl) hG
  have hcs := cauchy_schwarz_sq (P.col j) (vecSub (P.res βstar) θ)
  have hdiff_eq : dot (P.col j) (vecSub (P.res βstar) θ) = P.corr βstar j - P.xtVec θ j := by
    unfold BwenProblem.corr BwenProblem.xtVec dot vecSub
    rw [← finSum_sub]
    exact finSum_congr fun i => r_mul_sub _ _ _
  rw [hdiff_eq] at hcs
  have hbd : ratSq (P.corr βstar j - P.xtVec θ j) ≤ 2 * G * P.colSq j := by
    have hns_le : normSq (vecSub (P.res βstar) θ) ≤ 2 * G :=
      Rat.le_trans hsph (Rat.mul_le_mul_of_nonneg_left hgap_le (by decide : (0 : Rat) ≤ 2))
    have hm := Rat.mul_le_mul_of_nonneg_left hns_le (normSq_nonneg (P.col j))
    unfold BwenProblem.colSq
    exact Rat.le_trans hcs (by rwa [Rat.mul_comm (normSq (P.col j)) (2 * G)] at hm)
  have hstrict_pos : P.corr βstar j < P.lamPos j := by
    by_cases h : P.corr βstar j < P.lamPos j
    · exact h
    · exfalso
      have hge : P.lamPos j ≤ P.corr βstar j := Rat.not_lt.mp h
      have h1 : 0 ≤ P.lamPos j - P.xtVec θ j := r_sub_nonneg_of_le (Rat.le_of_lt hpos)
      have hle : P.lamPos j - P.xtVec θ j ≤ P.corr βstar j - P.xtVec θ j :=
        r_sub_le hge Rat.le_refl
      have h2 : 0 ≤ P.corr βstar j - P.xtVec θ j := Rat.le_trans h1 hle
      have habs : (P.lamPos j - P.xtVec θ j).abs ≤ (P.corr βstar j - P.xtVec θ j).abs := by
        rw [rat_abs_eq, rat_abs_eq, ite_eq_left h1, ite_eq_left h2]; exact hle
      exact r_not_le_of_lt hsqPos (Rat.le_trans (rat_sq_le_sq_of_abs_le habs) hbd)
  have hstrict_neg : -P.lamNeg j < P.corr βstar j := by
    by_cases h : -P.lamNeg j < P.corr βstar j
    · exact h
    · exfalso
      have hle_c : P.corr βstar j ≤ -P.lamNeg j := Rat.not_lt.mp h
      have h1 : 0 ≤ P.xtVec θ j + P.lamNeg j := by
        have := r_sub_nonneg_of_le (Rat.le_of_lt hneg)
        rwa [Rat.sub_eq_add_neg, Rat.neg_neg] at this
      have hle : P.xtVec θ j + P.lamNeg j ≤ P.xtVec θ j - P.corr βstar j := by
        have := r_add_le_left (Rat.neg_le_neg hle_c) (P.xtVec θ j)
        rwa [Rat.neg_neg, ← Rat.sub_eq_add_neg] at this
      have h2 : 0 ≤ P.xtVec θ j - P.corr βstar j := Rat.le_trans h1 hle
      have habs : (P.xtVec θ j + P.lamNeg j).abs ≤ (P.corr βstar j - P.xtVec θ j).abs := by
        rw [← rat_abs_neg (P.corr βstar j - P.xtVec θ j), r_neg_sub,
          rat_abs_eq, rat_abs_eq, ite_eq_left h1, ite_eq_left h2]
        exact hle
      exact r_not_le_of_lt hsqNeg (Rat.le_trans (rat_sq_le_sq_of_abs_le habs) hbd)
  by_cases h0 : βstar j = 0
  · exact h0
  · exfalso
    -- Since `assign j = .undec` and `βstar j ≠ 0`, setting coordinate `j` to `t = coordTarget`
    -- stays box-feasible, stays consistent with `assign`, and cannot increase the `ℓ₀` term!
    let t := P.coordTarget βstar j
    have ht_feas : P.BoxFeas (setCoord βstar j t) :=
      P.toBwenProblem.setCoord_boxFeas hstar j (P.toBwenProblem.coordTarget_boxFeas βstar j)
    have ht_cons : Consistent assign (setCoord βstar j t) := by
      intro k
      by_cases hkj : k = j
      · subst hkj; rw [hundec]; exact ⟨fun h => (by cases h), fun h => (by cases h)⟩
      · unfold setCoord; simp [hkj]; exact hcons k
    have hopt := hmin (setCoord βstar j t) ht_feas ht_cons
    have hl0_diff : P.primalL0Obj (setCoord βstar j t) - P.primalL0Obj βstar =
        (P.obj (setCoord βstar j t) - P.obj βstar) +
        ((if t = 0 then 0 else P.lam0 j) - P.lam0 j) := by
      unfold primalL0Obj BwenProblem.obj primalL0Coord
      have h1 : finSum (fun k => (if setCoord βstar j t k = 0 then 0 else P.lam0 k) +
            P.penCoord k (setCoord βstar j t k)) -
          finSum (fun k => (if βstar k = 0 then 0 else P.lam0 k) + P.penCoord k (βstar k)) =
          (finSum (fun k => P.penCoord k (setCoord βstar j t k)) -
            finSum (fun k => P.penCoord k (βstar k))) +
          ((if t = 0 then 0 else P.lam0 j) - P.lam0 j) := by
        rw [finSum_add, finSum_add]
        have hl0s : finSum (fun k => if setCoord βstar j t k = 0 then 0 else P.lam0 k) -
            finSum (fun k => if βstar k = 0 then 0 else P.lam0 k) =
            (if t = 0 then 0 else P.lam0 j) - P.lam0 j := by
          rw [← finSum_sub]
          have hc : finSum (fun k =>
              (if setCoord βstar j t k = 0 then 0 else P.lam0 k) -
              (if βstar k = 0 then 0 else P.lam0 k)) =
            finSum (fun k => if k = j then (if t = 0 then 0 else P.lam0 j) - P.lam0 j else 0) :=
            finSum_congr fun k => by
              unfold setCoord
              by_cases hkj : k = j
              · subst hkj; simp [h0]
              · simp [hkj, r_sub_self]
          rw [hc, finSum_ite_eq]
        rw [← hl0s]; simp only [Rat.sub_eq_add_neg, Rat.neg_add]; ac_rfl
      rw [show (1 / 2) * normSq (P.res (setCoord βstar j t)) +
            finSum (fun k => (if setCoord βstar j t k = 0 then 0 else P.lam0 k) +
              P.penCoord k (setCoord βstar j t k)) -
            ((1 / 2) * normSq (P.res βstar) +
              finSum (fun k => (if βstar k = 0 then 0 else P.lam0 k) + P.penCoord k (βstar k))) =
          ((1 / 2) * normSq (P.res (setCoord βstar j t)) - (1 / 2) * normSq (P.res βstar)) +
            (finSum (fun k => (if setCoord βstar j t k = 0 then 0 else P.lam0 k) +
                P.penCoord k (setCoord βstar j t k)) -
              finSum (fun k => (if βstar k = 0 then 0 else P.lam0 k) + P.penCoord k (βstar k))) by
        simp only [Rat.sub_eq_add_neg, Rat.neg_add]; ac_rfl, h1]
      simp only [Rat.sub_eq_add_neg, Rat.neg_add]; ac_rfl
    have hl0_le : (if t = 0 then 0 else P.lam0 j) - P.lam0 j ≤ 0 := by
      have hlam := P.hlam0 j
      by_cases ht0 : t = 0
      · simp only [ht0, ↓reduceIte, r_zero_sub]; exact r_neg_nonpos hlam
      · simp only [ht0, ↓reduceIte, r_sub_self]; exact Rat.le_refl
    have hgain0 : P.coordGain βstar j = 0 := by
      have h1 := P.toBwenProblem.coordGain_nonneg hstar j
      unfold BwenProblem.coordGain at h1 ⊢
      have hdiff_nn : 0 ≤ P.primalL0Obj (setCoord βstar j t) - P.primalL0Obj βstar :=
        r_sub_nonneg_of_le hopt
      rw [hl0_diff] at hdiff_nn
      have hobj_nn : 0 ≤ P.obj (setCoord βstar j t) - P.obj βstar :=
        Rat.le_trans hdiff_nn (by
          have := r_add_le_left hl0_le (P.obj (setCoord βstar j t) - P.obj βstar)
          rwa [Rat.add_zero] at this)
      have hgain_np : P.obj βstar - P.obj (setCoord βstar j t) ≤ 0 := by
        have := Rat.neg_le_neg hobj_nn; rwa [Rat.neg_zero, r_neg_sub] at this
      exact Rat.le_antisymm hgain_np h1
    have hfix : P.coordTarget βstar j = βstar j := by
      have hq := P.toBwenProblem.coordGain_ge_half_quad hstar j
      rw [hgain0] at hq
      have hsq0 : ratSq (P.coordTarget βstar j - βstar j) = 0 := by
        have hnn := ratSq_nonneg (P.coordTarget βstar j - βstar j)
        by_cases hz : ratSq (P.coordTarget βstar j - βstar j) = 0
        · exact hz
        · have hpos' : 0 < ratSq (P.coordTarget βstar j - βstar j) :=
            r_lt_of_le_of_ne hnn (Ne.symm hz)
          have hmul := rat_mul_pos
            (rat_div_pos (P.toBwenProblem.curv_pos j) (by decide : (0 : Rat) < 2)) hpos'
          exact absurd hq (r_not_le_of_lt hmul)
      have hsub0 := (ratSq_eq_zero_iff _).mp hsq0
      rw [← r_sub_add_cancel (P.coordTarget βstar j) (βstar j), hsub0, Rat.zero_add]
    -- Derive contradiction from `coordTarget βstar j = βstar j ≠ 0` and `-lamNeg < corr < lamPos`:
    have h0in := P.hzero j
    by_cases hgt : 0 < βstar j
    · have hcl : 0 < ratClamp (P.lo j) (P.hi j) (ratSoftAsym (P.lamPos j) (P.lamNeg j)
          (P.colSq j * βstar j + P.corr βstar j) / P.curv j) := by
        change 0 < P.coordTarget βstar j; rw [hfix]; exact hgt
      have hu_pos : 0 < ratSoftAsym (P.lamPos j) (P.lamNeg j)
          (P.colSq j * βstar j + P.corr βstar j) / P.curv j := by
        unfold ratClamp at hcl
        by_cases h1 : ratSoftAsym (P.lamPos j) (P.lamNeg j)
            (P.colSq j * βstar j + P.corr βstar j) / P.curv j < P.lo j
        · simp only [h1, ↓reduceIte] at hcl; exact absurd h0in.1 (r_not_le_of_lt hcl)
        · simp only [h1, ↓reduceIte] at hcl
          by_cases h2 : P.hi j < ratSoftAsym (P.lamPos j) (P.lamNeg j)
              (P.colSq j * βstar j + P.corr βstar j) / P.curv j
          · simp only [h2, ↓reduceIte] at hcl; exact r_lt_trans hcl h2
          · simp only [h2, ↓reduceIte] at hcl; exact hcl
      have hle_u : βstar j ≤ ratSoftAsym (P.lamPos j) (P.lamNeg j)
          (P.colSq j * βstar j + P.corr βstar j) / P.curv j := by
        have hcl_eq : βstar j = ratClamp (P.lo j) (P.hi j) (ratSoftAsym (P.lamPos j) (P.lamNeg j)
            (P.colSq j * βstar j + P.corr βstar j) / P.curv j) := hfix.symm
        unfold ratClamp at hcl_eq
        by_cases h1 : ratSoftAsym (P.lamPos j) (P.lamNeg j)
            (P.colSq j * βstar j + P.corr βstar j) / P.curv j < P.lo j
        · simp only [h1, ↓reduceIte] at hcl_eq
          exact absurd (hcl_eq ▸ h0in.1) (r_not_le_of_lt hgt)
        · simp only [h1, ↓reduceIte] at hcl_eq
          by_cases h2 : P.hi j < ratSoftAsym (P.lamPos j) (P.lamNeg j)
              (P.colSq j * βstar j + P.corr βstar j) / P.curv j
          · simp only [h2, ↓reduceIte] at hcl_eq; exact Rat.le_of_lt (hcl_eq ▸ h2)
          · simp only [h2, ↓reduceIte] at hcl_eq
            exact r_le_of_eq hcl_eq
      have hs_pos : 0 < ratSoftAsym (P.lamPos j) (P.lamNeg j)
          (P.colSq j * βstar j + P.corr βstar j) := by
        have hm := rat_mul_pos hu_pos (P.toBwenProblem.curv_pos j)
        have hne : P.curv j ≠ 0 :=
          fun hz => r_not_le_of_lt (P.toBwenProblem.curv_pos j) (hz ▸ Rat.le_refl)
        rwa [Rat.div_def, Rat.mul_assoc, Rat.inv_mul_cancel _ hne, Rat.mul_one] at hm
      have hg_gt : P.lamPos j < P.colSq j * βstar j + P.corr βstar j := by
        unfold ratSoftAsym at hs_pos
        by_cases h1 : P.lamPos j < P.colSq j * βstar j + P.corr βstar j
        · exact h1
        · simp only [h1, ↓reduceIte] at hs_pos
          by_cases h2 : P.colSq j * βstar j + P.corr βstar j < -P.lamNeg j
          · simp only [h2, ↓reduceIte] at hs_pos
            have hlt0 := r_add_lt_right h2 (P.lamNeg j)
            rw [Rat.neg_add_cancel] at hlt0
            exact absurd (Rat.le_of_lt hs_pos) (r_not_le_of_lt hlt0)
          · simp only [h2, ↓reduceIte] at hs_pos
            exact absurd Rat.le_refl (r_not_le_of_lt hs_pos)
      have hsoft_eq : ratSoftAsym (P.lamPos j) (P.lamNeg j)
          (P.colSq j * βstar j + P.corr βstar j) =
          P.colSq j * βstar j + P.corr βstar j - P.lamPos j := by
        unfold ratSoftAsym; simp [hg_gt]
      rw [hsoft_eq, rat_le_div_iff (P.toBwenProblem.curv_pos j)] at hle_u
      have hrho_b : 0 ≤ P.rho j * βstar j := Rat.mul_nonneg (P.hrho j) (Rat.le_of_lt hgt)
      unfold BwenProblem.curv at hle_u
      rw [Rat.mul_add] at hle_u
      have hdiff_le := r_add_le_left hle_u (-(βstar j * P.colSq j))
      rw [← Rat.add_assoc, Rat.neg_add_cancel, Rat.zero_add,
        show -(βstar j * P.colSq j) + (P.colSq j * βstar j + P.corr βstar j - P.lamPos j) =
          (-(βstar j * P.colSq j) + βstar j * P.colSq j) + (P.corr βstar j - P.lamPos j) by
        simp only [Rat.sub_eq_add_neg]; ac_rfl,
        Rat.neg_add_cancel, Rat.zero_add, Rat.mul_comm (βstar j)] at hdiff_le
      have hlt_neg : P.corr βstar j - P.lamPos j < 0 := by
        have := r_add_lt_right hstrict_pos (-P.lamPos j)
        rwa [Rat.add_neg_cancel, ← Rat.sub_eq_add_neg] at this
      exact r_not_le_of_lt hlt_neg (Rat.le_trans hrho_b hdiff_le)
    · have hlt : βstar j < 0 := r_lt_of_le_of_ne (Rat.not_lt.mp hgt) h0
      have hcl : ratClamp (P.lo j) (P.hi j) (ratSoftAsym (P.lamPos j) (P.lamNeg j)
            (P.colSq j * βstar j + P.corr βstar j) / P.curv j) < 0 := by
        change P.coordTarget βstar j < 0; rw [hfix]; exact hlt
      have hu_neg : ratSoftAsym (P.lamPos j) (P.lamNeg j)
          (P.colSq j * βstar j + P.corr βstar j) / P.curv j < 0 := by
        unfold ratClamp at hcl
        by_cases h1 : ratSoftAsym (P.lamPos j) (P.lamNeg j)
            (P.colSq j * βstar j + P.corr βstar j) / P.curv j < P.lo j
        · simp only [h1, ↓reduceIte] at hcl; exact r_lt_trans h1 hcl
        · simp only [h1, ↓reduceIte] at hcl
          by_cases h2 : P.hi j < ratSoftAsym (P.lamPos j) (P.lamNeg j)
              (P.colSq j * βstar j + P.corr βstar j) / P.curv j
          · simp only [h2, ↓reduceIte] at hcl; exact absurd h0in.2 (r_not_le_of_lt hcl)
          · simp only [h2, ↓reduceIte] at hcl; exact hcl
      have hge_u : ratSoftAsym (P.lamPos j) (P.lamNeg j)
          (P.colSq j * βstar j + P.corr βstar j) / P.curv j ≤ βstar j := by
        have hcl_eq : βstar j = ratClamp (P.lo j) (P.hi j) (ratSoftAsym (P.lamPos j) (P.lamNeg j)
            (P.colSq j * βstar j + P.corr βstar j) / P.curv j) := hfix.symm
        unfold ratClamp at hcl_eq
        by_cases h1 : ratSoftAsym (P.lamPos j) (P.lamNeg j)
            (P.colSq j * βstar j + P.corr βstar j) / P.curv j < P.lo j
        · simp only [h1, ↓reduceIte] at hcl_eq; exact Rat.le_of_lt (hcl_eq ▸ h1)
        · simp only [h1, ↓reduceIte] at hcl_eq
          by_cases h2 : P.hi j < ratSoftAsym (P.lamPos j) (P.lamNeg j)
              (P.colSq j * βstar j + P.corr βstar j) / P.curv j
          · simp only [h2, ↓reduceIte] at hcl_eq
            exact absurd (hcl_eq ▸ h0in.2) (r_not_le_of_lt hlt)
          · simp only [h2, ↓reduceIte] at hcl_eq
            exact r_le_of_eq hcl_eq.symm
      have hs_neg : ratSoftAsym (P.lamPos j) (P.lamNeg j)
          (P.colSq j * βstar j + P.corr βstar j) < 0 := by
        have hm := rat_mul_pos (r_neg_pos hu_neg) (P.toBwenProblem.curv_pos j)
        have hne : P.curv j ≠ 0 :=
          fun hz => r_not_le_of_lt (P.toBwenProblem.curv_pos j) (hz ▸ Rat.le_refl)
        rw [Rat.neg_mul, Rat.div_def, Rat.mul_assoc, Rat.inv_mul_cancel _ hne, Rat.mul_one] at hm
        have := Rat.neg_lt_neg hm; rwa [Rat.neg_neg, Rat.neg_zero] at this
      have hg_lt : P.colSq j * βstar j + P.corr βstar j < -P.lamNeg j := by
        unfold ratSoftAsym at hs_neg
        by_cases h1 : P.lamPos j < P.colSq j * βstar j + P.corr βstar j
        · simp only [h1, ↓reduceIte] at hs_neg
          have hpos' := r_add_lt_right h1 (-P.lamPos j)
          rw [Rat.add_neg_cancel, ← Rat.sub_eq_add_neg] at hpos'
          exact absurd (Rat.le_of_lt hpos') (r_not_le_of_lt hs_neg)
        · simp only [h1, ↓reduceIte] at hs_neg
          by_cases h2 : P.colSq j * βstar j + P.corr βstar j < -P.lamNeg j
          · exact h2
          · simp only [h2, ↓reduceIte] at hs_neg
            exact absurd Rat.le_refl (r_not_le_of_lt hs_neg)
      have hsoft_eq : ratSoftAsym (P.lamPos j) (P.lamNeg j)
          (P.colSq j * βstar j + P.corr βstar j) =
          P.colSq j * βstar j + P.corr βstar j + P.lamNeg j := by
        unfold ratSoftAsym
        have hnot : ¬(P.lamPos j < P.colSq j * βstar j + P.corr βstar j) := by
          intro h1
          have hsum := r_lt_trans h1 hg_lt
          have hle0 := r_add_lt_right hsum (P.lamNeg j)
          rw [Rat.neg_add_cancel] at hle0
          exact r_not_le_of_lt hle0 (P.hlam j)
        simp [hnot, hg_lt]
      rw [hsoft_eq, rat_div_le_iff (P.toBwenProblem.curv_pos j)] at hge_u
      have hrho_b : 0 ≤ P.rho j * (-βstar j) :=
        Rat.mul_nonneg (P.hrho j) (Rat.le_of_lt (r_neg_pos hlt))
      unfold BwenProblem.curv at hge_u
      rw [Rat.mul_add] at hge_u
      have hdiff_le := r_add_le_left hge_u (-(βstar j * P.colSq j))
      rw [show -(βstar j * P.colSq j) + (P.colSq j * βstar j + P.corr βstar j + P.lamNeg j) =
            (-(βstar j * P.colSq j) + βstar j * P.colSq j) + (P.corr βstar j + P.lamNeg j) by
          ac_rfl,
        show -(βstar j * P.colSq j) + (βstar j * P.colSq j + βstar j * P.rho j) =
            (-(βstar j * P.colSq j) + βstar j * P.colSq j) + P.rho j * βstar j by ac_rfl,
        Rat.neg_add_cancel, Rat.zero_add, Rat.zero_add] at hdiff_le
      have hrho_np : P.rho j * βstar j ≤ 0 := by
        rw [Rat.mul_neg] at hrho_b
        have := Rat.neg_le_neg hrho_b; rwa [Rat.neg_neg, Rat.neg_zero] at this
      have hpos_c : 0 < P.corr βstar j + P.lamNeg j := by
        have := r_add_lt_right hstrict_neg (P.lamNeg j)
        rwa [Rat.neg_add_cancel] at this
      exact r_not_le_of_lt hpos_c (Rat.le_trans hdiff_le hrho_np)

end
end L0BwenProb

/-! ## 2. Exhaustive `L0B1` Branch-and-Bound Proof-Tree Global Optimality -/

/-- A node in an `L0B1` Branch-and-Bound proof tree. -/
public inductive L0TreeNode (p n_nodes n_leaves : Nat) where
  | leaf (leafIdx : Fin n_leaves)
  | branch (var : Fin p) (leftIdx rightIdx : Fin n_nodes)
  deriving DecidableEq, Repr

/-- Flat `L0B1` Branch-and-Bound proof tree pairing `nodes` with `leafThetas`. -/
public structure L0ProofTree (m p n_nodes n_leaves : Nat) where
  nodes : Fin n_nodes → L0TreeNode p n_nodes n_leaves
  leafThetas : Fin n_leaves → RVec m

/-- Inductive certification judgment for node `idx` under partial assignment `assign`:
- Every `branch` splits an undecided variable `j` into `fixed0` (`left`) and `fixed1` (`right`)
  with strictly increasing node indices (`idx < left`, `idx < right`).
- Every `leaf` certifies `P_hi - tol ≤ nodeDualObj P assign (leafThetas l)`. -/
public inductive L0CertAt {m p n_nodes n_leaves : Nat}
    (P : L0BwenProb m p) (T : L0ProofTree m p n_nodes n_leaves)
    (P_hi tol : Rat) : Fin n_nodes → (Fin p → NodeState) → Prop where
  | leaf {idx : Fin n_nodes} {assign : Fin p → NodeState} {l : Fin n_leaves}
      (hnode : T.nodes idx = .leaf l)
      (hcert : P_hi - tol ≤ P.nodeDualObj assign (T.leafThetas l)) :
      L0CertAt P T P_hi tol idx assign
  | branch {idx left right : Fin n_nodes} {assign : Fin p → NodeState} {j : Fin p}
      (hnode : T.nodes idx = .branch j left right)
      (hleft_gt : idx.val < left.val)
      (hright_gt : idx.val < right.val)
      (hundec : assign j = .undec)
      (hleft : L0CertAt P T P_hi tol left (setAssign assign j .fixed0))
      (hright : L0CertAt P T P_hi tol right (setAssign assign j .fixed1)) :
      L0CertAt P T P_hi tol idx assign

public section

theorem consistent_setAssign_fixed0 {p : Nat} {assign : Fin p → NodeState} {β : RVec p}
    (hcons : Consistent assign β) {j : Fin p} (hz : β j = 0) :
    Consistent (setAssign assign j .fixed0) β := by
  intro k
  unfold setAssign
  by_cases hkj : k = j
  · subst hkj; simp only [↓reduceIte]; exact ⟨fun _ => hz, fun h => (by cases h)⟩
  · simp only [hkj, ↓reduceIte]; exact hcons k

theorem consistent_setAssign_fixed1 {p : Nat} {assign : Fin p → NodeState} {β : RVec p}
    (hcons : Consistent assign β) {j : Fin p} (hnz : β j ≠ 0) :
    Consistent (setAssign assign j .fixed1) β := by
  intro k
  unfold setAssign
  by_cases hkj : k = j
  · subst hkj; simp only [↓reduceIte]; exact ⟨fun h => (by cases h), fun _ => hnz⟩
  · simp only [hkj, ↓reduceIte]; exact hcons k

theorem consistent_all_undec {p : Nat} (β : RVec p) :
    Consistent (fun _ => NodeState.undec) β := by
  intro k; exact ⟨fun h => (by cases h), fun h => (by cases h)⟩

/-- Subtree certification implies `P_hi - primalL0Obj P β ≤ tol` for every box-feasible `β`
consistent with the node's assignment. -/
public theorem l0_bnb_subtree_opt {m p n_nodes n_leaves : Nat}
    {P : L0BwenProb m p} {T : L0ProofTree m p n_nodes n_leaves}
    {P_hi tol : Rat} {idx : Fin n_nodes} {assign : Fin p → NodeState}
    (hcert : L0CertAt P T P_hi tol idx assign) :
    ∀ β : RVec p, P.BoxFeas β → Consistent assign β → P_hi - P.primalL0Obj β ≤ tol := by
  induction hcert with
  | @leaf idx assign l _ hdual =>
    intro β hβ hcons
    have hw := P.l0_node_weak_duality hβ hcons (T.leafThetas l)
    have h1 : P_hi - tol ≤ P.primalL0Obj β := Rat.le_trans hdual hw
    have h2 := r_add_le_right (r_le_add_of_sub_le h1) (-P.primalL0Obj β)
    rw [Rat.add_comm (P.primalL0Obj β) tol, Rat.add_assoc, Rat.add_neg_cancel, Rat.add_zero,
      ← Rat.sub_eq_add_neg] at h2
    exact h2
  | @branch idx left right assign j _ _ _ _ _ _ ihL ihR =>
    intro β hβ hcons
    by_cases h0 : β j = 0
    · exact ihL β hβ (consistent_setAssign_fixed0 hcons h0)
    · exact ihR β hβ (consistent_setAssign_fixed1 hcons h0)

/-- **Exhaustive BnB Proof-Tree Global `ℓ₀`-Optimality (`<= std3`):**
If `β_best` is box-feasible, `P_hi ≥ primalL0Obj P β_best`, and node `0` is certified under
`fun _ => .undec`, then `β_best` is box-feasible and for **EVERY** box-feasible `β ∈ [lo, hi]^p`,
`primalL0Obj P β_best - primalL0Obj P β ≤ tol`! -/
public theorem l0_bnb_tree_global_opt {m p n_nodes n_leaves : Nat}
    (P : L0BwenProb m p) (T : L0ProofTree m p n_nodes n_leaves)
    (β_best : RVec p) (P_hi tol : Rat) (hpos : 0 < n_nodes)
    (hfeas : P.BoxFeas β_best)
    (hP : P.primalL0Obj β_best ≤ P_hi)
    (hroot : L0CertAt P T P_hi tol ⟨0, hpos⟩ (fun _ => .undec)) :
    P.BoxFeas β_best ∧
      ∀ β : RVec p, P.BoxFeas β → P.primalL0Obj β_best - P.primalL0Obj β ≤ tol := by
  refine ⟨hfeas, fun β hβ => ?_⟩
  have hsub := l0_bnb_subtree_opt hroot β hβ (consistent_all_undec β)
  exact Rat.le_trans (r_sub_le hP Rat.le_refl) hsub

/-! ## 3. In-Place DFS Open-Stack Partition Invariant & Leaf Completeness -/

/-- In-place DFS open-stack partition invariant for a direct verified `ℓ₀` BnB solver:
- `β_best` is box-feasible (`P.BoxFeas β_best`);
- `P_hi` is a valid upper bound on the incumbent `β_best`;
- Every box-feasible `β` either lies in some open node on `stack`, or is already certified
  within `tol` of `P_hi` (`P_hi - primalL0Obj P β ≤ tol`). -/
@[expose] public def OpenStackInv {m p : Nat} (P : L0BwenProb m p)
    (β_best : RVec p) (P_hi tol : Rat) (stack : List (Fin p → NodeState)) : Prop :=
  P.BoxFeas β_best ∧ P.primalL0Obj β_best ≤ P_hi ∧
    ∀ β : RVec p, P.BoxFeas β →
      (∃ a ∈ stack, Consistent a β) ∨ P_hi - P.primalL0Obj β ≤ tol

/-- Initial stack `[fun _ => .undec]` satisfies `OpenStackInv`. -/
public theorem l0_dfs_stack_init {m p : Nat} (P : L0BwenProb m p)
    (β_best : RVec p) (P_hi tol : Rat)
    (hfeas : P.BoxFeas β_best) (hP : P.primalL0Obj β_best ≤ P_hi) :
    OpenStackInv P β_best P_hi tol [fun _ => .undec] := by
  refine ⟨hfeas, hP, fun β _ => Or.inl ⟨fun _ => .undec, by simp, consistent_all_undec β⟩⟩

/-- Tightening the incumbent to a box-feasible `β_new` (`P_hi_new ≤ P_hi` with
`primalL0Obj P β_new ≤ P_hi_new`) preserves `OpenStackInv`. -/
public theorem l0_dfs_stack_incumbent_update {m p : Nat} {P : L0BwenProb m p}
    {β_best β_new : RVec p} {P_hi P_hi_new tol : Rat} {stack : List (Fin p → NodeState)}
    (hinv : OpenStackInv P β_best P_hi tol stack)
    (hfeas : P.BoxFeas β_new)
    (hPnew : P.primalL0Obj β_new ≤ P_hi_new) (hle : P_hi_new ≤ P_hi) :
    OpenStackInv P β_new P_hi_new tol stack := by
  refine ⟨hfeas, hPnew, fun β hβ => ?_⟩
  rcases hinv.2.2 β hβ with hopen | hcert
  · exact Or.inl hopen
  · exact Or.inr (Rat.le_trans (r_sub_le hle Rat.le_refl) hcert)

/-- Pruning the top node `a` via certified dual lower bound `P_hi - nodeDualObj P a θ ≤ tol`
preserves `OpenStackInv`. -/
public theorem l0_dfs_stack_prune {m p : Nat} {P : L0BwenProb m p}
    {β_best : RVec p} {P_hi tol : Rat} {a : Fin p → NodeState} {rest : List (Fin p → NodeState)}
    (hinv : OpenStackInv P β_best P_hi tol (a :: rest))
    (θ : RVec m) (hprune : P_hi - P.nodeDualObj a θ ≤ tol) :
    OpenStackInv P β_best P_hi tol rest := by
  refine ⟨hinv.1, hinv.2.1, fun β hβ => ?_⟩
  rcases hinv.2.2 β hβ with ⟨b, hb, hcons⟩ | hcert
  · simp only [List.mem_cons] at hb
    rcases hb with rfl | hrest
    · have hw := P.l0_node_weak_duality hβ hcons θ
      exact Or.inr (Rat.le_trans (r_sub_le Rat.le_refl hw) hprune)
    · exact Or.inl ⟨b, hrest, hcons⟩
  · exact Or.inr hcert

/-- Applying simultaneous node screening (`screenAssign`) to the top node `a` preserves
`OpenStackInv` whenever `0 ≤ tol` and `P_hi - nodeDualObj P a θ ≤ G`. -/
public theorem l0_dfs_stack_screen {m p : Nat} {P : L0BwenProb m p}
    {β_best : RVec p} {P_hi tol G : Rat}
    {a : Fin p → NodeState} {rest : List (Fin p → NodeState)}
    (hinv : OpenStackInv P β_best P_hi tol (a :: rest))
    (htol : 0 ≤ tol) (θ : RVec m) (hG : P_hi - P.nodeDualObj a θ ≤ G) :
    OpenStackInv P β_best P_hi tol (P.screenAssign a θ G :: rest) := by
  refine ⟨hinv.1, hinv.2.1, fun β hβ => ?_⟩
  rcases hinv.2.2 β hβ with ⟨b, hb, hcons⟩ | hcert
  · simp only [List.mem_cons] at hb
    rcases hb with rfl | hrest
    · by_cases hU : P.primalL0Obj β ≤ P_hi
      · have hsc := P.l0_screen_simultaneous_sound hβ hcons hU hG
        exact Or.inl ⟨P.screenAssign b θ G, by simp, hsc⟩
      · exact Or.inr (Rat.le_trans (r_sub_nonpos_of_le (Rat.le_of_lt (Rat.not_le.mp hU))) htol)
    · exact Or.inl ⟨b, List.mem_cons_of_mem _ hrest, hcons⟩
  · exact Or.inr hcert

/-- Applying any sound partial screening `a'` (fixing any subset of undecided coordinates whose
exact conjugate gap certifies `fixed0` or `fixed1`, e.g. under outward-rounded `f64` arithmetic)
preserves `OpenStackInv` whenever `0 ≤ tol` and `P_hi - nodeDualObj P a θ ≤ G`. -/
public theorem l0_dfs_stack_screen_partial {m p : Nat} {P : L0BwenProb m p}
    {β_best : RVec p} {P_hi tol G : Rat}
    {a a' : Fin p → NodeState} {rest : List (Fin p → NodeState)}
    (hinv : OpenStackInv P β_best P_hi tol (a :: rest))
    (htol : 0 ≤ tol) (θ : RVec m) (hG : P_hi - P.nodeDualObj a θ ≤ G)
    (hstep : ∀ j, a' j = a j ∨
      (a j = .undec ∧ a' j = .fixed0 ∧ P.conjCoord j (P.xtVec θ j) + G < P.lam0 j) ∨
      (a j = .undec ∧ a' j = .fixed1 ∧ P.lam0 j + G < P.conjCoord j (P.xtVec θ j))) :
    OpenStackInv P β_best P_hi tol (a' :: rest) := by
  refine ⟨hinv.1, hinv.2.1, fun β hβ => ?_⟩
  rcases hinv.2.2 β hβ with ⟨b, hb, hcons⟩ | hcert
  · simp only [List.mem_cons] at hb
    rcases hb with rfl | hrest
    · by_cases hU : P.primalL0Obj β ≤ P_hi
      · refine Or.inl ⟨a', by simp, fun j => ?_⟩
        rcases hstep j with heq | ⟨hu, hf0, hscr⟩ | ⟨hu, hf1, hscr⟩
        · rw [heq]; exact hcons j
        · rw [hf0]
          have hz := P.l0_screen_fix0_sound hβ hcons hU hG j hu hscr
          exact ⟨fun _ => hz, fun h => (by cases h)⟩
        · rw [hf1]
          have hnz := P.l0_screen_fix1_sound hβ hcons hU hG j hu hscr
          exact ⟨fun h => (by cases h), fun _ => hnz⟩
      · exact Or.inr (Rat.le_trans (r_sub_nonpos_of_le (Rat.le_of_lt (Rat.not_le.mp hU))) htol)
    · exact Or.inl ⟨b, List.mem_cons_of_mem _ hrest, hcons⟩
  · exact Or.inr hcert

/-- Binary branching on coordinate `j` (`setAssign a j .fixed0`, `setAssign a j .fixed1`)
preserves `OpenStackInv`. -/
public theorem l0_dfs_stack_branch {m p : Nat} {P : L0BwenProb m p}
    {β_best : RVec p} {P_hi tol : Rat}
    {a : Fin p → NodeState} {rest : List (Fin p → NodeState)}
    (hinv : OpenStackInv P β_best P_hi tol (a :: rest)) (j : Fin p) :
    OpenStackInv P β_best P_hi tol
      (setAssign a j .fixed0 :: setAssign a j .fixed1 :: rest) := by
  refine ⟨hinv.1, hinv.2.1, fun β hβ => ?_⟩
  rcases hinv.2.2 β hβ with ⟨b, hb, hcons⟩ | hcert
  · simp only [List.mem_cons] at hb
    rcases hb with rfl | hrest
    · by_cases h0 : β j = 0
      · exact Or.inl ⟨setAssign b j .fixed0, by simp, consistent_setAssign_fixed0 hcons h0⟩
      · exact Or.inl ⟨setAssign b j .fixed1, by simp, consistent_setAssign_fixed1 hcons h0⟩
    · exact Or.inl ⟨b, by simp [hrest], hcons⟩
  · exact Or.inr hcert

/-- When the DFS open stack becomes empty, `β_best` is box-feasible and globally `tol`-optimal
over the box! -/
public theorem l0_dfs_stack_empty_global_opt {m p : Nat} {P : L0BwenProb m p}
    {β_best : RVec p} {P_hi tol : Rat}
    (hinv : OpenStackInv P β_best P_hi tol []) :
    P.BoxFeas β_best ∧
      ∀ β : RVec p, P.BoxFeas β → P.primalL0Obj β_best - P.primalL0Obj β ≤ tol := by
  refine ⟨hinv.1, fun β hβ => ?_⟩
  rcases hinv.2.2 β hβ with ⟨_, hmem, _⟩ | hcert
  · simp at hmem
  · exact Rat.le_trans (r_sub_le hinv.2.1 Rat.le_refl) hcert

/-- Leaf `BWEN` subproblem induced by a complete assignment (`assign j ≠ .undec` for all `j`):
`fixed0` coordinates are pinned to `[0, 0]`, `fixed1` coordinates retain `[lo j, hi j]`. -/
@[expose] public def leafBwenProb {m p : Nat} (P : L0BwenProb m p)
    (assign : Fin p → NodeState) : BwenProblem m p where
  X := P.X
  y := P.y
  lamPos := P.lamPos
  lamNeg := P.lamNeg
  rho := P.rho
  lo := fun j => if assign j = .fixed0 then 0 else P.lo j
  hi := fun j => if assign j = .fixed0 then 0 else P.hi j
  hlam := P.hlam
  hrho := P.hrho
  hbox := fun j => by
    by_cases h : assign j = .fixed0
    · simp [h]
    · simp [h, P.hbox j]
  hcurv := P.hcurv

/-- Constant `ℓ₀` offset `∑_{j : assign j = fixed1} lam0 j` on a leaf node. -/
@[expose] public def leafL0Const {m p : Nat} (P : L0BwenProb m p)
    (assign : Fin p → NodeState) : Rat :=
  finSum (fun j => if assign j = .fixed1 then P.lam0 j else 0)

/-- **Leaf Completeness Theorem (`<= std3`):**
When `S_bullet = ∅` (`∀ j, assign j ≠ .undec`), any certified `BWEN` solution `(β_leaf, θ_leaf)`
on `leafBwenProb P assign` with `P_leaf.obj β_leaf - P_leaf.dualObj θ_leaf ≤ tol` satisfies:
1. `P.BoxFeas β_leaf`,
2. `P.primalL0Obj β_leaf ≤ P_leaf.obj β_leaf + leafL0Const P assign`, and
3. `P.primalL0Obj β_leaf - P.nodeDualObj assign θ_leaf ≤ tol` (so updating the incumbent with
   `β_leaf` ALWAYS closes the leaf!). -/
public theorem l0_leaf_complete_of_bwen_subproblem {m p : Nat} (P : L0BwenProb m p)
    (assign : Fin p → NodeState) (hleaf : ∀ j, assign j ≠ .undec)
    (β_leaf : RVec p) (θ_leaf : RVec m) (tol : Rat)
    (hfeas : (leafBwenProb P assign).BoxFeas β_leaf)
    (hgap : (leafBwenProb P assign).obj β_leaf - (leafBwenProb P assign).dualObj θ_leaf ≤ tol) :
    P.BoxFeas β_leaf ∧
    P.primalL0Obj β_leaf ≤ (leafBwenProb P assign).obj β_leaf + leafL0Const P assign ∧
    P.primalL0Obj β_leaf - P.nodeDualObj assign θ_leaf ≤ tol := by
  have hbox : P.BoxFeas β_leaf := by
    intro j
    have hj := hfeas j
    dsimp only [leafBwenProb] at hj
    by_cases h0 : assign j = .fixed0
    · simp only [h0, ↓reduceIte] at hj
      have hbz : β_leaf j = 0 := Rat.le_antisymm hj.2 hj.1
      rw [hbz]; exact P.hzero j
    · simp only [h0, ↓reduceIte] at hj
      exact hj
  have hprimal :
      P.primalL0Obj β_leaf ≤ (leafBwenProb P assign).obj β_leaf + leafL0Const P assign := by
    unfold L0BwenProb.primalL0Obj BwenProblem.obj leafL0Const L0BwenProb.primalL0Coord
    have hres : (leafBwenProb P assign).res β_leaf = P.res β_leaf := rfl
    rw [hres]
    have hpen_eq : ∀ j, (leafBwenProb P assign).penCoord j (β_leaf j) = P.penCoord j (β_leaf j) :=
      fun _ => rfl
    have hsum_le :
        finSum (fun j => (if β_leaf j = 0 then 0 else P.lam0 j) + P.penCoord j (β_leaf j)) ≤
        finSum (fun j => (leafBwenProb P assign).penCoord j (β_leaf j)) +
        finSum (fun j => if assign j = .fixed1 then P.lam0 j else 0) := by
      rw [← finSum_add]
      refine finSum_le fun j => ?_
      rw [hpen_eq j]
      cases ha : assign j with
      | undec => exact absurd ha (hleaf j)
      | fixed0 =>
        have hj := hfeas j
        dsimp only [leafBwenProb] at hj
        simp only [ha, ↓reduceIte] at hj
        have hbz : β_leaf j = 0 := Rat.le_antisymm hj.2 hj.1
        simp only [hbz, ↓reduceIte, reduceCtorEq, Rat.zero_add, Rat.add_zero]; exact Rat.le_refl
      | fixed1 =>
        have hl0 := P.hlam0 j
        by_cases hbz : β_leaf j = 0
        · simp only [hbz, ↓reduceIte, Rat.zero_add]; exact r_le_add_of_nn_right hl0
        · simp only [hbz, ↓reduceIte]; rw [Rat.add_comm]; exact Rat.le_refl
    rw [Rat.add_assoc]
    exact r_add_le_left hsum_le _
  have hdual_eq : P.nodeDualObj assign θ_leaf =
      (leafBwenProb P assign).dualObj θ_leaf + leafL0Const P assign := by
    unfold L0BwenProb.nodeDualObj BwenProblem.dualObj leafL0Const
    have hy : (leafBwenProb P assign).y = P.y := rfl
    rw [hy]
    have h1 : finSum (fun j => P.nodeConjCoord j (assign j) (P.xtVec θ_leaf j)) =
        finSum (fun j =>
          (leafBwenProb P assign).conjCoord j ((leafBwenProb P assign).xtVec θ_leaf j)) -
        finSum (fun j => if assign j = .fixed1 then P.lam0 j else 0) := by
      rw [← finSum_sub]
      refine finSum_congr fun j => ?_
      have hxt : (leafBwenProb P assign).xtVec θ_leaf j = P.xtVec θ_leaf j := rfl
      rw [hxt]
      cases ha : assign j with
      | undec => exact absurd ha (hleaf j)
      | fixed0 =>
        simp only [L0BwenProb.nodeConjCoord]
        have hcj0 : (leafBwenProb P assign).conjCoord j (P.xtVec θ_leaf j) = 0 := by
          unfold BwenProblem.conjCoord BwenProblem.penCoord ratPosPart ratNegPart ratSq
          dsimp only [leafBwenProb]
          simp only [ha, ↓reduceIte]
          split
          · have hcl :
                ratClamp 0 0 (ratSoftAsym (P.lamPos j) (P.lamNeg j) (P.xtVec θ_leaf j) /
                  P.rho j) = 0 := by
              unfold ratClamp
              by_cases h1 : ratSoftAsym (P.lamPos j) (P.lamNeg j) (P.xtVec θ_leaf j) /
                  P.rho j < 0
              · simp only [h1, ↓reduceIte]
              · simp only [h1, ↓reduceIte]
                by_cases h2 : 0 < ratSoftAsym (P.lamPos j) (P.lamNeg j) (P.xtVec θ_leaf j) /
                    P.rho j
                · simp only [h2, ↓reduceIte]
                · simp only [h2, ↓reduceIte]
                  exact Rat.le_antisymm (Rat.not_lt.mp h2) (Rat.not_lt.mp h1)
            rw [hcl]
            simp only [Rat.le_refl, ↓reduceIte, Rat.neg_zero, Rat.mul_zero, Rat.add_zero,
              r_sub_zero]
          · simp only [Rat.le_refl, ↓reduceIte, Rat.neg_zero, Rat.mul_zero, Rat.add_zero,
              r_sub_zero, and_self]
        rw [hcj0]; simp only [reduceCtorEq, ↓reduceIte, r_sub_zero]
      | fixed1 =>
        simp only [L0BwenProb.nodeConjCoord, ↓reduceIte]
        have hcj : (leafBwenProb P assign).conjCoord j (P.xtVec θ_leaf j) =
            P.conjCoord j (P.xtVec θ_leaf j) := by
          unfold BwenProblem.conjCoord
          dsimp only [leafBwenProb]
          simp only [ha]
          rfl
        rw [hcj]
    rw [h1]; simp only [Rat.sub_eq_add_neg, Rat.neg_add, Rat.neg_neg]; ac_rfl
  refine ⟨hbox, hprimal, ?_⟩
  rw [hdual_eq]
  have hsub := r_sub_le hprimal (Rat.le_refl (a := (leafBwenProb P assign).dualObj θ_leaf +
    leafL0Const P assign))
  have hcancel : (leafBwenProb P assign).obj β_leaf + leafL0Const P assign -
      ((leafBwenProb P assign).dualObj θ_leaf + leafL0Const P assign) =
      (leafBwenProb P assign).obj β_leaf - (leafBwenProb P assign).dualObj θ_leaf := by
    simp only [Rat.sub_eq_add_neg, Rat.neg_add]
    rw [show (leafBwenProb P assign).obj β_leaf + leafL0Const P assign +
          (-(leafBwenProb P assign).dualObj θ_leaf + -leafL0Const P assign) =
        (leafBwenProb P assign).obj β_leaf + -(leafBwenProb P assign).dualObj θ_leaf +
          (leafL0Const P assign + -leafL0Const P assign) by ac_rfl,
      Rat.add_neg_cancel, Rat.add_zero]
  exact Rat.le_trans (hcancel ▸ hsub) hgap

end

#assert_std3 L0BwenProb.penCoord_zero
#assert_std3 L0BwenProb.l0_fenchel_conj_le
#assert_std3 L0BwenProb.l0_node_coord_fenchel_ineq
#assert_std3 L0BwenProb.l0_node_dual_gap_decomp
#assert_std3 L0BwenProb.l0_node_weak_duality
#assert_std3 L0BwenProb.l0_node_dual_sphere
#assert_std3 L0BwenProb.l0_screen_fix0_sound
#assert_std3 L0BwenProb.l0_screen_fix1_sound
#assert_std3 L0BwenProb.l0_screen_simultaneous_sound
#assert_std3 L0BwenProb.l0_node_gap_safe_zero
#assert_std3 l0_bnb_subtree_opt
#assert_std3 l0_bnb_tree_global_opt
#assert_std3 l0_dfs_stack_init
#assert_std3 l0_dfs_stack_incumbent_update
#assert_std3 l0_dfs_stack_prune
#assert_std3 l0_dfs_stack_screen
#assert_std3 l0_dfs_stack_screen_partial
#assert_std3 l0_dfs_stack_branch
#assert_std3 l0_dfs_stack_empty_global_opt
#assert_std3 l0_leaf_complete_of_bwen_subproblem

end LeanQbe.T.Examples.NumOpt.Spec
