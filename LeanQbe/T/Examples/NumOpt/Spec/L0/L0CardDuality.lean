/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.NumOpt.Spec.L0.L0BnbDuality
import Init.Grind
meta import LeanQbe.T.Native.Std3Guard

/-!
# `NumOpt.Spec.L0CardDuality`: Cardinality-Capped Exact `ℓ₀` Duality, Screening, & Tree Bounds

Pure Tier-0 (`Init`-only, `0` Mathlib, `<= std3`) exact theory for cardinality-constrained `ℓ₀`
Box-Constrained Per-Index-Weighted Elastic Net (`‖β‖₀ ≤ K` and exact `‖β‖₀ = K`):
1. **Support & Node Counting (`finCount`, `supportCount`, `nodeFixed1Count`, `nodeUndecCount`)**:
   - Exact `O(1)` infeasibility pruning (`l0_card_infeasible_gt`, `l0_card_exact_infeasible_lt`)
     and exact leaf collapse (`l0_card_collapse_eq`, `l0_card_exact_collapse_to1`).
2. **`μ`-Shifted `TopSum_r` Weak Duality (`l0_card_mu_weak_duality`) & Exact Gap Decomposition**:
   For any `μ ≥ 0`, `θ : RVec m`, and remaining budget `r := K - |S_1|`,
   `D_card(ν, K, θ, μ) ≤ primalL0Obj β - ½ ‖res(β) - θ‖₂² ≤ primalL0Obj β`
   for EVERY box-feasible `β` consistent with `ν` with `‖β‖₀ ≤ K` (zero sorting proofs!).
   Plus tightness / optimality of separating threshold `μ = g_{(r+1)}` (`l0_card_mu_tight`).
3. **Strengthened Simultaneous Node Screening & Dual Sphere**:
   `l0_card_screen_fix0_sound` (works even at pure BSS `lam0 = 0` when `μ > 0`),
   `l0_card_screen_fix1_sound`, `l0_card_screen_simultaneous_sound`, and `l0_card_gap_safe_zero`.
4. **Cardinality-Capped Open-Stack Invariant & Binomial Tree Node Bound**:
   `L0CardOpenStackInv` with all stack transitions, `DfsStackInv` (`l0_card_dfs_stack_len_le`
   preserved across init/pop/replace/binary-branching), and `l0_card_tree_node_bound` proving
   `nodeCount ≤ cardTreeBound p K = 2 * binomSum p K - 1`, `depth ≤ p + 1`, and at most `K`
   `fixed1` steps on any root-to-leaf path.
5. **Compound-Group `max` `μ`-Shifted Dual Tightening (`CompDisjointFeas`)**:
   At-most-1 active replicate per compound cluster (`ECOSTRESS`/`OpenSpecy`), proving
   `cardClusterDualObj` tightens `cardNodeDualObj`, satisfies weak duality with `1`-strong
   concavity (`l0_card_cluster_mu_weak_duality`), and justifies immediate `fixed0` replicate
   pruning on the `fixed1` branch (`l0_card_cluster_branch_sound`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.NumOpt.Spec

/-! ## 1. Finite Boolean Counting Toolkit, Cardinality Modes, & Node Counts -/

/-- Exact count of indices `j : Fin p` satisfying a Boolean predicate `pred`. -/
@[expose] public def finCount {p : Nat} (pred : Fin p → Bool) : Nat :=
  (List.finRange p).foldl (fun acc j => if pred j then acc + 1 else acc) 0

/-- Cardinality (`ℓ₀` norm `‖β‖₀`): number of coordinates `j : Fin p` with `β j ≠ 0`. -/
@[expose] public def supportCount {p : Nat} (β : RVec p) : Nat :=
  finCount (fun j => if β j = 0 then false else true)

/-- Number of coordinates fixed to `fixed1` in a BnB node assignment (`k₁ = |S₁|`). -/
@[expose] public def nodeFixed1Count {p : Nat} (ν : Fin p → NodeState) : Nat :=
  finCount (fun j => ν j == .fixed1)

/-- Number of undecided coordinates in a BnB node assignment (`|S_•|`). -/
@[expose] public def nodeUndecCount {p : Nat} (ν : Fin p → NodeState) : Nat :=
  finCount (fun j => ν j == .undec)

/-- Number of coordinates fixed to `fixed0` in a BnB node assignment (`|S₀|`). -/
@[expose] public def nodeFixed0Count {p : Nat} (ν : Fin p → NodeState) : Nat :=
  finCount (fun j => ν j == .fixed0)

/-- Cardinality feasibility mode: at most `K` (`‖β‖₀ ≤ K`) or exact `K` (`‖β‖₀ = K`). -/
public inductive CardMode where
  | atMost (K : Nat)
  | exact (K : Nat)
  deriving DecidableEq, Repr

/-- Upper cardinality cap `K` of a `CardMode`. -/
@[expose] public def CardMode.cap : CardMode → Nat
  | .atMost K => K
  | .exact K => K

/-- Cardinality feasibility predicate for `CardMode`. -/
@[expose] public def CardFeas {p : Nat} (mode : CardMode) (β : RVec p) : Prop :=
  match mode with
  | .atMost K => supportCount β ≤ K
  | .exact K => supportCount β = K

/-- Combined node consistency and cardinality cap `‖β‖₀ ≤ K`. -/
@[expose] public def NodeCardConsistent {p : Nat} (ν : Fin p → NodeState) (K : Nat)
    (β : RVec p) : Prop :=
  Consistent ν β ∧ supportCount β ≤ K

/-- Leaf collapse: fix all remaining undecided coordinates to `fixed0` (used when `|S₁| = K`). -/
@[expose] public def collapseUndecTo0 {p : Nat} (ν : Fin p → NodeState) : Fin p → NodeState :=
  fun j => match ν j with | .undec => .fixed0 | s => s

/-- Exact-cardinality force-1 collapse: fix all remaining undecided coordinates to `fixed1`
(used when `|S₁| + |S_•| = K` under exact `‖β‖₀ = K`). -/
@[expose] public def collapseUndecTo1 {p : Nat} (ν : Fin p → NodeState) : Fin p → NodeState :=
  fun j => match ν j with | .undec => .fixed1 | s => s

private theorem foldl_count_shift {α : Type} (l : List α) (f : α → Bool) (init : Nat) :
    l.foldl (fun acc x => if f x then acc + 1 else acc) init =
      init + l.foldl (fun acc x => if f x then acc + 1 else acc) 0 := by
  induction l generalizing init with
  | nil => simp
  | cons a t ih =>
    simp only [List.foldl_cons]
    cases hfa : f a with
    | true =>
      simp only [↓reduceIte]
      rw [ih (init + 1), ih (0 + 1)]; omega
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      rw [ih init]

private theorem foldl_count_congr {α : Type} (l : List α) (f g : α → Bool)
    (h : ∀ x ∈ l, f x = g x) :
    l.foldl (fun acc x => if f x then acc + 1 else acc) 0 =
      l.foldl (fun acc x => if g x then acc + 1 else acc) 0 := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    simp only [List.foldl_cons]
    rw [foldl_count_shift t f, foldl_count_shift t g, h a List.mem_cons_self,
      ih (fun x hx => h x (List.mem_cons_of_mem a hx))]

private theorem foldl_count_le {α : Type} (l : List α) (f g : α → Bool)
    (h : ∀ x ∈ l, f x = true → g x = true) :
    l.foldl (fun acc x => if f x then acc + 1 else acc) 0 ≤
      l.foldl (fun acc x => if g x then acc + 1 else acc) 0 := by
  induction l with
  | nil => exact Nat.le_refl 0
  | cons a t ih =>
    simp only [List.foldl_cons]
    rw [foldl_count_shift t f, foldl_count_shift t g]
    have ht := ih (fun x hx => h x (List.mem_cons_of_mem a hx))
    cases hfa : f a with
    | true =>
      have hga := h a List.mem_cons_self hfa
      simp only [hga, ↓reduceIte]; omega
    | false =>
      cases hga : g a <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> omega

private theorem foldl_count_add_disjoint {α : Type} (l : List α) (f g : α → Bool)
    (hdisj : ∀ x ∈ l, f x = true → g x = false) :
    l.foldl (fun acc x => if f x || g x then acc + 1 else acc) 0 =
      l.foldl (fun acc x => if f x then acc + 1 else acc) 0 +
      l.foldl (fun acc x => if g x then acc + 1 else acc) 0 := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    simp only [List.foldl_cons]
    rw [foldl_count_shift t (fun x => f x || g x), foldl_count_shift t f, foldl_count_shift t g,
      ih (fun x hx => hdisj x (List.mem_cons_of_mem a hx))]
    cases hfa : f a with
    | false =>
      cases hga : g a <;> simp <;> omega
    | true =>
      have hga := hdisj a List.mem_cons_self hfa
      simp [hga]; omega

private theorem foldl_count_true {α : Type} (l : List α) :
    l.foldl (fun acc (_ : α) => acc + 1) 0 = l.length := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    simp only [List.foldl_cons, List.length_cons]
    have hs := foldl_count_shift t (fun _ => true) 1
    simp only [↓reduceIte] at hs
    rw [hs, ih]; omega

private theorem foldl_count_false {α : Type} (l : List α) :
    l.foldl (fun acc (_ : α) => acc) 0 = 0 := by
  induction l with
  | nil => rfl
  | cons _ t ih => simp only [List.foldl_cons]; exact ih

private theorem foldl_count_eq_zero_iff {α : Type} (l : List α) (f : α → Bool) :
    l.foldl (fun acc x => if f x then acc + 1 else acc) 0 = 0 ↔ ∀ x ∈ l, f x = false := by
  induction l with
  | nil => simp
  | cons a t ih =>
    simp only [List.foldl_cons, List.mem_cons]
    rw [foldl_count_shift t f]
    constructor
    · intro h
      cases hfa : f a with
      | true => simp only [hfa, ↓reduceIte] at h; omega
      | false =>
        simp only [hfa, Bool.false_eq_true, ↓reduceIte, Nat.zero_add] at h
        intro x hx
        rcases hx with rfl | hxt
        · exact hfa
        · exact ih.mp h x hxt
    · intro h
      have hfa := h a (Or.inl rfl)
      have ht := ih.mpr (fun x hx => h x (Or.inr hx))
      simp [hfa, ht]

private theorem foldl_count_update {α : Type} [DecidableEq α] (l : List α) (hnodup : l.Nodup)
    (f : α → Bool) (j : α) (hj : j ∈ l) (b : Bool) :
    l.foldl (fun acc x => if (if x = j then b else f x) then acc + 1 else acc) 0 +
        (if f j then 1 else 0) =
      l.foldl (fun acc x => if f x then acc + 1 else acc) 0 + (if b then 1 else 0) := by
  induction l with
  | nil => cases hj
  | cons a t ih =>
    simp only [List.foldl_cons]
    rw [foldl_count_shift t (fun x => if x = j then b else f x), foldl_count_shift t f]
    have hcons := List.nodup_cons.mp hnodup
    by_cases haj : a = j
    · subst haj
      have hnt : a ∉ t := hcons.1
      have hcongr : t.foldl (fun acc x => if (if x = a then b else f x) then acc + 1 else acc) 0 =
          t.foldl (fun acc x => if f x then acc + 1 else acc) 0 :=
        foldl_count_congr t _ _ fun x hx => by
          have hne : x ≠ a := fun h => hnt (h ▸ hx)
          simp [hne]
      rw [hcongr]
      simp only [↓reduceIte]
      cases hfa : f a <;> cases b <;> simp <;> omega
    · have hjt : j ∈ t := by
        simp only [List.mem_cons] at hj
        rcases hj with rfl | hmem
        · exact absurd rfl haj
        · exact hmem
      have iht := ih hcons.2 hjt
      simp only [haj, ↓reduceIte]
      cases hfa : f a <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> omega

private theorem foldl_rat_shift {α : Type} (l : List α) (f : α → Rat) (init : Rat) :
    l.foldl (fun acc x => acc + f x) init = init + l.foldl (fun acc x => acc + f x) 0 := by
  induction l generalizing init with
  | nil => grind
  | cons a t ih =>
    simp only [List.foldl_cons]
    rw [ih (init + f a), ih (0 + f a)]
    grind

private theorem foldl_count_cast_rat {α : Type} (l : List α) (f : α → Bool) :
    ((l.foldl (fun acc x => if f x then acc + 1 else acc) 0 : Nat) : Rat) =
      l.foldl (fun acc x => acc + if f x then (1 : Rat) else 0) 0 := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    simp only [List.foldl_cons]
    rw [foldl_count_shift t f,
      foldl_rat_shift t (fun x => if f x then (1 : Rat) else 0),
      Rat.natCast_add, ih]
    cases f a <;> simp <;> grind

public section

theorem finCount_congr {p : Nat} {f g : Fin p → Bool} (h : ∀ j, f j = g j) :
    finCount f = finCount g :=
  foldl_count_congr (List.finRange p) f g (fun x _ => h x)

theorem finCount_le {p : Nat} {f g : Fin p → Bool} (h : ∀ j, f j = true → g j = true) :
    finCount f ≤ finCount g :=
  foldl_count_le (List.finRange p) f g (fun x _ => h x)

theorem finCount_add_disjoint {p : Nat} (f g : Fin p → Bool)
    (hdisj : ∀ j, f j = true → g j = false) :
    finCount (fun j => f j || g j) = finCount f + finCount g :=
  foldl_count_add_disjoint (List.finRange p) f g (fun x _ => hdisj x)

theorem finCount_true {p : Nat} : finCount (fun (_ : Fin p) => true) = p := by
  unfold finCount
  simp only [↓reduceIte]
  rw [foldl_count_true, List.length_finRange]

theorem finCount_false {p : Nat} : finCount (fun (_ : Fin p) => false) = 0 := by
  unfold finCount
  simp only [Bool.false_eq_true, ↓reduceIte]
  exact foldl_count_false (List.finRange p)

theorem finCount_le_card {p : Nat} (f : Fin p → Bool) : finCount f ≤ p := by
  have h := finCount_le (f := f) (g := fun _ => true) (fun _ _ => rfl)
  rwa [finCount_true] at h

theorem finCount_eq_zero_iff {p : Nat} (f : Fin p → Bool) :
    finCount f = 0 ↔ ∀ j, f j = false := by
  unfold finCount
  rw [foldl_count_eq_zero_iff]
  exact ⟨fun h j => h j (List.mem_finRange j), fun h j _ => h j⟩

theorem finCount_update {p : Nat} (f : Fin p → Bool) (j : Fin p) (b : Bool) :
    finCount (fun i => if i = j then b else f i) + (if f j then 1 else 0) =
      finCount f + (if b then 1 else 0) :=
  foldl_count_update (List.finRange p) (List.nodup_finRange p) f j (List.mem_finRange j) b

theorem finCount_cast_rat {p : Nat} (f : Fin p → Bool) :
    (finCount f : Rat) = finSum (fun j => if f j then (1 : Rat) else 0) :=
  foldl_count_cast_rat (List.finRange p) f

theorem finSum_ite_bool_const {p : Nat} (f : Fin p → Bool) (c : Rat) :
    finSum (fun j => if f j then c else 0) = (finCount f : Rat) * c := by
  rw [finCount_cast_rat]
  have h1 : finSum (fun j => if f j then c else 0) =
      finSum (fun j => c * (if f j then (1 : Rat) else 0)) :=
    finSum_congr fun j => by cases f j <;> simp <;> grind
  rw [h1, finSum_mul_left]; grind

theorem cardFeas_le_cap {p : Nat} {mode : CardMode} {β : RVec p}
    (h : CardFeas mode β) : supportCount β ≤ mode.cap := by
  cases mode with
  | atMost K => exact h
  | exact K => unfold CardFeas at h; dsimp only [CardMode.cap]; omega

theorem supportCount_zero {p : Nat} : supportCount (fun (_ : Fin p) => (0 : Rat)) = 0 := by
  unfold supportCount
  simp only [↓reduceIte]
  exact finCount_false

theorem supportCount_eq_zero_iff {p : Nat} (β : RVec p) :
    supportCount β = 0 ↔ ∀ j, β j = 0 := by
  unfold supportCount
  rw [finCount_eq_zero_iff]
  constructor
  · intro h j
    have hj := h j
    by_cases h0 : β j = 0
    · exact h0
    · simp [h0] at hj
  · intro h j; simp [h j]

theorem supportCount_setCoord_le {p : Nat} (β : RVec p) (j : Fin p) (z : Rat)
    (hnz : β j ≠ 0) : supportCount (setCoord β j z) ≤ supportCount β := by
  unfold supportCount
  have hu := finCount_update (fun i => if β i = 0 then false else true) j
    (if z = 0 then false else true)
  have hcongr : finCount (fun i => if setCoord β j z i = 0 then false else true) =
      finCount (fun i => if i = j then (if z = 0 then false else true)
        else (if β i = 0 then false else true)) :=
    finCount_congr fun i => by
      unfold setCoord
      by_cases hij : i = j <;> simp [hij]
  rw [hcongr]
  have h1 : (if (if β j = 0 then false else true) = true then 1 else 0) = 1 := by simp [hnz]
  have h2 : (if (if z = 0 then false else true) = true then 1 else 0) ≤ 1 := by
    by_cases hz : z = 0 <;> simp [hz]
  omega

theorem nodeFixed1Count_all_undec {p : Nat} :
    nodeFixed1Count (fun (_ : Fin p) => NodeState.undec) = 0 := by
  unfold nodeFixed1Count
  have hc : (fun (_ : Fin p) => NodeState.undec == NodeState.fixed1) = (fun _ => false) := rfl
  rw [hc]; exact finCount_false

theorem nodeUndecCount_all_undec {p : Nat} :
    nodeUndecCount (fun (_ : Fin p) => NodeState.undec) = p := by
  unfold nodeUndecCount
  have hc : (fun (_ : Fin p) => NodeState.undec == NodeState.undec) = (fun _ => true) := rfl
  rw [hc]; exact finCount_true

theorem node_counts_sum {p : Nat} (ν : Fin p → NodeState) :
    nodeFixed1Count ν + nodeUndecCount ν + nodeFixed0Count ν = p := by
  unfold nodeFixed1Count nodeUndecCount nodeFixed0Count
  have h1 := finCount_add_disjoint (fun j => ν j == .fixed1) (fun j => ν j == .undec)
    fun j h => by cases hs : ν j <;> simp [hs] at h ⊢
  have h2 := finCount_add_disjoint
    (fun j => (ν j == .fixed1) || (ν j == .undec)) (fun j => ν j == .fixed0)
    fun j h => by cases hs : ν j <;> simp [hs] at h ⊢
  have hall :
      finCount (fun j => ((ν j == .fixed1) || (ν j == .undec)) || (ν j == .fixed0)) = p := by
    rw [finCount_congr (g := fun _ => true) (fun j => by cases ν j <;> rfl)]
    exact finCount_true
  omega

theorem nodeFixed1Count_setAssign_fixed1 {p : Nat} (ν : Fin p → NodeState) (j : Fin p)
    (hu : ν j = .undec) :
    nodeFixed1Count (setAssign ν j .fixed1) = nodeFixed1Count ν + 1 := by
  unfold nodeFixed1Count
  have hcongr : finCount (fun i => setAssign ν j .fixed1 i == .fixed1) =
      finCount (fun i => if i = j then true else (ν i == .fixed1)) :=
    finCount_congr fun i => by
      unfold setAssign
      by_cases hij : i = j <;> simp [hij]
  rw [hcongr]
  have hu' := finCount_update (fun i => ν i == .fixed1) j true
  have hne : (ν j == .fixed1) = false := by rw [hu]; rfl
  simp only [hne, Bool.false_eq_true, ↓reduceIte] at hu'; omega

theorem nodeFixed1Count_setAssign_fixed0 {p : Nat} (ν : Fin p → NodeState) (j : Fin p)
    (hu : ν j = .undec) :
    nodeFixed1Count (setAssign ν j .fixed0) = nodeFixed1Count ν := by
  unfold nodeFixed1Count
  have hcongr : finCount (fun i => setAssign ν j .fixed0 i == .fixed1) =
      finCount (fun i => if i = j then false else (ν i == .fixed1)) :=
    finCount_congr fun i => by
      unfold setAssign
      by_cases hij : i = j <;> simp [hij]
  rw [hcongr]
  have hu' := finCount_update (fun i => ν i == .fixed1) j false
  have hne : (ν j == .fixed1) = false := by rw [hu]; rfl
  simp only [hne, Bool.false_eq_true, ↓reduceIte] at hu'; omega

theorem nodeUndecCount_setAssign_fixed1 {p : Nat} (ν : Fin p → NodeState) (j : Fin p)
    (hu : ν j = .undec) :
    nodeUndecCount (setAssign ν j .fixed1) + 1 = nodeUndecCount ν := by
  unfold nodeUndecCount
  have hcongr : finCount (fun i => setAssign ν j .fixed1 i == .undec) =
      finCount (fun i => if i = j then false else (ν i == .undec)) :=
    finCount_congr fun i => by
      unfold setAssign
      by_cases hij : i = j <;> simp [hij]
  rw [hcongr]
  have hu' := finCount_update (fun i => ν i == .undec) j false
  have heq : (ν j == .undec) = true := by rw [hu]; rfl
  simp only [heq, Bool.false_eq_true, ↓reduceIte] at hu'; omega

theorem nodeUndecCount_setAssign_fixed0 {p : Nat} (ν : Fin p → NodeState) (j : Fin p)
    (hu : ν j = .undec) :
    nodeUndecCount (setAssign ν j .fixed0) + 1 = nodeUndecCount ν := by
  unfold nodeUndecCount
  have hcongr : finCount (fun i => setAssign ν j .fixed0 i == .undec) =
      finCount (fun i => if i = j then false else (ν i == .undec)) :=
    finCount_congr fun i => by
      unfold setAssign
      by_cases hij : i = j <;> simp [hij]
  rw [hcongr]
  have hu' := finCount_update (fun i => ν i == .undec) j false
  have heq : (ν j == .undec) = true := by rw [hu]; rfl
  simp only [heq, Bool.false_eq_true, ↓reduceIte] at hu'; omega

/-- Active undecided count: coordinates `j` with `ν j = .undec` and `β j ≠ 0`. -/
@[expose] public def undecActiveCount {p : Nat} (ν : Fin p → NodeState) (β : RVec p) : Nat :=
  finCount (fun j => (ν j == .undec) && (if β j = 0 then false else true))

/-- Exact support decomposition under `Consistent ν β`:
`supportCount β = nodeFixed1Count ν + undecActiveCount ν β`. -/
public theorem consistent_supportCount_decomp {p : Nat} {ν : Fin p → NodeState} {β : RVec p}
    (hcons : Consistent ν β) :
    supportCount β = nodeFixed1Count ν + undecActiveCount ν β := by
  unfold supportCount nodeFixed1Count undecActiveCount
  have hdisj : ∀ j : Fin p, (ν j == .fixed1) = true →
      ((ν j == .undec) && (if β j = 0 then false else true)) = false := by
    intro j h1
    cases hs : ν j <;> simp [hs] at h1 ⊢
  rw [← finCount_add_disjoint _ _ hdisj]
  refine finCount_congr fun j => ?_
  cases hs : ν j with
  | fixed0 =>
    have hz := (hcons j).1 hs
    simp [hz]
  | fixed1 =>
    have hnz := (hcons j).2 hs
    simp [hnz]
  | undec =>
    by_cases hz : β j = 0 <;> simp [hz]

/-- Consistency implies `|S₁| ≤ ‖β‖₀`. -/
public theorem consistent_fixed1_le_supportCount {p : Nat} {ν : Fin p → NodeState} {β : RVec p}
    (hcons : Consistent ν β) : nodeFixed1Count ν ≤ supportCount β := by
  rw [consistent_supportCount_decomp hcons]; omega

/-- Consistency implies `‖β‖₀ ≤ |S₁| + |S_•|`. -/
public theorem consistent_supportCount_le_fixed1_add_undec {p : Nat}
    {ν : Fin p → NodeState} {β : RVec p} (hcons : Consistent ν β) :
    supportCount β ≤ nodeFixed1Count ν + nodeUndecCount ν := by
  rw [consistent_supportCount_decomp hcons]
  have hle : undecActiveCount ν β ≤ nodeUndecCount ν := by
    unfold undecActiveCount nodeUndecCount
    exact finCount_le fun j h => by
      cases hs : ν j <;> simp [hs] at h ⊢
  omega

/-- **`O(1)` Cardinality Infeasibility Pruning (`<= std3`):**
If `|S₁| > K`, NO vector `β` consistent with `ν` can satisfy `‖β‖₀ ≤ K`. -/
public theorem l0_card_infeasible_gt {p : Nat} {ν : Fin p → NodeState} {K : Nat}
    (hgt : K < nodeFixed1Count ν) :
    ∀ β : RVec p, Consistent ν β → supportCount β ≤ K → False := by
  intro β hcons hle
  have := consistent_fixed1_le_supportCount hcons
  omega

/-- **`O(1)` Exact-Cardinality Lower Infeasibility Pruning (`<= std3`):**
If `|S₁| + |S_•| < K`, NO vector `β` consistent with `ν` can satisfy `‖β‖₀ = K`. -/
public theorem l0_card_exact_infeasible_lt {p : Nat} {ν : Fin p → NodeState} {K : Nat}
    (hlt : nodeFixed1Count ν + nodeUndecCount ν < K) :
    ∀ β : RVec p, Consistent ν β → supportCount β = K → False := by
  intro β hcons heq
  have := consistent_supportCount_le_fixed1_add_undec hcons
  omega

/-- **Exact Leaf Collapse at Budget Saturation (`|S₁| = K`, `<= std3`):**
When `nodeFixed1Count ν = K`, EVERY `β` consistent with `ν` with `‖β‖₀ ≤ K` satisfies
`β j = 0` for all undecided `j`, hence is consistent with the complete leaf `collapseUndecTo0 ν`. -/
public theorem l0_card_collapse_eq {p : Nat} {ν : Fin p → NodeState} {K : Nat}
    (heq : nodeFixed1Count ν = K) {β : RVec p}
    (hcons : Consistent ν β) (hle : supportCount β ≤ K) :
    (∀ j : Fin p, ν j = .undec → β j = 0) ∧ Consistent (collapseUndecTo0 ν) β := by
  have hdec := consistent_supportCount_decomp hcons
  have hu0 : undecActiveCount ν β = 0 := by omega
  have hall := (finCount_eq_zero_iff _).mp hu0
  have hz : ∀ j : Fin p, ν j = .undec → β j = 0 := by
    intro j hu
    have hj := hall j
    by_cases h0 : β j = 0
    · exact h0
    · simp [hu, h0] at hj
  refine ⟨hz, fun j => ?_⟩
  unfold collapseUndecTo0
  cases hs : ν j with
  | fixed0 => exact ⟨fun _ => (hcons j).1 hs, fun h => (by cases h)⟩
  | fixed1 => exact ⟨fun h => (by cases h), fun _ => (hcons j).2 hs⟩
  | undec => exact ⟨fun _ => hz j hs, fun h => (by cases h)⟩

theorem collapseUndecTo0_is_leaf {p : Nat} (ν : Fin p → NodeState) :
    ∀ j : Fin p, collapseUndecTo0 ν j ≠ .undec := by
  intro j; unfold collapseUndecTo0; cases ν j <;> decide

/-- **Exact-Cardinality Force-1 Collapse (`|S₁| + |S_•| = K`, `<= std3`):**
Under exact `‖β‖₀ = K`, when `nodeFixed1Count ν + nodeUndecCount ν = K`, EVERY `β` consistent
with `ν` and `supportCount β = K` has `β j ≠ 0` for all undecided `j`, hence is consistent with
the complete leaf `collapseUndecTo1 ν`. -/
public theorem l0_card_exact_collapse_to1 {p : Nat} {ν : Fin p → NodeState} {K : Nat}
    (heq : nodeFixed1Count ν + nodeUndecCount ν = K) {β : RVec p}
    (hcons : Consistent ν β) (hcard : supportCount β = K) :
    (∀ j : Fin p, ν j = .undec → β j ≠ 0) ∧ Consistent (collapseUndecTo1 ν) β := by
  have hdec := consistent_supportCount_decomp hcons
  have hueq : undecActiveCount ν β = nodeUndecCount ν := by omega
  have hcomp : finCount (fun j => (ν j == .undec) && (if β j = 0 then true else false)) = 0 := by
    have hdisj : ∀ j : Fin p,
        ((ν j == .undec) && (if β j = 0 then false else true)) = true →
        ((ν j == .undec) && (if β j = 0 then true else false)) = false := by
      intro j h
      by_cases h0 : β j = 0 <;> simp [h0] at h ⊢
    have hsum := finCount_add_disjoint _ _ hdisj
    have htot : finCount (fun j =>
        ((ν j == .undec) && (if β j = 0 then false else true)) ||
        ((ν j == .undec) && (if β j = 0 then true else false))) = nodeUndecCount ν := by
      unfold nodeUndecCount
      exact finCount_congr fun j => by
        cases ν j <;> by_cases h0 : β j = 0 <;> simp [h0]
    unfold undecActiveCount at hueq
    omega
  have hall := (finCount_eq_zero_iff _).mp hcomp
  have hnz : ∀ j : Fin p, ν j = .undec → β j ≠ 0 := by
    intro j hu h0
    have hj := hall j
    simp [hu, h0] at hj
  refine ⟨hnz, fun j => ?_⟩
  unfold collapseUndecTo1
  cases hs : ν j with
  | fixed0 => exact ⟨fun _ => (hcons j).1 hs, fun h => (by cases h)⟩
  | fixed1 => exact ⟨fun h => (by cases h), fun _ => (hcons j).2 hs⟩
  | undec => exact ⟨fun h => (by cases h), fun _ => hnz j hs⟩

theorem collapseUndecTo1_is_leaf {p : Nat} (ν : Fin p → NodeState) :
    ∀ j : Fin p, collapseUndecTo1 ν j ≠ .undec := by
  intro j; unfold collapseUndecTo1; cases ν j <;> decide

end

/-! ## 2. `μ`-Shifted `TopSum_r` Weak Duality & Tightness -/

namespace L0BwenProb

variable {m p : Nat} (P : L0BwenProb m p)

/-- Per-coordinate `μ`-shifted node conjugate:
- `fixed0`: `0`
- `fixed1`: `conjCoord j v - lam0 j`
- `undec`:  `max 0 (conjCoord j v - lam0 j - μ)` -/
@[expose] public def cardNodeConjCoord (j : Fin p) (s : NodeState) (v μ : Rat) : Rat :=
  match s with
  | .fixed0 => 0
  | .fixed1 => P.conjCoord j v - P.lam0 j
  | .undec => max 0 (P.conjCoord j v - P.lam0 j - μ)

/-- Unshifted undecided gain `g_j(v) = max 0 (conjCoord j v - lam0 j)`. -/
@[expose] public def undecGain (j : Fin p) (v : Rat) : Rat :=
  max 0 (P.conjCoord j v - P.lam0 j)

/-- Cardinality-capped `μ`-shifted node dual objective:
`D_card(ν, K, θ, μ) = ⟨y, θ⟩ - ½ ‖θ‖₂² + ∑_{j ∈ S₁} (λ_{0,j} - h_j*(v_j))`
`  - (K - |S₁|) · μ - ∑_{j ∈ S_•} max(0, h_j*(v_j) - λ_{0,j} - μ)`. -/
@[expose] public def cardNodeDualObj (ν : Fin p → NodeState) (K : Nat)
    (θ : RVec m) (μ : Rat) : Rat :=
  dot P.y θ - (1 / 2) * normSq θ - ((K - nodeFixed1Count ν : Nat) : Rat) * μ -
    finSum (fun j => P.cardNodeConjCoord j (ν j) (P.xtVec θ j) μ)

/-- Cardinality node primal-dual gap `primalL0Obj P β - cardNodeDualObj P ν K θ μ`. -/
@[expose] public def cardNodeDualGap (ν : Fin p → NodeState) (K : Nat)
    (β : RVec p) (θ : RVec m) (μ : Rat) : Rat :=
  P.primalL0Obj β - P.cardNodeDualObj ν K θ μ

/-- Per-coordinate `μ`-shifted Fenchel slack for `cardNodeDualGap`. -/
@[expose] public def cardCoordSlack (ν : Fin p → NodeState) (β : RVec p) (θ : RVec m)
    (μ : Rat) (j : Fin p) : Rat :=
  P.primalL0Coord j (β j) + P.cardNodeConjCoord j (ν j) (P.xtVec θ j) μ +
    (if ν j = .undec ∧ β j ≠ 0 then μ else 0) - β j * P.xtVec θ j

/-- Simultaneous `μ`-shifted cardinality node screening map: fixes undecided coordinates whose
`μ`-shifted conjugate gap strictly certifies `β j = 0` (`fixed0`) or `β j ≠ 0` (`fixed1`). -/
@[expose] public def cardScreenAssign (ν : Fin p → NodeState) (θ : RVec m)
    (μ G : Rat) : Fin p → NodeState :=
  fun j =>
    match ν j with
    | .undec =>
      if P.conjCoord j (P.xtVec θ j) + G < P.lam0 j + μ then .fixed0
      else if P.lam0 j + μ + G < P.conjCoord j (P.xtVec θ j) then .fixed1
      else .undec
    | s => s

public section

theorem max_zero_sub_eq (a μ : Rat) (hμ : 0 ≤ μ) :
    max (0 : Rat) (max (0 : Rat) a - μ) = max (0 : Rat) (a - μ) := by
  change (if (0 : Rat) ≤ (if (0 : Rat) ≤ a then a else 0) - μ then
      (if (0 : Rat) ≤ a then a else 0) - μ else 0) =
    if (0 : Rat) ≤ a - μ then a - μ else 0
  by_cases ha : (0 : Rat) ≤ a
  · simp [ha]
  · have h1 : ¬((0 : Rat) ≤ 0 - μ) ∨ μ = 0 := by grind
    have h2 : ¬((0 : Rat) ≤ a - μ) := by grind
    simp only [ha, h2, ↓reduceIte]
    split <;> grind

theorem cardNodeDualObj_mu_zero (ν : Fin p → NodeState) (K : Nat) (θ : RVec m) :
    P.cardNodeDualObj ν K θ 0 = P.nodeDualObj ν θ := by
  unfold cardNodeDualObj nodeDualObj
  have hsum : finSum (fun j => P.cardNodeConjCoord j (ν j) (P.xtVec θ j) 0) =
      finSum (fun j => P.nodeConjCoord j (ν j) (P.xtVec θ j)) := by
    refine finSum_congr fun j => ?_
    unfold cardNodeConjCoord nodeConjCoord
    cases ν j with
    | fixed0 => rfl
    | fixed1 => rfl
    | undec =>
      have h0 : P.conjCoord j (P.xtVec θ j) - P.lam0 j - 0 =
          P.conjCoord j (P.xtVec θ j) - P.lam0 j := by grind
      rw [h0]
  rw [hsum]; grind

/-- Per-coordinate `μ`-shifted Fenchel slack is nonnegative for box-feasible consistent `β`. -/
public theorem l0_card_coord_slack_nonneg {ν : Fin p → NodeState} {β : RVec p}
    (hβ : P.BoxFeas β) (hcons : Consistent ν β) (θ : RVec m) (μ : Rat) (j : Fin p) :
    0 ≤ P.cardCoordSlack ν β θ μ j := by
  unfold cardCoordSlack primalL0Coord cardNodeConjCoord
  cases hs : ν j with
  | fixed0 =>
    have hz : β j = 0 := (hcons j).1 hs
    rw [hz, P.penCoord_zero j]; simp; grind
  | fixed1 =>
    have hnz : β j ≠ 0 := (hcons j).2 hs
    have hf := P.toBwenProblem.penCoord_fenchel_ineq j (P.xtVec θ j) (hβ j)
    simp only [hnz, ↓reduceIte]; grind
  | undec =>
    by_cases h0 : β j = 0
    · rw [h0, P.penCoord_zero j]
      simp only [↓reduceIte]
      have hge := rat_max_ge_left 0 (P.conjCoord j (P.xtVec θ j) - P.lam0 j - μ)
      grind
    · simp only [h0, ↓reduceIte]
      have hf := P.toBwenProblem.penCoord_fenchel_ineq j (P.xtVec θ j) (hβ j)
      have hge := rat_max_ge_right 0 (P.conjCoord j (P.xtVec θ j) - P.lam0 j - μ)
      grind

/-- **Exact Cardinality Node Primal-Dual Gap Decomposition (`<= std3`):**
`primalL0Obj P β - cardNodeDualObj P ν K θ μ =`
`  ½ ‖res(β) - θ‖₂² + ((K - |S₁|) - |S_• ∩ supp(β)|) · μ + ∑_j cardCoordSlack j`. -/
public theorem l0_card_dual_gap_decomp (ν : Fin p → NodeState) (K : Nat)
    (β : RVec p) (θ : RVec m) (μ : Rat) :
    P.cardNodeDualGap ν K β θ μ =
      (1 / 2) * normSq (vecSub (P.res β) θ) +
      (((K - nodeFixed1Count ν : Nat) : Rat) - (undecActiveCount ν β : Rat)) * μ +
      finSum (P.cardCoordSlack ν β θ μ) := by
  unfold cardNodeDualGap primalL0Obj cardNodeDualObj
  have hsq : (1 / 2) * normSq (P.res β) - (dot P.y θ - (1 / 2) * normSq θ) =
      (1 / 2) * normSq (vecSub (P.res β) θ) - dot (P.matVec β) θ := by
    have hdot : dot (P.res β) θ = dot P.y θ - dot (P.matVec β) θ := by
      unfold dot BwenProblem.res vecSub
      rw [← finSum_sub]
      exact finSum_congr fun i => by grind
    have hns : normSq (vecSub (P.res β) θ) =
        normSq (P.res β) - 2 * dot (P.res β) θ + normSq θ := by
      unfold normSq dot vecSub ratSq
      have h1 : finSum (fun i => (P.res β i - θ i) * (P.res β i - θ i)) =
          finSum (fun i => P.res β i * P.res β i + ((-2) * (P.res β i * θ i) + θ i * θ i)) :=
        finSum_congr fun i => by grind
      rw [h1, finSum_add, finSum_add, finSum_mul_left]; grind
    rw [hns, hdot]; grind
  rw [P.toBwenProblem.dot_matVec β θ] at hsq
  have hmu_sum : finSum (fun j => if ν j = .undec ∧ β j ≠ 0 then μ else 0) =
      (undecActiveCount ν β : Rat) * μ := by
    unfold undecActiveCount
    rw [← finSum_ite_bool_const _ μ]
    refine finSum_congr fun j => ?_
    cases ν j <;> by_cases h0 : β j = 0 <;> simp [h0]
  have hslack : finSum (P.cardCoordSlack ν β θ μ) =
      finSum (fun j => P.primalL0Coord j (β j)) +
      finSum (fun j => P.cardNodeConjCoord j (ν j) (P.xtVec θ j) μ) +
      (undecActiveCount ν β : Rat) * μ -
      finSum (fun j => β j * P.xtVec θ j) := by
    unfold cardCoordSlack
    rw [← hmu_sum, ← finSum_add, ← finSum_add, ← finSum_sub]
  grind

/-- **`μ`-Shifted `TopSum_r` Weak Duality (`<= std3`, zero sorting proofs!):**
For ANY `μ ≥ 0`, ANY `θ : RVec m`, and ANY box-feasible `β` consistent with `ν` with
`supportCount β ≤ K`:
`D_card(ν, K, θ, μ) ≤ primalL0Obj P β - ½ ‖res(β) - θ‖₂² ≤ primalL0Obj P β`. -/
public theorem l0_card_mu_weak_duality {ν : Fin p → NodeState} {K : Nat} {β : RVec p}
    (hβ : P.BoxFeas β) (hcons : Consistent ν β) (hcard : supportCount β ≤ K)
    (θ : RVec m) {μ : Rat} (hμ : 0 ≤ μ) :
    P.cardNodeDualObj ν K θ μ ≤ P.primalL0Obj β - (1 / 2) * normSq (vecSub (P.res β) θ) ∧
      P.primalL0Obj β - (1 / 2) * normSq (vecSub (P.res β) θ) ≤ P.primalL0Obj β := by
  have hdec := P.l0_card_dual_gap_decomp ν K β θ μ
  have hcnt := consistent_supportCount_decomp hcons
  have hle_nat : undecActiveCount ν β ≤ K - nodeFixed1Count ν := by omega
  have hle_rat : (undecActiveCount ν β : Rat) ≤ ((K - nodeFixed1Count ν : Nat) : Rat) :=
    Rat.natCast_le_natCast.mpr hle_nat
  have hmu_nn : 0 ≤ (((K - nodeFixed1Count ν : Nat) : Rat) - (undecActiveCount ν β : Rat)) * μ :=
    Rat.mul_nonneg (by grind) hμ
  have hsum_nn : 0 ≤ finSum (P.cardCoordSlack ν β θ μ) :=
    finSum_nonneg fun j => P.l0_card_coord_slack_nonneg hβ hcons θ μ j
  have hfit_nn : 0 ≤ (1 / 2) * normSq (vecSub (P.res β) θ) :=
    Rat.mul_nonneg (rat_div_nonneg (by decide) (by decide)) (normSq_nonneg _)
  unfold cardNodeDualGap at hdec
  exact ⟨by grind, by grind⟩

/-- **Cardinality `1`-Strong-Concavity Dual Sphere (`<= std3`):**
`‖res(β) - θ‖₂² ≤ 2 * (primalL0Obj P β - cardNodeDualObj P ν K θ μ)`. -/
public theorem l0_card_dual_sphere {ν : Fin p → NodeState} {K : Nat} {β : RVec p}
    (hβ : P.BoxFeas β) (hcons : Consistent ν β) (hcard : supportCount β ≤ K)
    (θ : RVec m) {μ : Rat} (hμ : 0 ≤ μ) :
    normSq (vecSub (P.res β) θ) ≤ 2 * P.cardNodeDualGap ν K β θ μ := by
  have hw := (P.l0_card_mu_weak_duality hβ hcons hcard θ hμ).1
  unfold cardNodeDualGap; grind

/-- Universal `TopSum_r` upper bound: for any `μ ≥ 0` and any subset `T ⊆ S_•` with
`finCount T ≤ r`, `∑_{j ∈ T} g_j ≤ r · μ + ∑_{j ∈ S_•} max(0, g_j - μ)`. -/
public theorem l0_card_topsum_upper_bound (ν : Fin p → NodeState) (r : Nat) (θ : RVec m)
    {μ : Rat} (hμ : 0 ≤ μ) (T : Fin p → Bool)
    (hsub : ∀ j, T j = true → ν j = .undec) (hcard : finCount T ≤ r) :
    finSum (fun j => if T j then P.undecGain j (P.xtVec θ j) else 0) ≤
      (r : Rat) * μ +
        finSum (fun j => if ν j = .undec then
          max 0 (P.conjCoord j (P.xtVec θ j) - P.lam0 j - μ) else 0) := by
  have h1 : finSum (fun j => if T j then P.undecGain j (P.xtVec θ j) else 0) ≤
      finSum (fun j => (if T j then μ else 0) +
        (if ν j = .undec then max 0 (P.conjCoord j (P.xtVec θ j) - P.lam0 j - μ) else 0)) := by
    refine finSum_le fun j => ?_
    by_cases hT : T j = true
    · have hu := hsub j hT
      simp only [hT, hu, ↓reduceIte]
      unfold undecGain
      rw [← max_zero_sub_eq _ μ hμ]
      have hge := rat_max_ge_right 0 (max 0 (P.conjCoord j (P.xtVec θ j) - P.lam0 j) - μ)
      grind
    · simp only [hT]
      by_cases hu : ν j = .undec
      · simp only [hu, ↓reduceIte]
        have := rat_max_ge_left 0 (P.conjCoord j (P.xtVec θ j) - P.lam0 j - μ); grind
      · simp only [hu, ↓reduceIte]; grind
  rw [finSum_add, finSum_ite_bool_const] at h1
  have hle : (finCount T : Rat) * μ ≤ (r : Rat) * μ :=
    Rat.mul_le_mul_of_nonneg_right (Rat.natCast_le_natCast.mpr hcard) hμ
  grind

/-- **Tightness & Global Optimality of Separating Threshold `μ = g_{(r+1)}` (`<= std3`):**
When `T ⊆ S_•` has size `≤ r = K - |S₁|` with complementary slackness
(`finCount T < r → μ = 0`, handling both `|S_•| ≥ r` and `|S_•| < r` with `T = S_•, μ = 0`) and
`μ ≥ 0` separates `T` from `S_• \ T` (`∀ j ∈ T, μ ≤ g_j` and `∀ j ∈ S_• \ T, g_j ≤ μ`):
1. `r · μ + ∑_{j ∈ S_•} max(0, h_j*(v_j) - λ_{0,j} - μ) = ∑_{j ∈ T} g_j` (exact `TopSum_r`),
2. `T` achieves the maximum sum over ALL subsets `T' ⊆ S_•` of size `≤ r`, and
3. `μ` globally maximizes `D_card(ν, K, θ, ·)` over ALL `μ' ≥ 0`! -/
public theorem l0_card_mu_tight (ν : Fin p → NodeState) (K : Nat) (θ : RVec m)
    {μ : Rat} (hμ : 0 ≤ μ) (T : Fin p → Bool)
    (hsub : ∀ j, T j = true → ν j = .undec)
    (hsize : finCount T ≤ K - nodeFixed1Count ν)
    (hcompl : finCount T < K - nodeFixed1Count ν → μ = 0)
    (hge : ∀ j, T j = true → μ ≤ P.undecGain j (P.xtVec θ j))
    (hle : ∀ j, ν j = .undec → T j = false → P.undecGain j (P.xtVec θ j) ≤ μ) :
    (((K - nodeFixed1Count ν : Nat) : Rat) * μ +
      finSum (fun j => if ν j = .undec then
        max 0 (P.conjCoord j (P.xtVec θ j) - P.lam0 j - μ) else 0) =
      finSum (fun j => if T j then P.undecGain j (P.xtVec θ j) else 0)) ∧
    (∀ T' : Fin p → Bool, (∀ j, T' j = true → ν j = .undec) →
      finCount T' ≤ K - nodeFixed1Count ν →
      finSum (fun j => if T' j then P.undecGain j (P.xtVec θ j) else 0) ≤
        finSum (fun j => if T j then P.undecGain j (P.xtVec θ j) else 0)) ∧
    (∀ μ' : Rat, 0 ≤ μ' → P.cardNodeDualObj ν K θ μ' ≤ P.cardNodeDualObj ν K θ μ) := by
  have heq_sum : finSum (fun j => if ν j = .undec then
      max 0 (P.conjCoord j (P.xtVec θ j) - P.lam0 j - μ) else 0) =
      finSum (fun j => if T j then P.undecGain j (P.xtVec θ j) else 0) -
        finSum (fun j => if T j then μ else 0) := by
    rw [← finSum_sub]
    refine finSum_congr fun j => ?_
    by_cases hT : T j = true
    · have hu := hsub j hT
      have hgj := hge j hT
      simp only [hT, hu, ↓reduceIte]
      rw [← max_zero_sub_eq _ μ hμ]
      change (if (0 : Rat) ≤ P.undecGain j (P.xtVec θ j) - μ then
        P.undecGain j (P.xtVec θ j) - μ else 0) = P.undecGain j (P.xtVec θ j) - μ
      have hnn : (0 : Rat) ≤ P.undecGain j (P.xtVec θ j) - μ := by grind
      simp [hnn]
    · have hTf : T j = false := by cases h : T j <;> simp_all
      simp only [hTf, Bool.false_eq_true, ↓reduceIte]
      by_cases hu : ν j = .undec
      · have hgj := hle j hu hTf
        simp only [hu, ↓reduceIte]
        rw [← max_zero_sub_eq _ μ hμ]
        change (if (0 : Rat) ≤ P.undecGain j (P.xtVec θ j) - μ then
          P.undecGain j (P.xtVec θ j) - μ else 0) = 0 - 0
        split <;> grind
      · simp [hu]; grind
  have hrmu : ((K - nodeFixed1Count ν : Nat) : Rat) * μ = (finCount T : Rat) * μ := by
    by_cases heq : finCount T = K - nodeFixed1Count ν
    · rw [heq]
    · rw [hcompl (by omega)]; grind
  rw [finSum_ite_bool_const, ← hrmu] at heq_sum
  have h1 : ((K - nodeFixed1Count ν : Nat) : Rat) * μ +
      finSum (fun j => if ν j = .undec then
        max 0 (P.conjCoord j (P.xtVec θ j) - P.lam0 j - μ) else 0) =
      finSum (fun j => if T j then P.undecGain j (P.xtVec θ j) else 0) := by
    grind
  refine ⟨h1, ?_, ?_⟩
  · intro T' hsub' hcard'
    have hub := P.l0_card_topsum_upper_bound ν (K - nodeFixed1Count ν) θ hμ T' hsub' hcard'
    grind
  · intro μ' hμ'
    have hub := P.l0_card_topsum_upper_bound ν (K - nodeFixed1Count ν) θ hμ' T hsub hsize
    unfold cardNodeDualObj
    have hsplit : ∀ c : Rat,
        finSum (fun j => P.cardNodeConjCoord j (ν j) (P.xtVec θ j) c) =
          finSum (fun j => if ν j = .fixed1 then P.conjCoord j (P.xtVec θ j) - P.lam0 j else 0) +
          finSum (fun j => if ν j = .undec then
            max 0 (P.conjCoord j (P.xtVec θ j) - P.lam0 j - c) else 0) := by
      intro c
      rw [← finSum_add]
      refine finSum_congr fun j => ?_
      unfold cardNodeConjCoord
      cases ν j <;> simp <;> grind
    rw [hsplit μ', hsplit μ]
    grind

/-! ## 3. Strengthened Simultaneous Node Screening & Exact Child Dual Shifts -/

/-- Exact change in `D_card` when fixing an undecided coordinate `j` to `fixed1` (`|S₁| < K`). -/
public theorem l0_card_dual_fix1_eq {ν : Fin p → NodeState} {K : Nat}
    (hlt : nodeFixed1Count ν < K) (θ : RVec m) (μ : Rat) (j : Fin p) (hu : ν j = .undec) :
    P.cardNodeDualObj (setAssign ν j .fixed1) K θ μ =
      P.cardNodeDualObj ν K θ μ +
        max 0 (P.lam0 j + μ - P.conjCoord j (P.xtVec θ j)) := by
  unfold cardNodeDualObj
  have hcnt := nodeFixed1Count_setAssign_fixed1 ν j hu
  have hbud : ((K - nodeFixed1Count (setAssign ν j .fixed1) : Nat) : Rat) =
      ((K - nodeFixed1Count ν : Nat) : Rat) - 1 := by
    have hnat : K - (nodeFixed1Count ν + 1) + 1 = K - nodeFixed1Count ν := by omega
    rw [hcnt]
    have hc : (((K - (nodeFixed1Count ν + 1) + 1 : Nat) : Rat)) =
        ((K - nodeFixed1Count ν : Nat) : Rat) := congrArg (fun n : Nat => (n : Rat)) hnat
    rw [Rat.natCast_add] at hc
    grind
  have hdiff : finSum (fun i => P.cardNodeConjCoord i (setAssign ν j .fixed1 i) (P.xtVec θ i) μ) -
      finSum (fun i => P.cardNodeConjCoord i (ν i) (P.xtVec θ i) μ) =
      (P.conjCoord j (P.xtVec θ j) - P.lam0 j) -
        max 0 (P.conjCoord j (P.xtVec θ j) - P.lam0 j - μ) := by
    rw [← finSum_sub]
    have hc : finSum (fun i =>
        P.cardNodeConjCoord i (setAssign ν j .fixed1 i) (P.xtVec θ i) μ -
        P.cardNodeConjCoord i (ν i) (P.xtVec θ i) μ) =
      finSum (fun i => if i = j then
        (P.conjCoord j (P.xtVec θ j) - P.lam0 j) -
          max 0 (P.conjCoord j (P.xtVec θ j) - P.lam0 j - μ) else 0) :=
      finSum_congr fun i => by
        unfold setAssign
        by_cases hij : i = j
        · subst hij; simp [hu, cardNodeConjCoord]
        · simp [hij]; grind
    rw [hc, finSum_ite_eq]
  have hmax : μ + max 0 (P.conjCoord j (P.xtVec θ j) - P.lam0 j - μ) -
      (P.conjCoord j (P.xtVec θ j) - P.lam0 j) =
      max 0 (P.lam0 j + μ - P.conjCoord j (P.xtVec θ j)) := by
    change μ + (if (0 : Rat) ≤ P.conjCoord j (P.xtVec θ j) - P.lam0 j - μ then
        P.conjCoord j (P.xtVec θ j) - P.lam0 j - μ else 0) -
      (P.conjCoord j (P.xtVec θ j) - P.lam0 j) =
      if (0 : Rat) ≤ P.lam0 j + μ - P.conjCoord j (P.xtVec θ j) then
        P.lam0 j + μ - P.conjCoord j (P.xtVec θ j) else 0
    split <;> split <;> grind
  rw [hbud]; grind

/-- Exact change in `D_card` when fixing an undecided coordinate `j` to `fixed0`. -/
public theorem l0_card_dual_fix0_eq {ν : Fin p → NodeState} (K : Nat)
    (θ : RVec m) (μ : Rat) (j : Fin p) (hu : ν j = .undec) :
    P.cardNodeDualObj (setAssign ν j .fixed0) K θ μ =
      P.cardNodeDualObj ν K θ μ +
        max 0 (P.conjCoord j (P.xtVec θ j) - P.lam0 j - μ) := by
  unfold cardNodeDualObj
  rw [nodeFixed1Count_setAssign_fixed0 ν j hu]
  have hdiff : finSum (fun i => P.cardNodeConjCoord i (setAssign ν j .fixed0 i) (P.xtVec θ i) μ) -
      finSum (fun i => P.cardNodeConjCoord i (ν i) (P.xtVec θ i) μ) =
      -max 0 (P.conjCoord j (P.xtVec θ j) - P.lam0 j - μ) := by
    rw [← finSum_sub]
    have hc : finSum (fun i =>
        P.cardNodeConjCoord i (setAssign ν j .fixed0 i) (P.xtVec θ i) μ -
        P.cardNodeConjCoord i (ν i) (P.xtVec θ i) μ) =
      finSum (fun i => if i = j then
        -max 0 (P.conjCoord j (P.xtVec θ j) - P.lam0 j - μ) else 0) :=
      finSum_congr fun i => by
        unfold setAssign
        by_cases hij : i = j
        · subst hij; simp [hu, cardNodeConjCoord]; grind
        · simp [hij]; grind
    rw [hc, finSum_ite_eq]
  grind

/-- **Strengthened Simultaneous Node Screening to `fixed0` (`<= std3`):**
Works even at pure BSS (`lam0 = 0`) whenever `μ > 0`!
If `ν j = .undec`, `0 ≤ μ`, `U - D_card(ν, K, θ, μ) ≤ G`, and
`conjCoord j (X_jᵀ θ) + G < lam0 j + μ`, then EVERY box-feasible `β` consistent with `ν` with
`‖β‖₀ ≤ K` and `primalL0Obj P β ≤ U` satisfies `β j = 0`! -/
public theorem l0_card_screen_fix0_sound {ν : Fin p → NodeState} {K : Nat} {β : RVec p}
    {θ : RVec m} {μ U G : Rat}
    (hβ : P.BoxFeas β) (hcons : Consistent ν β) (hcard : supportCount β ≤ K)
    (hμ : 0 ≤ μ) (hU : P.primalL0Obj β ≤ U) (hG : U - P.cardNodeDualObj ν K θ μ ≤ G)
    (j : Fin p) (hundec : ν j = .undec)
    (hscr : P.conjCoord j (P.xtVec θ j) + G < P.lam0 j + μ) :
    β j = 0 := by
  have hdec := P.l0_card_dual_gap_decomp ν K β θ μ
  have hcnt := consistent_supportCount_decomp hcons
  have hle_rat : (undecActiveCount ν β : Rat) ≤ ((K - nodeFixed1Count ν : Nat) : Rat) :=
    Rat.natCast_le_natCast.mpr (by omega)
  have hmu_nn : 0 ≤ (((K - nodeFixed1Count ν : Nat) : Rat) - (undecActiveCount ν β : Rat)) * μ :=
    Rat.mul_nonneg (by grind) hμ
  have hfit_nn : 0 ≤ (1 / 2) * normSq (vecSub (P.res β) θ) :=
    Rat.mul_nonneg (rat_div_nonneg (by decide) (by decide)) (normSq_nonneg _)
  have hterm_le := finSum_le_of_nonneg_single
    (fun k => P.l0_card_coord_slack_nonneg hβ hcons θ μ k) j
  have hgap_le : P.cardNodeDualGap ν K β θ μ ≤ G := by unfold cardNodeDualGap; grind
  have hΔ : P.cardCoordSlack ν β θ μ j ≤ G := by grind
  by_cases h0 : β j = 0
  · exact h0
  · exfalso
    unfold cardCoordSlack primalL0Coord cardNodeConjCoord at hΔ
    rw [hundec] at hΔ
    simp only [h0, ↓reduceIte] at hΔ
    have hf := P.toBwenProblem.penCoord_fenchel_ineq j (P.xtVec θ j) (hβ j)
    have hmax := rat_max_ge_left 0 (P.conjCoord j (P.xtVec θ j) - P.lam0 j - μ)
    grind

/-- Contrapositive form of `l0_card_screen_fix0_sound`: if fixing `j → fixed1` lifts `D_card`
strictly above `U - tol`, then any feasible `β` with `β j ≠ 0` has `P(β) > U - tol`. -/
public theorem l0_card_screen_fix0_gt {ν : Fin p → NodeState} {K : Nat} {β : RVec p}
    {θ : RVec m} {μ U tol : Rat}
    (hβ : P.BoxFeas β) (hcons : Consistent ν β) (hcard : supportCount β ≤ K)
    (hμ : 0 ≤ μ) (j : Fin p) (hundec : ν j = .undec)
    (hlift : U - tol < P.cardNodeDualObj ν K θ μ +
      (P.lam0 j + μ - P.conjCoord j (P.xtVec θ j)))
    (hnz : β j ≠ 0) : U - tol < P.primalL0Obj β := by
  by_cases hle : P.primalL0Obj β ≤ U - tol
  · exfalso
    have h0 := P.l0_card_screen_fix0_sound (U := U - tol)
      (G := (U - tol) - P.cardNodeDualObj ν K θ μ)
      hβ hcons hcard hμ hle Rat.le_refl j hundec (by grind)
    exact hnz h0
  · grind

/-- **Strengthened Simultaneous Node Screening to `fixed1` (`<= std3`):**
If `ν j = .undec`, `0 ≤ μ`, `U - D_card(ν, K, θ, μ) ≤ G`, and
`lam0 j + μ + G < conjCoord j (X_jᵀ θ)`, then EVERY box-feasible `β` consistent with `ν` with
`‖β‖₀ ≤ K` and `primalL0Obj P β ≤ U` satisfies `β j ≠ 0`! -/
public theorem l0_card_screen_fix1_sound {ν : Fin p → NodeState} {K : Nat} {β : RVec p}
    {θ : RVec m} {μ U G : Rat}
    (hβ : P.BoxFeas β) (hcons : Consistent ν β) (hcard : supportCount β ≤ K)
    (hμ : 0 ≤ μ) (hU : P.primalL0Obj β ≤ U) (hG : U - P.cardNodeDualObj ν K θ μ ≤ G)
    (j : Fin p) (hundec : ν j = .undec)
    (hscr : P.lam0 j + μ + G < P.conjCoord j (P.xtVec θ j)) :
    β j ≠ 0 := by
  have hdec := P.l0_card_dual_gap_decomp ν K β θ μ
  have hcnt := consistent_supportCount_decomp hcons
  have hle_rat : (undecActiveCount ν β : Rat) ≤ ((K - nodeFixed1Count ν : Nat) : Rat) :=
    Rat.natCast_le_natCast.mpr (by omega)
  have hmu_nn : 0 ≤ (((K - nodeFixed1Count ν : Nat) : Rat) - (undecActiveCount ν β : Rat)) * μ :=
    Rat.mul_nonneg (by grind) hμ
  have hfit_nn : 0 ≤ (1 / 2) * normSq (vecSub (P.res β) θ) :=
    Rat.mul_nonneg (rat_div_nonneg (by decide) (by decide)) (normSq_nonneg _)
  have hterm_le := finSum_le_of_nonneg_single
    (fun k => P.l0_card_coord_slack_nonneg hβ hcons θ μ k) j
  have hgap_le : P.cardNodeDualGap ν K β θ μ ≤ G := by unfold cardNodeDualGap; grind
  have hΔ : P.cardCoordSlack ν β θ μ j ≤ G := by grind
  intro h0
  unfold cardCoordSlack primalL0Coord cardNodeConjCoord at hΔ
  rw [hundec, h0, P.penCoord_zero j] at hΔ
  simp only [↓reduceIte] at hΔ
  have hmax := rat_max_ge_right 0 (P.conjCoord j (P.xtVec θ j) - P.lam0 j - μ)
  grind

/-- Contrapositive form of `l0_card_screen_fix1_sound`: if removing `j`'s top-`r` excess
`h_j*(v_j) - λ_{0,j} - μ` pushes `D_card` strictly above `U - tol`, then any feasible `β` with
`β j = 0` has `P(β) > U - tol`. -/
public theorem l0_card_screen_fix1_gt {ν : Fin p → NodeState} {K : Nat} {β : RVec p}
    {θ : RVec m} {μ U tol : Rat}
    (hβ : P.BoxFeas β) (hcons : Consistent ν β) (hcard : supportCount β ≤ K)
    (hμ : 0 ≤ μ) (j : Fin p) (hundec : ν j = .undec)
    (hlift : U - tol < P.cardNodeDualObj ν K θ μ +
      (P.conjCoord j (P.xtVec θ j) - P.lam0 j - μ))
    (hz : β j = 0) : U - tol < P.primalL0Obj β := by
  by_cases hle : P.primalL0Obj β ≤ U - tol
  · exfalso
    have hnz := P.l0_card_screen_fix1_sound (U := U - tol)
      (G := (U - tol) - P.cardNodeDualObj ν K θ μ)
      hβ hcons hcard hμ hle Rat.le_refl j hundec (by grind)
    exact hnz hz
  · grind

/-- **Simultaneous Multi-Coordinate `μ`-Shifted Screening Soundness (`<= std3`):**
Applying `cardScreenAssign` across all coordinates simultaneously preserves consistency for EVERY
box-feasible `β` with `‖β‖₀ ≤ K` and `primalL0Obj P β ≤ U`. -/
public theorem l0_card_screen_simultaneous_sound {ν : Fin p → NodeState} {K : Nat} {β : RVec p}
    {θ : RVec m} {μ U G : Rat}
    (hβ : P.BoxFeas β) (hcons : Consistent ν β) (hcard : supportCount β ≤ K)
    (hμ : 0 ≤ μ) (hU : P.primalL0Obj β ≤ U) (hG : U - P.cardNodeDualObj ν K θ μ ≤ G) :
    Consistent (P.cardScreenAssign ν θ μ G) β := by
  intro j
  unfold cardScreenAssign
  cases h : ν j with
  | fixed0 =>
    exact ⟨fun _ => (hcons j).1 h, fun hf => (by cases hf)⟩
  | fixed1 =>
    exact ⟨fun hf => (by cases hf), fun _ => (hcons j).2 h⟩
  | undec =>
    by_cases h0 : P.conjCoord j (P.xtVec θ j) + G < P.lam0 j + μ
    · simp only [h0, ↓reduceIte]
      have hz := P.l0_card_screen_fix0_sound hβ hcons hcard hμ hU hG j h h0
      exact ⟨fun _ => hz, fun hf => (by cases hf)⟩
    · simp only [h0, ↓reduceIte]
      by_cases h1 : P.lam0 j + μ + G < P.conjCoord j (P.xtVec θ j)
      · simp only [h1, ↓reduceIte]
        have hnz := P.l0_card_screen_fix1_sound hβ hcons hcard hμ hU hG j h h1
        exact ⟨fun hf => (by cases hf), fun _ => hnz⟩
      · simp only [h1, ↓reduceIte]
        exact ⟨fun hf => (by cases hf), fun hf => (by cases hf)⟩

/-- **Cardinality Gap-Safe Zero-Support Screening via Dual Sphere (`<= std3`):**
Using the tighter `cardNodeDualObj` dual sphere `l0_card_dual_sphere`, any cardinality-constrained
node minimizer `βstar` (`‖βstar‖₀ ≤ K`) must vanish at undecided `j` whenever the dual-sphere
margin strictly clears `2 * G * colSq j`. -/
public theorem l0_card_gap_safe_zero {ν : Fin p → NodeState} {K : Nat} {βstar : RVec p}
    {θ : RVec m} {μ U G : Rat}
    (hstar : P.BoxFeas βstar) (hcons : Consistent ν βstar) (hcard : supportCount βstar ≤ K)
    (hmin : ∀ γ, P.BoxFeas γ → Consistent ν γ → supportCount γ ≤ K →
      P.primalL0Obj βstar ≤ P.primalL0Obj γ)
    (hμ : 0 ≤ μ) (hU : P.primalL0Obj βstar ≤ U) (hG : U - P.cardNodeDualObj ν K θ μ ≤ G)
    (j : Fin p) (hundec : ν j = .undec)
    (hpos : P.xtVec θ j < P.lamPos j) (hneg : -P.lamNeg j < P.xtVec θ j)
    (hsqPos : 2 * G * P.colSq j < ratSq (P.lamPos j - P.xtVec θ j))
    (hsqNeg : 2 * G * P.colSq j < ratSq (P.xtVec θ j + P.lamNeg j)) :
    βstar j = 0 := by
  have hsph := P.l0_card_dual_sphere hstar hcons hcard θ hμ
  have hgap_le : P.cardNodeDualGap ν K βstar θ μ ≤ G := by unfold cardNodeDualGap; grind
  have hcs := cauchy_schwarz_sq (P.col j) (vecSub (P.res βstar) θ)
  have hdiff_eq : dot (P.col j) (vecSub (P.res βstar) θ) = P.corr βstar j - P.xtVec θ j := by
    unfold BwenProblem.corr BwenProblem.xtVec dot vecSub
    rw [← finSum_sub]
    exact finSum_congr fun i => by grind
  rw [hdiff_eq] at hcs
  have hbd : ratSq (P.corr βstar j - P.xtVec θ j) ≤ 2 * G * P.colSq j := by
    have hm := Rat.mul_le_mul_of_nonneg_left
      (by grind : normSq (vecSub (P.res βstar) θ) ≤ 2 * G) (normSq_nonneg (P.col j))
    unfold BwenProblem.colSq at *; grind
  have hstrict_pos : P.corr βstar j < P.lamPos j := by
    by_cases h : P.corr βstar j < P.lamPos j
    · exact h
    · exfalso
      have habs : (P.lamPos j - P.xtVec θ j).abs ≤ (P.corr βstar j - P.xtVec θ j).abs := by
        rw [rat_abs_eq, rat_abs_eq]; split <;> split <;> grind
      have := rat_sq_le_sq_of_abs_le habs; grind
  have hstrict_neg : -P.lamNeg j < P.corr βstar j := by
    by_cases h : -P.lamNeg j < P.corr βstar j
    · exact h
    · exfalso
      have habs : (P.xtVec θ j + P.lamNeg j).abs ≤ (P.corr βstar j - P.xtVec θ j).abs := by
        rw [rat_abs_eq, rat_abs_eq]; split <;> split <;> grind
      have := rat_sq_le_sq_of_abs_le habs; grind
  by_cases h0 : βstar j = 0
  · exact h0
  · exfalso
    let t := P.coordTarget βstar j
    have ht_feas : P.BoxFeas (setCoord βstar j t) :=
      P.toBwenProblem.setCoord_boxFeas hstar j (P.toBwenProblem.coordTarget_boxFeas βstar j)
    have ht_cons : Consistent ν (setCoord βstar j t) := by
      intro k
      by_cases hkj : k = j
      · subst hkj; rw [hundec]; exact ⟨fun h => (by cases h), fun h => (by cases h)⟩
      · unfold setCoord; simp [hkj]; exact hcons k
    have ht_card : supportCount (setCoord βstar j t) ≤ K :=
      Nat.le_trans (supportCount_setCoord_le βstar j t h0) hcard
    have hopt := hmin (setCoord βstar j t) ht_feas ht_cons ht_card
    have hl0_diff : P.primalL0Obj (setCoord βstar j t) - P.primalL0Obj βstar =
        (P.obj (setCoord βstar j t) - P.obj βstar) +
        ((if t = 0 then 0 else P.lam0 j) - P.lam0 j) := by
      unfold primalL0Obj BwenProblem.obj primalL0Coord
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
            · simp [hkj]; grind
        rw [hc, finSum_ite_eq]
      grind
    have hl0_le : (if t = 0 then 0 else P.lam0 j) - P.lam0 j ≤ 0 := by
      have := P.hlam0 j
      by_cases ht0 : t = 0 <;> simp [ht0] <;> grind
    have hgain0 : P.coordGain βstar j = 0 := by
      have h1 := P.toBwenProblem.coordGain_nonneg hstar j
      unfold BwenProblem.coordGain at h1 ⊢; grind
    have hfix : P.coordTarget βstar j = βstar j := by
      have hq := P.toBwenProblem.coordGain_ge_half_quad hstar j
      rw [hgain0] at hq
      have hsq0 : ratSq (P.coordTarget βstar j - βstar j) = 0 := by
        have hnn := ratSq_nonneg (P.coordTarget βstar j - βstar j)
        by_cases hz : ratSq (P.coordTarget βstar j - βstar j) = 0
        · exact hz
        · have hpos' : 0 < ratSq (P.coordTarget βstar j - βstar j) := by grind
          have hmul := rat_mul_pos
            (rat_div_pos (P.toBwenProblem.curv_pos j) (by decide : (0 : Rat) < 2)) hpos'
          grind
      have := (ratSq_eq_zero_iff _).mp hsq0; grind
    have h0in := P.hzero j
    by_cases hgt : 0 < βstar j
    · have hcl : 0 < ratClamp (P.lo j) (P.hi j) (ratSoftAsym (P.lamPos j) (P.lamNeg j)
          (P.colSq j * βstar j + P.corr βstar j) / P.curv j) := by
        change 0 < P.coordTarget βstar j; rw [hfix]; exact hgt
      have hu_pos : 0 < ratSoftAsym (P.lamPos j) (P.lamNeg j)
          (P.colSq j * βstar j + P.corr βstar j) / P.curv j := by
        unfold ratClamp at hcl; split at hcl
        · grind
        · split at hcl <;> grind
      have hle_u : βstar j ≤ ratSoftAsym (P.lamPos j) (P.lamNeg j)
          (P.colSq j * βstar j + P.corr βstar j) / P.curv j := by
        have hcl_eq : βstar j = ratClamp (P.lo j) (P.hi j) (ratSoftAsym (P.lamPos j) (P.lamNeg j)
            (P.colSq j * βstar j + P.corr βstar j) / P.curv j) := hfix.symm
        unfold ratClamp at hcl_eq; split at hcl_eq
        · grind
        · split at hcl_eq <;> grind
      have hs_pos : 0 < ratSoftAsym (P.lamPos j) (P.lamNeg j)
          (P.colSq j * βstar j + P.corr βstar j) := by
        have := rat_mul_pos hu_pos (P.toBwenProblem.curv_pos j)
        have hne : P.curv j ≠ 0 := by have := P.toBwenProblem.curv_pos j; grind
        have heq : (ratSoftAsym (P.lamPos j) (P.lamNeg j)
            (P.colSq j * βstar j + P.corr βstar j) / P.curv j) * P.curv j =
            ratSoftAsym (P.lamPos j) (P.lamNeg j) (P.colSq j * βstar j + P.corr βstar j) := by
          grind
        grind
      have hg_gt : P.lamPos j < P.colSq j * βstar j + P.corr βstar j := by
        unfold ratSoftAsym at hs_pos
        split at hs_pos
        · assumption
        · split at hs_pos <;> grind
      have hsoft_eq : ratSoftAsym (P.lamPos j) (P.lamNeg j)
          (P.colSq j * βstar j + P.corr βstar j) =
          P.colSq j * βstar j + P.corr βstar j - P.lamPos j := by
        unfold ratSoftAsym; simp [hg_gt]
      rw [hsoft_eq, rat_le_div_iff (P.toBwenProblem.curv_pos j)] at hle_u
      have hrho_b : 0 ≤ P.rho j * βstar j := Rat.mul_nonneg (P.hrho j) (Rat.le_of_lt hgt)
      unfold BwenProblem.curv at hle_u; grind
    · have hlt : βstar j < 0 := by grind
      have hcl : ratClamp (P.lo j) (P.hi j) (ratSoftAsym (P.lamPos j) (P.lamNeg j)
            (P.colSq j * βstar j + P.corr βstar j) / P.curv j) < 0 := by
        change P.coordTarget βstar j < 0; rw [hfix]; exact hlt
      have hu_neg : ratSoftAsym (P.lamPos j) (P.lamNeg j)
          (P.colSq j * βstar j + P.corr βstar j) / P.curv j < 0 := by
        unfold ratClamp at hcl; split at hcl
        · grind
        · split at hcl <;> grind
      have hge_u : ratSoftAsym (P.lamPos j) (P.lamNeg j)
          (P.colSq j * βstar j + P.corr βstar j) / P.curv j ≤ βstar j := by
        have hcl_eq : βstar j = ratClamp (P.lo j) (P.hi j) (ratSoftAsym (P.lamPos j) (P.lamNeg j)
            (P.colSq j * βstar j + P.corr βstar j) / P.curv j) := hfix.symm
        unfold ratClamp at hcl_eq; split at hcl_eq
        · grind
        · split at hcl_eq <;> grind
      have hs_neg : ratSoftAsym (P.lamPos j) (P.lamNeg j)
          (P.colSq j * βstar j + P.corr βstar j) < 0 := by
        have := rat_mul_pos (by grind : 0 < -(ratSoftAsym (P.lamPos j) (P.lamNeg j)
            (P.colSq j * βstar j + P.corr βstar j) / P.curv j)) (P.toBwenProblem.curv_pos j)
        have hne : P.curv j ≠ 0 := by have := P.toBwenProblem.curv_pos j; grind
        have heq : (-(ratSoftAsym (P.lamPos j) (P.lamNeg j)
            (P.colSq j * βstar j + P.corr βstar j) / P.curv j)) * P.curv j =
            -ratSoftAsym (P.lamPos j) (P.lamNeg j)
              (P.colSq j * βstar j + P.corr βstar j) := by grind
        grind
      have hg_lt : P.colSq j * βstar j + P.corr βstar j < -P.lamNeg j := by
        unfold ratSoftAsym at hs_neg
        split at hs_neg
        · grind
        · split at hs_neg <;> grind
      have hsoft_eq : ratSoftAsym (P.lamPos j) (P.lamNeg j)
          (P.colSq j * βstar j + P.corr βstar j) =
          P.colSq j * βstar j + P.corr βstar j + P.lamNeg j := by
        unfold ratSoftAsym
        have hnot : ¬(P.lamPos j < P.colSq j * βstar j + P.corr βstar j) := by
          have := P.hlam j; grind
        simp [hnot, hg_lt]
      rw [hsoft_eq, rat_div_le_iff (P.toBwenProblem.curv_pos j)] at hge_u
      have hrho_b : 0 ≤ P.rho j * (-βstar j) := Rat.mul_nonneg (P.hrho j) (by grind)
      unfold BwenProblem.curv at hge_u; grind

end
end L0BwenProb

/-! ## 4. Cardinality-Capped Open-Stack Invariant & All BnB Transitions -/

/-- In-place DFS open-stack partition invariant for cardinality-capped exact `ℓ₀` (`‖β‖₀ ≤ K`):
- `β_best` is box-feasible, satisfies `‖β_best‖₀ ≤ K`, and has `primalL0Obj P β_best ≤ P_hi`;
- Every box-feasible `β` with `‖β‖₀ ≤ K` either lies in an open node on `stack`, or is certified
  within `tol` of `P_hi`. -/
@[expose] public def L0CardOpenStackInv {m p : Nat} (P : L0BwenProb m p) (K : Nat)
    (β_best : RVec p) (P_hi tol : Rat) (stack : List (Fin p → NodeState)) : Prop :=
  P.BoxFeas β_best ∧ supportCount β_best ≤ K ∧ P.primalL0Obj β_best ≤ P_hi ∧
    ∀ β : RVec p, P.BoxFeas β → supportCount β ≤ K →
      (∃ ν ∈ stack, Consistent ν β) ∨ P_hi - P.primalL0Obj β ≤ tol

public section

/-- Initial root stack `[fun _ => .undec]` satisfies `L0CardOpenStackInv`. -/
public theorem l0_card_stack_init {m p : Nat} (P : L0BwenProb m p) (K : Nat)
    (β_best : RVec p) (P_hi tol : Rat)
    (hfeas : P.BoxFeas β_best) (hcard : supportCount β_best ≤ K)
    (hP : P.primalL0Obj β_best ≤ P_hi) :
    L0CardOpenStackInv P K β_best P_hi tol [fun _ => .undec] :=
  ⟨hfeas, hcard, hP, fun β _ _ => Or.inl ⟨fun _ => .undec, by simp, consistent_all_undec β⟩⟩

/-- Initializing `L0CardOpenStackInv` at `β_best = 0` (always box-feasible with `‖0‖₀ = 0 ≤ K`). -/
public theorem l0_card_stack_init_zero {m p : Nat} (P : L0BwenProb m p) (K : Nat)
    (P_hi tol : Rat) (hP : P.primalL0Obj (fun _ => 0) ≤ P_hi) :
    L0CardOpenStackInv P K (fun _ => 0) P_hi tol [fun _ => .undec] :=
  l0_card_stack_init P K (fun _ => 0) P_hi tol (fun j => P.hzero j)
    (by rw [supportCount_zero]; exact Nat.zero_le K) hP

/-- Updating the incumbent to a feasible `β_new` with `‖β_new‖₀ ≤ K` and `P_hi_new ≤ P_hi`
preserves `L0CardOpenStackInv`. -/
public theorem l0_card_stack_incumbent_update {m p : Nat} {P : L0BwenProb m p} {K : Nat}
    {β_best β_new : RVec p} {P_hi P_hi_new tol : Rat} {stack : List (Fin p → NodeState)}
    (hinv : L0CardOpenStackInv P K β_best P_hi tol stack)
    (hfeas : P.BoxFeas β_new) (hcard : supportCount β_new ≤ K)
    (hPnew : P.primalL0Obj β_new ≤ P_hi_new) (hle : P_hi_new ≤ P_hi) :
    L0CardOpenStackInv P K β_new P_hi_new tol stack := by
  refine ⟨hfeas, hcard, hPnew, fun β hβ hβc => ?_⟩
  rcases hinv.2.2.2 β hβ hβc with hopen | hcert
  · exact Or.inl hopen
  · exact Or.inr (by grind)

/-- Pruning top node `ν` via `μ`-shifted `TopSum_r` dual bound (`0 ≤ μ`,
`P_hi - cardNodeDualObj P ν K θ μ ≤ tol`) preserves `L0CardOpenStackInv`. -/
public theorem l0_card_stack_prune {m p : Nat} {P : L0BwenProb m p} {K : Nat}
    {β_best : RVec p} {P_hi tol μ : Rat}
    {ν : Fin p → NodeState} {rest : List (Fin p → NodeState)}
    (hinv : L0CardOpenStackInv P K β_best P_hi tol (ν :: rest))
    (θ : RVec m) (hμ : 0 ≤ μ) (hprune : P_hi - P.cardNodeDualObj ν K θ μ ≤ tol) :
    L0CardOpenStackInv P K β_best P_hi tol rest := by
  refine ⟨hinv.1, hinv.2.1, hinv.2.2.1, fun β hβ hβc => ?_⟩
  rcases hinv.2.2.2 β hβ hβc with ⟨b, hb, hcons⟩ | hcert
  · simp only [List.mem_cons] at hb
    rcases hb with rfl | hrest
    · have hw := P.l0_card_mu_weak_duality hβ hcons hβc θ hμ
      exact Or.inr (by grind)
    · exact Or.inl ⟨b, hrest, hcons⟩
  · exact Or.inr hcert

/-- `O(1)` cardinality infeasibility pruning: dropping top node `ν` when `K < nodeFixed1Count ν`
preserves `L0CardOpenStackInv`. -/
public theorem l0_card_stack_infeasible {m p : Nat} {P : L0BwenProb m p} {K : Nat}
    {β_best : RVec p} {P_hi tol : Rat}
    {ν : Fin p → NodeState} {rest : List (Fin p → NodeState)}
    (hinv : L0CardOpenStackInv P K β_best P_hi tol (ν :: rest))
    (hgt : K < nodeFixed1Count ν) :
    L0CardOpenStackInv P K β_best P_hi tol rest := by
  refine ⟨hinv.1, hinv.2.1, hinv.2.2.1, fun β hβ hβc => ?_⟩
  rcases hinv.2.2.2 β hβ hβc with ⟨b, hb, hcons⟩ | hcert
  · simp only [List.mem_cons] at hb
    rcases hb with rfl | hrest
    · exact False.elim (l0_card_infeasible_gt hgt β hcons hβc)
    · exact Or.inl ⟨b, hrest, hcons⟩
  · exact Or.inr hcert

/-- Exact leaf collapse at budget saturation (`nodeFixed1Count ν = K`): replacing top node `ν` with
complete leaf `collapseUndecTo0 ν` preserves `L0CardOpenStackInv`. -/
public theorem l0_card_stack_collapse {m p : Nat} {P : L0BwenProb m p} {K : Nat}
    {β_best : RVec p} {P_hi tol : Rat}
    {ν : Fin p → NodeState} {rest : List (Fin p → NodeState)}
    (hinv : L0CardOpenStackInv P K β_best P_hi tol (ν :: rest))
    (heq : nodeFixed1Count ν = K) :
    L0CardOpenStackInv P K β_best P_hi tol (collapseUndecTo0 ν :: rest) := by
  refine ⟨hinv.1, hinv.2.1, hinv.2.2.1, fun β hβ hβc => ?_⟩
  rcases hinv.2.2.2 β hβ hβc with ⟨b, hb, hcons⟩ | hcert
  · simp only [List.mem_cons] at hb
    rcases hb with rfl | hrest
    · exact Or.inl ⟨collapseUndecTo0 b, by simp, (l0_card_collapse_eq heq hcons hβc).2⟩
    · exact Or.inl ⟨b, List.mem_cons_of_mem _ hrest, hcons⟩
  · exact Or.inr hcert

/-- Binary branching on coordinate `j` (`fixed0` / `fixed1`) preserves `L0CardOpenStackInv`. -/
public theorem l0_card_stack_branch {m p : Nat} {P : L0BwenProb m p} {K : Nat}
    {β_best : RVec p} {P_hi tol : Rat}
    {ν : Fin p → NodeState} {rest : List (Fin p → NodeState)}
    (hinv : L0CardOpenStackInv P K β_best P_hi tol (ν :: rest)) (j : Fin p) :
    L0CardOpenStackInv P K β_best P_hi tol
      (setAssign ν j .fixed0 :: setAssign ν j .fixed1 :: rest) := by
  refine ⟨hinv.1, hinv.2.1, hinv.2.2.1, fun β hβ hβc => ?_⟩
  rcases hinv.2.2.2 β hβ hβc with ⟨b, hb, hcons⟩ | hcert
  · simp only [List.mem_cons] at hb
    rcases hb with rfl | hrest
    · by_cases h0 : β j = 0
      · exact Or.inl ⟨setAssign b j .fixed0, by simp, consistent_setAssign_fixed0 hcons h0⟩
      · exact Or.inl ⟨setAssign b j .fixed1, by simp, consistent_setAssign_fixed1 hcons h0⟩
    · exact Or.inl ⟨b, by simp [hrest], hcons⟩
  · exact Or.inr hcert

/-- Applying simultaneous `μ`-shifted screening (`cardScreenAssign`) to top node `ν` preserves
`L0CardOpenStackInv` whenever `0 ≤ tol`, `0 ≤ μ`, and `P_hi - cardNodeDualObj P ν K θ μ ≤ G`. -/
public theorem l0_card_stack_screen {m p : Nat} {P : L0BwenProb m p} {K : Nat}
    {β_best : RVec p} {P_hi tol μ G : Rat}
    {ν : Fin p → NodeState} {rest : List (Fin p → NodeState)}
    (hinv : L0CardOpenStackInv P K β_best P_hi tol (ν :: rest))
    (htol : 0 ≤ tol) (θ : RVec m) (hμ : 0 ≤ μ)
    (hG : P_hi - P.cardNodeDualObj ν K θ μ ≤ G) :
    L0CardOpenStackInv P K β_best P_hi tol (P.cardScreenAssign ν θ μ G :: rest) := by
  refine ⟨hinv.1, hinv.2.1, hinv.2.2.1, fun β hβ hβc => ?_⟩
  rcases hinv.2.2.2 β hβ hβc with ⟨b, hb, hcons⟩ | hcert
  · simp only [List.mem_cons] at hb
    rcases hb with rfl | hrest
    · by_cases hU : P.primalL0Obj β ≤ P_hi
      · exact Or.inl ⟨P.cardScreenAssign b θ μ G, by simp,
          P.l0_card_screen_simultaneous_sound hβ hcons hβc hμ hU hG⟩
      · exact Or.inr (by grind)
    · exact Or.inl ⟨b, List.mem_cons_of_mem _ hrest, hcons⟩
  · exact Or.inr hcert

/-- Partial `μ`-shifted screening (e.g., under outward-rounded `f64` arithmetic) preserves
`L0CardOpenStackInv`. -/
public theorem l0_card_stack_screen_partial {m p : Nat} {P : L0BwenProb m p} {K : Nat}
    {β_best : RVec p} {P_hi tol μ G : Rat}
    {ν ν' : Fin p → NodeState} {rest : List (Fin p → NodeState)}
    (hinv : L0CardOpenStackInv P K β_best P_hi tol (ν :: rest))
    (htol : 0 ≤ tol) (θ : RVec m) (hμ : 0 ≤ μ)
    (hG : P_hi - P.cardNodeDualObj ν K θ μ ≤ G)
    (hstep : ∀ j, ν' j = ν j ∨
      (ν j = .undec ∧ ν' j = .fixed0 ∧ P.conjCoord j (P.xtVec θ j) + G < P.lam0 j + μ) ∨
      (ν j = .undec ∧ ν' j = .fixed1 ∧ P.lam0 j + μ + G < P.conjCoord j (P.xtVec θ j))) :
    L0CardOpenStackInv P K β_best P_hi tol (ν' :: rest) := by
  refine ⟨hinv.1, hinv.2.1, hinv.2.2.1, fun β hβ hβc => ?_⟩
  rcases hinv.2.2.2 β hβ hβc with ⟨b, hb, hcons⟩ | hcert
  · simp only [List.mem_cons] at hb
    rcases hb with rfl | hrest
    · by_cases hU : P.primalL0Obj β ≤ P_hi
      · refine Or.inl ⟨ν', by simp, fun j => ?_⟩
        rcases hstep j with heq | ⟨hu, hf0, hscr⟩ | ⟨hu, hf1, hscr⟩
        · rw [heq]; exact hcons j
        · rw [hf0]
          exact ⟨fun _ => P.l0_card_screen_fix0_sound hβ hcons hβc hμ hU hG j hu hscr,
            fun hf => (by cases hf)⟩
        · rw [hf1]
          exact ⟨fun hf => (by cases hf),
            fun _ => P.l0_card_screen_fix1_sound hβ hcons hβc hμ hU hG j hu hscr⟩
      · exact Or.inr (by grind)
    · exact Or.inl ⟨b, List.mem_cons_of_mem _ hrest, hcons⟩
  · exact Or.inr hcert

/-- **Empty Stack Global Cardinality-Capped `ℓ₀`-Optimality (`<= std3`):**
When the DFS stack becomes empty, `β_best` is box-feasible, satisfies `‖β_best‖₀ ≤ K`, and is
globally `tol`-optimal over ALL box-feasible `β` with `‖β‖₀ ≤ K`! -/
public theorem l0_card_stack_empty_global_opt {m p : Nat} {P : L0BwenProb m p} {K : Nat}
    {β_best : RVec p} {P_hi tol : Rat}
    (hinv : L0CardOpenStackInv P K β_best P_hi tol []) :
    P.BoxFeas β_best ∧ supportCount β_best ≤ K ∧
      ∀ β : RVec p, P.BoxFeas β → supportCount β ≤ K →
        P.primalL0Obj β_best - P.primalL0Obj β ≤ tol := by
  refine ⟨hinv.1, hinv.2.1, fun β hβ hβc => ?_⟩
  rcases hinv.2.2.2 β hβ hβc with ⟨_, hmem, _⟩ | hcert
  · simp at hmem
  · have hP := hinv.2.2.1; grind

end

/-! ## 5. Explicit Binomial Recurrence & Finite Cardinality-Capped Tree Bound -/

/-- Exact binomial coefficient `C(n, k)` (`<= std3`, zero Mathlib). -/
@[expose] public def natChoose : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => natChoose n k + natChoose n (k + 1)

/-- Partial binomial sum `∑_{i=0}^{k} C(n, i)`. -/
@[expose] public def binomSum (n : Nat) : Nat → Nat
  | 0 => 1
  | k + 1 => binomSum n k + natChoose n (k + 1)

/-- Explicit binomial recurrence for the maximum total nodes of a cardinality-capped BnB tree
with `u = |S_•|` undecided variables and `r = K - |S₁|` remaining `fixed1` budget:
`cardTreeBound 0 _ = 1`, `cardTreeBound _ 0 = 1`,
`cardTreeBound (u+1) (r+1) = 1 + cardTreeBound u (r+1) + cardTreeBound u r`. -/
@[expose] public def cardTreeBound : Nat → Nat → Nat
  | 0, _ => 1
  | _, 0 => 1
  | u + 1, r + 1 => 1 + cardTreeBound u (r + 1) + cardTreeBound u r

/-- Cardinality-capped BnB binary search tree. -/
public inductive L0CardTree (p : Nat) where
  | leaf
  | branch (var : Fin p) (left right : L0CardTree p)
  deriving DecidableEq, Repr

/-- Total number of nodes (internal + leaves) in an `L0CardTree`. -/
@[expose] public def L0CardTree.nodeCount {p : Nat} : L0CardTree p → Nat
  | .leaf => 1
  | .branch _ l r => 1 + l.nodeCount + r.nodeCount

/-- Maximum root-to-leaf path length (in nodes, hence maximum DFS stack depth). -/
@[expose] public def L0CardTree.depth {p : Nat} : L0CardTree p → Nat
  | .leaf => 1
  | .branch _ l r => 1 + max l.depth r.depth

/-- Maximum number of `fixed1` (right-child) branch steps along any root-to-leaf path. -/
@[expose] public def L0CardTree.maxFixed1Steps {p : Nat} : L0CardTree p → Nat
  | .leaf => 0
  | .branch _ l r => max l.maxFixed1Steps (1 + r.maxFixed1Steps)

/-- Structural validity of a cardinality-capped BnB tree rooted at assignment `ν` with cap `K`:
every non-leaf node may optionally apply monotone screening (`|S_•|` non-increasing, `|S₁|`
non-decreasing) before branching on an undecided variable `j` with `|S₁| < K`. -/
public inductive L0CardTreeValid {p : Nat} (K : Nat) :
    (Fin p → NodeState) → L0CardTree p → Prop where
  | leaf {ν : Fin p → NodeState} (hle : nodeFixed1Count ν ≤ K) :
      L0CardTreeValid K ν .leaf
  | branch {ν ν' : Fin p → NodeState} {j : Fin p} {l r : L0CardTree p}
      (hundec_le : nodeUndecCount ν' ≤ nodeUndecCount ν)
      (hfix1_ge : nodeFixed1Count ν ≤ nodeFixed1Count ν')
      (hfix1_lt : nodeFixed1Count ν' < K)
      (hj : ν' j = .undec)
      (hl : L0CardTreeValid K (setAssign ν' j .fixed0) l)
      (hr : L0CardTreeValid K (setAssign ν' j .fixed1) r) :
      L0CardTreeValid K ν (.branch j l r)

public section

theorem binomSum_pos (n k : Nat) : 1 ≤ binomSum n k := by
  induction k with
  | zero => exact Nat.le_refl 1
  | succ k ih => unfold binomSum; omega

theorem binomSum_zero_left (r : Nat) : binomSum 0 r = 1 := by
  induction r with
  | zero => rfl
  | succ r ih => simp [binomSum, natChoose, ih]

theorem binomSum_pascal (u r : Nat) :
    binomSum (u + 1) (r + 1) = binomSum u (r + 1) + binomSum u r := by
  induction r with
  | zero =>
    simp [binomSum, natChoose]; omega
  | succ r ih =>
    change binomSum (u + 1) (r + 1) + natChoose (u + 1) (r + 2) =
      (binomSum u (r + 1) + natChoose u (r + 2)) + (binomSum u r + natChoose u (r + 1))
    rw [ih]
    change binomSum u (r + 1) + binomSum u r + (natChoose u (r + 1) + natChoose u (r + 2)) = _
    omega

/-- Exact closed form relating `cardTreeBound` to the partial binomial sum:
`cardTreeBound u r = 2 * ∑_{i=0}^{r} C(u, i) - 1`. -/
public theorem cardTreeBound_eq_two_mul_binomSum_sub_one (u r : Nat) :
    cardTreeBound u r = 2 * binomSum u r - 1 := by
  induction u generalizing r with
  | zero =>
    rw [binomSum_zero_left]; rfl
  | succ u ih =>
    cases r with
    | zero => rfl
    | succ r =>
      unfold cardTreeBound
      rw [ih (r + 1), ih r, binomSum_pascal]
      have h1 := binomSum_pos u (r + 1)
      have h2 := binomSum_pos u r
      omega

theorem cardTreeBound_ge_one (u r : Nat) : 1 ≤ cardTreeBound u r := by
  rw [cardTreeBound_eq_two_mul_binomSum_sub_one]
  have := binomSum_pos u r; omega

theorem cardTreeBound_mono_left {u₁ u₂ : Nat} (h : u₁ ≤ u₂) (r : Nat) :
    cardTreeBound u₁ r ≤ cardTreeBound u₂ r := by
  induction u₂ generalizing u₁ r with
  | zero =>
    have : u₁ = 0 := by omega
    subst this; exact Nat.le_refl _
  | succ u₂ ih =>
    by_cases heq : u₁ = u₂ + 1
    · subst heq; exact Nat.le_refl _
    · have hle : u₁ ≤ u₂ := by omega
      have hstep : cardTreeBound u₂ r ≤ cardTreeBound (u₂ + 1) r := by
        cases r with
        | zero => cases u₂ <;> simp [cardTreeBound]
        | succ r =>
          change cardTreeBound u₂ (r + 1) ≤
            1 + cardTreeBound u₂ (r + 1) + cardTreeBound u₂ r
          omega
      exact Nat.le_trans (ih hle r) hstep

theorem cardTreeBound_mono_right (u : Nat) {r₁ r₂ : Nat} (h : r₁ ≤ r₂) :
    cardTreeBound u r₁ ≤ cardTreeBound u r₂ := by
  induction u generalizing r₁ r₂ with
  | zero => simp [cardTreeBound]
  | succ u ih =>
    cases r₁ with
    | zero => exact cardTreeBound_ge_one (u + 1) r₂
    | succ r₁ =>
      cases r₂ with
      | zero => omega
      | succ r₂ =>
        change 1 + cardTreeBound u (r₁ + 1) + cardTreeBound u r₁ ≤
          1 + cardTreeBound u (r₂ + 1) + cardTreeBound u r₂
        have h1 := ih (r₁ := r₁ + 1) (r₂ := r₂ + 1) (by omega)
        have h2 := ih (r₁ := r₁) (r₂ := r₂) (by omega)
        omega

/-- **Cardinality-Capped BnB Finite Tree Bound (`<= std3`):**
For ANY valid cardinality-capped BnB tree `t` rooted at `ν` with cap `K`:
1. `t.nodeCount ≤ cardTreeBound (nodeUndecCount ν) (K - nodeFixed1Count ν)`,
2. `t.depth ≤ nodeUndecCount ν + 1`, and
3. `t.maxFixed1Steps ≤ K - nodeFixed1Count ν`. -/
public theorem l0_card_tree_node_bound {p K : Nat} {ν : Fin p → NodeState} {t : L0CardTree p}
    (hv : L0CardTreeValid K ν t) :
    t.nodeCount ≤ cardTreeBound (nodeUndecCount ν) (K - nodeFixed1Count ν) ∧
    t.depth ≤ nodeUndecCount ν + 1 ∧
    t.maxFixed1Steps ≤ K - nodeFixed1Count ν := by
  induction hv with
  | @leaf ν _ =>
    exact ⟨cardTreeBound_ge_one _ _, by unfold L0CardTree.depth; omega,
      by unfold L0CardTree.maxFixed1Steps; omega⟩
  | @branch ν ν' j l r hundec_le hfix1_ge hfix1_lt hj _ _ ihL ihR =>
    have huL := nodeUndecCount_setAssign_fixed0 ν' j hj
    have huR := nodeUndecCount_setAssign_fixed1 ν' j hj
    have hfL := nodeFixed1Count_setAssign_fixed0 ν' j hj
    have hfR := nodeFixed1Count_setAssign_fixed1 ν' j hj
    have hL_cnt : l.nodeCount ≤ cardTreeBound (nodeUndecCount ν' - 1) (K - nodeFixed1Count ν') := by
      have h1 : nodeUndecCount (setAssign ν' j .fixed0) = nodeUndecCount ν' - 1 := by omega
      rw [h1, hfL] at ihL; exact ihL.1
    have hR_cnt : r.nodeCount ≤
        cardTreeBound (nodeUndecCount ν' - 1) (K - nodeFixed1Count ν' - 1) := by
      have h1 : nodeUndecCount (setAssign ν' j .fixed1) = nodeUndecCount ν' - 1 := by omega
      have h2 : K - nodeFixed1Count (setAssign ν' j .fixed1) = K - nodeFixed1Count ν' - 1 := by
        omega
      rw [h1, h2] at ihR; exact ihR.1
    have hmono : cardTreeBound (nodeUndecCount ν') (K - nodeFixed1Count ν') ≤
        cardTreeBound (nodeUndecCount ν) (K - nodeFixed1Count ν) :=
      Nat.le_trans (cardTreeBound_mono_left hundec_le _)
        (cardTreeBound_mono_right _ (by omega))
    have hcard_eq : cardTreeBound (nodeUndecCount ν') (K - nodeFixed1Count ν') =
        1 + cardTreeBound (nodeUndecCount ν' - 1) (K - nodeFixed1Count ν') +
          cardTreeBound (nodeUndecCount ν' - 1) (K - nodeFixed1Count ν' - 1) := by
      obtain ⟨u', hu'⟩ : ∃ u', nodeUndecCount ν' = u' + 1 := ⟨nodeUndecCount ν' - 1, by omega⟩
      obtain ⟨r', hr'⟩ : ∃ r', K - nodeFixed1Count ν' = r' + 1 :=
        ⟨K - nodeFixed1Count ν' - 1, by omega⟩
      rw [hu', hr']
      simp [cardTreeBound]
    have hrec : 1 + l.nodeCount + r.nodeCount ≤
        cardTreeBound (nodeUndecCount ν') (K - nodeFixed1Count ν') := by
      rw [hcard_eq]; omega
    refine ⟨?_, ?_, ?_⟩
    · unfold L0CardTree.nodeCount
      exact Nat.le_trans hrec hmono
    · unfold L0CardTree.depth
      have hdL := ihL.2.1
      have hdR := ihR.2.1
      omega
    · unfold L0CardTree.maxFixed1Steps
      have hsL := ihL.2.2
      have hsR := ihR.2.2
      omega

/-- Root corollary of `l0_card_tree_node_bound`: at root `fun _ => .undec`,
`t.nodeCount ≤ cardTreeBound p K = 2 * binomSum p K - 1`, `t.depth ≤ p + 1`, and
`t.maxFixed1Steps ≤ K`. -/
public theorem l0_card_tree_root_bound {p K : Nat} {t : L0CardTree p}
    (hv : L0CardTreeValid K (fun _ => .undec) t) :
    t.nodeCount ≤ cardTreeBound p K ∧ t.depth ≤ p + 1 ∧ t.maxFixed1Steps ≤ K := by
  have hb := l0_card_tree_node_bound hv
  rw [nodeUndecCount_all_undec, nodeFixed1Count_all_undec, Nat.sub_zero] at hb
  exact hb

/-- Real iterative-DFS stack depth invariant: the active top node `ν` has `nodeUndecCount`
at most every deferred sibling on `rest`, while `rest` has strictly increasing `nodeUndecCount`s
all strictly below `p`. Preserved across init, pop, top replacement (collapse/screen), AND
binary branching `(fixed0 :: fixed1 :: rest)`! -/
@[expose] public def DfsStackInv {p : Nat} : List (Fin p → NodeState) → Prop
  | [] => True
  | ν :: rest =>
    (∀ x ∈ rest, nodeUndecCount ν ≤ nodeUndecCount x) ∧
    rest.Pairwise (fun a b => nodeUndecCount a < nodeUndecCount b) ∧
    (∀ x ∈ rest, nodeUndecCount x < p)

/-- Root DFS stack `[fun _ => .undec]` satisfies `DfsStackInv`. -/
public theorem dfsStackInv_init {p : Nat} :
    DfsStackInv ([fun (_ : Fin p) => NodeState.undec]) := by
  simp [DfsStackInv]

/-- Popping the top node (`prune` / `infeasible` / `close_leaf`) preserves `DfsStackInv`. -/
public theorem dfsStackInv_pop {p : Nat} {ν : Fin p → NodeState}
    {rest : List (Fin p → NodeState)} (hinv : DfsStackInv (ν :: rest)) :
    DfsStackInv rest := by
  cases rest with
  | nil => trivial
  | cons ν' rest' =>
    have hc := List.pairwise_cons.mp hinv.2.1
    refine ⟨fun x hx => Nat.le_of_lt (hc.1 x hx), hc.2, fun x hx =>
      hinv.2.2 x (List.mem_cons_of_mem ν' hx)⟩

/-- Replacing the top node with `ν'` satisfying `nodeUndecCount ν' ≤ nodeUndecCount ν`
(`collapse` / `exact_collapse_to1` / `screen`) preserves `DfsStackInv`. -/
public theorem dfsStackInv_replace_top {p : Nat} {ν ν' : Fin p → NodeState}
    {rest : List (Fin p → NodeState)} (hinv : DfsStackInv (ν :: rest))
    (hle : nodeUndecCount ν' ≤ nodeUndecCount ν) :
    DfsStackInv (ν' :: rest) :=
  ⟨fun x hx => Nat.le_trans hle (hinv.1 x hx), hinv.2.1, hinv.2.2⟩

/-- Binary branching on any undecided coordinate `j` (`fixed0 :: fixed1 :: rest`) preserves
`DfsStackInv`! -/
public theorem dfsStackInv_branch {p : Nat} {ν : Fin p → NodeState}
    {rest : List (Fin p → NodeState)} (hinv : DfsStackInv (ν :: rest))
    (j : Fin p) (hu : ν j = .undec) :
    DfsStackInv (setAssign ν j .fixed0 :: setAssign ν j .fixed1 :: rest) := by
  have hu0 := nodeUndecCount_setAssign_fixed0 ν j hu
  have hu1 := nodeUndecCount_setAssign_fixed1 ν j hu
  have hle_p : nodeUndecCount ν ≤ p := finCount_le_card _
  refine ⟨fun x hx => ?_, ?_, fun x hx => ?_⟩
  · simp only [List.mem_cons] at hx
    rcases hx with rfl | hrest
    · omega
    · have := hinv.1 x hrest; omega
  · rw [List.pairwise_cons]
    refine ⟨fun x hx => ?_, hinv.2.1⟩
    have := hinv.1 x hx; omega
  · simp only [List.mem_cons] at hx
    rcases hx with rfl | hrest
    · omega
    · exact hinv.2.2 x hrest

/-- Every iterative-DFS stack satisfying `DfsStackInv` has length `≤ p + 1`! -/
public theorem l0_card_dfs_stack_len_le {p : Nat} (stack : List (Fin p → NodeState))
    (hinv : DfsStackInv stack) :
    stack.length ≤ p + 1 := by
  have aux_lt : ∀ (s : List (Fin p → NodeState)) (lo : Nat),
      lo ≤ p →
      s.Pairwise (fun x y => nodeUndecCount x < nodeUndecCount y) →
      (∀ x ∈ s, lo ≤ nodeUndecCount x ∧ nodeUndecCount x < p) →
      s.length + lo ≤ p := by
    intro s
    induction s with
    | nil => intro lo hle _ _; simp; exact hle
    | cons u vs ihs =>
      intro lo _ hps hbds
      have hpu := List.pairwise_cons.mp hps
      have hu := hbds u List.mem_cons_self
      have hvs := ihs (nodeUndecCount u + 1) (by omega) hpu.2 fun x hx =>
        ⟨Nat.succ_le_of_lt (hpu.1 x hx), (hbds x (List.mem_cons_of_mem u hx)).2⟩
      simp only [List.length_cons]; omega
  cases stack with
  | nil => simp
  | cons ν rest =>
    have hrest := aux_lt rest 0 (Nat.zero_le p) hinv.2.1
      (fun x hx => ⟨Nat.zero_le _, hinv.2.2 x hx⟩)
    simp only [List.length_cons]; omega

end

/-! ## 6. Compound-Group `max` `μ`-Shifted Dual Tightening (`CompDisjointFeas`) -/

/-- Compound-group mutual exclusion: at most ONE nonzero coordinate per compound cluster `c`
(`∀ j₁ ≠ j₂, compId j₁ = compId j₂ → β j₁ = 0 ∨ β j₂ = 0`). -/
@[expose] public def CompDisjointFeas {p nComp : Nat} (compId : Fin p → Fin nComp)
    (β : RVec p) : Prop :=
  ∀ j₁ j₂ : Fin p, j₁ ≠ j₂ → compId j₁ = compId j₂ → β j₁ = 0 ∨ β j₂ = 0

/-- Whether compound cluster `c` already contains a coordinate fixed to `fixed1` in `ν`. -/
@[expose] public def clusterHasFixed1 {p nComp : Nat} (compId : Fin p → Fin nComp)
    (ν : Fin p → NodeState) (c : Fin nComp) : Bool :=
  (List.finRange p).any (fun j => (compId j == c) && (ν j == .fixed1))

/-- Compound-cluster undecided gain: `0` if cluster `c` already has a `fixed1` member, otherwise
`max(0, max_{j ∈ cluster(c) ∩ S_•} g j)`. -/
@[expose] public def clusterGain {p nComp : Nat} (compId : Fin p → Fin nComp)
    (ν : Fin p → NodeState) (g : Fin p → Rat) (c : Fin nComp) : Rat :=
  if clusterHasFixed1 compId ν c then 0
  else
    (List.finRange p).foldl
      (fun acc j => if compId j == c && ν j == .undec then max acc (g j) else acc) 0

/-- Compound-group `fixed1` child assignment when branching on `j`: forces `j → fixed1` and all
other replicates `j' ≠ j` in the same compound cluster (`compId j' = compId j`) to `fixed0`. -/
@[expose] public def branchClusterFix1 {p nComp : Nat} (compId : Fin p → Fin nComp)
    (ν : Fin p → NodeState) (j : Fin p) : Fin p → NodeState :=
  fun i => if i = j then .fixed1 else if compId i = compId j then .fixed0 else ν i

private theorem foldl_max_ge_init {α : Type} (l : List α) (pred : α → Bool) (g : α → Rat)
    (init : Rat) :
    init ≤ l.foldl (fun acc x => if pred x then max acc (g x) else acc) init := by
  induction l generalizing init with
  | nil => exact Rat.le_refl
  | cons a t ih =>
    simp only [List.foldl_cons]
    split
    · have h1 : init ≤ max init (g a) := L0BwenProb.rat_max_ge_left _ _
      exact Rat.le_trans h1 (ih (max init (g a)))
    · exact ih init

private theorem foldl_max_ge_mem {α : Type} (l : List α) (pred : α → Bool) (g : α → Rat)
    (init : Rat) {x : α} (hx : x ∈ l) (hp : pred x = true) :
    g x ≤ l.foldl (fun acc y => if pred y then max acc (g y) else acc) init := by
  induction l generalizing init with
  | nil => cases hx
  | cons a t ih =>
    simp only [List.foldl_cons, List.mem_cons] at hx ⊢
    rcases hx with rfl | ht
    · simp only [hp, ↓reduceIte]
      have h1 : g x ≤ max init (g x) := L0BwenProb.rat_max_ge_right _ _
      exact Rat.le_trans h1 (foldl_max_ge_init t pred g _)
    · split
      · exact ih (max init (g a)) ht
      · exact ih init ht

private theorem clusterGain_nonneg {p nComp : Nat} (compId : Fin p → Fin nComp)
    (ν : Fin p → NodeState) (g : Fin p → Rat) (c : Fin nComp) :
    0 ≤ clusterGain compId ν g c := by
  unfold clusterGain
  split
  · exact Rat.le_refl
  · exact foldl_max_ge_init (List.finRange p) _ g 0

private theorem clusterGain_ge_mem {p nComp : Nat} (compId : Fin p → Fin nComp)
    (ν : Fin p → NodeState) (g : Fin p → Rat) {c : Fin nComp} {j : Fin p}
    (hnf1 : clusterHasFixed1 compId ν c = false) (hc : compId j = c) (hu : ν j = .undec) :
    g j ≤ clusterGain compId ν g c := by
  unfold clusterGain
  simp only [hnf1, Bool.false_eq_true, ↓reduceIte]
  refine foldl_max_ge_mem (List.finRange p) _ g 0 (List.mem_finRange j) ?_
  simp [hc, hu]

private theorem foldl_max_eq_init_or_mem {α : Type} (l : List α) (pred : α → Bool)
    (g : α → Rat) (init : Rat) :
    l.foldl (fun acc x => if pred x then max acc (g x) else acc) init = init ∨
      ∃ x ∈ l, pred x = true ∧
        l.foldl (fun acc y => if pred y then max acc (g y) else acc) init = g x := by
  induction l generalizing init with
  | nil => exact Or.inl rfl
  | cons a t ih =>
    simp only [List.foldl_cons]
    by_cases hp : pred a = true
    · simp only [hp, ↓reduceIte]
      rcases ih (max init (g a)) with heq | ⟨x, hx, hpx, heqx⟩
      · by_cases hle : init ≤ g a
        · have hm : max init (g a) = g a := by
            change (if init ≤ g a then g a else init) = g a; simp [hle]
          rw [hm] at heq
          exact Or.inr ⟨a, List.mem_cons_self, hp, by rw [hm]; exact heq⟩
        · have hm : max init (g a) = init := by
            change (if init ≤ g a then g a else init) = init; simp [hle]
          rw [hm] at heq
          exact Or.inl (by rw [hm]; exact heq)
      · exact Or.inr ⟨x, List.mem_cons_of_mem a hx, hpx, heqx⟩
    · simp only [hp, Bool.false_eq_true, ↓reduceIte]
      rcases ih init with heq | ⟨x, hx, hpx, heqx⟩
      · exact Or.inl heq
      · exact Or.inr ⟨x, List.mem_cons_of_mem a hx, hpx, heqx⟩

private theorem clusterGain_eq_zero_or_mem {p nComp : Nat} (compId : Fin p → Fin nComp)
    (ν : Fin p → NodeState) (g : Fin p → Rat) (c : Fin nComp) :
    clusterGain compId ν g c = 0 ∨
      (clusterHasFixed1 compId ν c = false ∧
        ∃ j : Fin p, compId j = c ∧ ν j = .undec ∧ clusterGain compId ν g c = g j) := by
  unfold clusterGain
  by_cases hnf1 : clusterHasFixed1 compId ν c = true
  · simp [hnf1]
  · have hnf1_f : clusterHasFixed1 compId ν c = false := by
      cases h : clusterHasFixed1 compId ν c <;> simp_all
    simp only [hnf1_f, Bool.false_eq_true, ↓reduceIte]
    rcases foldl_max_eq_init_or_mem (List.finRange p)
        (fun j => compId j == c && ν j == .undec) g 0 with h0 | ⟨j, _, hp, heq⟩
    · exact Or.inl h0
    · simp only [Bool.and_eq_true, beq_iff_eq] at hp
      exact Or.inr ⟨trivial, j, hp.1, hp.2, heq⟩

namespace L0BwenProb

variable {m p : Nat} (P : L0BwenProb m p)

/-- Compound-group `max` `μ`-shifted node dual objective: replaces `∑_{j ∈ S_•} max(0, g_j - μ)`
with `∑_{c : Fin nComp} max(0, clusterGain c - μ)`. -/
@[expose] public def cardClusterDualObj {nComp : Nat} (compId : Fin p → Fin nComp)
    (ν : Fin p → NodeState) (K : Nat) (θ : RVec m) (μ : Rat) : Rat :=
  dot P.y θ - (1 / 2) * normSq θ - ((K - nodeFixed1Count ν : Nat) : Rat) * μ -
    finSum (fun j => if ν j = .fixed1 then P.conjCoord j (P.xtVec θ j) - P.lam0 j else 0) -
    finSum (fun c : Fin nComp =>
      max 0 (clusterGain compId ν (fun j => P.conjCoord j (P.xtVec θ j) - P.lam0 j) c - μ))

public section

/-- **Compound-Group Dual Tightening (`<= std3`):**
For `0 ≤ μ`, `cardClusterDualObj` is ALWAYS at least as tight as `cardNodeDualObj`! -/
public theorem l0_card_node_dual_le_cluster_dual {nComp : Nat} (compId : Fin p → Fin nComp)
    (ν : Fin p → NodeState) (K : Nat) (θ : RVec m) {μ : Rat} (hμ : 0 ≤ μ) :
    P.cardNodeDualObj ν K θ μ ≤ P.cardClusterDualObj compId ν K θ μ := by
  let g : Fin p → Rat := fun j => P.conjCoord j (P.xtVec θ j) - P.lam0 j
  have hpart :
      finSum (fun j : Fin p => if ν j = .undec then max 0 (g j - μ) else 0) =
      finSum (fun c : Fin nComp => finSum (fun j : Fin p =>
        if compId j = c then (if ν j = .undec then max 0 (g j - μ) else 0) else 0)) := by
    rw [finSum_swap]
    refine finSum_congr fun j => ?_
    have hc : finSum (fun c : Fin nComp =>
        if compId j = c then (if ν j = .undec then max 0 (g j - μ) else 0) else 0) =
        finSum (fun c : Fin nComp =>
          if c = compId j then (if ν j = .undec then max 0 (g j - μ) else 0) else 0) :=
      finSum_congr fun c => by by_cases h : c = compId j <;> simp [h, eq_comm]
    rw [hc, finSum_ite_eq]
  have hcl_le : ∀ c : Fin nComp,
      max 0 (clusterGain compId ν g c - μ) ≤
        finSum (fun j : Fin p =>
          if compId j = c then (if ν j = .undec then max 0 (g j - μ) else 0) else 0) := by
    intro c
    have hnn_fn : ∀ j : Fin p, 0 ≤
        if compId j = c then (if ν j = .undec then max 0 (g j - μ) else 0) else 0 := by
      intro j
      by_cases hc : compId j = c <;> by_cases hu : ν j = .undec <;>
        simp [hc, hu, rat_max_ge_left]
    rcases clusterGain_eq_zero_or_mem compId ν g c with h0 | ⟨_, j, hc, hu, hj⟩
    · rw [h0]
      have hm0 : max (0 : Rat) (0 - μ) = 0 := by
        change (if (0 : Rat) ≤ 0 - μ then 0 - μ else 0) = 0; split <;> grind
      rw [hm0]
      exact finSum_nonneg hnn_fn
    · rw [hj]
      have hterm := finSum_le_of_nonneg_single hnn_fn j
      simp only [hc, hu, ↓reduceIte] at hterm
      exact hterm
  have hsum_le :
      finSum (fun c : Fin nComp => max 0 (clusterGain compId ν g c - μ)) ≤
      finSum (fun j : Fin p => if ν j = .undec then max 0 (g j - μ) else 0) := by
    rw [hpart]
    exact finSum_le hcl_le
  unfold cardNodeDualObj cardClusterDualObj
  have hsplit : finSum (fun j => P.cardNodeConjCoord j (ν j) (P.xtVec θ j) μ) =
      finSum (fun j => if ν j = .fixed1 then P.conjCoord j (P.xtVec θ j) - P.lam0 j else 0) +
      finSum (fun j => if ν j = .undec then max 0 (g j - μ) else 0) := by
    rw [← finSum_add]
    refine finSum_congr fun j => ?_
    unfold cardNodeConjCoord
    cases ν j <;> simp [g] <;> grind
  rw [hsplit]
  grind

/-- **Compound-Group `max` `μ`-Shifted Weak Duality (`<= std3`):**
For ANY `μ ≥ 0`, ANY `θ : RVec m`, and ANY box-feasible `β` consistent with `ν` satisfying
`CompDisjointFeas compId β` and `supportCount β ≤ K`:
`cardClusterDualObj compId ν K θ μ ≤ P(β) - ½ ‖res(β) - θ‖₂² ≤ P(β)`! -/
public theorem l0_card_cluster_mu_weak_duality {nComp : Nat} (compId : Fin p → Fin nComp)
    {ν : Fin p → NodeState} {K : Nat} {β : RVec p}
    (hβ : P.BoxFeas β) (hcons : Consistent ν β) (hcomp : CompDisjointFeas compId β)
    (hcard : supportCount β ≤ K) (θ : RVec m) {μ : Rat} (hμ : 0 ≤ μ) :
    P.cardClusterDualObj compId ν K θ μ ≤
        P.primalL0Obj β - (1 / 2) * normSq (vecSub (P.res β) θ) ∧
      P.primalL0Obj β - (1 / 2) * normSq (vecSub (P.res β) θ) ≤ P.primalL0Obj β := by
  let g : Fin p → Rat := fun j => P.conjCoord j (P.xtVec θ j) - P.lam0 j
  let f : Fin p → Rat := fun j =>
    if ν j = .undec then
      β j * P.xtVec θ j - P.primalL0Coord j (β j) - (if β j ≠ 0 then μ else 0)
    else 0
  have hf_zero : ∀ j : Fin p, β j = 0 → f j = 0 := by
    intro j hz
    dsimp only [f]
    rw [hz]
    unfold primalL0Coord
    rw [P.penCoord_zero j]
    split <;> simp <;> grind
  have hf_le_g : ∀ j : Fin p, ν j = .undec → β j ≠ 0 → f j ≤ g j - μ := by
    intro j hu hnz
    dsimp only [f, g]
    simp only [hu, ↓reduceIte]
    unfold primalL0Coord
    have hf := P.toBwenProblem.penCoord_fenchel_ineq j (P.xtVec θ j) (hβ j)
    grind
  have hcl_le : ∀ c : Fin nComp,
      finSum (fun j : Fin p => if compId j = c then f j else 0) ≤
        max 0 (clusterGain compId ν g c - μ) := by
    intro c
    by_cases hex : ∃ j₀ : Fin p, compId j₀ = c ∧ ν j₀ = .undec ∧ β j₀ ≠ 0
    · rcases hex with ⟨j₀, hc0, hu0, hnz0⟩
      have hnf1 : clusterHasFixed1 compId ν c = false := by
        cases h : clusterHasFixed1 compId ν c with
        | false => rfl
        | true =>
          exfalso
          unfold clusterHasFixed1 at h
          rw [List.any_eq_true] at h
          rcases h with ⟨j₁, _, hj1⟩
          simp only [Bool.and_eq_true, beq_iff_eq] at hj1
          have hnz1 : β j₁ ≠ 0 := (hcons j₁).2 hj1.2
          have hne : j₁ ≠ j₀ := fun h => by rw [h, hu0] at hj1; cases hj1.2
          rcases hcomp j₁ j₀ hne (hj1.1.trans hc0.symm) with hz1 | hz0
          · exact hnz1 hz1
          · exact hnz0 hz0
      have hsingle : finSum (fun j : Fin p => if compId j = c then f j else 0) = f j₀ := by
        have hcongr : finSum (fun j : Fin p => if compId j = c then f j else 0) =
            finSum (fun j : Fin p => if j = j₀ then f j₀ else 0) := by
          refine finSum_congr fun j => ?_
          by_cases hj : j = j₀
          · subst hj; simp [hc0]
          · simp only [hj, ↓reduceIte]
            by_cases hcj : compId j = c
            · simp only [hcj, ↓reduceIte]
              rcases hcomp j j₀ hj (hcj.trans hc0.symm) with hzj | hz0
              · exact hf_zero j hzj
              · exact absurd hz0 hnz0
            · simp [hcj]
        rw [hcongr, finSum_ite_eq]
      rw [hsingle]
      have hfg := hf_le_g j₀ hu0 hnz0
      have hcg := clusterGain_ge_mem compId ν g hnf1 hc0 hu0
      have hmax := rat_max_ge_right (0 : Rat) (clusterGain compId ν g c - μ)
      grind
    · have hzero : finSum (fun j : Fin p => if compId j = c then f j else 0) = 0 := by
        have hc : finSum (fun j : Fin p => if compId j = c then f j else 0) =
            finSum (fun (_ : Fin p) => (0 : Rat)) := by
          refine finSum_congr fun j => ?_
          by_cases hcj : compId j = c
          · simp only [hcj, ↓reduceIte]
            by_cases hu : ν j = .undec
            · by_cases hnz : β j = 0
              · exact hf_zero j hnz
              · exact False.elim (hex ⟨j, hcj, hu, hnz⟩)
            · dsimp only [f]; simp [hu]
          · simp [hcj]
        rw [hc, finSum_zero]
      rw [hzero]
      exact rat_max_ge_left 0 _
  have hsum_f_le : finSum f ≤
      finSum (fun c : Fin nComp => max 0 (clusterGain compId ν g c - μ)) := by
    have hpart : finSum f =
        finSum (fun c : Fin nComp =>
          finSum (fun j : Fin p => if compId j = c then f j else 0)) := by
      rw [finSum_swap]
      refine finSum_congr fun j => ?_
      have hc : finSum (fun c : Fin nComp => if compId j = c then f j else 0) =
          finSum (fun c : Fin nComp => if c = compId j then f j else 0) :=
        finSum_congr fun c => by by_cases h : c = compId j <;> simp [h, eq_comm]
      rw [hc, finSum_ite_eq]
    rw [hpart]
    exact finSum_le hcl_le
  -- Now compare `P(β) - cardClusterDualObj` via the exact square identity!
  have hsq : (1 / 2) * normSq (P.res β) - (dot P.y θ - (1 / 2) * normSq θ) =
      (1 / 2) * normSq (vecSub (P.res β) θ) - dot (P.matVec β) θ := by
    have hdot : dot (P.res β) θ = dot P.y θ - dot (P.matVec β) θ := by
      unfold dot BwenProblem.res vecSub
      rw [← finSum_sub]
      exact finSum_congr fun i => by grind
    have hns : normSq (vecSub (P.res β) θ) =
        normSq (P.res β) - 2 * dot (P.res β) θ + normSq θ := by
      unfold normSq dot vecSub ratSq
      have h1 : finSum (fun i => (P.res β i - θ i) * (P.res β i - θ i)) =
          finSum (fun i => P.res β i * P.res β i + ((-2) * (P.res β i * θ i) + θ i * θ i)) :=
        finSum_congr fun i => by grind
      rw [h1, finSum_add, finSum_add, finSum_mul_left]; grind
    rw [hns, hdot]; grind
  rw [P.toBwenProblem.dot_matVec β θ] at hsq
  have hmu_sum : finSum (fun j => if ν j = .undec ∧ β j ≠ 0 then μ else 0) =
      (undecActiveCount ν β : Rat) * μ := by
    unfold undecActiveCount
    rw [← finSum_ite_bool_const _ μ]
    refine finSum_congr fun j => ?_
    cases ν j <;> by_cases h0 : β j = 0 <;> simp [h0]
  have hfix1_nn : 0 ≤ finSum (fun j =>
      if ν j = .fixed1 then P.primalL0Coord j (β j) + g j - β j * P.xtVec θ j else 0) := by
    refine finSum_nonneg fun j => ?_
    by_cases hf1 : ν j = .fixed1
    · simp only [hf1, ↓reduceIte]
      have hnz : β j ≠ 0 := (hcons j).2 hf1
      unfold primalL0Coord
      have hf := P.toBwenProblem.penCoord_fenchel_ineq j (P.xtVec θ j) (hβ j)
      dsimp only [g]; simp only [hnz, ↓reduceIte]; grind
    · simp [hf1]
  have hsplit_main :
      finSum (fun j => P.primalL0Coord j (β j)) +
        finSum (fun j => if ν j = .fixed1 then g j else 0) +
        (undecActiveCount ν β : Rat) * μ - finSum (fun j => β j * P.xtVec θ j) =
      finSum (fun j =>
        if ν j = .fixed1 then P.primalL0Coord j (β j) + g j - β j * P.xtVec θ j else 0) -
        finSum f := by
    rw [← hmu_sum, ← finSum_add, ← finSum_add, ← finSum_sub, ← finSum_sub]
    refine finSum_congr fun j => ?_
    dsimp only [f]
    cases hs : ν j with
    | fixed0 =>
      have hz := (hcons j).1 hs
      rw [hz]; unfold primalL0Coord; rw [P.penCoord_zero j]; simp; grind
    | fixed1 => simp; grind
    | undec => by_cases h0 : β j = 0 <;> simp [h0] <;> grind
  have hcnt := consistent_supportCount_decomp hcons
  have hle_rat : (undecActiveCount ν β : Rat) ≤ ((K - nodeFixed1Count ν : Nat) : Rat) :=
    Rat.natCast_le_natCast.mpr (by omega)
  have hmu_nn : 0 ≤ (((K - nodeFixed1Count ν : Nat) : Rat) - (undecActiveCount ν β : Rat)) * μ :=
    Rat.mul_nonneg (by grind) hμ
  have hfit_nn : 0 ≤ (1 / 2) * normSq (vecSub (P.res β) θ) :=
    Rat.mul_nonneg (rat_div_nonneg (by decide) (by decide)) (normSq_nonneg _)
  unfold cardClusterDualObj primalL0Obj
  exact ⟨by grind, by grind⟩

end

end L0BwenProb

public section

/-- **Compound-Group Branch Soundness (`<= std3`):**
When branching on `j`, the `fixed1` child `branchClusterFix1 compId ν j` immediately forces ALL
replicates `j' ≠ j` in the same compound cluster (`compId j' = compId j`) to `fixed0` without
losing ANY `CompDisjointFeas compId β`! -/
public theorem l0_card_cluster_branch_sound {p nComp : Nat} (compId : Fin p → Fin nComp)
    {ν : Fin p → NodeState} {β : RVec p}
    (hcons : Consistent ν β) (hcomp : CompDisjointFeas compId β) (j : Fin p) :
    Consistent (setAssign ν j .fixed0) β ∨
      Consistent (branchClusterFix1 compId ν j) β := by
  by_cases h0 : β j = 0
  · exact Or.inl (consistent_setAssign_fixed0 hcons h0)
  · refine Or.inr fun i => ?_
    unfold branchClusterFix1
    by_cases hij : i = j
    · subst hij; simp only [↓reduceIte]; exact ⟨fun h => (by cases h), fun _ => h0⟩
    · simp only [hij, ↓reduceIte]
      by_cases hcid : compId i = compId j
      · simp only [hcid, ↓reduceIte]
        have hzi : β i = 0 := by
          rcases hcomp i j hij hcid with hz | hz0
          · exact hz
          · exact absurd hz0 h0
        exact ⟨fun _ => hzi, fun h => (by cases h)⟩
      · simp only [hcid, ↓reduceIte]
        exact hcons i

end

#assert_std3 consistent_supportCount_decomp
#assert_std3 consistent_fixed1_le_supportCount
#assert_std3 consistent_supportCount_le_fixed1_add_undec
#assert_std3 l0_card_infeasible_gt
#assert_std3 l0_card_exact_infeasible_lt
#assert_std3 l0_card_collapse_eq
#assert_std3 l0_card_exact_collapse_to1
#assert_std3 L0BwenProb.l0_card_coord_slack_nonneg
#assert_std3 L0BwenProb.l0_card_dual_gap_decomp
#assert_std3 L0BwenProb.l0_card_mu_weak_duality
#assert_std3 L0BwenProb.l0_card_dual_sphere
#assert_std3 L0BwenProb.l0_card_topsum_upper_bound
#assert_std3 L0BwenProb.l0_card_mu_tight
#assert_std3 L0BwenProb.l0_card_dual_fix1_eq
#assert_std3 L0BwenProb.l0_card_dual_fix0_eq
#assert_std3 L0BwenProb.l0_card_screen_fix0_sound
#assert_std3 L0BwenProb.l0_card_screen_fix0_gt
#assert_std3 L0BwenProb.l0_card_screen_fix1_sound
#assert_std3 L0BwenProb.l0_card_screen_fix1_gt
#assert_std3 L0BwenProb.l0_card_screen_simultaneous_sound
#assert_std3 L0BwenProb.l0_card_gap_safe_zero
#assert_std3 l0_card_stack_init
#assert_std3 l0_card_stack_init_zero
#assert_std3 l0_card_stack_incumbent_update
#assert_std3 l0_card_stack_prune
#assert_std3 l0_card_stack_infeasible
#assert_std3 l0_card_stack_collapse
#assert_std3 l0_card_stack_branch
#assert_std3 l0_card_stack_screen
#assert_std3 l0_card_stack_screen_partial
#assert_std3 l0_card_stack_empty_global_opt
#assert_std3 cardTreeBound_eq_two_mul_binomSum_sub_one
#assert_std3 l0_card_tree_node_bound
#assert_std3 l0_card_tree_root_bound
#assert_std3 dfsStackInv_init
#assert_std3 dfsStackInv_pop
#assert_std3 dfsStackInv_replace_top
#assert_std3 dfsStackInv_branch
#assert_std3 l0_card_dfs_stack_len_le
#assert_std3 L0BwenProb.l0_card_node_dual_le_cluster_dual
#assert_std3 L0BwenProb.l0_card_cluster_mu_weak_duality
#assert_std3 l0_card_cluster_branch_sound

end LeanQbe.T.Examples.NumOpt.Spec
