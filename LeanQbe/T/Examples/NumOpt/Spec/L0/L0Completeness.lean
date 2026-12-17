/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.NumOpt.Spec.L0.L0BnbDuality
public import LeanQbe.T.Examples.NumOpt.Spec.Convex.BwenConvergence
public import LeanQbe.T.Examples.NumOpt.Interval.Float64ModelBridge2
import Init.Data.Rat.Lemmas
meta import LeanQbe.T.Native.Std3Guard

/-!
# `NumOpt.Spec.L0Completeness`: Finite-Precision Global MIP Completeness Theory (`<= std3`)

Pure Tier-0 (`Init`-only, `0` Mathlib, `<= std3`) theory for exact `ℓ₀` Branch-and-Bound
code-level completeness:
1. **Finite Binary BnB Tree Bounds**:
   - `undecCount`, `StackDepthInv` (`∀ k < sp, undecCount (slot k) + k ≤ p`), proving stack depth
     ALWAYS satisfies `sp ≤ p + 1` (never hits `stack_cap = p + 2`).
   - `stackPotential` (`∑_{a ∈ stk} (2^(u(a)+1) - 1)`), proving `nodes + stackPotential stk ≤
     2^(p+1) - 1` is invariant across pruning, screening, and branching, so for
     `maxNodes ≥ 2^(p+1) - 1`, `nodes < maxNodes` whenever `sp > 0`.
2. **Strongly-Convex Primal-Suboptimality → Residual Dual-Gap (`bwen_primal_subopt_to_dual_gap`)**:
   For any `BwenProblem` with `0 < ρMin ≤ B.rho j` and `B.curv j ≤ cMax`,
   `(∀ γ, B.BoxFeas γ → B.obj β - B.obj γ ≤ ε) →
     B.obj β - B.dualObj (B.res β) ≤ (4 * p * cMax / ρMin) * ε` (zero minimizer existence needed!).
3. **Dual Lipschitz Continuity (`bwen_dualObj_sub_le_of_res_err`)**:
   `|θ i - B.res β i| ≤ δr → B.dualObj (B.res β) - B.dualObj θ ≤ 2 * n * M_rHat * δr`.
4. **Zero-MXCSR `f64NextUp` / `f64NextDn` Tightness**:
   `f64ValRat (f64NextUp b) - f64ValRat b ≤ f64UlpRat b ≤ 2 * u64 * |b| + 2 * eta64`.
5. **Leaf Subproblem Regime Inheritance, Computable Leaf FP Floor `l0LeafFpFloor`, &
   Computable Leaf Iteration Bound `l0LeafIterBound`** (`l0_leaf_gap_closes`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.NumOpt.Spec

open LeanQbe.T Float.Model

/-! ## 0. Private Pure-Kernel `Rat`/`Nat` Micro-Kit -/

private local instance : Std.Associative (α := Rat) (· + ·) := ⟨Rat.add_assoc⟩
private local instance : Std.Commutative (α := Rat) (· + ·) := ⟨Rat.add_comm⟩
private local instance : Std.Associative (α := Rat) (· * ·) := ⟨Rat.mul_assoc⟩
private local instance : Std.Commutative (α := Rat) (· * ·) := ⟨Rat.mul_comm⟩

private theorem r_tr {a b c : Rat} (h1 : a ≤ b) (h2 : b ≤ c) : a ≤ c := Rat.le_trans h1 h2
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
private theorem r_le_of_eq {a b : Rat} (h : a = b) : a ≤ b := h ▸ Rat.le_refl
private theorem r_sub_zero (a : Rat) : a - 0 = a := by
  rw [Rat.sub_eq_add_neg, Rat.neg_zero, Rat.add_zero]
private theorem r_sub_le_self {a b : Rat} (hb : 0 ≤ b) : a - b ≤ a := by
  have h := r_sub_le (Rat.le_refl (a := a)) hb; rwa [r_sub_zero] at h
private theorem r_sub_nn {a b : Rat} (h : b ≤ a) : 0 ≤ a - b := by
  have h1 := r_sub_le h (Rat.le_refl (a := b)); rwa [Rat.sub_self] at h1
private theorem r_sub_pos {a b : Rat} (h : b < a) : 0 < a - b :=
  Rat.not_le.mp fun hle => Rat.not_le.mpr h (by
    have h1 := r_ar (c := b) hle
    rwa [Rat.zero_add, Rat.sub_eq_add_neg, Rat.add_assoc, Rat.neg_add_cancel, Rat.add_zero] at h1)
private theorem r_lt_of_sub_pos {a b : Rat} (h : 0 < a - b) : b < a :=
  Rat.not_le.mp fun hle => Rat.not_le.mpr h (by
    have h1 := r_sub_le hle (Rat.le_refl (a := b)); rwa [Rat.sub_self] at h1)
private theorem r_sub_le_iff {a b c : Rat} : a - b ≤ c ↔ a ≤ c + b := Rat.sub_right_le_iff_le_add
private theorem r_le_sub_iff {a b c : Rat} : a ≤ b - c ↔ a + c ≤ b :=
  ⟨fun h => by
    have h1 := r_ar (c := c) h
    rwa [Rat.sub_eq_add_neg, Rat.add_assoc, Rat.neg_add_cancel, Rat.add_zero] at h1,
   fun h => by
    have h1 := r_ar (c := -c) h
    rwa [Rat.add_assoc, Rat.add_neg_cancel, Rat.add_zero, ← Rat.sub_eq_add_neg] at h1⟩
private theorem r_neg_nn {a : Rat} (h : a ≤ 0) : 0 ≤ -a := by
  have h1 := Rat.neg_le_neg h; rwa [Rat.neg_zero] at h1
private theorem r_neg_np {a : Rat} (h : 0 ≤ a) : -a ≤ 0 := by
  have h1 := Rat.neg_le_neg h; rwa [Rat.neg_zero] at h1
private theorem r_neg_sub (a b : Rat) : -(a - b) = b - a := by
  rw [Rat.sub_eq_add_neg, Rat.neg_add, Rat.neg_neg, Rat.add_comm, ← Rat.sub_eq_add_neg]
private theorem r_neg_sub_neg (a b : Rat) : -a - -b = b - a := by
  rw [Rat.sub_eq_add_neg, Rat.neg_neg, Rat.add_comm, ← Rat.sub_eq_add_neg]
private theorem r_sub_add_cancel (a b : Rat) : a - b + b = a := by
  rw [Rat.sub_eq_add_neg, Rat.add_assoc, Rat.neg_add_cancel, Rat.add_zero]
private theorem r_sub_mul (a b c : Rat) : (a - b) * c = a * c - b * c := by
  rw [Rat.sub_eq_add_neg, Rat.add_mul, Rat.neg_mul, ← Rat.sub_eq_add_neg]
private theorem r_mul_sub (a b c : Rat) : a * (b - c) = a * b - a * c := by
  rw [Rat.sub_eq_add_neg, Rat.mul_add, Rat.mul_neg, ← Rat.sub_eq_add_neg]
private theorem r_two_mul (a : Rat) : 2 * a = a + a := by
  have h2 : (2 : Rat) = 1 + 1 := Rat.natCast_add 1 1
  rw [h2, Rat.add_mul, Rat.one_mul]
private theorem r_div_mul_cancel {d : Rat} (hd : d ≠ 0) (x : Rat) : x / d * d = x := by
  rw [Rat.div_def, Rat.mul_assoc, Rat.inv_mul_cancel d hd, Rat.mul_one]
private theorem r_mul_div_cancel {d : Rat} (hd : d ≠ 0) (x : Rat) : d * (x / d) = x := by
  rw [Rat.mul_comm, r_div_mul_cancel hd]
private theorem r_div_eq_of_mul_eq {d x y : Rat} (hd : d ≠ 0) (h : y * d = x) : x / d = y := by
  rw [← h, Rat.mul_div_cancel hd]
private theorem r_half_nn : (0 : Rat) ≤ 1 / 2 := rat_div_nonneg (by decide) (by decide)
private theorem r_half_le_one : (1 / 2 : Rat) ≤ 1 :=
  (rat_div_le_iff (by decide : (0 : Rat) < 2)).mpr (by rw [Rat.one_mul]; decide)
private theorem r_half_mul_two : (1 / 2 : Rat) * 2 = 1 :=
  r_div_mul_cancel (by decide : (2 : Rat) ≠ 0) 1
private theorem r_div_two_mul_two (x : Rat) : x / 2 * 2 = x :=
  r_div_mul_cancel (by decide : (2 : Rat) ≠ 0) x
private theorem r_half_add_half (x : Rat) : x / 2 + x / 2 = x := by
  rw [← r_two_mul, Rat.mul_comm, r_div_two_mul_two]
private theorem r_one_sub_div_add {d : Rat} (hd : 1 + d ≠ 0) :
    1 - d / (1 + d) = 1 / (1 + d) :=
  (r_div_eq_of_mul_eq hd (by
    rw [r_sub_mul, Rat.one_mul, r_div_mul_cancel hd, Rat.sub_eq_add_neg, Rat.add_assoc,
      Rat.add_neg_cancel, Rat.add_zero])).symm
private theorem r_mix_sub (τ a b : Rat) : (1 - τ) * a + τ * b - a = τ * (b - a) := by
  rw [r_sub_mul, Rat.one_mul, r_mul_sub]
  simp only [Rat.sub_eq_add_neg]
  rw [show a + -(τ * a) + τ * b + -a = (a + -a) + (τ * b + -(τ * a)) by ac_rfl,
    Rat.add_neg_cancel, Rat.zero_add]
private theorem r_sq_sub (a b : Rat) : ratSq (a - b) = ratSq a - 2 * a * b + ratSq b := by
  unfold ratSq
  rw [r_sub_mul, r_mul_sub, r_mul_sub, Rat.mul_comm b a]
  simp only [Rat.sub_eq_add_neg, Rat.neg_add, Rat.neg_neg]
  rw [show a * a + -(a * b) + (-(a * b) + b * b) = a * a + (-(a * b) + -(a * b)) + b * b by ac_rfl,
    ← Rat.neg_add, ← r_two_mul (a * b), ← Rat.mul_assoc]
private theorem r_sq_add (a b : Rat) : ratSq (a + b) = ratSq a + 2 * a * b + ratSq b := by
  unfold ratSq
  rw [Rat.add_mul, Rat.mul_add, Rat.mul_add, Rat.mul_comm b a]
  rw [show a * a + a * b + (a * b + b * b) = a * a + (a * b + a * b) + b * b by ac_rfl,
    ← r_two_mul (a * b), ← Rat.mul_assoc]
private theorem r_sq_sub_sq (a b : Rat) : ratSq a - ratSq b = (a - b) * (a + b) := by
  unfold ratSq
  rw [r_sub_mul, Rat.mul_add, Rat.mul_add, Rat.mul_comm b a]
  simp only [Rat.sub_eq_add_neg, Rat.neg_add]
  rw [show a * a + a * b + (-(a * b) + -(b * b)) = a * a + (a * b + -(a * b)) + -(b * b) by ac_rfl,
    Rat.add_neg_cancel, Rat.add_zero]
private theorem nat_divMod_unique {d q1 m1 q2 m2 : Nat} (hm1 : m1 < d) (hm2 : m2 < d)
    (heq : q1 * d + m1 = q2 * d + m2) : q1 = q2 ∧ m1 = m2 := by
  have hd : 0 < d := Nat.lt_of_le_of_lt (Nat.zero_le m1) hm1
  have hdiv := congrArg (· / d) heq
  have hmod := congrArg (· % d) heq
  rw [Nat.mul_comm q1 d, Nat.mul_add_div hd, Nat.div_eq_of_lt hm1, Nat.add_zero,
      Nat.mul_comm q2 d, Nat.mul_add_div hd, Nat.div_eq_of_lt hm2, Nat.add_zero] at hdiv
  rw [Nat.mul_comm q1 d, Nat.mul_add_mod, Nat.mod_eq_of_lt hm1,
      Nat.mul_comm q2 d, Nat.mul_add_mod, Nat.mod_eq_of_lt hm2] at hmod
  exact ⟨hdiv, hmod⟩

/-! ## 1. Finite Binary BnB Tree Bounds (`undecCount`, `StackDepthInv`, `stackPotential`) -/

@[expose] public section

/-- Number of undecided (`NodeState.undec`) coordinates in a BnB assignment `a`. -/
def undecCount {p : Nat} (a : Fin p → NodeState) : Nat :=
  ((List.finRange p).filter fun j => decide (a j = .undec)).length

/-- Maximum number of DFS nodes in the full binary subtree rooted at `a`: `2^(u(a) + 1) - 1`. -/
def nodeSubtreeBound {p : Nat} (a : Fin p → NodeState) : Nat :=
  2 ^ (undecCount a + 1) - 1

/-- Total remaining node potential across an open DFS stack. -/
def stackPotential {p : Nat} : List (Fin p → NodeState) → Nat
  | [] => 0
  | a :: rest => nodeSubtreeBound a + stackPotential rest

/-- Bottom-up stack depth invariant: every slot `k < sp` has `undecCount (slot k) + k ≤ p`.
Implies `sp ≤ p + 1` always and `sp ≤ p` before any branch! -/
def StackDepthInv {p : Nat} (slot : Nat → Fin p → NodeState) (sp : Nat) : Prop :=
  ∀ k, k < sp → undecCount (slot k) + k ≤ p

end

public section

private theorem filter_length_le_of_imp {α : Type} (l : List α) (f g : α → Bool)
    (h : ∀ x ∈ l, f x = true → g x = true) :
    (l.filter f).length ≤ (l.filter g).length := by
  induction l with
  | nil => simp
  | cons a rest ih =>
    have hrest := ih (fun x hx => h x (List.mem_cons_of_mem a hx))
    simp only [List.filter_cons]
    cases hf : f a
    · cases hg : g a
      · simp only [Bool.false_eq_true, ↓reduceIte]; exact hrest
      · simp only [Bool.false_eq_true, ↓reduceIte, List.length_cons]; exact Nat.le_succ_of_le hrest
    · have hg : g a = true := h a List.mem_cons_self hf
      simp only [hg, ↓reduceIte, List.length_cons]; exact Nat.succ_le_succ hrest

private theorem filter_length_eq_zero_iff {α : Type} (l : List α) (f : α → Bool) :
    (l.filter f).length = 0 ↔ ∀ x ∈ l, f x = false := by
  induction l with
  | nil => simp
  | cons a rest ih =>
    simp only [List.filter_cons, List.mem_cons]
    cases hf : f a
    · simp only [Bool.false_eq_true, ↓reduceIte, ih]
      constructor
      · intro h x hx; rcases hx with rfl | hr; exact hf; exact h x hr
      · intro h x hr; exact h x (Or.inr hr)
    · simp only [↓reduceIte, List.length_cons, Nat.add_one_ne_zero, false_iff]
      intro h; have := h a (Or.inl rfl); rw [hf] at this; cases this

private theorem filter_length_set_false_of_nodup {α : Type} [DecidableEq α]
    (l : List α) (hnd : l.Nodup) (f g : α → Bool) (a : α) (hmem : a ∈ l)
    (hfa : f a = true) (hga : g a = false) (hother : ∀ x ∈ l, x ≠ a → g x = f x) :
    (l.filter g).length + 1 = (l.filter f).length := by
  induction l with
  | nil => cases hmem
  | cons b rest ih =>
    simp only [List.nodup_cons] at hnd
    simp only [List.filter_cons]
    by_cases hba : b = a
    · subst hba
      have heq : rest.filter g = rest.filter f := by
        refine List.filter_congr fun x hx => ?_
        have hne : x ≠ b := fun h => hnd.1 (h ▸ hx)
        exact hother x (List.mem_cons_of_mem b hx) hne
      rw [hfa, hga, heq]; simp
    · have ham : a ∈ rest := by
        rcases List.mem_cons.mp hmem with rfl | hr
        · exact absurd rfl hba
        · exact hr
      have hgb : g b = f b := hother b List.mem_cons_self hba
      have hsub := ih hnd.2 ham (fun x hx hne => hother x (List.mem_cons_of_mem b hx) hne)
      rw [hgb]
      cases f b
      · simp only [Bool.false_eq_true, ↓reduceIte]; exact hsub
      · simp only [↓reduceIte, List.length_cons]; exact congrArg (· + 1) hsub

public theorem undecCount_le {p : Nat} (a : Fin p → NodeState) : undecCount a ≤ p := by
  unfold undecCount
  have h := List.length_filter_le (fun j : Fin p => decide (a j = .undec)) (List.finRange p)
  simpa using h

public theorem undecCount_all_undec (p : Nat) :
    undecCount (fun _ : Fin p => NodeState.undec) = p := by
  unfold undecCount
  have h : (List.finRange p).filter (fun _ : Fin p => decide (NodeState.undec = .undec)) =
      List.finRange p := by
    simp
  rw [h, List.length_finRange]

public theorem undecCount_eq_zero_iff {p : Nat} (a : Fin p → NodeState) :
    undecCount a = 0 ↔ ∀ j : Fin p, a j ≠ .undec := by
  unfold undecCount
  rw [filter_length_eq_zero_iff]
  constructor
  · intro h j; have hj := h j (List.mem_finRange j); simpa using hj
  · intro h j _; simpa using h j

public theorem undecCount_pos_of_undec {p : Nat} {a : Fin p → NodeState} {j : Fin p}
    (hj : a j = .undec) : 1 ≤ undecCount a := by
  by_cases h0 : undecCount a = 0
  · exfalso; exact (undecCount_eq_zero_iff a).mp h0 j hj
  · exact Nat.pos_of_ne_zero h0

public theorem undecCount_le_of_screen {p : Nat} {a a' : Fin p → NodeState}
    (h : ∀ j : Fin p, a' j = .undec → a j = .undec) :
    undecCount a' ≤ undecCount a :=
  filter_length_le_of_imp (List.finRange p) _ _ fun j _ h' => by
    simp only [decide_eq_true_eq] at h' ⊢; exact h j h'

public theorem undecCount_setAssign_nonundec {p : Nat} {a : Fin p → NodeState} {j : Fin p}
    (hj : a j = .undec) {s : NodeState} (hs : s ≠ .undec) :
    undecCount (setAssign a j s) + 1 = undecCount a := by
  unfold undecCount
  refine filter_length_set_false_of_nodup (List.finRange p) (List.nodup_finRange p)
    (fun k => decide (a k = .undec)) (fun k => decide (setAssign a j s k = .undec)) j
    (List.mem_finRange j) (by simp [hj]) (by simp [setAssign, hs]) fun k _ hne => ?_
  simp [setAssign, hne]

public theorem nodeSubtreeBound_pos {p : Nat} (a : Fin p → NodeState) :
    1 ≤ nodeSubtreeBound a := by
  unfold nodeSubtreeBound
  have h : 2 ≤ 2 ^ (undecCount a + 1) := by
    rw [Nat.pow_succ]
    have h1 := Nat.mul_le_mul_right 2 (Nat.two_pow_pos (undecCount a))
    rwa [Nat.one_mul] at h1
  exact Nat.le_sub_of_add_le h

public theorem stackPotential_pos_of_ne_nil {p : Nat} {stk : List (Fin p → NodeState)}
    (h : stk ≠ []) : 1 ≤ stackPotential stk := by
  cases stk with
  | nil => exact absurd rfl h
  | cons a rest =>
    unfold stackPotential
    exact Nat.le_trans (nodeSubtreeBound_pos a) (Nat.le_add_right _ _)

public theorem stackPotential_root (p : Nat) :
    stackPotential [fun _ : Fin p => NodeState.undec] = 2 ^ (p + 1) - 1 := by
  simp [stackPotential, nodeSubtreeBound, undecCount_all_undec]

public theorem stackPotential_prune_le {p : Nat} (a : Fin p → NodeState)
    (rest : List (Fin p → NodeState)) :
    stackPotential rest + 1 ≤ stackPotential (a :: rest) := by
  simp only [stackPotential]
  rw [Nat.add_comm (stackPotential rest) 1]
  exact Nat.add_le_add_right (nodeSubtreeBound_pos a) _

public theorem stackPotential_screen_branch_le {p : Nat} {a a' : Fin p → NodeState} {j : Fin p}
    (rest : List (Fin p → NodeState))
    (hscr : ∀ k : Fin p, a' k = .undec → a k = .undec) (hj : a' j = .undec) :
    stackPotential (setAssign a' j .fixed0 :: setAssign a' j .fixed1 :: rest) + 1 ≤
      stackPotential (a :: rest) := by
  simp only [stackPotential, nodeSubtreeBound]
  have hu0 : undecCount (setAssign a' j .fixed0) + 1 = undecCount a' :=
    undecCount_setAssign_nonundec hj (by decide)
  have hu1 : undecCount (setAssign a' j .fixed1) + 1 = undecCount a' :=
    undecCount_setAssign_nonundec hj (by decide)
  have hle : undecCount a' ≤ undecCount a := undecCount_le_of_screen hscr
  have hpow : 2 ^ (undecCount a' + 1) ≤ 2 ^ (undecCount a + 1) :=
    Nat.pow_le_pow_right (by decide) (Nat.succ_le_succ hle)
  have hpos : 1 ≤ 2 ^ undecCount a' := Nat.two_pow_pos _
  have hpow2 : 2 ^ (undecCount a' + 1) = 2 ^ undecCount a' + 2 ^ undecCount a' := by
    rw [Nat.pow_succ, Nat.mul_two]
  rw [hu0, hu1]
  let x := 2 ^ undecCount a'
  let s := stackPotential rest
  have hlhs : (x - 1) + ((x - 1) + s) + 1 = (x + x - 1) + s := by
    rw [Nat.add_comm (x - 1) s, ← Nat.add_assoc, Nat.add_assoc (x - 1) s (x - 1),
      Nat.add_comm s (x - 1), ← Nat.add_assoc, Nat.add_assoc ((x - 1) + (x - 1)) s 1,
      Nat.add_comm s 1, ← Nat.add_assoc, Nat.add_assoc (x - 1) (x - 1) 1,
      Nat.sub_add_cancel hpos, Nat.add_comm (x - 1) x, Nat.add_sub_assoc hpos x]
  change (x - 1) + ((x - 1) + s) + 1 ≤ (2 ^ (undecCount a + 1) - 1) + s
  rw [hlhs]
  exact Nat.add_le_add_right (Nat.sub_le_sub_right (hpow2 ▸ hpow) 1) s

public theorem stackDepthInv_init {p : Nat} (slot : Nat → Fin p → NodeState)
    (h0 : slot 0 = fun _ => .undec) : StackDepthInv slot 1 := by
  intro k hk
  have hk0 : k = 0 := Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ hk)
  subst hk0; rw [h0, undecCount_all_undec, Nat.add_zero]; exact Nat.le_refl p

public theorem stackDepthInv_pop {p : Nat} {slot : Nat → Fin p → NodeState} {sp : Nat}
    (h : StackDepthInv slot sp) : StackDepthInv slot (sp - 1) :=
  fun k hk => h k (Nat.lt_of_lt_of_le hk (Nat.sub_le sp 1))

public theorem stackDepthInv_branch_sp_le {p : Nat} {slot : Nat → Fin p → NodeState} {sp : Nat}
    {a' : Fin p → NodeState} {j : Fin p}
    (h : StackDepthInv slot sp) (hsp : 0 < sp)
    (hscr : ∀ k : Fin p, a' k = .undec → slot (sp - 1) k = .undec) (hj : a' j = .undec) :
    sp ≤ p ∧ (sp - 1) + 2 ≤ p + 1 := by
  have htop := h (sp - 1) (Nat.sub_lt hsp (by decide))
  have huPos := undecCount_pos_of_undec hj
  have hle := undecCount_le_of_screen hscr
  have hspLe : sp ≤ p := by
    have h1 := Nat.le_trans (Nat.add_le_add_right (Nat.le_trans huPos hle) (sp - 1)) htop
    rwa [Nat.add_comm 1 (sp - 1), Nat.sub_add_cancel hsp] at h1
  have h2 : (sp - 1) + 2 = sp + 1 := by
    rw [show (2 : Nat) = 1 + 1 from rfl, ← Nat.add_assoc, Nat.sub_add_cancel hsp]
  exact ⟨hspLe, h2 ▸ Nat.succ_le_succ hspLe⟩

public theorem stackDepthInv_push2 {p : Nat} {slot slot' : Nat → Fin p → NodeState} {sp : Nat}
    {a' : Fin p → NodeState} {j : Fin p}
    (h : StackDepthInv slot sp) (hsp : 0 < sp)
    (hscr : ∀ k : Fin p, a' k = .undec → slot (sp - 1) k = .undec) (hj : a' j = .undec)
    (hpre : ∀ k, k < sp - 1 → slot' k = slot k)
    (hc1 : slot' (sp - 1) = setAssign a' j .fixed1)
    (hc0 : slot' sp = setAssign a' j .fixed0) :
    StackDepthInv slot' ((sp - 1) + 2) := by
  intro k hk
  have hspLt : sp - 1 < sp := Nat.sub_lt hsp (by decide)
  have htop := h (sp - 1) hspLt
  have hle := undecCount_le_of_screen hscr
  have hu0 : undecCount (setAssign a' j .fixed0) + 1 = undecCount a' :=
    undecCount_setAssign_nonundec hj (by decide)
  have hu1 : undecCount (setAssign a' j .fixed1) + 1 = undecCount a' :=
    undecCount_setAssign_nonundec hj (by decide)
  by_cases hk1 : k < sp - 1
  · rw [hpre k hk1]; exact h k (Nat.lt_trans hk1 hspLt)
  · by_cases hk2 : k = sp - 1
    · rw [hk2, hc1]
      have h1 : undecCount (setAssign a' j .fixed1) ≤ undecCount a' :=
        Nat.le_trans (Nat.le_succ _) (Nat.le_of_eq hu1)
      exact Nat.le_trans (Nat.add_le_add_right (Nat.le_trans h1 hle) (sp - 1)) htop
    · have hge : sp - 1 < k := Nat.lt_of_le_of_ne (Nat.le_of_not_lt hk1) (Ne.symm hk2)
      have hk3 : k = sp := by
        have hlo : (sp - 1) + 1 ≤ k := hge
        have hhi : k ≤ (sp - 1) + 1 := Nat.le_of_lt_succ hk
        rw [Nat.le_antisymm hhi hlo, Nat.sub_add_cancel hsp]
      rw [hk3, hc0]
      have hspEq : sp = 1 + (sp - 1) := by rw [Nat.add_comm, Nat.sub_add_cancel hsp]
      rw [hspEq, ← Nat.add_assoc, hu0]
      exact Nat.le_trans (Nat.add_le_add_right hle (sp - 1)) htop

public theorem bnb_nodes_lt_budget_of_open {p nodes maxNodes : Nat}
    {stk : List (Fin p → NodeState)}
    (hinv : nodes + stackPotential stk ≤ 2 ^ (p + 1) - 1)
    (hopen : stk ≠ []) (hbud : 2 ^ (p + 1) - 1 ≤ maxNodes) :
    nodes < maxNodes := by
  have hpos := stackPotential_pos_of_ne_nil hopen
  exact Nat.le_trans (Nat.add_le_add_left hpos nodes) (Nat.le_trans hinv hbud)

/-! ## 2. Strongly-Convex Primal Suboptimality → Residual Dual Gap & Dual Lipschitz -/

private theorem rat_mul_le_mul {a b c d : Rat} (ha : 0 ≤ a) (hc : 0 ≤ c)
    (hab : a ≤ b) (hcd : c ≤ d) : a * c ≤ b * d :=
  r_tr (r_mr hab hc) (r_ml hcd (r_tr ha hab))

public theorem bwen_obj_nonneg {m p : Nat} (B : BwenProblem m p)
    (hlamNN : ∀ j, 0 ≤ B.lamPos j ∧ 0 ≤ B.lamNeg j) (β : RVec p) :
    0 ≤ B.obj β := by
  unfold BwenProblem.obj
  have h1 : 0 ≤ (1 / 2) * normSq (B.res β) :=
    r_mn (rat_div_nonneg (by decide) (by decide)) (normSq_nonneg _)
  have h2 : 0 ≤ finSum (fun j => B.penCoord j (β j)) :=
    finSum_nonneg fun j => by
      unfold BwenProblem.penCoord ratPosPart ratNegPart
      have hpos : 0 ≤ (if 0 ≤ β j then β j else 0) := by
        split
        · assumption
        · exact Rat.le_refl
      have hneg : 0 ≤ (if β j ≤ 0 then -β j else 0) := by
        split
        · exact r_neg_nn ‹_›
        · exact Rat.le_refl
      have ha := r_mn (hlamNN j).1 hpos
      have hb := r_mn (hlamNN j).2 hneg
      have hc := r_mn (rat_div_nonneg (B.hrho j) (by decide : (0 : Rat) < 2))
        (ratSq_nonneg (β j))
      exact r_an (r_an ha hb) hc
  exact r_an h1 h2

private theorem ratPosPart_convex (a b τ : Rat) (hτ0 : 0 ≤ τ) (hτ1 : τ ≤ 1) :
    ratPosPart ((1 - τ) * a + τ * b) ≤ (1 - τ) * ratPosPart a + τ * ratPosPart b := by
  unfold ratPosPart
  have ha : a ≤ (if 0 ≤ a then a else 0) := by
    split
    · exact Rat.le_refl
    · exact Rat.le_of_lt (r_lt_of_not_le ‹_›)
  have hb : b ≤ (if 0 ≤ b then b else 0) := by
    split
    · exact Rat.le_refl
    · exact Rat.le_of_lt (r_lt_of_not_le ‹_›)
  have ha0 : 0 ≤ (if 0 ≤ a then a else 0) := by
    split
    · assumption
    · exact Rat.le_refl
  have hb0 : 0 ≤ (if 0 ≤ b then b else 0) := by
    split
    · assumption
    · exact Rat.le_refl
  have h1τ : 0 ≤ 1 - τ := r_sub_nn hτ1
  have h1 := r_ml ha h1τ
  have h2 := r_ml hb hτ0
  have h3 := r_mn h1τ ha0
  have h4 := r_mn hτ0 hb0
  split
  · exact r_add_le h1 h2
  · exact r_an h3 h4

private theorem ratNegPart_convex (a b τ : Rat) (hτ0 : 0 ≤ τ) (hτ1 : τ ≤ 1) :
    ratNegPart ((1 - τ) * a + τ * b) ≤ (1 - τ) * ratNegPart a + τ * ratNegPart b := by
  unfold ratNegPart
  have ha : -a ≤ (if a ≤ 0 then -a else 0) := by
    split
    · exact Rat.le_refl
    · exact r_neg_np (Rat.le_of_lt (r_lt_of_not_le ‹_›))
  have hb : -b ≤ (if b ≤ 0 then -b else 0) := by
    split
    · exact Rat.le_refl
    · exact r_neg_np (Rat.le_of_lt (r_lt_of_not_le ‹_›))
  have ha0 : 0 ≤ (if a ≤ 0 then -a else 0) := by
    split
    · exact r_neg_nn ‹_›
    · exact Rat.le_refl
  have hb0 : 0 ≤ (if b ≤ 0 then -b else 0) := by
    split
    · exact r_neg_nn ‹_›
    · exact Rat.le_refl
  have h1τ : 0 ≤ 1 - τ := r_sub_nn hτ1
  have h1 := r_ml ha h1τ
  have h2 := r_ml hb hτ0
  have h3 := r_mn h1τ ha0
  have h4 := r_mn hτ0 hb0
  split
  · rw [Rat.neg_add, ← Rat.mul_neg, ← Rat.mul_neg]
    exact r_add_le h1 h2
  · exact r_an h3 h4

private theorem ratSq_convex (a b τ : Rat) (hτ0 : 0 ≤ τ) (hτ1 : τ ≤ 1) :
    ratSq ((1 - τ) * a + τ * b) ≤ (1 - τ) * ratSq a + τ * ratSq b := by
  let s := 1 - τ
  have hs0 : 0 ≤ s := r_sub_nn hτ1
  have hsτ : s + τ = 1 := r_sub_add_cancel 1 τ
  have hnn : 0 ≤ τ * s * ratSq (a - b) := r_mn (r_mn hτ0 hs0) (ratSq_nonneg _)
  have hid : ratSq (s * a + τ * b) + τ * s * ratSq (a - b) = s * ratSq a + τ * ratSq b := by
    rw [r_sq_add, r_sq_sub, Rat.mul_add, r_mul_sub]
    have hsq1 : ratSq (s * a) = ratSq s * ratSq a := by unfold ratSq; ac_rfl
    have hsq2 : ratSq (τ * b) = ratSq τ * ratSq b := by unfold ratSq; ac_rfl
    rw [hsq1, hsq2, Rat.sub_eq_add_neg,
      show ratSq s * ratSq a + 2 * (s * a) * (τ * b) + ratSq τ * ratSq b +
          (τ * s * ratSq a + -(τ * s * (2 * a * b)) + τ * s * ratSq b) =
        (ratSq s * ratSq a + τ * s * ratSq a) + (ratSq τ * ratSq b + τ * s * ratSq b) +
          (2 * (s * a) * (τ * b) + -(τ * s * (2 * a * b))) by ac_rfl,
      show 2 * (s * a) * (τ * b) = τ * s * (2 * a * b) by ac_rfl,
      Rat.add_neg_cancel, Rat.add_zero]
    have ha : ratSq s * ratSq a + τ * s * ratSq a = s * ratSq a := by
      unfold ratSq
      rw [show s * s * (a * a) + τ * s * (a * a) = (s + τ) * (s * (a * a)) by
        rw [Rat.add_mul]; ac_rfl, hsτ, Rat.one_mul]
    have hb : ratSq τ * ratSq b + τ * s * ratSq b = τ * ratSq b := by
      unfold ratSq
      rw [show τ * τ * (b * b) + τ * s * (b * b) = (s + τ) * (τ * (b * b)) by
        rw [Rat.add_mul]; ac_rfl, hsτ, Rat.one_mul]
    rw [ha, hb]
  exact r_tr (r_le_add_r hnn) (r_le_of_eq hid)

public theorem bwen_penCoord_convex {m p : Nat} (B : BwenProblem m p)
    (hlamNN : ∀ j, 0 ≤ B.lamPos j ∧ 0 ≤ B.lamNeg j) (j : Fin p) (a b τ : Rat)
    (hτ0 : 0 ≤ τ) (hτ1 : τ ≤ 1) :
    B.penCoord j ((1 - τ) * a + τ * b) ≤ (1 - τ) * B.penCoord j a + τ * B.penCoord j b := by
  unfold BwenProblem.penCoord
  have h1 := r_ml (ratPosPart_convex a b τ hτ0 hτ1) (hlamNN j).1
  have h2 := r_ml (ratNegPart_convex a b τ hτ0 hτ1) (hlamNN j).2
  have h3 := r_ml (ratSq_convex a b τ hτ0 hτ1)
    (rat_div_nonneg (B.hrho j) (by decide : (0 : Rat) < 2))
  have hsum := r_add_le (r_add_le h1 h2) h3
  have hrhs :
      B.lamPos j * ((1 - τ) * ratPosPart a + τ * ratPosPart b) +
        B.lamNeg j * ((1 - τ) * ratNegPart a + τ * ratNegPart b) +
        B.rho j / 2 * ((1 - τ) * ratSq a + τ * ratSq b) =
      (1 - τ) * (B.lamPos j * ratPosPart a + B.lamNeg j * ratNegPart a +
        B.rho j / 2 * ratSq a) +
      τ * (B.lamPos j * ratPosPart b + B.lamNeg j * ratNegPart b +
        B.rho j / 2 * ratSq b) := by
    simp only [Rat.mul_add]; ac_rfl
  rwa [hrhs] at hsum

/-- **Per-Coordinate Primal-to-Dual-Gap Bound (`<= std3`):**
When `0 < B.rho j`, the exact 1D Fenchel duality gap at `v_j = B.corr β j` is bounded by
`(4 * B.curv j / B.rho j) * B.coordGain β j`! -/
public theorem bwen_coord_dual_gap_le_coordGain {m p : Nat} (B : BwenProblem m p)
    (hlamNN : ∀ j, 0 ≤ B.lamPos j ∧ 0 ≤ B.lamNeg j) {β : RVec p} (hβ : B.BoxFeas β)
    (j : Fin p) (hρ : 0 < B.rho j) :
    B.penCoord j (β j) + B.conjCoord j (B.corr β j) - β j * B.corr β j ≤
      (4 * B.curv j / B.rho j) * B.coordGain β j := by
  let v := B.corr β j
  let zStar := ratClamp (B.lo j) (B.hi j) (ratSoftAsym (B.lamPos j) (B.lamNeg j) v / B.rho j)
  have hzStarBox : B.lo j ≤ zStar ∧ zStar ≤ B.hi j := ratClamp_mem (B.hbox j)
  have hconj : B.conjCoord j v = v * zStar - B.penCoord j zStar := by
    unfold BwenProblem.conjCoord; simp [hρ, zStar]
  let Δ := B.penCoord j (β j) + B.conjCoord j v - β j * v
  have hΔeq : Δ = (B.penCoord j (β j) - v * β j) - (B.penCoord j zStar - v * zStar) := by
    dsimp only [Δ]; rw [hconj]
    simp only [Rat.sub_eq_add_neg, Rat.neg_add, Rat.neg_neg]
    rw [Rat.mul_comm (β j) v]; ac_rfl
  have hquad : (B.rho j / 2) * ratSq (β j - zStar) ≤ Δ := by
    have hex := BwenProblem.scalar_clamped_soft_excess hρ (B.hlam j) (B.hbox j) (hβ j) (g := v)
    have hre : ∀ a : Rat,
        (B.rho j / 2) * ratSq a - v * a + B.lamPos j * ratPosPart a +
          B.lamNeg j * ratNegPart a = B.penCoord j a - v * a := fun a => by
      unfold BwenProblem.penCoord; simp only [Rat.sub_eq_add_neg]; ac_rfl
    rw [hΔeq, ← hre (β j), ← hre zStar]
    exact hex
  have hcurvPos : 0 < B.curv j := B.curv_pos j
  have h2curvPos : 0 < 2 * B.curv j := rat_mul_pos (by decide) hcurvPos
  have hcolNN : 0 ≤ B.colSq j := normSq_nonneg _
  let τ : Rat := B.rho j / (2 * B.curv j)
  have hτ0 : 0 ≤ τ := rat_div_nonneg (Rat.le_of_lt hρ) h2curvPos
  have hτHalf : τ ≤ 1 / 2 := by
    dsimp only [τ]; rw [rat_div_le_iff h2curvPos, ← Rat.mul_assoc, r_half_mul_two, Rat.one_mul]
    unfold BwenProblem.curv; exact r_le_add_l hcolNN
  have hτ1 : τ ≤ 1 := r_tr hτHalf r_half_le_one
  have h1τ : 0 ≤ 1 - τ := r_sub_nn hτ1
  let zτ := (1 - τ) * β j + τ * zStar
  have hmixConst : ∀ x : Rat, (1 - τ) * x + τ * x = x := fun x => by
    rw [← Rat.add_mul, r_sub_add_cancel, Rat.one_mul]
  have hzτBox : B.lo j ≤ zτ ∧ zτ ≤ B.hi j := by
    have hlo := r_add_le (r_ml (hβ j).1 h1τ) (r_ml hzStarBox.1 hτ0)
    have hhi := r_add_le (r_ml (hβ j).2 h1τ) (r_ml hzStarBox.2 hτ0)
    rw [hmixConst] at hlo hhi
    exact ⟨hlo, hhi⟩
  have hmin := B.coordTarget_is_coord_min β j hzτBox
  have hsub := B.obj_setCoord_sub β j zτ
  have hgainGe : B.coordGain β j ≥
      v * (zτ - β j) - (B.penCoord j zτ - B.penCoord j (β j)) -
        (B.colSq j / 2) * ratSq (zτ - β j) := by
    unfold BwenProblem.coordGain
    have h1 : B.obj β - B.obj (setCoord β j zτ) ≤
        B.obj β - B.obj (setCoord β j (B.coordTarget β j)) := r_sub_le Rat.le_refl hmin
    have h2 : B.obj β - B.obj (setCoord β j zτ) =
        v * (zτ - β j) - (B.penCoord j zτ - B.penCoord j (β j)) -
          (B.colSq j / 2) * ratSq (zτ - β j) := by
      rw [← r_neg_sub, hsub]
      dsimp only [v]
      simp only [Rat.sub_eq_add_neg, Rat.neg_add, Rat.neg_neg]; ac_rfl
    rwa [h2] at h1
  have hcvx := bwen_penCoord_convex B hlamNN j (β j) zStar τ hτ0 hτ1
  have hdiffEq : zτ - β j = τ * (zStar - β j) := r_mix_sub τ (β j) zStar
  have hsqEq : ratSq (zτ - β j) = ratSq τ * ratSq (β j - zStar) := by
    rw [hdiffEq]
    have h1 : ratSq (τ * (zStar - β j)) = ratSq τ * ratSq (zStar - β j) := by
      unfold ratSq; ac_rfl
    have h2 : ratSq (zStar - β j) = ratSq (β j - zStar) := by
      rw [← r_neg_sub (β j) zStar]; unfold ratSq; rw [Rat.neg_mul, Rat.mul_neg, Rat.neg_neg]
    rw [h1, h2]
  have hlinGe : v * (zτ - β j) - (B.penCoord j zτ - B.penCoord j (β j)) ≥ τ * Δ := by
    have hpenSub : B.penCoord j zτ - B.penCoord j (β j) ≤
        τ * (B.penCoord j zStar - B.penCoord j (β j)) := by
      have h1 := r_sub_le hcvx (Rat.le_refl (a := B.penCoord j (β j)))
      rwa [r_mix_sub] at h1
    have h1 := r_sub_le (Rat.le_refl (a := v * (zτ - β j))) hpenSub
    rw [hdiffEq] at h1
    have halg : v * (τ * (zStar - β j)) - τ * (B.penCoord j zStar - B.penCoord j (β j)) =
        τ * Δ := by
      rw [hΔeq, r_mul_sub, r_mul_sub, r_mul_sub, r_mul_sub, r_mul_sub, r_mul_sub]
      simp only [Rat.sub_eq_add_neg, Rat.neg_add, Rat.neg_neg]
      rw [show v * (τ * zStar) = τ * (v * zStar) by ac_rfl,
        show v * (τ * β j) = τ * (v * β j) by ac_rfl]
      ac_rfl
    rw [hdiffEq]; rwa [halg] at h1
  have hρNe : B.rho j ≠ 0 := r_ne_gt hρ
  have hsqBd : ratSq (β j - zStar) ≤ (2 / B.rho j) * Δ := by
    have hm := r_ml hquad (rat_div_nonneg (by decide : (0 : Rat) ≤ 2) hρ)
    have hl : (2 / B.rho j) * ((B.rho j / 2) * ratSq (β j - zStar)) = ratSq (β j - zStar) := by
      rw [Rat.div_def, Rat.div_def,
        show 2 * (B.rho j)⁻¹ * (B.rho j * (2 : Rat)⁻¹ * ratSq (β j - zStar)) =
          ((2 : Rat)⁻¹ * 2) * ((B.rho j)⁻¹ * B.rho j) * ratSq (β j - zStar) by ac_rfl,
        Rat.inv_mul_cancel 2 (by decide), Rat.inv_mul_cancel (B.rho j) hρNe,
        Rat.one_mul, Rat.one_mul]
    rwa [hl] at hm
  have hpenQuad : (B.colSq j / 2) * ratSq (zτ - β j) ≤
      (B.colSq j / B.rho j) * ratSq τ * Δ := by
    rw [hsqEq]
    have hcoeff : 0 ≤ (B.colSq j / 2) * ratSq τ :=
      r_mn (rat_div_nonneg hcolNN (by decide : (0 : Rat) < 2)) (ratSq_nonneg τ)
    have hm := r_ml hsqBd hcoeff
    have halg : (B.colSq j / 2) * ratSq τ * ((2 / B.rho j) * Δ) =
        (B.colSq j / B.rho j) * ratSq τ * Δ := by
      rw [Rat.div_def, Rat.div_def, Rat.div_def,
        show B.colSq j * (2 : Rat)⁻¹ * ratSq τ * (2 * (B.rho j)⁻¹ * Δ) =
          ((2 : Rat)⁻¹ * 2) * (B.colSq j * (B.rho j)⁻¹ * ratSq τ * Δ) by ac_rfl,
        Rat.inv_mul_cancel 2 (by decide), Rat.one_mul]
    rw [← halg, ← Rat.mul_assoc]; exact hm
  have hcoefGe : τ / 2 ≤ τ - (B.colSq j / B.rho j) * ratSq τ := by
    have h1 : (B.colSq j / B.rho j) * τ ≤ 1 / 2 := by
      dsimp only [τ]
      have heq : (B.colSq j / B.rho j) * (B.rho j / (2 * B.curv j)) =
          B.colSq j / (2 * B.curv j) := by
        rw [Rat.div_def, Rat.div_def, Rat.div_def,
          show B.colSq j * (B.rho j)⁻¹ * (B.rho j * (2 * B.curv j)⁻¹) =
            ((B.rho j)⁻¹ * B.rho j) * (B.colSq j * (2 * B.curv j)⁻¹) by ac_rfl,
          Rat.inv_mul_cancel (B.rho j) hρNe, Rat.one_mul]
      rw [heq, rat_div_le_iff h2curvPos, ← Rat.mul_assoc, r_half_mul_two, Rat.one_mul]
      unfold BwenProblem.curv; exact r_le_add_r (Rat.le_of_lt hρ)
    have h2 := r_mr h1 hτ0
    have h2' : (B.colSq j / B.rho j) * ratSq τ ≤ τ / 2 := by
      unfold ratSq
      rw [← Rat.mul_assoc]
      have hhalfEq : (1 / 2) * τ = τ / 2 := by
        rw [Rat.div_def, Rat.div_def, Rat.one_mul, Rat.mul_comm]
      rwa [hhalfEq] at h2
    exact r_le_sub_iff.mpr (r_tr (r_al h2') (r_le_of_eq (r_half_add_half τ)))
  have hΔnn : 0 ≤ Δ := r_tr
    (r_mn (rat_div_nonneg (Rat.le_of_lt hρ) (by decide : (0 : Rat) < 2)) (ratSq_nonneg _)) hquad
  have hstep1 : (τ / 2) * Δ ≤ B.coordGain β j := by
    have hm := r_mr hcoefGe hΔnn
    rw [r_sub_mul] at hm
    exact r_tr hm (r_tr (r_sub_le hlinGe hpenQuad) hgainGe)
  have h4cPos : 0 < 4 * B.curv j := rat_mul_pos (by decide) hcurvPos
  have hinvPos : 0 < 4 * B.curv j / B.rho j := rat_div_pos h4cPos hρ
  have hmul := r_ml hstep1 (Rat.le_of_lt hinvPos)
  have hcancel : (4 * B.curv j / B.rho j) * ((τ / 2) * Δ) = Δ := by
    dsimp only [τ]
    have h1 : (4 * B.curv j / B.rho j) * (B.rho j / (2 * B.curv j) / 2) = 1 := by
      have hm4 : (4 * B.curv j / B.rho j) * (B.rho j / (2 * B.curv j) / 2) * (4 * B.curv j) =
          1 * (4 * B.curv j) := by
        have h4 : 4 * B.curv j = 2 * (2 * B.curv j) := by
          have h42 : (4 : Rat) = 2 * 2 := Rat.natCast_mul 2 2
          rw [h42, Rat.mul_assoc]
        rw [Rat.mul_assoc, h4,
          show (B.rho j / (2 * B.curv j) / 2) * (2 * (2 * B.curv j)) =
            (B.rho j / (2 * B.curv j) / 2 * 2) * (2 * B.curv j) by ac_rfl,
          r_div_two_mul_two, r_div_mul_cancel (r_ne_gt h2curvPos),
          ← h4, r_div_mul_cancel hρNe, Rat.one_mul]
      have hd := congrArg (· / (4 * B.curv j)) hm4
      rwa [Rat.mul_div_cancel (r_ne_gt h4cPos), Rat.mul_div_cancel (r_ne_gt h4cPos)] at hd
    rw [← Rat.mul_assoc, h1, Rat.one_mul]
  rwa [hcancel] at hmul

/-- **Strongly-Convex Primal-Suboptimality → Residual Dual-Gap Theorem (`<= std3`):**
For ANY `BwenProblem m p` with `0 < ρMin ≤ B.rho j` and `B.curv j ≤ cMax`, if `β` is box-feasible
and within `ε` of EVERY box-feasible `γ` (zero minimizer existence needed!), then the exact
residual dual `θ = B.res β` has dual gap at most `(4 * p * cMax / ρMin) * ε`! -/
public theorem bwen_primal_subopt_to_dual_gap {m p : Nat} (B : BwenProblem m p)
    (hlamNN : ∀ j, 0 ≤ B.lamPos j ∧ 0 ≤ B.lamNeg j)
    {ρMin cMax eps : Rat} (hρPos : 0 < ρMin) (hρLo : ∀ j, ρMin ≤ B.rho j)
    (hcMax : ∀ j, B.curv j ≤ cMax) {β : RVec p} (hβ : B.BoxFeas β)
    (hsub : ∀ γ : RVec p, B.BoxFeas γ → B.obj β - B.obj γ ≤ eps) :
    B.obj β - B.dualObj (B.res β) ≤ (4 * (p : Rat) * cMax / ρMin) * eps := by
  have hdec := B.dualGap_decomposition β (B.res β)
  have hres0 : normSq (vecSub (B.res β) (B.res β)) = 0 := by
    unfold normSq vecSub ratSq
    rw [finSum_congr (g := fun _ => (0 : Rat)) (fun i => by rw [Rat.sub_self, Rat.mul_zero]),
      finSum_zero]
  have hterm : ∀ j : Fin p,
      B.penCoord j (β j) + B.conjCoord j (B.xtVec (B.res β) j) - β j * B.xtVec (B.res β) j ≤
        (4 * cMax / ρMin) * eps := by
    intro j
    have hρj : 0 < B.rho j := r_lt_le hρPos (hρLo j)
    have h1 := bwen_coord_dual_gap_le_coordGain B hlamNN hβ j hρj
    have hgainLe : B.coordGain β j ≤ eps :=
      hsub _ (B.setCoord_boxFeas hβ j (B.coordTarget_boxFeas β j))
    have hgainNN := B.coordGain_nonneg hβ j
    have hc1 : 4 * B.curv j / B.rho j ≤ 4 * cMax / ρMin := by
      have hnum : 4 * B.curv j ≤ 4 * cMax := r_ml (hcMax j) (by decide : (0 : Rat) ≤ 4)
      have hinv := rat_one_div_le_one_div hρPos (hρLo j)
      have hm := rat_mul_le_mul (Rat.le_of_lt (rat_mul_pos (by decide) (B.curv_pos j)))
        (rat_div_nonneg (by decide : (0 : Rat) ≤ 1) hρj) hnum hinv
      have he1 : 4 * B.curv j * (1 / B.rho j) = 4 * B.curv j / B.rho j := by
        rw [Rat.div_def, Rat.div_def, Rat.one_mul]
      have he2 : 4 * cMax * (1 / ρMin) = 4 * cMax / ρMin := by
        rw [Rat.div_def, Rat.div_def, Rat.one_mul]
      rwa [he1, he2] at hm
    have hcMaxNN : 0 ≤ 4 * cMax / ρMin :=
      rat_div_nonneg (Rat.le_of_lt (rat_mul_pos (by decide) (r_lt_le (B.curv_pos j) (hcMax j))))
        hρPos
    have h2 := r_mr hc1 hgainNN
    have h3 := r_ml hgainLe hcMaxNN
    change B.penCoord j (β j) + B.conjCoord j (B.corr β j) - β j * B.corr β j ≤ _
    exact r_tr h1 (r_tr h2 h3)
  have hsum : finSum (fun j => B.penCoord j (β j) + B.conjCoord j (B.xtVec (B.res β) j) -
        β j * B.xtVec (B.res β) j) ≤ (p : Rat) * ((4 * cMax / ρMin) * eps) := by
    rw [← finSum_const (n := p)]
    exact finSum_le hterm
  have halg : (p : Rat) * ((4 * cMax / ρMin) * eps) = (4 * (p : Rat) * cMax / ρMin) * eps := by
    rw [Rat.div_def, Rat.div_def]; ac_rfl
  unfold BwenProblem.dualGap at hdec
  rw [hres0, Rat.mul_zero, Rat.zero_add] at hdec
  rw [hdec, ← halg]; exact hsum

/-- `M_β`-Lipschitz continuity of the 1D Fenchel conjugate `B.conjCoord j` on finite boxes. -/
public theorem bwen_conjCoord_lipschitz {m p : Nat} (B : BwenProblem m p)
    {M_β : Rat} (hMβ : 0 ≤ M_β)
    (hbox : ∀ j, (B.lo j).abs ≤ M_β ∧ (B.hi j).abs ≤ M_β)
    (j : Fin p) (hρ : 0 < B.rho j) (v1 v2 : Rat) :
    B.conjCoord j v1 - B.conjCoord j v2 ≤ M_β * (v1 - v2).abs := by
  have _ := hMβ
  let z1 := ratClamp (B.lo j) (B.hi j) (ratSoftAsym (B.lamPos j) (B.lamNeg j) v1 / B.rho j)
  have hz1 : B.lo j ≤ z1 ∧ z1 ≤ B.hi j := ratClamp_mem (B.hbox j)
  have hc1 : B.conjCoord j v1 = v1 * z1 - B.penCoord j z1 := by
    unfold BwenProblem.conjCoord; simp [hρ, z1]
  have hf2 := B.penCoord_fenchel_ineq j v2 hz1
  have hz1Abs : z1.abs ≤ M_β := by
    have ⟨hlo, hhi⟩ := hbox j
    rw [rat_abs_le_iff] at hlo hhi ⊢
    exact ⟨r_tr hlo.1 hz1.1, r_tr hz1.2 hhi.2⟩
  have h1 := rat_le_abs ((v1 - v2) * z1)
  rw [rat_abs_mul] at h1
  have h2 := r_ml hz1Abs (rat_abs_nonneg (v1 - v2))
  have hsub : B.conjCoord j v1 - B.conjCoord j v2 ≤ (v1 - v2) * z1 := by
    have h3 : v2 * z1 - B.penCoord j z1 ≤ B.conjCoord j v2 :=
      r_sub_le_iff.mpr (by rw [Rat.add_comm]; exact hf2)
    have h4 := r_sub_le (r_le_of_eq hc1) h3
    have heq : (v1 * z1 - B.penCoord j z1) - (v2 * z1 - B.penCoord j z1) = (v1 - v2) * z1 := by
      rw [r_sub_mul]
      simp only [Rat.sub_eq_add_neg, Rat.neg_add, Rat.neg_neg]
      rw [show v1 * z1 + -B.penCoord j z1 + (-(v2 * z1) + B.penCoord j z1) =
        v1 * z1 + -(v2 * z1) + (-B.penCoord j z1 + B.penCoord j z1) by ac_rfl,
        Rat.neg_add_cancel, Rat.add_zero]
    rwa [heq] at h4
  rw [Rat.mul_comm M_β]
  exact r_tr hsub (r_tr h1 h2)

/-- **Dual Objective Lipschitz Continuity in `θ` (`<= std3`):**
For `‖θ - B.res β‖_∞ ≤ δr ≤ M_rHat - M_r`,
`B.dualObj (B.res β) - B.dualObj θ ≤ 2 * n * M_rHat * δr`. -/
public theorem bwen_dualObj_sub_le_of_res_err {m p : Nat} {B : BwenProblem m p}
    (R : BwenBoxRegime B) (hρPos : 0 < R.ρMin) {β : RVec p} (hβ : B.BoxFeas β)
    {θ : RVec m} {δr MrHat : Rat} (hδrNN : 0 ≤ δr)
    (hMrHat : R.M_r + δr ≤ MrHat)
    (hθErr : ∀ i : Fin m, (θ i - B.res β i).abs ≤ δr) :
    B.dualObj (B.res β) - B.dualObj θ ≤ 2 * (m : Rat) * MrHat * δr := by
  have hResBd : ∀ i : Fin m, (B.res β i).abs ≤ R.M_r := fun i => by
    unfold BwenProblem.res vecSub BwenProblem.matVec
    have htri := rat_abs_add_le (B.y i) (-(finSum fun j => B.X i j * β j))
    rw [← Rat.sub_eq_add_neg, rat_abs_neg] at htri
    have hl1 := finSum_abs_le_l1 (fun j => B.X i j * β j)
    unfold l1Norm at hl1
    have hsum : finSum (fun j => (B.X i j * β j).abs) ≤ (p : Rat) * (R.M_X * R.M_β) := by
      rw [← finSum_const (n := p)]
      refine finSum_le fun j => ?_
      rw [rat_abs_mul]
      exact rat_mul_le_mul (rat_abs_nonneg _) (rat_abs_nonneg _) (R.hX i j) (R.boxFeas_abs_le hβ j)
    unfold BwenBoxRegime.M_r
    rw [Rat.mul_assoc (p : Rat) R.M_X R.M_β]
    exact r_tr htri (r_add_le (R.hy i) (r_tr hl1 hsum))
  have hyt : dot B.y (B.res β) - dot B.y θ ≤ (m : Rat) * R.M_y * δr := by
    unfold dot; rw [← finSum_sub, Rat.mul_assoc (m : Rat) R.M_y δr, ← finSum_const (n := m)]
    refine finSum_le fun i => ?_
    rw [← r_mul_sub]
    have h1 := rat_le_abs (B.y i * (B.res β i - θ i))
    rw [rat_abs_mul, show (B.res β i - θ i).abs = (θ i - B.res β i).abs by
      rw [← rat_abs_neg, r_neg_sub]] at h1
    exact r_tr h1 (rat_mul_le_mul (rat_abs_nonneg _) (rat_abs_nonneg _) (R.hy i) (hθErr i))
  have htt : (1 / 2) * normSq θ - (1 / 2) * normSq (B.res β) ≤ (m : Rat) * MrHat * δr := by
    rw [← r_mul_sub]
    unfold normSq; rw [← finSum_sub]
    have hsum : finSum (fun i => ratSq (θ i) - ratSq (B.res β i)) ≤
        (m : Rat) * (2 * MrHat * δr) := by
      rw [← finSum_const (n := m)]
      refine finSum_le fun i => ?_
      rw [r_sq_sub_sq]
      have h1 := rat_le_abs ((θ i - B.res β i) * (θ i + B.res β i))
      rw [rat_abs_mul] at h1
      have hθAbs : (θ i).abs ≤ MrHat := by
        have htri := rat_abs_add_le (θ i - B.res β i) (B.res β i)
        rw [r_sub_add_cancel] at htri
        exact r_tr htri (r_tr (by rw [Rat.add_comm]; exact r_add_le (hResBd i) (hθErr i)) hMrHat)
      have haddAbs : (θ i + B.res β i).abs ≤ 2 * MrHat := by
        have htri := rat_abs_add_le (θ i) (B.res β i)
        have hresLe : (B.res β i).abs ≤ MrHat :=
          r_tr (hResBd i) (r_tr (r_le_add_r hδrNN) hMrHat)
        rw [r_two_mul]
        exact r_tr htri (r_add_le hθAbs hresLe)
      have h2 := rat_mul_le_mul (rat_abs_nonneg _) (rat_abs_nonneg _) (hθErr i) haddAbs
      rw [show δr * (2 * MrHat) = 2 * MrHat * δr by ac_rfl] at h2
      exact r_tr h1 h2
    have hhalf := r_ml hsum r_half_nn
    have hrhs : (1 / 2) * ((m : Rat) * (2 * MrHat * δr)) = (m : Rat) * MrHat * δr := by
      rw [show (1 / 2) * ((m : Rat) * (2 * MrHat * δr)) =
        ((1 / 2) * 2) * ((m : Rat) * MrHat * δr) by ac_rfl, r_half_mul_two, Rat.one_mul]
    rwa [hrhs] at hhalf
  have hconj : finSum (fun j => B.conjCoord j (B.xtVec θ j)) -
      finSum (fun j => B.conjCoord j (B.xtVec (B.res β) j)) ≤
      (p : Rat) * ((m : Rat) * R.M_X * R.M_β * δr) := by
    rw [← finSum_sub, ← finSum_const (n := p)]
    refine finSum_le fun j => ?_
    have hρj : 0 < B.rho j := r_lt_le hρPos (R.hrhoLo j)
    have hlip := bwen_conjCoord_lipschitz B R.hMβ R.hbox j hρj (B.xtVec θ j) (B.xtVec (B.res β) j)
    have hxt : (B.xtVec θ j - B.xtVec (B.res β) j).abs ≤ (m : Rat) * R.M_X * δr := by
      unfold BwenProblem.xtVec dot BwenProblem.col; rw [← finSum_sub]
      have hc : finSum (fun i => B.X i j * θ i - B.X i j * B.res β i) =
          finSum (fun i => B.X i j * (θ i - B.res β i)) :=
        finSum_congr fun i => (r_mul_sub _ _ _).symm
      rw [hc]
      refine r_tr (finSum_abs_le_l1 _) ?_
      rw [Rat.mul_assoc (m : Rat) R.M_X δr, ← finSum_const (n := m)]
      refine finSum_le fun i => ?_
      rw [rat_abs_mul]
      exact rat_mul_le_mul (rat_abs_nonneg _) (rat_abs_nonneg _) (R.hX i j) (hθErr i)
    have hm := r_ml hxt R.hMβ
    rw [show R.M_β * ((m : Rat) * R.M_X * δr) = (m : Rat) * R.M_X * R.M_β * δr by ac_rfl] at hm
    exact r_tr hlip hm
  have hMrLe : R.M_y + (p : Rat) * R.M_X * R.M_β ≤ MrHat := by
    unfold BwenBoxRegime.M_r at hMrHat
    exact r_tr (r_le_add_r hδrNN) hMrHat
  have hmδ : 0 ≤ (m : Rat) * δr := r_mn r_nn hδrNN
  have hcomb := r_mr hMrLe hmδ
  have hdualEq : B.dualObj (B.res β) - B.dualObj θ =
      (dot B.y (B.res β) - dot B.y θ) +
        ((1 / 2) * normSq θ - (1 / 2) * normSq (B.res β)) +
        (finSum (fun j => B.conjCoord j (B.xtVec θ j)) -
          finSum (fun j => B.conjCoord j (B.xtVec (B.res β) j))) := by
    unfold BwenProblem.dualObj
    simp only [Rat.sub_eq_add_neg, Rat.neg_add, Rat.neg_neg]; ac_rfl
  rw [hdualEq]
  have hsum := r_add_le (r_add_le hyt htt) hconj
  have hlhsEq : (m : Rat) * R.M_y * δr + (m : Rat) * MrHat * δr +
      (p : Rat) * ((m : Rat) * R.M_X * R.M_β * δr) =
      (R.M_y + (p : Rat) * R.M_X * R.M_β) * ((m : Rat) * δr) + (m : Rat) * MrHat * δr := by
    rw [Rat.add_mul]; ac_rfl
  have hrhsEq : MrHat * ((m : Rat) * δr) + (m : Rat) * MrHat * δr = 2 * (m : Rat) * MrHat * δr := by
    rw [show MrHat * ((m : Rat) * δr) = (m : Rat) * MrHat * δr by ac_rfl, ← r_two_mul]; ac_rfl
  exact r_tr hsum (by rw [hlhsEq, ← hrhsEq]; exact r_ar hcomb)

/-! ## 3. Zero-MXCSR `f64NextUp` / `f64NextDn` Exact Tightness Bounds -/

private theorem f64Exp_mant_of_toNat {b : BitVec 64} :
    (b &&& 0x7FFFFFFFFFFFFFFF#64).toNat = f64Exp b * 2 ^ 52 + f64Mant b := by
  unfold f64Exp f64Mant
  have h1 : (b &&& 0x7FFFFFFFFFFFFFFF#64).toNat = b.toNat % 2 ^ 63 := by
    have hm : (0x7FFFFFFFFFFFFFFF#64 : BitVec 64).toNat = 2 ^ 63 - 1 := by decide
    rw [BitVec.toNat_and, hm, Nat.and_two_pow_sub_one_eq_mod]
  have h2 : (b &&& 0x000FFFFFFFFFFFFF#64).toNat = b.toNat % 2 ^ 52 := by
    have hm : (0x000FFFFFFFFFFFFF#64 : BitVec 64).toNat = 2 ^ 52 - 1 := by decide
    rw [BitVec.toNat_and, hm, Nat.and_two_pow_sub_one_eq_mod]
  have h3 : ((b >>> 52) &&& 0x7FF#64).toNat = (b.toNat / 2 ^ 52) % 2 ^ 11 := by
    have hm : (0x7FF#64 : BitVec 64).toNat = 2 ^ 11 - 1 := by decide
    rw [BitVec.toNat_and, BitVec.toNat_ushiftRight, hm, Nat.and_two_pow_sub_one_eq_mod,
      Nat.shiftRight_eq_div_pow]
  rw [h1, h2, h3]
  have hpow : 2 ^ 63 = 2 ^ 52 * 2 ^ 11 := by decide
  have hdiv : (b.toNat % 2 ^ 63) / 2 ^ 52 = (b.toNat / 2 ^ 52) % 2 ^ 11 := by
    rw [hpow, Nat.mod_mul_right_div_self]
  have hmod : (b.toNat % 2 ^ 63) % 2 ^ 52 = b.toNat % 2 ^ 52 := by
    rw [hpow, Nat.mod_mul_right_mod]
  have hdm := Nat.div_add_mod (b.toNat % 2 ^ 63) (2 ^ 52)
  rw [← hdm, hdiv, hmod, Nat.mul_comm]

private theorem f64Sign_iff_ge_2_63 (b : BitVec 64) : f64Sign b = true ↔ 2 ^ 63 ≤ b.toNat := by
  unfold f64Sign
  rw [BitVec.getLsbD, Nat.testBit, Nat.shiftRight_eq_div_pow]
  have hlt64 : b.toNat < 2 ^ 64 := b.isLt
  have hdivLt2 : b.toNat / 2 ^ 63 < 2 :=
    Nat.div_lt_of_lt_mul (by rw [show 2 ^ 63 * 2 = 2 ^ 64 by decide]; exact hlt64)
  by_cases hge : 2 ^ 63 ≤ b.toNat
  · have hdivGe1 : 1 ≤ b.toNat / 2 ^ 63 :=
      (Nat.le_div_iff_mul_le (by decide : 0 < 2 ^ 63)).mpr (by rw [Nat.one_mul]; exact hge)
    have hdiv1 : b.toNat / 2 ^ 63 = 1 := Nat.le_antisymm (Nat.le_of_lt_succ hdivLt2) hdivGe1
    simp [hdiv1, hge]
  · have hdiv0 : b.toNat / 2 ^ 63 = 0 := Nat.div_eq_of_lt (Nat.lt_of_not_le hge)
    simp [hdiv0, hge]

private theorem f64Mant_lt_2_52 (b : BitVec 64) : f64Mant b < 2 ^ 52 := by
  unfold f64Mant
  have hm : (0x000FFFFFFFFFFFFF#64 : BitVec 64).toNat = 2 ^ 52 - 1 := by decide
  rw [BitVec.toNat_and, hm, Nat.and_two_pow_sub_one_eq_mod]
  exact Nat.mod_lt _ (by decide)

private theorem f64MagRat_succ_sub_le {a b : BitVec 64}
    (hstep : (b &&& 0x7FFFFFFFFFFFFFFF#64).toNat = (a &&& 0x7FFFFFFFFFFFFFFF#64).toNat + 1) :
    f64MagRat b - f64MagRat a ≤ f64UlpRat a ∧ f64MagRat b - f64MagRat a ≤ f64UlpRat b := by
  have haM := f64Mant_lt_2_52 a
  have hbM := f64Mant_lt_2_52 b
  rw [f64Exp_mant_of_toNat, f64Exp_mant_of_toNat] at hstep
  have hsub1 : ∀ x p : Rat, (x + 1) * p - x * p = p := fun x p => by
    rw [Rat.add_mul, Rat.one_mul, Rat.sub_eq_add_neg,
      show x * p + p + -(x * p) = (x * p + -(x * p)) + p by ac_rfl,
      Rat.add_neg_cancel, Rat.zero_add]
  by_cases hcarry : f64Mant a + 1 < 2 ^ 52
  · rw [Nat.add_assoc] at hstep
    have ⟨hexp, hmant⟩ := nat_divMod_unique hbM hcarry hstep
    unfold f64MagRat f64UlpRat
    rw [hexp, hmant]
    by_cases h0 : (f64Exp a == 0) = true
    · simp only [h0, ↓reduceIte, Rat.natCast_add]
      have h1 : ((1 : Nat) : Rat) = 1 := rfl
      rw [h1, hsub1]; exact ⟨Rat.le_refl, Rat.le_refl⟩
    · simp only [h0, Bool.false_eq_true, ↓reduceIte, ← Nat.add_assoc, Rat.natCast_add]
      have h1 : ((1 : Nat) : Rat) = 1 := rfl
      rw [h1, hsub1]; exact ⟨Rat.le_refl, Rat.le_refl⟩
  · have hma1 : f64Mant a + 1 = 2 ^ 52 := Nat.le_antisymm haM (Nat.le_of_not_lt hcarry)
    have hma : f64Mant a = 2 ^ 52 - 1 := Nat.eq_sub_of_add_eq hma1
    have hstep' : f64Exp b * 2 ^ 52 + f64Mant b = (f64Exp a + 1) * 2 ^ 52 + 0 := by
      rw [hstep, Nat.add_assoc, hma1, Nat.add_zero, Nat.succ_mul]
    have ⟨hexp, hmb⟩ := nat_divMod_unique hbM (by decide : 0 < 2 ^ 52) hstep'
    unfold f64MagRat f64UlpRat
    rw [hexp, hma, hmb]
    have hne : ((f64Exp a + 1) == 0) = false := by simp
    simp only [hne, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
    by_cases h0 : (f64Exp a == 0) = true
    · have ha0 : f64Exp a = 0 := beq_iff_eq.mp h0
      simp only [ha0, beq_self_eq_true, ↓reduceIte]
      have he1 : (((0 + 1 : Nat) : Int) - 1075) = -1074 := by decide
      rw [he1]
      have hcast : ((2 ^ 52 - 1 : Nat) : Rat) + 1 = ((2 ^ 52 : Nat) : Rat) :=
        (Rat.natCast_add (2 ^ 52 - 1) 1).symm.trans
          (congrArg (fun k : Nat => (k : Rat)) (by decide : (2 ^ 52 - 1) + 1 = 2 ^ 52))
      rw [← hcast, hsub1]; exact ⟨Rat.le_refl, Rat.le_refl⟩
    · simp only [h0, Bool.false_eq_true, ↓reduceIte]
      have he2 : (((f64Exp a + 1 : Nat) : Int) - 1075) = ((f64Exp a : Int) - 1075) + 1 := by
        rw [Int.natCast_add, Int.ofNat_one, Int.sub_eq_add_neg, Int.sub_eq_add_neg,
          Int.add_right_comm]
      rw [he2, pow2Z_add_one]
      have hcast : ((2 ^ 52 + (2 ^ 52 - 1) : Nat) : Rat) + 1 = 2 * ((2 ^ 52 : Nat) : Rat) :=
        (Rat.natCast_add (2 ^ 52 + (2 ^ 52 - 1)) 1).symm.trans
          ((congrArg (fun k : Nat => (k : Rat))
              (by decide : (2 ^ 52 + (2 ^ 52 - 1)) + 1 = 2 * 2 ^ 52)).trans
            (Rat.natCast_mul 2 (2 ^ 52)))
      have hpos := pow2Z_pos ((f64Exp a : Int) - 1075)
      have hdiff : ((2 ^ 52 : Nat) : Rat) * (2 * pow2Z ((f64Exp a : Int) - 1075)) -
          ((2 ^ 52 + (2 ^ 52 - 1) : Nat) : Rat) * pow2Z ((f64Exp a : Int) - 1075) =
          pow2Z ((f64Exp a : Int) - 1075) := by
        rw [show ((2 ^ 52 : Nat) : Rat) * (2 * pow2Z ((f64Exp a : Int) - 1075)) =
          (2 * ((2 ^ 52 : Nat) : Rat)) * pow2Z ((f64Exp a : Int) - 1075) by ac_rfl,
          ← hcast, hsub1]
      rw [hdiff]
      exact ⟨Rat.le_refl, by rw [r_two_mul]; exact r_le_add_r (Rat.le_of_lt hpos)⟩

/-- Exact 1-ULP step upper bound for `f64NextUp` (`<= std3`):
for EVERY finite `b` with finite `f64NextUp b`,
`f64ValRat (f64NextUp b) - f64ValRat b ≤ f64UlpRat b`. -/
public theorem f64ValRat_nextUp_sub_le {b : BitVec 64}
    (hbFin : f64IsFinite b = true) (hupFin : f64IsFinite (f64NextUp b) = true) :
    f64ValRat (f64NextUp b) - f64ValRat b ≤ f64UlpRat b := by
  have hfinAbsLt : f64Exp b * 2 ^ 52 + f64Mant b < 2047 * 2 ^ 52 := by
    have hexp : f64Exp b < 2047 := (f64IsFinite_iff_exp_lt b).mp hbFin
    have hmant := f64Mant_lt_2_52 b
    have h1 : f64Exp b * 2 ^ 52 + f64Mant b < (f64Exp b + 1) * 2 ^ 52 := by
      rw [Nat.succ_mul]; exact Nat.add_lt_add_left hmant _
    exact Nat.lt_of_lt_of_le h1 (Nat.mul_le_mul_right (2 ^ 52) hexp)
  have hnotNan : ¬(0x7FF0000000000000#64 < (b &&& 0x7FFFFFFFFFFFFFFF#64)) := by
    intro hlt
    have hv : 0x7FF0000000000000 < (b &&& 0x7FFFFFFFFFFFFFFF#64).toNat := hlt
    rw [f64Exp_mant_of_toNat, show 0x7FF0000000000000 = 2047 * 2 ^ 52 by decide] at hv
    exact Nat.lt_asymm hv hfinAbsLt
  have hnotInf : (b == 0x7FF0000000000000#64) = false := by
    simp only [beq_eq_false_iff_ne]; intro heq; subst heq; simp [f64IsFinite] at hbFin
  have hm1 : (0x7FFFFFFFFFFFFFFF#64 : BitVec 64).toNat = 2 ^ 63 - 1 := by decide
  have habsMod : ∀ x : BitVec 64, (x &&& 0x7FFFFFFFFFFFFFFF#64).toNat = x.toNat % 2 ^ 63 := by
    intro x; rw [BitVec.toNat_and, hm1, Nat.and_two_pow_sub_one_eq_mod]
  unfold f64NextUp at hupFin ⊢
  simp only [hnotNan, hnotInf, Bool.false_eq_true, ↓reduceIte] at hupFin ⊢
  by_cases hz : (b &&& 0x7FFFFFFFFFFFFFFF#64) == 0#64
  · simp only [hz, ↓reduceIte]
    have habs0 : (b &&& 0x7FFFFFFFFFFFFFFF#64).toNat = 0 := by rw [eq_of_beq hz]; rfl
    rw [f64Exp_mant_of_toNat] at habs0
    have ⟨heMul0, hm0⟩ := Nat.add_eq_zero_iff.mp habs0
    have he0 : f64Exp b = 0 := (Nat.mul_eq_zero.mp heMul0).resolve_right (by decide)
    have hvb : f64ValRat b = 0 := by
      unfold f64ValRat f64MagRat; rw [he0, hm0]; simp
    have hu : f64UlpRat b = pow2Z (-1074) := by unfold f64UlpRat; rw [he0]; simp
    have h1 : f64ValRat 1#64 = pow2Z (-1074) := by
      unfold f64ValRat f64Sign f64MagRat f64Exp f64Mant; simp
    rw [hvb, hu, h1, r_sub_zero]; exact Rat.le_refl
  · simp only [hz, Bool.false_eq_true, ↓reduceIte] at hupFin ⊢
    have habsPos : 0 < (b &&& 0x7FFFFFFFFFFFFFFF#64).toNat := by
      by_cases h0 : (b &&& 0x7FFFFFFFFFFFFFFF#64) = 0#64
      · exact absurd (beq_iff_eq.mpr h0) hz
      · exact Nat.pos_of_ne_zero fun ht => h0 (BitVec.eq_of_toNat_eq ht)
    by_cases hs : f64Sign b = true
    · simp only [hs, ↓reduceIte]
      have hbge : 2 ^ 63 ≤ b.toNat := (f64Sign_iff_ge_2_63 b).mp hs
      have hlt64 : b.toNat < 2 ^ 64 := b.isLt
      let r := b.toNat - 2 ^ 63
      have hbEq : b.toNat = 2 ^ 63 + r := (Nat.add_sub_of_le hbge).symm
      have hsum64 : 2 ^ 63 + r < 2 ^ 63 + 2 ^ 63 := by
        rw [← hbEq, show 2 ^ 63 + 2 ^ 63 = 2 ^ 64 by rw [← Nat.mul_two, ← Nat.pow_succ]]
        exact hlt64
      have hrLt : r < 2 ^ 63 := Nat.lt_of_add_lt_add_left hsum64
      have hbModEq : b.toNat % 2 ^ 63 = r := by
        rw [hbEq, Nat.add_mod_left, Nat.mod_eq_of_lt hrLt]
      have hrPos : 0 < r := by rw [habsMod b, hbModEq] at habsPos; exact habsPos
      have hb1Eq : b.toNat - 1 = 2 ^ 63 + (r - 1) := by rw [hbEq, Nat.add_sub_assoc hrPos]
      have hpred : (b - 1#64).toNat = b.toNat - 1 := by
        rw [BitVec.toNat_sub]
        have hbPos : 1 ≤ b.toNat := Nat.le_trans (by decide : 1 ≤ 2 ^ 63) hbge
        have h1lt : b.toNat - 1 < 2 ^ 64 := Nat.lt_of_le_of_lt (Nat.sub_le _ _) hlt64
        have hsum : 2 ^ 64 - (1#64 : BitVec 64).toNat + b.toNat = 2 ^ 64 + (b.toNat - 1) := by
          have hbSplit : (2 ^ 64 - 1) + b.toNat = (2 ^ 64 - 1) + (1 + (b.toNat - 1)) :=
            congrArg ((2 ^ 64 - 1) + ·) (by rw [Nat.add_comm, Nat.sub_add_cancel hbPos])
          change (2 ^ 64 - 1) + b.toNat = 2 ^ 64 + (b.toNat - 1)
          rw [hbSplit, ← Nat.add_assoc, Nat.sub_add_cancel (by decide : 1 ≤ 2 ^ 64)]
        rw [hsum, Nat.add_mod_left, Nat.mod_eq_of_lt h1lt]
      have hs' : f64Sign (b - 1#64) = true := by
        rw [f64Sign_iff_ge_2_63, hpred, hb1Eq]; exact Nat.le_add_right _ _
      have hstep : (b &&& 0x7FFFFFFFFFFFFFFF#64).toNat =
          ((b - 1#64) &&& 0x7FFFFFFFFFFFFFFF#64).toNat + 1 := by
        rw [habsMod b, habsMod (b - 1#64), hpred, hbModEq, hb1Eq, Nat.add_mod_left,
          Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.sub_le _ _) hrLt), Nat.sub_add_cancel hrPos]
      have hdiff := (f64MagRat_succ_sub_le hstep).2
      unfold f64ValRat; simp only [hs, hs', ↓reduceIte]; rwa [r_neg_sub_neg]
    · have hsf : f64Sign b = false := Bool.eq_false_iff.mpr hs
      simp only [hsf, Bool.false_eq_true, ↓reduceIte] at hupFin ⊢
      have hblt : b.toNat < 2 ^ 63 := by
        by_cases hge : 2 ^ 63 ≤ b.toNat
        · exact absurd ((f64Sign_iff_ge_2_63 b).mpr hge) hs
        · exact Nat.lt_of_not_le hge
      have hsucc : (b + 1#64).toNat = b.toNat + 1 := by
        rw [BitVec.toNat_add]
        have hlt : b.toNat + (1#64 : BitVec 64).toNat < 2 ^ 64 :=
          Nat.lt_trans (Nat.succ_lt_succ hblt) (by decide)
        exact Nat.mod_eq_of_lt hlt
      have hs' : f64Sign (b + 1#64) = false := by
        by_cases hst : f64Sign (b + 1#64) = true
        · exfalso
          have hge := (f64Sign_iff_ge_2_63 (b + 1#64)).mp hst
          have hmEq := f64Exp_mant_of_toNat (b := b)
          rw [habsMod b, Nat.mod_eq_of_lt hblt] at hmEq
          have hlt63 : b.toNat + 1 < 2 ^ 63 :=
            Nat.lt_of_le_of_lt (hmEq ▸ hfinAbsLt) (by decide : 2047 * 2 ^ 52 < 2 ^ 63)
          exact Nat.not_lt_of_ge (hsucc ▸ hge) hlt63
        · exact Bool.eq_false_iff.mpr hst
      have hblt' : (b + 1#64).toNat < 2 ^ 63 := by
        by_cases hge : 2 ^ 63 ≤ (b + 1#64).toNat
        · exact absurd ((f64Sign_iff_ge_2_63 _).mpr hge) (by simp [hs'])
        · exact Nat.lt_of_not_le hge
      have hstep : ((b + 1#64) &&& 0x7FFFFFFFFFFFFFFF#64).toNat =
          (b &&& 0x7FFFFFFFFFFFFFFF#64).toNat + 1 := by
        rw [habsMod (b + 1#64), habsMod b, Nat.mod_eq_of_lt hblt', Nat.mod_eq_of_lt hblt, hsucc]
      have hdiff := (f64MagRat_succ_sub_le hstep).1
      unfold f64ValRat; simp only [hsf, hs', Bool.false_eq_true, ↓reduceIte]; exact hdiff

public theorem f64ValRat_nextUp_le_mixed {b : BitVec 64}
    (hbFin : f64IsFinite b = true) (hupFin : f64IsFinite (f64NextUp b) = true) :
    f64ValRat (f64NextUp b) - f64ValRat b ≤ 2 * u64 * (f64ValRat b).abs + 2 * eta64 := by
  have h1 := f64ValRat_nextUp_sub_le hbFin hupFin
  have h2 := r_mr (half_ulp_le_mixed b) (by decide : (0 : Rat) ≤ 2)
  rw [r_div_two_mul_two, Rat.add_mul,
    show u64 * (f64ValRat b).abs * 2 = 2 * u64 * (f64ValRat b).abs by ac_rfl,
    Rat.mul_comm eta64 2] at h2
  exact r_tr h1 h2

public theorem f64ValRat_sub_nextDn_le_mixed {b : BitVec 64}
    (hbFin : f64IsFinite b = true) (hdnFin : f64IsFinite (f64NextDn b) = true) :
    f64ValRat b - f64ValRat (f64NextDn b) ≤ 2 * u64 * (f64ValRat b).abs + 2 * eta64 := by
  let nb := b ^^^ 0x8000000000000000#64
  have hnbFin : f64IsFinite nb = true := by dsimp only [nb]; rwa [f64IsFinite_fneg]
  have hupFin : f64IsFinite (f64NextUp nb) = true := by
    unfold f64NextDn at hdnFin; dsimp only [nb]; rwa [f64IsFinite_fneg] at hdnFin
  have h := f64ValRat_nextUp_le_mixed hnbFin hupFin
  unfold f64NextDn; dsimp only [nb] at h ⊢
  rw [f64ValRat_neg, rat_abs_neg, Rat.sub_eq_add_neg, Rat.neg_neg] at h
  rw [f64ValRat_neg, Rat.sub_eq_add_neg, Rat.neg_neg]
  rwa [Rat.add_comm] at h

private theorem nextStep_mixed_of_rn {x z : Rat}
    (hrn : MixedRnErr u64 eta64 x z) :
    2 * u64 * z.abs + 2 * eta64 + (u64 * x.abs + eta64) ≤ 4 * u64 * x.abs + 4 * eta64 := by
  unfold MixedRnErr at hrn
  have hzAbs : z.abs ≤ (1 + u64) * x.abs + eta64 := by
    have htri := rat_abs_add_le (z - x) x
    rw [r_sub_add_cancel] at htri
    have hadd := r_add_le hrn (Rat.le_refl (a := x.abs))
    rw [show u64 * x.abs + eta64 + x.abs = (1 + u64) * x.abs + eta64 by
      rw [Rat.add_mul, Rat.one_mul]; ac_rfl] at hadd
    exact r_tr htri hadd
  have huHalf : u64 ≤ 1 / 2 := by
    unfold u64; rw [← pow2Z_neg_one]; exact pow2Z_le_of_le (by decide)
  have h2uNN : 0 ≤ 2 * u64 := r_mn (by decide) (Rat.le_of_lt u64_pos)
  have h1 := r_ml hzAbs h2uNN
  rw [Rat.mul_add, ← Rat.mul_assoc] at h1
  have h2uLe1 : 2 * u64 ≤ 1 := by
    have h := r_ml huHalf (by decide : (0 : Rat) ≤ 2)
    rwa [Rat.mul_comm 2 (1 / 2), r_half_mul_two] at h
  have h2uProd : 2 * u64 * (1 + u64) ≤ 3 * u64 := by
    rw [Rat.mul_add, Rat.mul_one]
    have h := r_mr h2uLe1 (Rat.le_of_lt u64_pos)
    rw [Rat.one_mul] at h
    have h3 : 2 * u64 + u64 = 3 * u64 := by
      rw [show (3 : Rat) = 2 + 1 from Rat.natCast_add 2 1, Rat.add_mul, Rat.one_mul]
    rw [← h3]
    exact r_al h
  have h2 := r_mr h2uProd (rat_abs_nonneg x)
  have h3 := r_mr h2uLe1 (Rat.le_of_lt eta64_pos)
  rw [Rat.one_mul] at h3
  have hcomb := r_tr h1 (r_add_le h2 h3)
  have htot := r_add_le (r_ar (c := 2 * eta64) hcomb) (Rat.le_refl (a := u64 * x.abs + eta64))
  have hrhs : 3 * u64 * x.abs + eta64 + 2 * eta64 + (u64 * x.abs + eta64) =
      4 * u64 * x.abs + 4 * eta64 := by
    have h4u : 3 * u64 * x.abs + u64 * x.abs = 4 * u64 * x.abs := by
      rw [show (4 : Rat) = 3 + 1 from Rat.natCast_add 3 1,
        Rat.add_mul, Rat.one_mul, Rat.add_mul]
    have h4e : eta64 + 2 * eta64 + eta64 = 4 * eta64 := by
      have h4eq : (4 : Rat) = 1 + 2 + 1 :=
        (Rat.natCast_add 3 1).trans (congrArg (· + 1) (Rat.natCast_add 1 2))
      rw [h4eq, Rat.add_mul, Rat.add_mul, Rat.one_mul]
    rw [← h4u, ← h4e]; ac_rfl
  rwa [hrhs] at htot

/-- Combining RN-even `MixedRnErr` with `f64NextUp` gives outward upper bound
`x + 4 u |x| + 4 η`. -/
public theorem nextUp_mixed_of_rn {x : Rat} {z : BitVec 64}
    (hzFin : f64IsFinite z = true) (hupFin : f64IsFinite (f64NextUp z) = true)
    (hrn : MixedRnErr u64 eta64 x (f64ValRat z)) :
    f64ValRat (f64NextUp z) ≤ x + 4 * u64 * x.abs + 4 * eta64 := by
  have hstep := f64ValRat_nextUp_le_mixed hzFin hupFin
  have hzx : f64ValRat z - x ≤ u64 * x.abs + eta64 := (rat_abs_le_iff.mp hrn).2
  have hsum := r_tr (r_add_le hstep hzx) (nextStep_mixed_of_rn hrn)
  have hlhs : f64ValRat (f64NextUp z) - f64ValRat z + (f64ValRat z - x) =
      f64ValRat (f64NextUp z) - x := by
    simp only [Rat.sub_eq_add_neg]
    rw [show f64ValRat (f64NextUp z) + -f64ValRat z + (f64ValRat z + -x) =
      f64ValRat (f64NextUp z) + (-f64ValRat z + f64ValRat z) + -x by ac_rfl,
      Rat.neg_add_cancel, Rat.add_zero]
  rw [hlhs] at hsum
  have hres := r_sub_le_iff.mp hsum
  rwa [show 4 * u64 * x.abs + 4 * eta64 + x = x + 4 * u64 * x.abs + 4 * eta64 by ac_rfl] at hres

/-- Combining RN-even `MixedRnErr` with `f64NextDn` gives outward lower bound
`x - (4 u |x| + 4 η)`. -/
public theorem nextDn_mixed_of_rn {x : Rat} {z : BitVec 64}
    (hzFin : f64IsFinite z = true) (hdnFin : f64IsFinite (f64NextDn z) = true)
    (hrn : MixedRnErr u64 eta64 x (f64ValRat z)) :
    x - (4 * u64 * x.abs + 4 * eta64) ≤ f64ValRat (f64NextDn z) := by
  have hstep := f64ValRat_sub_nextDn_le_mixed hzFin hdnFin
  have hxz : x - f64ValRat z ≤ u64 * x.abs + eta64 := by
    have h := Rat.neg_le_neg (rat_abs_le_iff.mp hrn).1
    rwa [Rat.neg_neg, r_neg_sub] at h
  have hsum := r_tr (r_add_le hstep hxz) (nextStep_mixed_of_rn hrn)
  have hlhs : f64ValRat z - f64ValRat (f64NextDn z) + (x - f64ValRat z) =
      x - f64ValRat (f64NextDn z) := by
    simp only [Rat.sub_eq_add_neg]
    rw [show f64ValRat z + -f64ValRat (f64NextDn z) + (x + -f64ValRat z) =
      x + (f64ValRat z + -f64ValRat z) + -f64ValRat (f64NextDn z) by ac_rfl,
      Rat.add_neg_cancel, Rat.add_zero]
  rw [hlhs] at hsum
  have hres := r_sub_le_iff.mp hsum
  exact r_sub_le_iff.mpr (by rwa [Rat.add_comm] at hres)

/-! ## 4. Leaf Regime Inheritance & Computable Leaf FP Floor / Iteration Bound -/

/-- A single `BwenBoxRegime` on the root problem `P.toBwenProblem` automatically induces an
identical-constant `BwenBoxRegime` on EVERY leaf subproblem `leafBwenProb P a`! -/
@[expose] public def leafRegimeOf {n p : Nat} (P : L0BwenProb n p)
    (R : BwenBoxRegime P.toBwenProblem) (a : Fin p → NodeState) :
    BwenBoxRegime (leafBwenProb P a) where
  M_X := R.M_X
  M_y := R.M_y
  M_β := R.M_β
  M_lam := R.M_lam
  M_ρ := R.M_ρ
  cMin := R.cMin
  ρMin := R.ρMin
  L := R.L
  hMX := R.hMX
  hMy := R.hMy
  hMβ := R.hMβ
  hMlam := R.hMlam
  hMρ := R.hMρ
  hcMinPos := R.hcMinPos
  hρMinNN := R.hρMinNN
  hX := R.hX
  hy := R.hy
  hbox := fun j => by
    dsimp only [leafBwenProb]
    by_cases h0 : a j = .fixed0
    · simp only [h0, ↓reduceIte]
      have h0a : (0 : Rat).abs = 0 := by decide
      rw [h0a]; exact ⟨R.hMβ, R.hMβ⟩
    · simp only [h0, ↓reduceIte]; exact R.hbox j
  hlamNN := R.hlamNN
  hlam := R.hlam
  hrhoHi := R.hrhoHi
  hrhoLo := R.hrhoLo
  hcurvLo := R.hcurvLo
  hLip := R.hLip
  hDims := R.hDims
  hNoOverflow := R.hNoOverflow

@[expose] public section

/-- Initial suboptimality upper bound `H0 = ½ n M_y²` valid for EVERY leaf subproblem (`β₀ = 0`). -/
def l0LeafH0 {n p : Nat} {B : BwenProblem n p} (R : BwenBoxRegime B) : Rat :=
  (1 / 2) * (n : Rat) * ratSq R.M_y

/-- Per-sweep initial residual refresh drift `δ_r0_leaf` for `bwen_l0_vsolv_refresh_res`. -/
def l0LeafDeltaR0 {n p : Nat} {B : BwenProblem n p} (R : BwenBoxRegime B) : Rat :=
  4 * (p : Rat) * u64 * R.M_r + 4 * (p : Rat) * eta64

/-- Per-coordinate residual drift bound after `j` scalar leaf CCD updates. -/
def l0LeafDriftBound {n p : Nat} {B : BwenProblem n p} (R : BwenBoxRegime B) (j : Nat) : Rat :=
  ratPow (1 + u64) j * (l0LeafDeltaR0 R + (j : Rat) * (8 * u64 * R.M_r + 2 * eta64))

/-- Uniform upper bound on `l0LeafDriftBound R j` across `j ≤ p`. -/
def l0LeafDeltaRMax {n p : Nat} {B : BwenProblem n p} (R : BwenBoxRegime B) : Rat :=
  24 * (p : Rat) * u64 * R.M_r + 12 * (p : Rat) * eta64

def l0LeafMrHat {n p : Nat} {B : BwenProblem n p} (R : BwenBoxRegime B) : Rat :=
  R.M_r + l0LeafDeltaRMax R

def l0LeafDeltaDot {n p : Nat} {B : BwenProblem n p} (R : BwenBoxRegime B) : Rat :=
  2 * (n : Rat) * (n : Rat) * u64 * R.M_X * l0LeafMrHat R + 2 * (n : Rat) * eta64

def l0LeafDeltaDrift {n p : Nat} {B : BwenProblem n p} (R : BwenBoxRegime B) : Rat :=
  (n : Rat) * R.M_X * l0LeafDeltaRMax R

def l0LeafDeltaC {n p : Nat} {B : BwenProblem n p} (R : BwenBoxRegime B) : Rat :=
  (1 + u64) * (l0LeafDeltaDot R + l0LeafDeltaDrift R + R.δ_diag) + u64 * R.M_g

def l0LeafEpsCoord {n p : Nat} {B : BwenProblem n p} (R : BwenBoxRegime B) : Rat :=
  ((2 + u64) * u64 * (R.M_g + l0LeafDeltaC R) + l0LeafDeltaC R) / (R.ρMin / 2) +
  (R.M_g * R.δ_a) / ((R.ρMin / 2) * R.ρMin) + eta64

def l0LeafDelta2 {n p : Nat} {B : BwenProblem n p} (R : BwenBoxRegime B) : Rat :=
  (p : Rat) * ratSq (l0LeafEpsCoord R)

def l0LeafEStep {n p : Nat} {B : BwenProblem n p} (R : BwenBoxRegime B) : Rat :=
  (R.c_max / 2) * ratSq (l0LeafEpsCoord R) + R.G_1 * l0LeafEpsCoord R

def l0LeafEPath {n p : Nat} {B : BwenProblem n p} (R : BwenBoxRegime B) : Rat :=
  (p : Rat) * ((4 / R.ρMin) * l0LeafEStep R + 2 * ratSq (l0LeafEpsCoord R))

def l0LeafEw {n p : Nat} {B : BwenProblem n p} (R : BwenBoxRegime B) : Rat :=
  ((p : Rat) * ((n : Rat) * (p : Rat) * ratSq R.M_X + R.M_ρ) / 2) * ratSq (l0LeafEpsCoord R) +
  (p : Rat) * R.G_1 * l0LeafEpsCoord R

def l0LeafECyc {n p : Nat} {B : BwenProblem n p} (R : BwenBoxRegime B) : Rat :=
  (l0LeafEw R + ((p : Rat) * ratSq R.L / R.ρMin) * (l0LeafEPath R + 4 * l0LeafDelta2 R)) /
    (1 + bwenCycleRatioC p R.ρMin R.L)

/-- Row interval-residual rounding error in `bwen_l0_vsolv_leaf_primal_upper`. -/
def l0LeafPrimalResErr {n p : Nat} {B : BwenProblem n p} (R : BwenBoxRegime B) : Rat :=
  (p : Rat) * (20 * u64 * R.M_r + 20 * eta64)

/-- Upper bound on one coordinate's exact penalty + `lam0` (`M_pen1`). -/
def l0LeafCoordPenMax {n p : Nat} {B : BwenProblem n p} (R : BwenBoxRegime B)
    (M_lam0 : Rat) : Rat :=
  R.M_lam * R.M_β + (1 / 2) * R.M_ρ * ratSq R.M_β + M_lam0

/-- Computable IEEE-754 outward-rounding excess of `bwen_l0_vsolv_leaf_primal_upper`:
`P_hi - unifiedL0Obj P lam0 β ≤ l0LeafPrimalFpErr R M_lam0`. -/
def l0LeafPrimalFpErr {n p : Nat} {B : BwenProblem n p} (R : BwenBoxRegime B)
    (M_lam0 : Rat) : Rat :=
  let Δr := l0LeafPrimalResErr R
  let r2Max := ratSq (R.M_r + Δr)
  let fitRowErr := 2 * R.M_r * Δr + ratSq Δr + 4 * u64 * r2Max + 4 * eta64
  let fitSumErr := (n : Rat) * fitRowErr + (n : Rat) * (8 * u64 * ((n : Rat) * r2Max) + 8 * eta64)
  let M_fit := (n : Rat) * r2Max + fitSumErr
  let halfFitErr := (1 / 2) * fitSumErr + 4 * u64 * ((1 / 2) * M_fit) + 4 * eta64
  let M_pen1 := l0LeafCoordPenMax R M_lam0
  let penCoordErr := 32 * u64 * M_pen1 + (32 + 4 * R.M_ρ) * eta64
  let penSumErr := (p : Rat) * (penCoordErr + 16 * u64 * ((p : Rat) * M_pen1) + 16 * eta64)
  let M_tot := (1 / 2) * M_fit + (p : Rat) * M_pen1 + halfFitErr + penSumErr
  halfFitErr + penSumErr + 4 * u64 * M_tot + 4 * eta64

/-- Per-coordinate interval-dot error `δ_v` for `[v_lo, v_hi]` in `leaf_dual_lower`. -/
def l0LeafDualDotErr {n p : Nat} {B : BwenProblem n p} (R : BwenBoxRegime B) : Rat :=
  (n : Rat) * (20 * u64 * ((n : Rat) * R.M_X * l0LeafMrHat R) + 20 * eta64)

/-- Per-coordinate `half_conj_hi` + `bar_c` rounding excess in `leaf_dual_lower`. -/
def l0LeafHalfConjErr {n p : Nat} {B : BwenProblem n p} (R : BwenBoxRegime B) : Rat :=
  let M_v := (n : Rat) * R.M_X * l0LeafMrHat R
  let δv := l0LeafDualDotErr R
  let δbar := δv + 4 * u64 * (M_v + δv + R.M_lam) + 4 * eta64
  let M_bar := M_v + δv + R.M_lam + δbar
  let M_rb := R.M_ρ * R.M_β
  let bdyErr := ratSq (4 * u64 * M_rb + 4 * eta64) / (2 * R.ρMin)
  let M_lin := M_bar * R.M_β + (1 / 2) * R.M_ρ * ratSq R.M_β
  let endErr := 32 * u64 * M_lin + (32 + 4 * R.M_ρ) * eta64
  let M_int := ratSq (M_rb + 4 * u64 * M_rb + 4 * eta64) / R.ρMin
  let intErr := 32 * u64 * M_int + (32 + 4 / R.ρMin) * eta64
  R.M_β * δbar + bdyErr + endErr + intErr

/-- Computable IEEE-754 outward-rounding excess of `bwen_l0_vsolv_leaf_dual_lower`:
`nodeDualObj P lam0 a θ - D_lo ≤ l0LeafDualFpErr R M_lam0`. -/
def l0LeafDualFpErr {n p : Nat} {B : BwenProblem n p} (R : BwenBoxRegime B)
    (M_lam0 : Rat) : Rat :=
  let M_rh := l0LeafMrHat R
  let M_yt := (n : Rat) * R.M_y * M_rh
  let ytErr := (n : Rat) * (20 * u64 * M_yt + 20 * eta64)
  let M_tt := (n : Rat) * ratSq M_rh
  let ttErr := (n : Rat) * (20 * u64 * M_tt + 20 * eta64)
  let halfTtErr := (1 / 2) * ttErr + 4 * u64 * ((1 / 2) * (M_tt + ttErr)) + 4 * eta64
  let M_df := M_yt + ytErr + (1 / 2) * (M_tt + ttErr) + halfTtErr
  let dualFitErr := ytErr + halfTtErr + 4 * u64 * M_df + 4 * eta64
  let M_l0s := (p : Rat) * M_lam0
  let lam0Err := (p : Rat) * (8 * u64 * M_l0s + 8 * eta64)
  let M_v := (n : Rat) * R.M_X * M_rh
  let M_cj1 := (M_v + l0LeafDualDotErr R + R.M_lam) * R.M_β +
    ratSq (R.M_ρ * R.M_β + 4 * u64 * R.M_ρ * R.M_β + 4 * eta64) / R.ρMin +
    l0LeafHalfConjErr R
  let conjErr := (p : Rat) * (l0LeafHalfConjErr R + 8 * u64 * ((p : Rat) * M_cj1) + 8 * eta64)
  let M_base := M_df + dualFitErr + M_l0s + lam0Err
  let baseErr := dualFitErr + lam0Err + 4 * u64 * M_base + 4 * eta64
  let M_D := M_base + baseErr + (p : Rat) * M_cj1 + conjErr
  baseErr + conjErr + 4 * u64 * M_D + 4 * eta64

/-- Dual-gap floor from finite-precision leaf CCD (`(4 p c_max / ρMin) * (E_cyc / (1 - q))`). -/
def l0LeafCcdDualFloor {n p : Nat} {B : BwenProblem n p} (R : BwenBoxRegime B) : Rat :=
  (4 * (p : Rat) * R.c_max / R.ρMin) * (l0LeafECyc R / (1 - bwenCycleFactorQ p R.ρMin R.L))

/-- Dual-gap perturbation from refreshed `θ` vs exact `B_a.res β`. -/
def l0LeafDualThetaErr {n p : Nat} {B : BwenProblem n p} (R : BwenBoxRegime B) : Rat :=
  2 * (n : Rat) * l0LeafMrHat R * l0LeafDeltaR0 R

/-- **Computable Leaf IEEE-754 Error Floor (`l0LeafFpFloor`):**
Any `tol > l0LeafFpFloor R M_lam0` strictly exceeds all finite-precision CCD, residual-refresh,
outward-primal, outward-dual, and gap-subtraction rounding floors! -/
def l0LeafFpFloor {n p : Nat} {B : BwenProblem n p} (R : BwenBoxRegime B)
    (M_lam0 : Rat) : Rat :=
  (1 + 4 * u64) *
    (l0LeafCcdDualFloor R + l0LeafDualThetaErr R +
      l0LeafPrimalFpErr R M_lam0 + l0LeafDualFpErr R M_lam0) +
  4 * eta64

/-- **Computable Leaf Iteration Bound (`l0LeafIterBound`):**
Running `K ≥ l0LeafIterBound R M_lam0 tol` sweeps of `bwen_l0_vsolv_leaf_ccd` at ANY leaf
drives the outward-rounded primal-dual gap `gap_hi ≤ tol`, guaranteeing EVERY leaf prunes! -/
def l0LeafIterBound {n p : Nat} {B : BwenProblem n p} (R : BwenBoxRegime B)
    (M_lam0 tol : Rat) : Nat :=
  let c := bwenCycleRatioC p R.ρMin R.L
  let fl := l0LeafFpFloor R M_lam0
  let scale := (1 + 4 * u64) * (4 * (p : Rat) * R.c_max / R.ρMin)
  let margin := (tol - fl) / scale
  if margin ≤ 0 || l0LeafH0 R ≤ margin then 0
  else max 1 (ratCeilNat (c * (l0LeafH0 R / margin)))

end

/-! ## 5. End-to-End Leaf Gap Closure Theorem (`l0_leaf_gap_closes`) -/

public theorem l0LeafH0_nonneg {n p : Nat} {B : BwenProblem n p} (R : BwenBoxRegime B) :
    0 ≤ l0LeafH0 R := by
  unfold l0LeafH0
  exact Rat.mul_nonneg
    (Rat.mul_nonneg (rat_div_nonneg (by decide) (by decide)) Rat.natCast_nonneg)
    (ratSq_nonneg R.M_y)

public theorem l0Leaf_init_subopt_le {n p : Nat} (P : L0BwenProb n p)
    (R : BwenBoxRegime P.toBwenProblem) (a : Fin p → NodeState)
    {γ : RVec p} (_hγ : (leafBwenProb P a).BoxFeas γ) :
    (leafBwenProb P a).obj (fun _ => 0) - (leafBwenProb P a).obj γ ≤ l0LeafH0 R := by
  have hnn := bwen_obj_nonneg (leafBwenProb P a) R.hlamNN γ
  have h0 : (leafBwenProb P a).obj (fun _ => 0) ≤ l0LeafH0 R := by
    unfold BwenProblem.obj BwenProblem.res vecSub BwenProblem.matVec BwenProblem.penCoord
      ratPosPart ratNegPart normSq l0LeafH0
    have hmv : ∀ i : Fin n, finSum (fun j : Fin p => (leafBwenProb P a).X i j * 0) = 0 :=
      fun _ => by
        rw [finSum_congr (g := fun _ => (0 : Rat)) (fun _ => Rat.mul_zero _), finSum_zero]
    have hpen : finSum (fun j : Fin p =>
        (leafBwenProb P a).lamPos j * (if (0 : Rat) ≤ 0 then 0 else 0) +
        (leafBwenProb P a).lamNeg j * (if (0 : Rat) ≤ 0 then -0 else 0) +
        ((leafBwenProb P a).rho j / 2) * ratSq 0) = 0 := by
      rw [finSum_congr (g := fun _ => (0 : Rat)) (fun _ => by
        unfold ratSq
        simp only [Rat.le_refl, ↓reduceIte, Rat.neg_zero, Rat.mul_zero, Rat.add_zero]),
        finSum_zero]
    have hfit : finSum (fun i : Fin n =>
        ratSq ((leafBwenProb P a).y i - finSum (fun j => (leafBwenProb P a).X i j * 0))) ≤
        (n : Rat) * ratSq R.M_y := by
      rw [← finSum_const (n := n)]
      refine finSum_le fun i => ?_
      rw [hmv i, show (leafBwenProb P a).y i - 0 = P.y i from by
        dsimp [leafBwenProb]; exact r_sub_zero _]
      refine rat_sq_le_sq_of_abs_le ?_
      rw [rat_abs_eq R.M_y]; simp [R.hMy, R.hy i]
    rw [hpen, Rat.add_zero, Rat.mul_assoc]
    exact r_ml hfit r_half_nn
  exact r_tr (r_sub_le_self hnn) h0

public theorem l0LeafIterBound_hit {n p : Nat} {B : BwenProblem n p}
    (R : BwenBoxRegime B) (hρPos : 0 < R.ρMin) (hcMaxPos : 0 < R.c_max)
    {M_lam0 tol : Rat} {K : Nat}
    (hFloor : l0LeafFpFloor R M_lam0 < tol)
    (hK : l0LeafIterBound R M_lam0 tol ≤ K) :
    let scale := (1 + 4 * u64) * (4 * (p : Rat) * R.c_max / R.ρMin)
    scale * (ratPow (bwenCycleFactorQ p R.ρMin R.L) K * l0LeafH0 R) +
      l0LeafFpFloor R M_lam0 ≤ tol := by
  intro scale
  have hpPos : (0 : Rat) < (p : Rat) :=
    Rat.natCast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one R.hDims.2.2.1)
  have h1uPos : (0 : Rat) < 1 + 4 * u64 :=
    r_lt_le (by decide : (0 : Rat) < 1) (r_le_add_r (r_mn (by decide) (Rat.le_of_lt u64_pos)))
  have hscalePos : 0 < scale :=
    rat_mul_pos h1uPos (rat_div_pos (rat_mul_pos (rat_mul_pos (by decide) hpPos) hcMaxPos) hρPos)
  let c := bwenCycleRatioC p R.ρMin R.L
  let q := bwenCycleFactorQ p R.ρMin R.L
  let fl := l0LeafFpFloor R M_lam0
  let margin := (tol - fl) / scale
  have hMarginPos : 0 < margin := rat_div_pos (r_sub_pos hFloor) hscalePos
  have hH0nn := l0LeafH0_nonneg R
  have hcNN : 0 ≤ c := by
    dsimp only [c, bwenCycleRatioC]
    exact rat_div_nonneg (r_mn (r_mn (by decide : (0 : Rat) ≤ 4) r_nn) (ratSq_nonneg R.L))
      (rat_mul_pos hρPos hρPos)
  have h1cPos : 0 < 1 + c := r_lt_le (by decide : (0 : Rat) < 1) (r_le_add_r hcNN)
  have hq0 : 0 ≤ q := rat_div_nonneg hcNN h1cPos
  have hq1 : q < 1 := by
    dsimp only [q, bwenCycleFactorQ]
    apply r_lt_of_sub_pos
    rw [r_one_sub_div_add (r_ne_gt h1cPos)]
    exact rat_div_pos (by decide) h1cPos
  have hqK_le : ratPow q K * l0LeafH0 R ≤ margin := by
    by_cases hSmall : l0LeafH0 R ≤ margin
    · have hle1 := ratPow_le_one hq0 (Rat.le_of_lt hq1) K
      have hm := r_mr hle1 hH0nn
      rw [Rat.one_mul] at hm
      exact r_tr hm hSmall
    · have hK' : (if (margin ≤ 0 || l0LeafH0 R ≤ margin) then 0
          else max 1 (ratCeilNat (c * (l0LeafH0 R / margin)))) ≤ K := hK
      have hnot1 : ¬(margin ≤ 0) := r_not_le hMarginPos
      simp only [hnot1, hSmall, decide_false, Bool.or_false, Bool.false_eq_true, ↓reduceIte] at hK'
      by_cases hc0 : c = 0
      · have hqZ : q = 0 := by
          have hqe : q = c / (1 + c) := rfl
          rw [hqe, hc0, Rat.div_def, Rat.zero_mul]
        cases K with
        | zero => exact absurd (Nat.le_trans (Nat.le_max_left _ _) hK') (Nat.not_succ_le_zero 0)
        | succ k =>
          rw [ratPow_succ, hqZ, Rat.zero_mul, Rat.zero_mul]
          exact Rat.le_of_lt hMarginPos
      · have hcPos : 0 < c := r_lt_of_not_le fun h => hc0 (Rat.le_antisymm h hcNN)
        have hqPos : 0 < q := rat_div_pos hcPos h1cPos
        have hBern := ratPow_le_inv_bernoulli hqPos hq1 K
        have h1q_q : (1 - q) / q = 1 / c := by
          apply r_div_eq_of_mul_eq (r_ne_gt hqPos)
          dsimp only [q, bwenCycleFactorQ]
          rw [r_one_sub_div_add (r_ne_gt h1cPos), Rat.div_def, Rat.div_def, Rat.div_def,
            show 1 * c⁻¹ * (c * (1 + c)⁻¹) = (c⁻¹ * c) * (1 * (1 + c)⁻¹) by ac_rfl,
            Rat.inv_mul_cancel c (r_ne_gt hcPos), Rat.one_mul]
        rw [h1q_q] at hBern
        have hK_ge : c * (l0LeafH0 R / margin) ≤ (K : Rat) :=
          r_tr (rat_le_ratCeilNat _)
            (Rat.natCast_le_natCast.mpr (Nat.le_trans (Nat.le_max_right _ _) hK'))
        have hdenGe : l0LeafH0 R / margin ≤ 1 + (K : Rat) * (1 / c) := by
          have h1 := rat_div_le_div_of_nonneg_right hK_ge hcPos
          have heq1 : c * (l0LeafH0 R / margin) / c = l0LeafH0 R / margin := by
            rw [Rat.mul_comm, Rat.mul_div_cancel (r_ne_gt hcPos)]
          have heq2 : (K : Rat) / c = (K : Rat) * (1 / c) := by
            rw [Rat.div_def, Rat.div_def, Rat.one_mul]
          rw [heq1, heq2] at h1
          exact r_tr h1 (r_le_add_l (by decide : (0 : Rat) ≤ 1))
        have hH0Pos : 0 < l0LeafH0 R := r_lt_le hMarginPos (Rat.le_of_lt (r_lt_of_not_le hSmall))
        have hinv := rat_one_div_le_one_div (rat_div_pos hH0Pos hMarginPos) hdenGe
        have hinvEq : 1 / (l0LeafH0 R / margin) = margin / l0LeafH0 R := by
          apply r_div_eq_of_mul_eq (r_ne_gt (rat_div_pos hH0Pos hMarginPos))
          rw [Rat.div_def, Rat.div_def,
            show margin * (l0LeafH0 R)⁻¹ * (l0LeafH0 R * margin⁻¹) =
              ((l0LeafH0 R)⁻¹ * l0LeafH0 R) * (margin⁻¹ * margin) by ac_rfl,
            Rat.inv_mul_cancel _ (r_ne_gt hH0Pos), Rat.inv_mul_cancel _ (r_ne_gt hMarginPos),
            Rat.one_mul]
        rw [hinvEq] at hinv
        have hqK := r_tr hBern hinv
        have hm := r_mr hqK hH0nn
        rwa [r_div_mul_cancel (r_ne_gt hH0Pos)] at hm
  have hm := r_ml hqK_le (Rat.le_of_lt hscalePos)
  have hsc : scale * margin = tol - fl := r_mul_div_cancel (r_ne_gt hscalePos) (tol - fl)
  rw [hsc] at hm
  exact r_le_sub_iff.mp hm

public theorem l0LeafMrHat_nonneg {n p : Nat} {B : BwenProblem n p} (R : BwenBoxRegime B) :
    0 ≤ l0LeafMrHat R := by
  unfold l0LeafMrHat l0LeafDeltaRMax
  have h1 := r_mn (r_mn (r_mn (by decide : (0 : Rat) ≤ 24) (r_nn (n := p))) (Rat.le_of_lt u64_pos))
    R.M_r_nonneg
  have h2 := r_mn (r_mn (by decide : (0 : Rat) ≤ 12) (r_nn (n := p))) (Rat.le_of_lt eta64_pos)
  exact r_an R.M_r_nonneg (r_an h1 h2)

public theorem l0LeafECyc_nonneg {n p : Nat} {B : BwenProblem n p} (R : BwenBoxRegime B)
    (hρPos : 0 < R.ρMin) : 0 ≤ l0LeafECyc R := by
  have hpNN : (0 : Rat) ≤ (p : Rat) := r_nn
  have hnNN : (0 : Rat) ≤ (n : Rat) := r_nn
  have huNN : 0 ≤ u64 := Rat.le_of_lt u64_pos
  have heNN : 0 ≤ eta64 := Rat.le_of_lt eta64_pos
  have h1uNN : 0 ≤ 1 + u64 := r_an (by decide) huNN
  have hMrHatNN := l0LeafMrHat_nonneg R
  have hδrmNN : 0 ≤ l0LeafDeltaRMax R := by
    unfold l0LeafDeltaRMax
    exact r_an (r_mn (r_mn (r_mn (by decide : (0 : Rat) ≤ 24) hpNN) huNN) R.M_r_nonneg)
      (r_mn (r_mn (by decide : (0 : Rat) ≤ 12) hpNN) heNN)
  have hddNN : 0 ≤ l0LeafDeltaDot R := by
    unfold l0LeafDeltaDot
    exact r_an (r_mn (r_mn (r_mn (r_mn (r_mn (by decide : (0 : Rat) ≤ 2) hnNN) hnNN) huNN) R.hMX)
      hMrHatNN) (r_mn (r_mn (by decide : (0 : Rat) ≤ 2) hnNN) heNN)
  have hdrNN : 0 ≤ l0LeafDeltaDrift R := r_mn (r_mn hnNN R.hMX) hδrmNN
  have hδdgNN : 0 ≤ R.δ_diag := by
    unfold BwenBoxRegime.δ_diag
    exact r_an (r_an (r_mn (r_mn h1uNN R.δ_col_nonneg) R.hMβ)
      (r_mn (r_mn (r_mn huNN hnNN) (ratSq_nonneg R.M_X)) R.hMβ)) heNN
  have hdcNN : 0 ≤ l0LeafDeltaC R := by
    unfold l0LeafDeltaC
    exact r_an (r_mn h1uNN (r_an (r_an hddNN hdrNN) hδdgNN)) (r_mn huNN R.M_g_nonneg)
  have hepsNN : 0 ≤ l0LeafEpsCoord R := by
    unfold l0LeafEpsCoord
    have h1 := r_mn (r_mn (r_an (by decide : (0 : Rat) ≤ 2) huNN) huNN)
      (r_an R.M_g_nonneg hdcNN)
    have h2 := rat_div_nonneg (r_an h1 hdcNN) (rat_div_pos hρPos (by decide : (0 : Rat) < 2))
    have h3 := rat_div_nonneg (r_mn R.M_g_nonneg R.δ_a_nonneg)
      (rat_mul_pos (rat_div_pos hρPos (by decide : (0 : Rat) < 2)) hρPos)
    exact r_an (r_an h2 h3) heNN
  have hstepNN : 0 ≤ l0LeafEStep R := by
    unfold l0LeafEStep
    exact r_an (r_mn (rat_div_nonneg R.c_max_nonneg (by decide : (0 : Rat) < 2)) (ratSq_nonneg _))
      (r_mn R.G_1_nonneg hepsNN)
  have hpathNN : 0 ≤ l0LeafEPath R := by
    unfold l0LeafEPath
    exact r_mn hpNN (r_an (r_mn (rat_div_nonneg (by decide : (0 : Rat) ≤ 4) hρPos) hstepNN)
      (r_mn (by decide : (0 : Rat) ≤ 2) (ratSq_nonneg _)))
  have hΔ2NN : 0 ≤ l0LeafDelta2 R := r_mn hpNN (ratSq_nonneg _)
  have hewNN : 0 ≤ l0LeafEw R := by
    unfold l0LeafEw
    have h1 : 0 ≤ (n : Rat) * (p : Rat) * ratSq R.M_X + R.M_ρ :=
      r_an (r_mn (r_mn hnNN hpNN) (ratSq_nonneg R.M_X)) R.hMρ
    exact r_an (r_mn (rat_div_nonneg (r_mn hpNN h1) (by decide : (0 : Rat) < 2)) (ratSq_nonneg _))
      (r_mn (r_mn hpNN R.G_1_nonneg) hepsNN)
  have hcNN : 0 ≤ bwenCycleRatioC p R.ρMin R.L := by
    unfold bwenCycleRatioC
    exact rat_div_nonneg (r_mn (r_mn (by decide : (0 : Rat) ≤ 4) hpNN) (ratSq_nonneg R.L))
      (rat_mul_pos hρPos hρPos)
  unfold l0LeafECyc
  have hcoef := rat_div_nonneg (r_mn hpNN (ratSq_nonneg R.L)) hρPos
  have hmul := r_mn hcoef (r_an hpathNN (r_mn (by decide : (0 : Rat) ≤ 4) hΔ2NN))
  exact rat_div_nonneg (r_an hewNN hmul) (r_lt_le (by decide : (0 : Rat) < 1) (r_le_add_r hcNN))

public theorem l0LeafPrimalFpErr_nonneg {n p : Nat} {B : BwenProblem n p}
    (R : BwenBoxRegime B) {M_lam0 : Rat} (hMlam0 : 0 ≤ M_lam0) :
    0 ≤ l0LeafPrimalFpErr R M_lam0 := by
  have hpNN : (0 : Rat) ≤ (p : Rat) := r_nn
  have hnNN : (0 : Rat) ≤ (n : Rat) := r_nn
  have huNN : 0 ≤ u64 := Rat.le_of_lt u64_pos
  have heNN : 0 ≤ eta64 := Rat.le_of_lt eta64_pos
  have hhalf : (0 : Rat) ≤ 1 / 2 := r_half_nn
  have hΔrNN : 0 ≤ l0LeafPrimalResErr R := by
    unfold l0LeafPrimalResErr
    exact r_mn hpNN (r_an (r_mn (r_mn (by decide : (0 : Rat) ≤ 20) huNN) R.M_r_nonneg)
      (r_mn (by decide : (0 : Rat) ≤ 20) heNN))
  have hMpen1NN : 0 ≤ l0LeafCoordPenMax R M_lam0 := by
    unfold l0LeafCoordPenMax
    exact r_an (r_an (r_mn R.hMlam R.hMβ) (r_mn (r_mn hhalf R.hMρ) (ratSq_nonneg R.M_β))) hMlam0
  unfold l0LeafPrimalFpErr
  let Δr := l0LeafPrimalResErr R
  let r2Max := ratSq (R.M_r + Δr)
  have hr2NN : 0 ≤ r2Max := ratSq_nonneg _
  let fitRowErr := 2 * R.M_r * Δr + ratSq Δr + 4 * u64 * r2Max + 4 * eta64
  have hfrNN : 0 ≤ fitRowErr :=
    r_an (r_an (r_an (r_mn (r_mn (by decide : (0 : Rat) ≤ 2) R.M_r_nonneg) hΔrNN)
      (ratSq_nonneg Δr)) (r_mn (r_mn (by decide : (0 : Rat) ≤ 4) huNN) hr2NN))
      (r_mn (by decide : (0 : Rat) ≤ 4) heNN)
  let fitSumErr := (n : Rat) * fitRowErr + (n : Rat) * (8 * u64 * ((n : Rat) * r2Max) + 8 * eta64)
  have hfsNN : 0 ≤ fitSumErr :=
    r_an (r_mn hnNN hfrNN) (r_mn hnNN (r_an (r_mn (r_mn (by decide : (0 : Rat) ≤ 8) huNN)
      (r_mn hnNN hr2NN)) (r_mn (by decide : (0 : Rat) ≤ 8) heNN)))
  let M_fit := (n : Rat) * r2Max + fitSumErr
  have hMfitNN : 0 ≤ M_fit := r_an (r_mn hnNN hr2NN) hfsNN
  let halfFitErr := (1 / 2) * fitSumErr + 4 * u64 * ((1 / 2) * M_fit) + 4 * eta64
  have hhfNN : 0 ≤ halfFitErr :=
    r_an (r_an (r_mn hhalf hfsNN) (r_mn (r_mn (by decide : (0 : Rat) ≤ 4) huNN)
      (r_mn hhalf hMfitNN))) (r_mn (by decide : (0 : Rat) ≤ 4) heNN)
  let M_pen1 := l0LeafCoordPenMax R M_lam0
  let penCoordErr := 32 * u64 * M_pen1 + (32 + 4 * R.M_ρ) * eta64
  have hpcNN : 0 ≤ penCoordErr :=
    r_an (r_mn (r_mn (by decide : (0 : Rat) ≤ 32) huNN) hMpen1NN)
      (r_mn (r_an (by decide : (0 : Rat) ≤ 32) (r_mn (by decide : (0 : Rat) ≤ 4) R.hMρ)) heNN)
  let penSumErr := (p : Rat) * (penCoordErr + 16 * u64 * ((p : Rat) * M_pen1) + 16 * eta64)
  have hpsNN : 0 ≤ penSumErr :=
    r_mn hpNN (r_an (r_an hpcNN (r_mn (r_mn (by decide : (0 : Rat) ≤ 16) huNN)
      (r_mn hpNN hMpen1NN))) (r_mn (by decide : (0 : Rat) ≤ 16) heNN))
  let M_tot := (1 / 2) * M_fit + (p : Rat) * M_pen1 + halfFitErr + penSumErr
  have hMtotNN : 0 ≤ M_tot :=
    r_an (r_an (r_an (r_mn hhalf hMfitNN) (r_mn hpNN hMpen1NN)) hhfNN) hpsNN
  exact r_an (r_an (r_an hhfNN hpsNN) (r_mn (r_mn (by decide : (0 : Rat) ≤ 4) huNN) hMtotNN))
    (r_mn (by decide : (0 : Rat) ≤ 4) heNN)

public theorem l0LeafDualFpErr_nonneg {n p : Nat} {B : BwenProblem n p}
    (R : BwenBoxRegime B) (hρPos : 0 < R.ρMin) {M_lam0 : Rat} (hMlam0 : 0 ≤ M_lam0) :
    0 ≤ l0LeafDualFpErr R M_lam0 := by
  have hpNN : (0 : Rat) ≤ (p : Rat) := r_nn
  have hnNN : (0 : Rat) ≤ (n : Rat) := r_nn
  have huNN : 0 ≤ u64 := Rat.le_of_lt u64_pos
  have heNN : 0 ≤ eta64 := Rat.le_of_lt eta64_pos
  have hhalf : (0 : Rat) ≤ 1 / 2 := r_half_nn
  have hmrhNN := l0LeafMrHat_nonneg R
  have hdvNN : 0 ≤ l0LeafDualDotErr R := by
    unfold l0LeafDualDotErr
    exact r_mn hnNN (r_an (r_mn (r_mn (by decide : (0 : Rat) ≤ 20) huNN)
      (r_mn (r_mn hnNN R.hMX) hmrhNN)) (r_mn (by decide : (0 : Rat) ≤ 20) heNN))
  have hhcNN : 0 ≤ l0LeafHalfConjErr R := by
    unfold l0LeafHalfConjErr
    let M_v := (n : Rat) * R.M_X * l0LeafMrHat R
    have hMvNN : 0 ≤ M_v := r_mn (r_mn hnNN R.hMX) hmrhNN
    let δv := l0LeafDualDotErr R
    let δbar := δv + 4 * u64 * (M_v + δv + R.M_lam) + 4 * eta64
    have hdbNN : 0 ≤ δbar :=
      r_an (r_an hdvNN (r_mn (r_mn (by decide : (0 : Rat) ≤ 4) huNN)
        (r_an (r_an hMvNN hdvNN) R.hMlam))) (r_mn (by decide : (0 : Rat) ≤ 4) heNN)
    let M_bar := M_v + δv + R.M_lam + δbar
    have hMbNN : 0 ≤ M_bar := r_an (r_an (r_an hMvNN hdvNN) R.hMlam) hdbNN
    let M_rb := R.M_ρ * R.M_β
    let bdyErr := ratSq (4 * u64 * M_rb + 4 * eta64) / (2 * R.ρMin)
    have hbdyNN : 0 ≤ bdyErr := rat_div_nonneg (ratSq_nonneg _) (rat_mul_pos (by decide) hρPos)
    let M_lin := M_bar * R.M_β + (1 / 2) * R.M_ρ * ratSq R.M_β
    have hMlinNN : 0 ≤ M_lin :=
      r_an (r_mn hMbNN R.hMβ) (r_mn (r_mn hhalf R.hMρ) (ratSq_nonneg R.M_β))
    let endErr := 32 * u64 * M_lin + (32 + 4 * R.M_ρ) * eta64
    have hendNN : 0 ≤ endErr :=
      r_an (r_mn (r_mn (by decide : (0 : Rat) ≤ 32) huNN) hMlinNN)
        (r_mn (r_an (by decide : (0 : Rat) ≤ 32) (r_mn (by decide : (0 : Rat) ≤ 4) R.hMρ)) heNN)
    let M_int := ratSq (M_rb + 4 * u64 * M_rb + 4 * eta64) / R.ρMin
    have hMintNN : 0 ≤ M_int := rat_div_nonneg (ratSq_nonneg _) hρPos
    let intErr := 32 * u64 * M_int + (32 + 4 / R.ρMin) * eta64
    have hintNN : 0 ≤ intErr :=
      r_an (r_mn (r_mn (by decide : (0 : Rat) ≤ 32) huNN) hMintNN)
        (r_mn (r_an (by decide : (0 : Rat) ≤ 32) (rat_div_nonneg (by decide) hρPos)) heNN)
    exact r_an (r_an (r_an (r_mn R.hMβ hdbNN) hbdyNN) hendNN) hintNN
  unfold l0LeafDualFpErr
  let M_rh := l0LeafMrHat R
  let M_yt := (n : Rat) * R.M_y * M_rh
  have hMytNN : 0 ≤ M_yt := r_mn (r_mn hnNN R.hMy) hmrhNN
  let ytErr := (n : Rat) * (20 * u64 * M_yt + 20 * eta64)
  have hytNN : 0 ≤ ytErr :=
    r_mn hnNN (r_an (r_mn (r_mn (by decide : (0 : Rat) ≤ 20) huNN) hMytNN)
      (r_mn (by decide : (0 : Rat) ≤ 20) heNN))
  let M_tt := (n : Rat) * ratSq M_rh
  have hMttNN : 0 ≤ M_tt := r_mn hnNN (ratSq_nonneg _)
  let ttErr := (n : Rat) * (20 * u64 * M_tt + 20 * eta64)
  have httNN : 0 ≤ ttErr :=
    r_mn hnNN (r_an (r_mn (r_mn (by decide : (0 : Rat) ≤ 20) huNN) hMttNN)
      (r_mn (by decide : (0 : Rat) ≤ 20) heNN))
  let halfTtErr := (1 / 2) * ttErr + 4 * u64 * ((1 / 2) * (M_tt + ttErr)) + 4 * eta64
  have hhttNN : 0 ≤ halfTtErr :=
    r_an (r_an (r_mn hhalf httNN) (r_mn (r_mn (by decide : (0 : Rat) ≤ 4) huNN)
      (r_mn hhalf (r_an hMttNN httNN)))) (r_mn (by decide : (0 : Rat) ≤ 4) heNN)
  let M_df := M_yt + ytErr + (1 / 2) * (M_tt + ttErr) + halfTtErr
  have hMdfNN : 0 ≤ M_df :=
    r_an (r_an (r_an hMytNN hytNN) (r_mn hhalf (r_an hMttNN httNN))) hhttNN
  let dualFitErr := ytErr + halfTtErr + 4 * u64 * M_df + 4 * eta64
  have hdfNN : 0 ≤ dualFitErr :=
    r_an (r_an (r_an hytNN hhttNN) (r_mn (r_mn (by decide : (0 : Rat) ≤ 4) huNN) hMdfNN))
      (r_mn (by decide : (0 : Rat) ≤ 4) heNN)
  let M_l0s := (p : Rat) * M_lam0
  have hMl0sNN : 0 ≤ M_l0s := r_mn hpNN hMlam0
  let lam0Err := (p : Rat) * (8 * u64 * M_l0s + 8 * eta64)
  have hl0NN : 0 ≤ lam0Err :=
    r_mn hpNN (r_an (r_mn (r_mn (by decide : (0 : Rat) ≤ 8) huNN) hMl0sNN)
      (r_mn (by decide : (0 : Rat) ≤ 8) heNN))
  let M_v := (n : Rat) * R.M_X * M_rh
  have hMvNN : 0 ≤ M_v := r_mn (r_mn hnNN R.hMX) hmrhNN
  let M_cj1 := (M_v + l0LeafDualDotErr R + R.M_lam) * R.M_β +
    ratSq (R.M_ρ * R.M_β + 4 * u64 * R.M_ρ * R.M_β + 4 * eta64) / R.ρMin +
    l0LeafHalfConjErr R
  have hMcjNN : 0 ≤ M_cj1 :=
    r_an (r_an (r_mn (r_an (r_an hMvNN hdvNN) R.hMlam) R.hMβ)
      (rat_div_nonneg (ratSq_nonneg _) hρPos)) hhcNN
  let conjErr := (p : Rat) * (l0LeafHalfConjErr R + 8 * u64 * ((p : Rat) * M_cj1) + 8 * eta64)
  have hcjNN : 0 ≤ conjErr :=
    r_mn hpNN (r_an (r_an hhcNN (r_mn (r_mn (by decide : (0 : Rat) ≤ 8) huNN)
      (r_mn hpNN hMcjNN))) (r_mn (by decide : (0 : Rat) ≤ 8) heNN))
  let M_base := M_df + dualFitErr + M_l0s + lam0Err
  have hMbNN : 0 ≤ M_base := r_an (r_an (r_an hMdfNN hdfNN) hMl0sNN) hl0NN
  let baseErr := dualFitErr + lam0Err + 4 * u64 * M_base + 4 * eta64
  have hbeNN : 0 ≤ baseErr :=
    r_an (r_an (r_an hdfNN hl0NN) (r_mn (r_mn (by decide : (0 : Rat) ≤ 4) huNN) hMbNN))
      (r_mn (by decide : (0 : Rat) ≤ 4) heNN)
  let M_D := M_base + baseErr + (p : Rat) * M_cj1 + conjErr
  have hMDNN : 0 ≤ M_D := r_an (r_an (r_an hMbNN hbeNN) (r_mn hpNN hMcjNN)) hcjNN
  exact r_an (r_an (r_an hbeNN hcjNN) (r_mn (r_mn (by decide : (0 : Rat) ≤ 4) huNN) hMDNN))
    (r_mn (by decide : (0 : Rat) ≤ 4) heNN)

/-- **Master Leaf Primal-to-Dual-Gap Closure Theorem (`<= std3`):**
At ANY leaf `a` (`∀ j, a j ≠ .undec`), given:
- `β` leaf-feasible with `K`-sweep CCD suboptimality `B_a.obj β - B_a.obj γ ≤ q^K H0 + E_cyc/(1-q)`,
- `θ` within `l0LeafDeltaR0 R` of `B_a.res β`,
- outward-rounded `P_hi ≤ P.primalL0Obj β + l0LeafPrimalFpErr R M_lam0`,
- outward-rounded `D_lo ≥ P.nodeDualObj a θ - l0LeafDualFpErr R M_lam0`,
- incumbent `bestPHi ≤ P_hi`,
- `gap_hi ≤ (1 + 4 * u64) * (bestPHi - D_lo) + 4 * eta64` (or `≤ 4 * eta64` if `bestPHi ≤ D_lo`),
- `l0LeafFpFloor R M_lam0 < tol` and `l0LeafIterBound R M_lam0 tol ≤ K`,
THEN **`gap_hi ≤ tol`** — guaranteeing EVERY leaf prunes! -/
public theorem l0_leaf_gap_closes {n p : Nat} (P : L0BwenProb n p)
    (R : BwenBoxRegime P.toBwenProblem) (hρPos : 0 < R.ρMin) {M_lam0 : Rat} (hMlam0 : 0 ≤ M_lam0)
    (a : Fin p → NodeState) (hleaf : ∀ j, a j ≠ .undec)
    {β : RVec p} {θ : RVec n} {P_hi bestPHi D_lo gap_hi tol : Rat} {K : Nat}
    (hβFeas : (leafBwenProb P a).BoxFeas β)
    (hSub : ∀ γ : RVec p, (leafBwenProb P a).BoxFeas γ →
      (leafBwenProb P a).obj β - (leafBwenProb P a).obj γ ≤
        ratPow (bwenCycleFactorQ p R.ρMin R.L) K * l0LeafH0 R +
          l0LeafECyc R / (1 - bwenCycleFactorQ p R.ρMin R.L))
    (hθErr : ∀ i : Fin n, (θ i - (leafBwenProb P a).res β i).abs ≤ l0LeafDeltaR0 R)
    (hPHi : P_hi ≤ P.primalL0Obj β + l0LeafPrimalFpErr R M_lam0)
    (hDLo : P.nodeDualObj a θ - l0LeafDualFpErr R M_lam0 ≤ D_lo)
    (hBestLe : bestPHi ≤ P_hi)
    (hGap : (bestPHi ≤ D_lo → gap_hi ≤ 4 * eta64) ∧
      (D_lo < bestPHi → gap_hi ≤ (1 + 4 * u64) * (bestPHi - D_lo) + 4 * eta64))
    (hFloor : l0LeafFpFloor R M_lam0 < tol)
    (hK : l0LeafIterBound R M_lam0 tol ≤ K) :
    gap_hi ≤ tol := by
  let B_a := leafBwenProb P a
  let R_a := leafRegimeOf P R a
  have hcurvLe : ∀ j : Fin p, B_a.curv j ≤ R.c_max := fun j => by
    unfold BwenProblem.curv BwenProblem.colSq normSq BwenProblem.col BwenBoxRegime.c_max
    have hcs : finSum (fun i : Fin n => ratSq (P.X i j)) ≤ (n : Rat) * ratSq R.M_X := by
      rw [← finSum_const (n := n)]
      refine finSum_le fun i => rat_sq_le_sq_of_abs_le ?_
      rw [rat_abs_eq R.M_X]; simp [R.hMX, R.hX i j]
    exact r_add_le hcs (R.hrhoHi j)
  have hcMaxPos : 0 < R.c_max := by
    have hpPos : 0 < p := Nat.lt_of_lt_of_le Nat.zero_lt_one R.hDims.2.2.1
    exact r_lt_le (B_a.curv_pos ⟨0, hpPos⟩) (hcurvLe ⟨0, hpPos⟩)
  have hDualGapExact := bwen_primal_subopt_to_dual_gap B_a R.hlamNN hρPos R.hrhoLo hcurvLe
    hβFeas hSub
  have hδ0NN : 0 ≤ l0LeafDeltaR0 R := by
    unfold l0LeafDeltaR0
    exact r_an (r_mn (r_mn (r_mn (by decide : (0 : Rat) ≤ 4) r_nn) (Rat.le_of_lt u64_pos))
      R.M_r_nonneg) (r_mn (r_mn (by decide : (0 : Rat) ≤ 4) r_nn) (Rat.le_of_lt eta64_pos))
  have hδ0Le : R_a.M_r + l0LeafDeltaR0 R ≤ l0LeafMrHat R := by
    change R.M_r + l0LeafDeltaR0 R ≤ R.M_r + l0LeafDeltaRMax R
    unfold l0LeafDeltaR0 l0LeafDeltaRMax
    have h1 := r_mr (by decide : (4 : Rat) ≤ 24)
      (r_mn (r_mn (r_nn (n := p)) (Rat.le_of_lt u64_pos)) R.M_r_nonneg)
    have h2 := r_mr (by decide : (4 : Rat) ≤ 12)
      (r_mn (r_nn (n := p)) (Rat.le_of_lt eta64_pos))
    simp only [← Rat.mul_assoc] at h1 h2
    exact r_al (r_add_le h1 h2)
  have hLip := bwen_dualObj_sub_le_of_res_err R_a hρPos hβFeas hδ0NN hδ0Le hθErr
  have hLeafGap := l0_leaf_complete_of_bwen_subproblem P a hleaf β θ (B_a.obj β - B_a.dualObj θ)
    hβFeas Rat.le_refl
  have hL0Gap : P.primalL0Obj β - P.nodeDualObj a θ ≤ B_a.obj β - B_a.dualObj θ := hLeafGap.2.2
  have hDiff : P_hi - D_lo ≤
      (4 * (p : Rat) * R.c_max / R.ρMin) *
        (ratPow (bwenCycleFactorQ p R.ρMin R.L) K * l0LeafH0 R) +
      (l0LeafCcdDualFloor R + l0LeafDualThetaErr R +
        l0LeafPrimalFpErr R M_lam0 + l0LeafDualFpErr R M_lam0) := by
    unfold l0LeafCcdDualFloor l0LeafDualThetaErr
    have hpd : P_hi - D_lo ≤
        (P.primalL0Obj β - P.nodeDualObj a θ) +
          l0LeafPrimalFpErr R M_lam0 + l0LeafDualFpErr R M_lam0 := by
      have h1 := r_sub_le hPHi hDLo
      have heq : P.primalL0Obj β + l0LeafPrimalFpErr R M_lam0 -
          (P.nodeDualObj a θ - l0LeafDualFpErr R M_lam0) =
          (P.primalL0Obj β - P.nodeDualObj a θ) +
            l0LeafPrimalFpErr R M_lam0 + l0LeafDualFpErr R M_lam0 := by
        simp only [Rat.sub_eq_add_neg, Rat.neg_add, Rat.neg_neg]; ac_rfl
      rwa [heq] at h1
    have hba : B_a.obj β - B_a.dualObj θ =
        (B_a.obj β - B_a.dualObj (B_a.res β)) + (B_a.dualObj (B_a.res β) - B_a.dualObj θ) := by
      simp only [Rat.sub_eq_add_neg]
      rw [show B_a.obj β + -B_a.dualObj (B_a.res β) + (B_a.dualObj (B_a.res β) + -B_a.dualObj θ) =
        B_a.obj β + (-B_a.dualObj (B_a.res β) + B_a.dualObj (B_a.res β)) + -B_a.dualObj θ by ac_rfl,
        Rat.neg_add_cancel, Rat.add_zero]
    have hsum1 : B_a.obj β - B_a.dualObj θ ≤
        (4 * (p : Rat) * R.c_max / R.ρMin) *
          (ratPow (bwenCycleFactorQ p R.ρMin R.L) K * l0LeafH0 R +
            l0LeafECyc R / (1 - bwenCycleFactorQ p R.ρMin R.L)) +
        2 * (n : Rat) * l0LeafMrHat R * l0LeafDeltaR0 R := by
      rw [hba]; exact r_add_le hDualGapExact hLip
    have hchain := r_tr hpd (r_ar (r_ar (r_tr hL0Gap hsum1)))
    rw [Rat.mul_add] at hchain
    have hrhs :
        (4 * (p : Rat) * R.c_max / R.ρMin) *
            (ratPow (bwenCycleFactorQ p R.ρMin R.L) K * l0LeafH0 R) +
          (4 * (p : Rat) * R.c_max / R.ρMin) *
            (l0LeafECyc R / (1 - bwenCycleFactorQ p R.ρMin R.L)) +
          2 * (n : Rat) * l0LeafMrHat R * l0LeafDeltaR0 R +
          l0LeafPrimalFpErr R M_lam0 + l0LeafDualFpErr R M_lam0 =
        (4 * (p : Rat) * R.c_max / R.ρMin) *
            (ratPow (bwenCycleFactorQ p R.ρMin R.L) K * l0LeafH0 R) +
          ((4 * (p : Rat) * R.c_max / R.ρMin) *
              (l0LeafECyc R / (1 - bwenCycleFactorQ p R.ρMin R.L)) +
            2 * (n : Rat) * l0LeafMrHat R * l0LeafDeltaR0 R +
            l0LeafPrimalFpErr R M_lam0 + l0LeafDualFpErr R M_lam0) := by ac_rfl
    rwa [hrhs] at hchain
  have hHit := l0LeafIterBound_hit R hρPos hcMaxPos hFloor hK
  have h1uPos : (0 : Rat) < 1 + 4 * u64 :=
    r_lt_le (by decide : (0 : Rat) < 1) (r_le_add_r (r_mn (by decide) (Rat.le_of_lt u64_pos)))
  have hCcdNN : 0 ≤ l0LeafCcdDualFloor R := by
    unfold l0LeafCcdDualFloor bwenCycleFactorQ
    have hcNN : 0 ≤ bwenCycleRatioC p R.ρMin R.L := by
      unfold bwenCycleRatioC
      exact rat_div_nonneg (r_mn (r_mn (by decide : (0 : Rat) ≤ 4) r_nn) (ratSq_nonneg R.L))
        (rat_mul_pos hρPos hρPos)
    have h1qPos : 0 < 1 - bwenCycleRatioC p R.ρMin R.L / (1 + bwenCycleRatioC p R.ρMin R.L) := by
      have h1c : 0 < 1 + bwenCycleRatioC p R.ρMin R.L :=
        r_lt_le (by decide : (0 : Rat) < 1) (r_le_add_r hcNN)
      rw [r_one_sub_div_add (r_ne_gt h1c)]
      exact rat_div_pos (by decide) h1c
    exact r_mn
      (rat_div_nonneg (r_mn (r_mn (by decide : (0 : Rat) ≤ 4) r_nn) R.c_max_nonneg) hρPos)
      (rat_div_nonneg (l0LeafECyc_nonneg R hρPos) h1qPos)
  have hThNN : 0 ≤ l0LeafDualThetaErr R := by
    unfold l0LeafDualThetaErr
    exact r_mn (r_mn (r_mn (by decide : (0 : Rat) ≤ 2) r_nn) (l0LeafMrHat_nonneg R)) hδ0NN
  have hPFpNN := l0LeafPrimalFpErr_nonneg R hMlam0
  have hDFpNN := l0LeafDualFpErr_nonneg R hρPos hMlam0
  have hGnn : 0 ≤ (1 + 4 * u64) *
      (l0LeafCcdDualFloor R + l0LeafDualThetaErr R +
        l0LeafPrimalFpErr R M_lam0 + l0LeafDualFpErr R M_lam0) :=
    r_mn (Rat.le_of_lt h1uPos) (r_an (r_an (r_an hCcdNN hThNN) hPFpNN) hDFpNN)
  by_cases hle : bestPHi ≤ D_lo
  · have hg := hGap.1 hle
    unfold l0LeafFpFloor at hFloor
    exact r_tr hg (r_tr (r_le_add_l hGnn) (Rat.le_of_lt hFloor))
  · have hlt : D_lo < bestPHi := r_lt_of_not_le hle
    have hg := hGap.2 hlt
    have hbd : bestPHi - D_lo ≤
        (4 * (p : Rat) * R.c_max / R.ρMin) *
          (ratPow (bwenCycleFactorQ p R.ρMin R.L) K * l0LeafH0 R) +
        (l0LeafCcdDualFloor R + l0LeafDualThetaErr R +
          l0LeafPrimalFpErr R M_lam0 + l0LeafDualFpErr R M_lam0) :=
      r_tr (r_sub_le hBestLe Rat.le_refl) hDiff
    have hmul := r_ml hbd (Rat.le_of_lt h1uPos)
    rw [Rat.mul_add, ← Rat.mul_assoc] at hmul
    dsimp only at hHit
    unfold l0LeafFpFloor at hHit
    have hsum := r_ar (c := 4 * eta64) hmul
    rw [Rat.add_assoc] at hsum
    exact r_tr hg (r_tr hsum hHit)

end

#assert_std3 stackPotential_screen_branch_le
#assert_std3 stackDepthInv_push2
#assert_std3 bnb_nodes_lt_budget_of_open
#assert_std3 bwen_primal_subopt_to_dual_gap
#assert_std3 bwen_dualObj_sub_le_of_res_err
#assert_std3 f64ValRat_nextUp_sub_le
#assert_std3 l0LeafIterBound_hit
#assert_std3 l0_leaf_gap_closes

end LeanQbe.T.Examples.NumOpt.Spec
