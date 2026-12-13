/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.NumOpt.Spec.L0.L0BnbDuality
public import LeanQbe.T.Examples.NumOpt.Spec.Convex.BwenConvergence
public import LeanQbe.T.Examples.NumOpt.Interval.Float64ModelBridge2
import Init.Grind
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
    · cases hg : g a <;> simp <;> omega
    · have hg : g a = true := h a List.mem_cons_self hf
      simp [hg]; omega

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
      cases f b <;> simp <;> omega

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
  · omega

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
    rw [Nat.pow_succ]; have := Nat.two_pow_pos (undecCount a); omega
  omega

public theorem stackPotential_pos_of_ne_nil {p : Nat} {stk : List (Fin p → NodeState)}
    (h : stk ≠ []) : 1 ≤ stackPotential stk := by
  cases stk with
  | nil => exact absurd rfl h
  | cons a rest =>
    unfold stackPotential
    have := nodeSubtreeBound_pos a; omega

public theorem stackPotential_root (p : Nat) :
    stackPotential [fun _ : Fin p => NodeState.undec] = 2 ^ (p + 1) - 1 := by
  simp [stackPotential, nodeSubtreeBound, undecCount_all_undec]

public theorem stackPotential_prune_le {p : Nat} (a : Fin p → NodeState)
    (rest : List (Fin p → NodeState)) :
    stackPotential rest + 1 ≤ stackPotential (a :: rest) := by
  simp only [stackPotential]
  have := nodeSubtreeBound_pos a; omega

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
    Nat.pow_le_pow_right (by decide) (by omega)
  have hpos : 1 ≤ 2 ^ undecCount a' := Nat.two_pow_pos _
  have hpow2 : 2 ^ (undecCount a' + 1) = 2 ^ undecCount a' + 2 ^ undecCount a' := by
    rw [Nat.pow_succ]; omega
  rw [hu0, hu1]; omega

public theorem stackDepthInv_init {p : Nat} (slot : Nat → Fin p → NodeState)
    (h0 : slot 0 = fun _ => .undec) : StackDepthInv slot 1 := by
  intro k hk
  have hk0 : k = 0 := by omega
  subst hk0; rw [h0, undecCount_all_undec]; omega

public theorem stackDepthInv_pop {p : Nat} {slot : Nat → Fin p → NodeState} {sp : Nat}
    (h : StackDepthInv slot sp) : StackDepthInv slot (sp - 1) :=
  fun k hk => h k (by omega)

public theorem stackDepthInv_branch_sp_le {p : Nat} {slot : Nat → Fin p → NodeState} {sp : Nat}
    {a' : Fin p → NodeState} {j : Fin p}
    (h : StackDepthInv slot sp) (hsp : 0 < sp)
    (hscr : ∀ k : Fin p, a' k = .undec → slot (sp - 1) k = .undec) (hj : a' j = .undec) :
    sp ≤ p ∧ (sp - 1) + 2 ≤ p + 1 := by
  have htop := h (sp - 1) (by omega)
  have huPos := undecCount_pos_of_undec hj
  have hle := undecCount_le_of_screen hscr
  omega

public theorem stackDepthInv_push2 {p : Nat} {slot slot' : Nat → Fin p → NodeState} {sp : Nat}
    {a' : Fin p → NodeState} {j : Fin p}
    (h : StackDepthInv slot sp) (hsp : 0 < sp)
    (hscr : ∀ k : Fin p, a' k = .undec → slot (sp - 1) k = .undec) (hj : a' j = .undec)
    (hpre : ∀ k, k < sp - 1 → slot' k = slot k)
    (hc1 : slot' (sp - 1) = setAssign a' j .fixed1)
    (hc0 : slot' sp = setAssign a' j .fixed0) :
    StackDepthInv slot' ((sp - 1) + 2) := by
  intro k hk
  have htop := h (sp - 1) (by omega)
  have hle := undecCount_le_of_screen hscr
  have hu0 : undecCount (setAssign a' j .fixed0) + 1 = undecCount a' :=
    undecCount_setAssign_nonundec hj (by decide)
  have hu1 : undecCount (setAssign a' j .fixed1) + 1 = undecCount a' :=
    undecCount_setAssign_nonundec hj (by decide)
  by_cases hk1 : k < sp - 1
  · rw [hpre k hk1]; exact h k (by omega)
  · by_cases hk2 : k = sp - 1
    · rw [hk2, hc1]; omega
    · have hk3 : k = sp := by omega
      rw [hk3, hc0]; omega

public theorem bnb_nodes_lt_budget_of_open {p nodes maxNodes : Nat}
    {stk : List (Fin p → NodeState)}
    (hinv : nodes + stackPotential stk ≤ 2 ^ (p + 1) - 1)
    (hopen : stk ≠ []) (hbud : 2 ^ (p + 1) - 1 ≤ maxNodes) :
    nodes < maxNodes := by
  have hpos := stackPotential_pos_of_ne_nil hopen
  omega

/-! ## 2. Strongly-Convex Primal Suboptimality → Residual Dual Gap & Dual Lipschitz -/

private theorem rat_lt_of_lt_of_le {a b c : Rat} (h1 : a < b) (h2 : b ≤ c) : a < c := by grind

private theorem rat_mul_le_mul {a b c d : Rat} (ha : 0 ≤ a) (hc : 0 ≤ c)
    (hab : a ≤ b) (hcd : c ≤ d) : a * c ≤ b * d := by
  have h1 := Rat.mul_le_mul_of_nonneg_right hab hc
  have h2 := Rat.mul_le_mul_of_nonneg_left hcd (by grind : 0 ≤ b)
  grind

public theorem bwen_obj_nonneg {m p : Nat} (B : BwenProblem m p)
    (hlamNN : ∀ j, 0 ≤ B.lamPos j ∧ 0 ≤ B.lamNeg j) (β : RVec p) :
    0 ≤ B.obj β := by
  unfold BwenProblem.obj
  have h1 : 0 ≤ (1 / 2) * normSq (B.res β) :=
    Rat.mul_nonneg (rat_div_nonneg (by decide) (by decide)) (normSq_nonneg _)
  have h2 : 0 ≤ finSum (fun j => B.penCoord j (β j)) :=
    finSum_nonneg fun j => by
      unfold BwenProblem.penCoord ratPosPart ratNegPart
      have hpos : 0 ≤ (if 0 ≤ β j then β j else 0) := by split <;> grind
      have hneg : 0 ≤ (if β j ≤ 0 then -β j else 0) := by split <;> grind
      have ha := Rat.mul_nonneg (hlamNN j).1 hpos
      have hb := Rat.mul_nonneg (hlamNN j).2 hneg
      have hc := Rat.mul_nonneg (rat_div_nonneg (B.hrho j) (by decide : (0 : Rat) < 2))
        (ratSq_nonneg (β j))
      grind
  grind

private theorem ratPosPart_convex (a b τ : Rat) (hτ0 : 0 ≤ τ) (hτ1 : τ ≤ 1) :
    ratPosPart ((1 - τ) * a + τ * b) ≤ (1 - τ) * ratPosPart a + τ * ratPosPart b := by
  unfold ratPosPart
  have ha : a ≤ (if 0 ≤ a then a else 0) := by split <;> grind
  have hb : b ≤ (if 0 ≤ b then b else 0) := by split <;> grind
  have ha0 : 0 ≤ (if 0 ≤ a then a else 0) := by split <;> grind
  have hb0 : 0 ≤ (if 0 ≤ b then b else 0) := by split <;> grind
  have h1 := Rat.mul_le_mul_of_nonneg_left ha (by grind : 0 ≤ 1 - τ)
  have h2 := Rat.mul_le_mul_of_nonneg_left hb hτ0
  have h3 := Rat.mul_nonneg (by grind : 0 ≤ 1 - τ) ha0
  have h4 := Rat.mul_nonneg hτ0 hb0
  split <;> grind

private theorem ratNegPart_convex (a b τ : Rat) (hτ0 : 0 ≤ τ) (hτ1 : τ ≤ 1) :
    ratNegPart ((1 - τ) * a + τ * b) ≤ (1 - τ) * ratNegPart a + τ * ratNegPart b := by
  unfold ratNegPart
  have ha : -a ≤ (if a ≤ 0 then -a else 0) := by split <;> grind
  have hb : -b ≤ (if b ≤ 0 then -b else 0) := by split <;> grind
  have ha0 : 0 ≤ (if a ≤ 0 then -a else 0) := by split <;> grind
  have hb0 : 0 ≤ (if b ≤ 0 then -b else 0) := by split <;> grind
  have h1 := Rat.mul_le_mul_of_nonneg_left ha (by grind : 0 ≤ 1 - τ)
  have h2 := Rat.mul_le_mul_of_nonneg_left hb hτ0
  have h3 := Rat.mul_nonneg (by grind : 0 ≤ 1 - τ) ha0
  have h4 := Rat.mul_nonneg hτ0 hb0
  split <;> grind

private theorem ratSq_convex (a b τ : Rat) (hτ0 : 0 ≤ τ) (hτ1 : τ ≤ 1) :
    ratSq ((1 - τ) * a + τ * b) ≤ (1 - τ) * ratSq a + τ * ratSq b := by
  have hnn : 0 ≤ τ * (1 - τ) * ratSq (a - b) :=
    Rat.mul_nonneg (Rat.mul_nonneg hτ0 (by grind)) (ratSq_nonneg _)
  unfold ratSq at hnn ⊢; grind

public theorem bwen_penCoord_convex {m p : Nat} (B : BwenProblem m p)
    (hlamNN : ∀ j, 0 ≤ B.lamPos j ∧ 0 ≤ B.lamNeg j) (j : Fin p) (a b τ : Rat)
    (hτ0 : 0 ≤ τ) (hτ1 : τ ≤ 1) :
    B.penCoord j ((1 - τ) * a + τ * b) ≤ (1 - τ) * B.penCoord j a + τ * B.penCoord j b := by
  unfold BwenProblem.penCoord
  have h1 := Rat.mul_le_mul_of_nonneg_left (ratPosPart_convex a b τ hτ0 hτ1) (hlamNN j).1
  have h2 := Rat.mul_le_mul_of_nonneg_left (ratNegPart_convex a b τ hτ0 hτ1) (hlamNN j).2
  have h3 := Rat.mul_le_mul_of_nonneg_left (ratSq_convex a b τ hτ0 hτ1)
    (rat_div_nonneg (B.hrho j) (by decide : (0 : Rat) < 2))
  grind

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
    dsimp only [Δ]; rw [hconj]; grind
  have hquad : (B.rho j / 2) * ratSq (β j - zStar) ≤ Δ := by
    have hex := BwenProblem.scalar_clamped_soft_excess hρ (B.hlam j) (B.hbox j) (hβ j) (g := v)
    rw [hΔeq]; unfold BwenProblem.penCoord; dsimp only [zStar] at hex ⊢; grind
  have hcurvPos : 0 < B.curv j := B.curv_pos j
  have hcolNN : 0 ≤ B.colSq j := normSq_nonneg _
  let τ : Rat := B.rho j / (2 * B.curv j)
  have hτ0 : 0 ≤ τ := rat_div_nonneg (Rat.le_of_lt hρ) (by grind)
  have hτHalf : τ ≤ 1 / 2 := by
    dsimp only [τ]; rw [rat_div_le_iff (by grind : 0 < 2 * B.curv j)]
    unfold BwenProblem.curv; grind
  have hτ1 : τ ≤ 1 := by grind
  let zτ := (1 - τ) * β j + τ * zStar
  have hzτBox : B.lo j ≤ zτ ∧ zτ ≤ B.hi j := by
    have hlo1 := Rat.mul_le_mul_of_nonneg_left (hβ j).1 (by grind : 0 ≤ 1 - τ)
    have hlo2 := Rat.mul_le_mul_of_nonneg_left hzStarBox.1 hτ0
    have hhi1 := Rat.mul_le_mul_of_nonneg_left (hβ j).2 (by grind : 0 ≤ 1 - τ)
    have hhi2 := Rat.mul_le_mul_of_nonneg_left hzStarBox.2 hτ0
    dsimp only [zτ]; grind
  have hmin := B.coordTarget_is_coord_min β j hzτBox
  have hsub := B.obj_setCoord_sub β j zτ
  have hgainGe : B.coordGain β j ≥
      v * (zτ - β j) - (B.penCoord j zτ - B.penCoord j (β j)) -
        (B.colSq j / 2) * ratSq (zτ - β j) := by
    unfold BwenProblem.coordGain; dsimp only [v] at hsub ⊢; grind
  have hcvx := bwen_penCoord_convex B hlamNN j (β j) zStar τ hτ0 hτ1
  have hdiffEq : zτ - β j = τ * (zStar - β j) := by dsimp only [zτ]; grind
  have hsqEq : ratSq (zτ - β j) = ratSq τ * ratSq (β j - zStar) := by
    rw [hdiffEq]; unfold ratSq; grind
  have hlinGe : v * (zτ - β j) - (B.penCoord j zτ - B.penCoord j (β j)) ≥ τ * Δ := by
    rw [hΔeq]; dsimp only [zτ] at hcvx ⊢; grind
  have hsqBd : ratSq (β j - zStar) ≤ (2 / B.rho j) * Δ := by
    have hm := Rat.mul_le_mul_of_nonneg_left hquad (rat_div_nonneg (by decide : (0 : Rat) ≤ 2) hρ)
    have hl : (2 / B.rho j) * ((B.rho j / 2) * ratSq (β j - zStar)) = ratSq (β j - zStar) := by
      have hne : B.rho j ≠ 0 := by grind
      grind
    rw [hl] at hm; exact hm
  have hpenQuad : (B.colSq j / 2) * ratSq (zτ - β j) ≤
      (B.colSq j / B.rho j) * ratSq τ * Δ := by
    rw [hsqEq]
    have hcoeff : 0 ≤ (B.colSq j / 2) * ratSq τ :=
      Rat.mul_nonneg (rat_div_nonneg hcolNN (by decide : (0 : Rat) < 2)) (ratSq_nonneg τ)
    have hm := Rat.mul_le_mul_of_nonneg_left hsqBd hcoeff
    have halg : (B.colSq j / 2) * ratSq τ * ((2 / B.rho j) * Δ) =
        (B.colSq j / B.rho j) * ratSq τ * Δ := by
      have hne : B.rho j ≠ 0 := by grind
      grind
    rw [← halg]; grind
  have hcoefGe : τ / 2 ≤ τ - (B.colSq j / B.rho j) * ratSq τ := by
    have h1 : (B.colSq j / B.rho j) * τ ≤ 1 / 2 := by
      dsimp only [τ]
      have heq : (B.colSq j / B.rho j) * (B.rho j / (2 * B.curv j)) =
          B.colSq j / (2 * B.curv j) := by
        have hne1 : B.rho j ≠ 0 := by grind
        have hne2 : B.curv j ≠ 0 := by grind
        grind
      rw [heq, rat_div_le_iff (by grind : 0 < 2 * B.curv j)]
      unfold BwenProblem.curv; grind
    have h2 := Rat.mul_le_mul_of_nonneg_right h1 hτ0
    unfold ratSq; grind
  have hΔnn : 0 ≤ Δ := Rat.le_trans
    (Rat.mul_nonneg (rat_div_nonneg (Rat.le_of_lt hρ) (by decide : (0 : Rat) < 2))
      (ratSq_nonneg _)) hquad
  have hstep1 : (τ / 2) * Δ ≤ B.coordGain β j := by
    have hm := Rat.mul_le_mul_of_nonneg_right hcoefGe hΔnn
    grind
  have hinvPos : 0 < 4 * B.curv j / B.rho j := rat_div_pos (by grind) hρ
  have hmul := Rat.mul_le_mul_of_nonneg_left hstep1 (Rat.le_of_lt hinvPos)
  have hcancel : (4 * B.curv j / B.rho j) * ((τ / 2) * Δ) = Δ := by
    dsimp only [τ]
    have hne1 : B.rho j ≠ 0 := by grind
    have hne2 : B.curv j ≠ 0 := by grind
    have h1 : (4 * B.curv j / B.rho j) * (B.rho j / (2 * B.curv j) / 2) = 1 := by
      have h2 : (4 * B.curv j / B.rho j) * (B.rho j / (2 * B.curv j)) = 2 := by
        calc (4 * B.curv j / B.rho j) * (B.rho j / (2 * B.curv j))
            = (4 * B.curv j * B.rho j) / (B.rho j * (2 * B.curv j)) := by grind
          _ = 2 := by grind
      grind
    calc (4 * B.curv j / B.rho j) * ((B.rho j / (2 * B.curv j) / 2) * Δ)
        = ((4 * B.curv j / B.rho j) * (B.rho j / (2 * B.curv j) / 2)) * Δ := by grind
      _ = 1 * Δ := by rw [h1]
      _ = Δ := by grind
  rw [hcancel] at hmul; exact hmul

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
    rw [finSum_congr (g := fun _ => (0 : Rat)) (fun i => by grind), finSum_zero]
  have hterm : ∀ j : Fin p,
      B.penCoord j (β j) + B.conjCoord j (B.xtVec (B.res β) j) - β j * B.xtVec (B.res β) j ≤
        (4 * cMax / ρMin) * eps := by
    intro j
    have hρj : 0 < B.rho j := rat_lt_of_lt_of_le hρPos (hρLo j)
    have h1 := bwen_coord_dual_gap_le_coordGain B hlamNN hβ j hρj
    have hgainLe : B.coordGain β j ≤ eps :=
      hsub _ (B.setCoord_boxFeas hβ j (B.coordTarget_boxFeas β j))
    have hgainNN := B.coordGain_nonneg hβ j
    have hc1 : 4 * B.curv j / B.rho j ≤ 4 * cMax / ρMin := by
      have hnum : 4 * B.curv j ≤ 4 * cMax := by have := hcMax j; grind
      have hinv := rat_one_div_le_one_div hρPos (hρLo j)
      have hm := rat_mul_le_mul (by have := B.curv_pos j; grind : 0 ≤ 4 * B.curv j)
        (rat_div_nonneg (by decide : (0 : Rat) ≤ 1) hρj) hnum hinv
      have he1 : 4 * B.curv j * (1 / B.rho j) = 4 * B.curv j / B.rho j := by grind
      have he2 : 4 * cMax * (1 / ρMin) = 4 * cMax / ρMin := by grind
      rwa [he1, he2] at hm
    have hcMaxNN : 0 ≤ 4 * cMax / ρMin :=
      rat_div_nonneg (by have := B.curv_pos j; have := hcMax j; grind) hρPos
    have h2 := Rat.mul_le_mul_of_nonneg_right hc1 hgainNN
    have h3 := Rat.mul_le_mul_of_nonneg_left hgainLe hcMaxNN
    change B.penCoord j (β j) + B.conjCoord j (B.corr β j) - β j * B.corr β j ≤ _
    grind
  have hsum : finSum (fun j => B.penCoord j (β j) + B.conjCoord j (B.xtVec (B.res β) j) -
        β j * B.xtVec (B.res β) j) ≤ (p : Rat) * ((4 * cMax / ρMin) * eps) := by
    rw [← finSum_const (n := p)]
    exact finSum_le hterm
  have halg : (p : Rat) * ((4 * cMax / ρMin) * eps) = (4 * (p : Rat) * cMax / ρMin) * eps := by
    have hne : ρMin ≠ 0 := by grind
    grind
  unfold BwenProblem.dualGap at hdec; rw [hres0] at hdec; grind

/-- `M_β`-Lipschitz continuity of the 1D Fenchel conjugate `B.conjCoord j` on finite boxes. -/
public theorem bwen_conjCoord_lipschitz {m p : Nat} (B : BwenProblem m p)
    {M_β : Rat} (hMβ : 0 ≤ M_β)
    (hbox : ∀ j, (B.lo j).abs ≤ M_β ∧ (B.hi j).abs ≤ M_β)
    (j : Fin p) (hρ : 0 < B.rho j) (v1 v2 : Rat) :
    B.conjCoord j v1 - B.conjCoord j v2 ≤ M_β * (v1 - v2).abs := by
  let z1 := ratClamp (B.lo j) (B.hi j) (ratSoftAsym (B.lamPos j) (B.lamNeg j) v1 / B.rho j)
  have hz1 : B.lo j ≤ z1 ∧ z1 ≤ B.hi j := ratClamp_mem (B.hbox j)
  have hc1 : B.conjCoord j v1 = v1 * z1 - B.penCoord j z1 := by
    unfold BwenProblem.conjCoord; simp [hρ, z1]
  have hf2 := B.penCoord_fenchel_ineq j v2 hz1
  have hz1Abs : z1.abs ≤ M_β := by
    have ⟨hlo, hhi⟩ := hbox j
    rw [rat_abs_le_iff] at hlo hhi ⊢; grind
  have h1 := rat_le_abs ((v1 - v2) * z1)
  rw [rat_abs_mul] at h1
  have h2 := Rat.mul_le_mul_of_nonneg_left hz1Abs (rat_abs_nonneg (v1 - v2))
  have _ := hMβ; grind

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
    rw [show B.y i + -(finSum fun j => B.X i j * β j) = B.y i - finSum (fun j => B.X i j * β j) by
      grind, rat_abs_neg] at htri
    have hl1 := finSum_abs_le_l1 (fun j => B.X i j * β j)
    unfold l1Norm at hl1
    have hsum : finSum (fun j => (B.X i j * β j).abs) ≤ (p : Rat) * (R.M_X * R.M_β) := by
      rw [← finSum_const (n := p)]
      refine finSum_le fun j => ?_
      rw [rat_abs_mul]
      exact rat_mul_le_mul (rat_abs_nonneg _) (rat_abs_nonneg _) (R.hX i j) (R.boxFeas_abs_le hβ j)
    have := R.hy i; unfold BwenBoxRegime.M_r; grind
  have hyt : dot B.y (B.res β) - dot B.y θ ≤ (m : Rat) * R.M_y * δr := by
    unfold dot; rw [← finSum_sub]
    have hconst : (m : Rat) * R.M_y * δr = (m : Rat) * (R.M_y * δr) := by grind
    rw [hconst, ← finSum_const (n := m)]
    refine finSum_le fun i => ?_
    have heq : B.y i * B.res β i - B.y i * θ i = B.y i * (B.res β i - θ i) := by grind
    rw [heq]
    have h1 := rat_le_abs (B.y i * (B.res β i - θ i))
    rw [rat_abs_mul, show (B.res β i - θ i).abs = (θ i - B.res β i).abs by
      rw [← rat_abs_neg]; congr 1; grind] at h1
    have h2 := rat_mul_le_mul (rat_abs_nonneg _) (rat_abs_nonneg _) (R.hy i) (hθErr i)
    grind
  have htt : (1 / 2) * normSq θ - (1 / 2) * normSq (B.res β) ≤ (m : Rat) * MrHat * δr := by
    have hhalfSub : (1 / 2) * normSq θ - (1 / 2) * normSq (B.res β) =
        (1 / 2) * (normSq θ - normSq (B.res β)) := by grind
    rw [hhalfSub]
    unfold normSq; rw [← finSum_sub]
    have hsum : finSum (fun i => ratSq (θ i) - ratSq (B.res β i)) ≤
        (m : Rat) * (2 * MrHat * δr) := by
      rw [← finSum_const (n := m)]
      refine finSum_le fun i => ?_
      have heq : ratSq (θ i) - ratSq (B.res β i) = (θ i - B.res β i) * (θ i + B.res β i) := by
        unfold ratSq; grind
      rw [heq]
      have h1 := rat_le_abs ((θ i - B.res β i) * (θ i + B.res β i))
      rw [rat_abs_mul] at h1
      have hθAbs : (θ i).abs ≤ MrHat := by
        have htri := rat_abs_add_le (θ i - B.res β i) (B.res β i)
        rw [show θ i - B.res β i + B.res β i = θ i by grind] at htri
        have := hθErr i; have := hResBd i; grind
      have haddAbs : (θ i + B.res β i).abs ≤ 2 * MrHat := by
        have htri := rat_abs_add_le (θ i) (B.res β i)
        have := hResBd i; grind
      have h2 := rat_mul_le_mul (rat_abs_nonneg _) (rat_abs_nonneg _) (hθErr i) haddAbs
      grind
    grind
  have hconj : finSum (fun j => B.conjCoord j (B.xtVec θ j)) -
      finSum (fun j => B.conjCoord j (B.xtVec (B.res β) j)) ≤
      (p : Rat) * ((m : Rat) * R.M_X * R.M_β * δr) := by
    rw [← finSum_sub, ← finSum_const (n := p)]
    refine finSum_le fun j => ?_
    have hρj : 0 < B.rho j := rat_lt_of_lt_of_le hρPos (R.hrhoLo j)
    have hlip := bwen_conjCoord_lipschitz B R.hMβ R.hbox j hρj (B.xtVec θ j) (B.xtVec (B.res β) j)
    have hxt : (B.xtVec θ j - B.xtVec (B.res β) j).abs ≤ (m : Rat) * R.M_X * δr := by
      unfold BwenProblem.xtVec dot BwenProblem.col; rw [← finSum_sub]
      have hc : finSum (fun i => B.X i j * θ i - B.X i j * B.res β i) =
          finSum (fun i => B.X i j * (θ i - B.res β i)) := finSum_congr fun i => by grind
      rw [hc]
      refine Rat.le_trans (finSum_abs_le_l1 _) ?_
      have hconst : (m : Rat) * R.M_X * δr = (m : Rat) * (R.M_X * δr) := by grind
      rw [hconst, ← finSum_const (n := m)]
      refine finSum_le fun i => ?_
      rw [rat_abs_mul]
      exact rat_mul_le_mul (rat_abs_nonneg _) (rat_abs_nonneg _) (R.hX i j) (hθErr i)
    have hm := Rat.mul_le_mul_of_nonneg_left hxt R.hMβ
    grind
  have hMrLe : R.M_y + (p : Rat) * R.M_X * R.M_β ≤ MrHat := by
    unfold BwenBoxRegime.M_r at hMrHat; grind
  have hmδ : 0 ≤ (m : Rat) * δr := Rat.mul_nonneg (Rat.natCast_nonneg (a := m)) hδrNN
  have hcomb := Rat.mul_le_mul_of_nonneg_right hMrLe hmδ
  unfold BwenProblem.dualObj; grind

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
  omega

private theorem f64Sign_iff_ge_2_63 (b : BitVec 64) : f64Sign b = true ↔ 2 ^ 63 ≤ b.toNat := by
  unfold f64Sign
  rw [BitVec.getLsbD, Nat.testBit, Nat.shiftRight_eq_div_pow]
  have hlt64 : b.toNat < 2 ^ 64 := b.isLt
  have hmod : b.toNat / 2 ^ 63 = 0 ∨ b.toNat / 2 ^ 63 = 1 := by omega
  rcases hmod with h0 | h1
  · simp [h0]; omega
  · simp [h1]; omega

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
  have h252 : 0 < 2 ^ 52 := Nat.two_pow_pos 52
  by_cases hcarry : f64Mant a + 1 < 2 ^ 52
  · have hexp : f64Exp b = f64Exp a := by omega
    have hmant : f64Mant b = f64Mant a + 1 := by omega
    unfold f64MagRat f64UlpRat
    rw [hexp, hmant]
    by_cases h0 : (f64Exp a == 0) = true
    · simp only [h0, ↓reduceIte, Rat.natCast_add]
      have h1 : ((1 : Nat) : Rat) = 1 := rfl
      rw [h1]; exact ⟨by grind, by grind⟩
    · simp only [h0, Bool.false_eq_true, ↓reduceIte, Rat.natCast_add]
      have h1 : ((1 : Nat) : Rat) = 1 := rfl
      rw [h1]; exact ⟨by grind, by grind⟩
  · have hma : f64Mant a = 2 ^ 52 - 1 := by omega
    have hmb : f64Mant b = 0 := by omega
    have hexp : f64Exp b = f64Exp a + 1 := by omega
    unfold f64MagRat f64UlpRat
    rw [hexp, hma, hmb]
    have hne : ((f64Exp a + 1) == 0) = false := by simp
    simp only [hne, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
    by_cases h0 : (f64Exp a == 0) = true
    · have ha0 : f64Exp a = 0 := beq_iff_eq.mp h0
      simp only [ha0]
      have he1 : (((0 + 1 : Nat) : Int) - 1075) = -1074 := by decide
      rw [he1]
      have hcast : ((2 ^ 52 - 1 : Nat) : Rat) + 1 = ((2 ^ 52 : Nat) : Rat) :=
        (Rat.natCast_add (2 ^ 52 - 1) 1).symm.trans
          (congrArg (fun k : Nat => (k : Rat)) (by decide : (2 ^ 52 - 1) + 1 = 2 ^ 52))
      grind
    · have haPos : 0 < f64Exp a := by
        have : f64Exp a ≠ 0 := by simpa using h0
        omega
      simp only [h0, Bool.false_eq_true, ↓reduceIte]
      have he2 : (((f64Exp a + 1 : Nat) : Int) - 1075) = ((f64Exp a : Int) - 1075) + 1 := by omega
      rw [he2, pow2Z_add_one]
      have hcast : ((2 ^ 52 + (2 ^ 52 - 1) : Nat) : Rat) + 1 = 2 * ((2 ^ 52 : Nat) : Rat) :=
        (Rat.natCast_add (2 ^ 52 + (2 ^ 52 - 1)) 1).symm.trans
          ((congrArg (fun k : Nat => (k : Rat))
              (by decide : (2 ^ 52 + (2 ^ 52 - 1)) + 1 = 2 * 2 ^ 52)).trans
            (Rat.natCast_mul 2 (2 ^ 52)))
      have hpos := pow2Z_pos ((f64Exp a : Int) - 1075)
      grind

/-- Exact 1-ULP step upper bound for `f64NextUp` (`<= std3`):
for EVERY finite `b` with finite `f64NextUp b`,
`f64ValRat (f64NextUp b) - f64ValRat b ≤ f64UlpRat b`. -/
public theorem f64ValRat_nextUp_sub_le {b : BitVec 64}
    (hbFin : f64IsFinite b = true) (hupFin : f64IsFinite (f64NextUp b) = true) :
    f64ValRat (f64NextUp b) - f64ValRat b ≤ f64UlpRat b := by
  have hnotNan : ¬(0x7FF0000000000000#64 < (b &&& 0x7FFFFFFFFFFFFFFF#64)) := by
    have hexp : f64Exp b < 2047 := (f64IsFinite_iff_exp_lt b).mp hbFin
    have hmant := f64Mant_lt_2_52 b
    intro hlt
    have hv : 0x7FF0000000000000 < (b &&& 0x7FFFFFFFFFFFFFFF#64).toNat := hlt
    rw [f64Exp_mant_of_toNat] at hv
    have : 0x7FF0000000000000 = 2047 * 2 ^ 52 := by decide
    omega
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
    have he0 : f64Exp b = 0 := by omega
    have hm0 : f64Mant b = 0 := by omega
    have hvb : f64ValRat b = 0 := by
      unfold f64ValRat f64MagRat; rw [he0, hm0]; simp
    have hu : f64UlpRat b = pow2Z (-1074) := by unfold f64UlpRat; rw [he0]; simp
    have h1 : f64ValRat 1#64 = pow2Z (-1074) := by
      unfold f64ValRat f64Sign f64MagRat f64Exp f64Mant; simp
    rw [hvb, hu, h1]; grind
  · simp only [hz, Bool.false_eq_true, ↓reduceIte] at hupFin ⊢
    have habsPos : 0 < (b &&& 0x7FFFFFFFFFFFFFFF#64).toNat := by
      by_cases h0 : (b &&& 0x7FFFFFFFFFFFFFFF#64) = 0#64
      · exact absurd (beq_iff_eq.mpr h0) hz
      · have hne : (b &&& 0x7FFFFFFFFFFFFFFF#64).toNat ≠ 0 := fun ht =>
          h0 (BitVec.eq_of_toNat_eq ht)
        omega
    by_cases hs : f64Sign b = true
    · simp only [hs, ↓reduceIte]
      have hbge : 2 ^ 63 ≤ b.toNat := (f64Sign_iff_ge_2_63 b).mp hs
      have hlt64 : b.toNat < 2 ^ 64 := b.isLt
      have hpred : (b - 1#64).toNat = b.toNat - 1 := by rw [BitVec.toNat_sub]; simp; omega
      have hs' : f64Sign (b - 1#64) = true := by
        rw [f64Sign_iff_ge_2_63, hpred]; rw [habsMod b] at habsPos; omega
      have hstep : (b &&& 0x7FFFFFFFFFFFFFFF#64).toNat =
          ((b - 1#64) &&& 0x7FFFFFFFFFFFFFFF#64).toNat + 1 := by
        rw [habsMod b, habsMod (b - 1#64), hpred]
        rw [habsMod b] at habsPos; omega
      have hdiff := (f64MagRat_succ_sub_le hstep).2
      unfold f64ValRat; simp only [hs, hs', ↓reduceIte]; grind
    · have hsf : f64Sign b = false := Bool.eq_false_iff.mpr hs
      simp only [hsf, Bool.false_eq_true, ↓reduceIte] at hupFin ⊢
      have hblt : b.toNat < 2 ^ 63 := by
        by_cases hge : 2 ^ 63 ≤ b.toNat
        · exact absurd ((f64Sign_iff_ge_2_63 b).mpr hge) hs
        · omega
      have hsucc : (b + 1#64).toNat = b.toNat + 1 := by rw [BitVec.toNat_add]; simp; omega
      have hexp' : f64Exp (b + 1#64) < 2047 := (f64IsFinite_iff_exp_lt _).mp hupFin
      have hs' : f64Sign (b + 1#64) = false := by
        by_cases hst : f64Sign (b + 1#64) = true
        · exfalso
          have hge := (f64Sign_iff_ge_2_63 (b + 1#64)).mp hst
          have hexpB : f64Exp b < 2047 := (f64IsFinite_iff_exp_lt b).mp hbFin
          have hmantB := f64Mant_lt_2_52 b
          have hmEq := f64Exp_mant_of_toNat (b := b)
          rw [habsMod b, Nat.mod_eq_of_lt hblt] at hmEq
          have : 2047 * 2 ^ 52 < 2 ^ 63 := by decide
          omega
        · exact Bool.eq_false_iff.mpr hst
      have hblt' : (b + 1#64).toNat < 2 ^ 63 := by
        by_cases hge : 2 ^ 63 ≤ (b + 1#64).toNat
        · exact absurd ((f64Sign_iff_ge_2_63 _).mpr hge) (by simp [hs'])
        · omega
      have hstep : ((b + 1#64) &&& 0x7FFFFFFFFFFFFFFF#64).toNat =
          (b &&& 0x7FFFFFFFFFFFFFFF#64).toNat + 1 := by
        rw [habsMod (b + 1#64), habsMod b, Nat.mod_eq_of_lt hblt', Nat.mod_eq_of_lt hblt, hsucc]
      have hdiff := (f64MagRat_succ_sub_le hstep).1
      unfold f64ValRat; simp only [hsf, hs', Bool.false_eq_true, ↓reduceIte]; exact hdiff

public theorem f64ValRat_nextUp_le_mixed {b : BitVec 64}
    (hbFin : f64IsFinite b = true) (hupFin : f64IsFinite (f64NextUp b) = true) :
    f64ValRat (f64NextUp b) - f64ValRat b ≤ 2 * u64 * (f64ValRat b).abs + 2 * eta64 := by
  have h1 := f64ValRat_nextUp_sub_le hbFin hupFin
  have h2 := half_ulp_le_mixed b
  grind

public theorem f64ValRat_sub_nextDn_le_mixed {b : BitVec 64}
    (hbFin : f64IsFinite b = true) (hdnFin : f64IsFinite (f64NextDn b) = true) :
    f64ValRat b - f64ValRat (f64NextDn b) ≤ 2 * u64 * (f64ValRat b).abs + 2 * eta64 := by
  let nb := b ^^^ 0x8000000000000000#64
  have hnbFin : f64IsFinite nb = true := by dsimp only [nb]; rwa [f64IsFinite_fneg]
  have hupFin : f64IsFinite (f64NextUp nb) = true := by
    unfold f64NextDn at hdnFin; dsimp only [nb]; rwa [f64IsFinite_fneg] at hdnFin
  have h := f64ValRat_nextUp_le_mixed hnbFin hupFin
  unfold f64NextDn; dsimp only [nb] at h ⊢
  rw [f64ValRat_neg, rat_abs_neg] at h
  rw [f64ValRat_neg]; grind

/-- Combining RN-even `MixedRnErr` with `f64NextUp` gives outward upper bound
`x + 4 u |x| + 4 η`. -/
public theorem nextUp_mixed_of_rn {x : Rat} {z : BitVec 64}
    (hzFin : f64IsFinite z = true) (hupFin : f64IsFinite (f64NextUp z) = true)
    (hrn : MixedRnErr u64 eta64 x (f64ValRat z)) :
    f64ValRat (f64NextUp z) ≤ x + 4 * u64 * x.abs + 4 * eta64 := by
  have hstep := f64ValRat_nextUp_le_mixed hzFin hupFin
  unfold MixedRnErr at hrn
  have hzAbs : (f64ValRat z).abs ≤ (1 + u64) * x.abs + eta64 := by
    have htri := rat_abs_add_le (f64ValRat z - x) x
    rw [show f64ValRat z - x + x = f64ValRat z by grind] at htri; grind
  have huHalf : u64 ≤ 1 / 2 := by
    unfold u64; rw [← pow2Z_neg_one]; exact pow2Z_le_of_le (by omega)
  have h1 := Rat.mul_le_mul_of_nonneg_left hzAbs (by have := u64_pos; grind : 0 ≤ 2 * u64)
  have h2 := Rat.mul_le_mul_of_nonneg_right (show 2 * u64 * (1 + u64) ≤ 3 * u64 by
    have := Rat.mul_le_mul_of_nonneg_left huHalf (Rat.le_of_lt u64_pos); grind) (rat_abs_nonneg x)
  have h3 := Rat.mul_le_mul_of_nonneg_right (show 2 * u64 ≤ 1 by grind) (Rat.le_of_lt eta64_pos)
  rw [rat_abs_le_iff] at hrn; grind

/-- Combining RN-even `MixedRnErr` with `f64NextDn` gives outward lower bound
`x - (4 u |x| + 4 η)`. -/
public theorem nextDn_mixed_of_rn {x : Rat} {z : BitVec 64}
    (hzFin : f64IsFinite z = true) (hdnFin : f64IsFinite (f64NextDn z) = true)
    (hrn : MixedRnErr u64 eta64 x (f64ValRat z)) :
    x - (4 * u64 * x.abs + 4 * eta64) ≤ f64ValRat (f64NextDn z) := by
  have hstep := f64ValRat_sub_nextDn_le_mixed hzFin hdnFin
  unfold MixedRnErr at hrn
  have hzAbs : (f64ValRat z).abs ≤ (1 + u64) * x.abs + eta64 := by
    have htri := rat_abs_add_le (f64ValRat z - x) x
    rw [show f64ValRat z - x + x = f64ValRat z by grind] at htri; grind
  have huHalf : u64 ≤ 1 / 2 := by
    unfold u64; rw [← pow2Z_neg_one]; exact pow2Z_le_of_le (by omega)
  have h1 := Rat.mul_le_mul_of_nonneg_left hzAbs (by have := u64_pos; grind : 0 ≤ 2 * u64)
  have h2 := Rat.mul_le_mul_of_nonneg_right (show 2 * u64 * (1 + u64) ≤ 3 * u64 by
    have := Rat.mul_le_mul_of_nonneg_left huHalf (Rat.le_of_lt u64_pos); grind) (rat_abs_nonneg x)
  have h3 := Rat.mul_le_mul_of_nonneg_right (show 2 * u64 ≤ 1 by grind) (Rat.le_of_lt eta64_pos)
  rw [rat_abs_le_iff] at hrn; grind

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
      fun i => by
        rw [finSum_congr (g := fun _ => (0 : Rat)) (fun _ => by grind), finSum_zero]
    have hpen : finSum (fun j : Fin p =>
        (leafBwenProb P a).lamPos j * (if (0 : Rat) ≤ 0 then 0 else 0) +
        (leafBwenProb P a).lamNeg j * (if (0 : Rat) ≤ 0 then -0 else 0) +
        ((leafBwenProb P a).rho j / 2) * ratSq 0) = 0 := by
      rw [finSum_congr (g := fun _ => (0 : Rat)) (fun _ => by unfold ratSq; simp; grind),
        finSum_zero]
    have hfit : finSum (fun i : Fin n =>
        ratSq ((leafBwenProb P a).y i - finSum (fun j => (leafBwenProb P a).X i j * 0))) ≤
        (n : Rat) * ratSq R.M_y := by
      rw [← finSum_const (n := n)]
      refine finSum_le fun i => ?_
      rw [hmv i, show (leafBwenProb P a).y i - 0 = P.y i by dsimp [leafBwenProb]; grind]
      refine rat_sq_le_sq_of_abs_le ?_
      rw [rat_abs_eq R.M_y]; simp [R.hMy, R.hy i]
    rw [hpen]; grind
  grind

public theorem l0LeafIterBound_hit {n p : Nat} {B : BwenProblem n p}
    (R : BwenBoxRegime B) (hρPos : 0 < R.ρMin) (hcMaxPos : 0 < R.c_max)
    {M_lam0 tol : Rat} {K : Nat}
    (hFloor : l0LeafFpFloor R M_lam0 < tol)
    (hK : l0LeafIterBound R M_lam0 tol ≤ K) :
    let scale := (1 + 4 * u64) * (4 * (p : Rat) * R.c_max / R.ρMin)
    scale * (ratPow (bwenCycleFactorQ p R.ρMin R.L) K * l0LeafH0 R) +
      l0LeafFpFloor R M_lam0 ≤ tol := by
  intro scale
  have hpPos : (0 : Rat) < (p : Rat) := Rat.natCast_pos.mpr (by have := R.hDims; omega)
  have h1uPos : (0 : Rat) < 1 + 4 * u64 := by have := u64_pos; grind
  have hscalePos : 0 < scale :=
    rat_mul_pos h1uPos (rat_div_pos (rat_mul_pos (rat_mul_pos (by decide) hpPos) hcMaxPos) hρPos)
  let c := bwenCycleRatioC p R.ρMin R.L
  let q := bwenCycleFactorQ p R.ρMin R.L
  let fl := l0LeafFpFloor R M_lam0
  let margin := (tol - fl) / scale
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
  have hqK_le : ratPow q K * l0LeafH0 R ≤ margin := by
    by_cases hSmall : l0LeafH0 R ≤ margin
    · have hle1 := ratPow_le_one hq0 (Rat.le_of_lt hq1) K
      have hm := Rat.mul_le_mul_of_nonneg_right hle1 hH0nn; grind
    · have hK' : (if (margin ≤ 0 || l0LeafH0 R ≤ margin) then 0
          else max 1 (ratCeilNat (c * (l0LeafH0 R / margin)))) ≤ K := hK
      have hnot1 : ¬(margin ≤ 0) := by grind
      simp only [hnot1, hSmall, decide_false, Bool.or_false, Bool.false_eq_true, ↓reduceIte] at hK'
      by_cases hc0 : c = 0
      · have hqZ : q = 0 := by
          have hqe : q = c / (1 + c) := rfl
          rw [hqe, hc0]; grind
        cases K with
        | zero => omega
        | succ k =>
          rw [ratPow_succ, hqZ]
          have : (0 : Rat) * ratPow 0 k * l0LeafH0 R = 0 := by grind
          grind
      · have hcPos : 0 < c := by grind
        have hqPos : 0 < q := rat_div_pos hcPos h1cPos
        have hBern := ratPow_le_inv_bernoulli hqPos hq1 K
        have h1q_q : (1 - q) / q = 1 / c := by
          dsimp only [q, bwenCycleFactorQ]
          have : 1 + c ≠ 0 := by grind
          have : c ≠ 0 := by grind
          grind
        rw [h1q_q] at hBern
        have hK_ge : c * (l0LeafH0 R / margin) ≤ (K : Rat) :=
          Rat.le_trans (rat_le_ratCeilNat _)
            (Rat.natCast_le_natCast.mpr (Nat.le_trans (Nat.le_max_right _ _) hK'))
        have hdenGe : l0LeafH0 R / margin ≤ 1 + (K : Rat) * (1 / c) := by
          have h1 := rat_div_le_div_of_nonneg_right hK_ge hcPos
          have heq1 : c * (l0LeafH0 R / margin) / c = l0LeafH0 R / margin := by
            have : c ≠ 0 := by grind
            grind
          have heq2 : (K : Rat) / c = (K : Rat) * (1 / c) := by grind
          rw [heq1, heq2] at h1; grind
        have hinv := rat_one_div_le_one_div (rat_div_pos (by grind) hMarginPos) hdenGe
        have hinvEq : 1 / (l0LeafH0 R / margin) = margin / l0LeafH0 R := by
          have : l0LeafH0 R ≠ 0 := by grind
          have : margin ≠ 0 := by grind
          grind
        rw [hinvEq] at hinv
        have hqK := Rat.le_trans hBern hinv
        have hm := Rat.mul_le_mul_of_nonneg_right hqK hH0nn
        have hcancel : margin / l0LeafH0 R * l0LeafH0 R = margin := by
          have : l0LeafH0 R ≠ 0 := by grind
          grind
        rwa [hcancel] at hm
  have hm := Rat.mul_le_mul_of_nonneg_left hqK_le (Rat.le_of_lt hscalePos)
  have hsc : scale * margin = tol - fl := by
    dsimp only [margin]; have : scale ≠ 0 := by grind
    grind
  rw [hsc] at hm; dsimp only [fl] at hm; grind

public theorem l0LeafMrHat_nonneg {n p : Nat} {B : BwenProblem n p} (R : BwenBoxRegime B) :
    0 ≤ l0LeafMrHat R := by
  unfold l0LeafMrHat l0LeafDeltaRMax
  have h1 := Rat.mul_nonneg (Rat.mul_nonneg (by have := Rat.natCast_nonneg (a := p); grind :
    0 ≤ 24 * (p : Rat)) (Rat.le_of_lt u64_pos)) R.M_r_nonneg
  have h2 := Rat.mul_nonneg (by have := Rat.natCast_nonneg (a := p); grind : 0 ≤ 12 * (p : Rat))
    (Rat.le_of_lt eta64_pos)
  have := R.M_r_nonneg; grind

public theorem l0LeafECyc_nonneg {n p : Nat} {B : BwenProblem n p} (R : BwenBoxRegime B)
    (hρPos : 0 < R.ρMin) : 0 ≤ l0LeafECyc R := by
  have hpNN : (0 : Rat) ≤ (p : Rat) := Rat.natCast_nonneg
  have hnNN : (0 : Rat) ≤ (n : Rat) := Rat.natCast_nonneg
  have huNN : 0 ≤ u64 := Rat.le_of_lt u64_pos
  have heNN : 0 ≤ eta64 := Rat.le_of_lt eta64_pos
  have hMrHatNN := l0LeafMrHat_nonneg R
  have hδrmNN : 0 ≤ l0LeafDeltaRMax R := by
    unfold l0LeafDeltaRMax
    have h1 := Rat.mul_nonneg (Rat.mul_nonneg (by grind : 0 ≤ 24 * (p : Rat)) huNN) R.M_r_nonneg
    have h2 := Rat.mul_nonneg (by grind : 0 ≤ 12 * (p : Rat)) heNN
    grind
  have hddNN : 0 ≤ l0LeafDeltaDot R := by
    unfold l0LeafDeltaDot
    have h1 := Rat.mul_nonneg (Rat.mul_nonneg (Rat.mul_nonneg (Rat.mul_nonneg
      (by grind : 0 ≤ 2 * (n : Rat)) hnNN) huNN) R.hMX) hMrHatNN
    have h2 := Rat.mul_nonneg (by grind : 0 ≤ 2 * (n : Rat)) heNN
    grind
  have hdrNN : 0 ≤ l0LeafDeltaDrift R :=
    Rat.mul_nonneg (Rat.mul_nonneg hnNN R.hMX) hδrmNN
  have hδdgNN : 0 ≤ R.δ_diag := by
    unfold BwenBoxRegime.δ_diag
    have h1 := Rat.mul_nonneg (Rat.mul_nonneg (by grind : 0 ≤ 1 + u64) R.δ_col_nonneg) R.hMβ
    have h2 := Rat.mul_nonneg (Rat.mul_nonneg (Rat.mul_nonneg huNN hnNN)
      (ratSq_nonneg R.M_X)) R.hMβ
    grind
  have hdcNN : 0 ≤ l0LeafDeltaC R := by
    unfold l0LeafDeltaC
    have h1 := Rat.mul_nonneg (by grind : 0 ≤ 1 + u64)
      (by grind : (0 : Rat) ≤ l0LeafDeltaDot R + l0LeafDeltaDrift R + R.δ_diag)
    have h2 := Rat.mul_nonneg huNN R.M_g_nonneg
    grind
  have hepsNN : 0 ≤ l0LeafEpsCoord R := by
    unfold l0LeafEpsCoord
    have h1 := Rat.mul_nonneg (Rat.mul_nonneg (by grind : 0 ≤ 2 + u64) huNN)
      (by have := R.M_g_nonneg; grind : 0 ≤ R.M_g + l0LeafDeltaC R)
    have h2 := rat_div_nonneg (by grind : 0 ≤ (2 + u64) * u64 * (R.M_g + l0LeafDeltaC R) +
      l0LeafDeltaC R) (rat_div_pos hρPos (by decide : (0 : Rat) < 2))
    have h3 := rat_div_nonneg (Rat.mul_nonneg R.M_g_nonneg R.δ_a_nonneg)
      (rat_mul_pos (rat_div_pos hρPos (by decide : (0 : Rat) < 2)) hρPos)
    grind
  have hstepNN : 0 ≤ l0LeafEStep R := by
    unfold l0LeafEStep
    have h1 := Rat.mul_nonneg (rat_div_nonneg R.c_max_nonneg (by decide : (0 : Rat) < 2))
      (ratSq_nonneg (l0LeafEpsCoord R))
    have h2 := Rat.mul_nonneg R.G_1_nonneg hepsNN
    grind
  have hpathNN : 0 ≤ l0LeafEPath R := by
    unfold l0LeafEPath
    have h1 := Rat.mul_nonneg (rat_div_nonneg (by decide : (0 : Rat) ≤ 4) hρPos) hstepNN
    have h2 := Rat.mul_nonneg (by decide : (0 : Rat) ≤ 2) (ratSq_nonneg (l0LeafEpsCoord R))
    exact Rat.mul_nonneg hpNN (by grind)
  have hΔ2NN : 0 ≤ l0LeafDelta2 R := Rat.mul_nonneg hpNN (ratSq_nonneg _)
  have hewNN : 0 ≤ l0LeafEw R := by
    unfold l0LeafEw
    have h1 : 0 ≤ (n : Rat) * (p : Rat) * ratSq R.M_X + R.M_ρ := by
      have ha := Rat.mul_nonneg (Rat.mul_nonneg hnNN hpNN) (ratSq_nonneg R.M_X)
      have := R.hMρ; grind
    have h2 := Rat.mul_nonneg (rat_div_nonneg (Rat.mul_nonneg hpNN h1)
      (by decide : (0 : Rat) < 2)) (ratSq_nonneg (l0LeafEpsCoord R))
    have h3 := Rat.mul_nonneg (Rat.mul_nonneg hpNN R.G_1_nonneg) hepsNN
    grind
  have hcNN : 0 ≤ bwenCycleRatioC p R.ρMin R.L := by
    unfold bwenCycleRatioC
    exact rat_div_nonneg (Rat.mul_nonneg (by grind : 0 ≤ 4 * (p : Rat)) (ratSq_nonneg R.L))
      (rat_mul_pos hρPos hρPos)
  unfold l0LeafECyc
  have hcoef := rat_div_nonneg (Rat.mul_nonneg hpNN (ratSq_nonneg R.L)) hρPos
  have hmul := Rat.mul_nonneg hcoef (by grind : 0 ≤ l0LeafEPath R + 4 * l0LeafDelta2 R)
  exact rat_div_nonneg (by grind) (by grind)

public theorem l0LeafPrimalFpErr_nonneg {n p : Nat} {B : BwenProblem n p}
    (R : BwenBoxRegime B) {M_lam0 : Rat} (hMlam0 : 0 ≤ M_lam0) :
    0 ≤ l0LeafPrimalFpErr R M_lam0 := by
  have hpNN : (0 : Rat) ≤ (p : Rat) := Rat.natCast_nonneg
  have hnNN : (0 : Rat) ≤ (n : Rat) := Rat.natCast_nonneg
  have huNN : 0 ≤ u64 := Rat.le_of_lt u64_pos
  have heNN : 0 ≤ eta64 := Rat.le_of_lt eta64_pos
  have hΔrNN : 0 ≤ l0LeafPrimalResErr R := by
    unfold l0LeafPrimalResErr
    have := Rat.mul_nonneg (by grind : 0 ≤ 20 * u64) R.M_r_nonneg
    exact Rat.mul_nonneg hpNN (by grind)
  have hMpen1NN : 0 ≤ l0LeafCoordPenMax R M_lam0 := by
    unfold l0LeafCoordPenMax
    have h1 := Rat.mul_nonneg R.hMlam R.hMβ
    have h2 := Rat.mul_nonneg
      (Rat.mul_nonneg (rat_div_nonneg (by decide : (0 : Rat) ≤ 1) (by decide : (0 : Rat) < 2))
        R.hMρ) (ratSq_nonneg R.M_β)
    grind
  unfold l0LeafPrimalFpErr
  let Δr := l0LeafPrimalResErr R
  let r2Max := ratSq (R.M_r + Δr)
  have hr2NN : 0 ≤ r2Max := ratSq_nonneg _
  let fitRowErr := 2 * R.M_r * Δr + ratSq Δr + 4 * u64 * r2Max + 4 * eta64
  have hfrNN : 0 ≤ fitRowErr := by
    dsimp only [fitRowErr]
    have h1 := Rat.mul_nonneg (by have := R.M_r_nonneg; grind : 0 ≤ 2 * R.M_r) hΔrNN
    have h2 := ratSq_nonneg Δr
    have h3 := Rat.mul_nonneg (by grind : 0 ≤ 4 * u64) hr2NN
    grind
  let fitSumErr := (n : Rat) * fitRowErr + (n : Rat) * (8 * u64 * ((n : Rat) * r2Max) + 8 * eta64)
  have hfsNN : 0 ≤ fitSumErr := by
    dsimp only [fitSumErr]
    have h1 := Rat.mul_nonneg hnNN hfrNN
    have h2 := Rat.mul_nonneg hnNN
      (by have := Rat.mul_nonneg (by grind : 0 ≤ 8 * u64) (Rat.mul_nonneg hnNN hr2NN)
          grind : 0 ≤ 8 * u64 * ((n : Rat) * r2Max) + 8 * eta64)
    grind
  let M_fit := (n : Rat) * r2Max + fitSumErr
  have hMfitNN : 0 ≤ M_fit := by
    dsimp only [M_fit]; have := Rat.mul_nonneg hnNN hr2NN; grind
  let halfFitErr := (1 / 2) * fitSumErr + 4 * u64 * ((1 / 2) * M_fit) + 4 * eta64
  have hhfNN : 0 ≤ halfFitErr := by
    dsimp only [halfFitErr]
    have h1 := Rat.mul_nonneg
      (rat_div_nonneg (by decide : (0 : Rat) ≤ 1) (by decide : (0 : Rat) < 2)) hfsNN
    have h2 := Rat.mul_nonneg (by grind : 0 ≤ 4 * u64)
      (Rat.mul_nonneg
        (rat_div_nonneg (by decide : (0 : Rat) ≤ 1) (by decide : (0 : Rat) < 2)) hMfitNN)
    grind
  let M_pen1 := l0LeafCoordPenMax R M_lam0
  let penCoordErr := 32 * u64 * M_pen1 + (32 + 4 * R.M_ρ) * eta64
  have hpcNN : 0 ≤ penCoordErr := by
    dsimp only [penCoordErr]
    have h1 := Rat.mul_nonneg (by grind : 0 ≤ 32 * u64) hMpen1NN
    have h2 := Rat.mul_nonneg (by have := R.hMρ; grind : 0 ≤ 32 + 4 * R.M_ρ) heNN
    grind
  let penSumErr := (p : Rat) * (penCoordErr + 16 * u64 * ((p : Rat) * M_pen1) + 16 * eta64)
  have hpsNN : 0 ≤ penSumErr := by
    dsimp only [penSumErr]
    have h1 := Rat.mul_nonneg (by grind : 0 ≤ 16 * u64) (Rat.mul_nonneg hpNN hMpen1NN)
    exact Rat.mul_nonneg hpNN (by grind)
  let M_tot := (1 / 2) * M_fit + (p : Rat) * M_pen1 + halfFitErr + penSumErr
  have hMtotNN : 0 ≤ M_tot := by
    dsimp only [M_tot]
    have h1 := Rat.mul_nonneg
      (rat_div_nonneg (by decide : (0 : Rat) ≤ 1) (by decide : (0 : Rat) < 2)) hMfitNN
    have h2 := Rat.mul_nonneg hpNN hMpen1NN
    grind
  have hlast := Rat.mul_nonneg (by grind : 0 ≤ 4 * u64) hMtotNN
  change 0 ≤ halfFitErr + penSumErr + 4 * u64 * M_tot + 4 * eta64
  grind

public theorem l0LeafDualFpErr_nonneg {n p : Nat} {B : BwenProblem n p}
    (R : BwenBoxRegime B) (hρPos : 0 < R.ρMin) {M_lam0 : Rat} (hMlam0 : 0 ≤ M_lam0) :
    0 ≤ l0LeafDualFpErr R M_lam0 := by
  have hpNN : (0 : Rat) ≤ (p : Rat) := Rat.natCast_nonneg
  have hnNN : (0 : Rat) ≤ (n : Rat) := Rat.natCast_nonneg
  have huNN : 0 ≤ u64 := Rat.le_of_lt u64_pos
  have heNN : 0 ≤ eta64 := Rat.le_of_lt eta64_pos
  have hmrhNN := l0LeafMrHat_nonneg R
  have hdvNN : 0 ≤ l0LeafDualDotErr R := by
    unfold l0LeafDualDotErr
    have h1 := Rat.mul_nonneg (Rat.mul_nonneg hnNN R.hMX) hmrhNN
    have h2 := Rat.mul_nonneg (by grind : 0 ≤ 20 * u64) h1
    exact Rat.mul_nonneg hnNN (by grind)
  have hhcNN : 0 ≤ l0LeafHalfConjErr R := by
    unfold l0LeafHalfConjErr
    let M_v := (n : Rat) * R.M_X * l0LeafMrHat R
    have hMvNN : 0 ≤ M_v := Rat.mul_nonneg (Rat.mul_nonneg hnNN R.hMX) hmrhNN
    let δv := l0LeafDualDotErr R
    let δbar := δv + 4 * u64 * (M_v + δv + R.M_lam) + 4 * eta64
    have hdbNN : 0 ≤ δbar := by
      dsimp only [δbar]
      have := Rat.mul_nonneg (by grind : 0 ≤ 4 * u64)
        (by have := R.hMlam; grind : 0 ≤ M_v + δv + R.M_lam)
      grind
    let M_bar := M_v + δv + R.M_lam + δbar
    have hMbNN : 0 ≤ M_bar := by dsimp only [M_bar]; have := R.hMlam; grind
    let M_rb := R.M_ρ * R.M_β
    let bdyErr := ratSq (4 * u64 * M_rb + 4 * eta64) / (2 * R.ρMin)
    have hbdyNN : 0 ≤ bdyErr := rat_div_nonneg (ratSq_nonneg _) (by grind)
    let M_lin := M_bar * R.M_β + (1 / 2) * R.M_ρ * ratSq R.M_β
    have hMlinNN : 0 ≤ M_lin := by
      dsimp only [M_lin]
      have h1 := Rat.mul_nonneg hMbNN R.hMβ
      have h2 := Rat.mul_nonneg
        (Rat.mul_nonneg (rat_div_nonneg (by decide : (0 : Rat) ≤ 1) (by decide : (0 : Rat) < 2))
          R.hMρ) (ratSq_nonneg R.M_β)
      grind
    let endErr := 32 * u64 * M_lin + (32 + 4 * R.M_ρ) * eta64
    have hendNN : 0 ≤ endErr := by
      dsimp only [endErr]
      have h1 := Rat.mul_nonneg (by grind : 0 ≤ 32 * u64) hMlinNN
      have h2 := Rat.mul_nonneg (by have := R.hMρ; grind : 0 ≤ 32 + 4 * R.M_ρ) heNN
      grind
    let M_int := ratSq (M_rb + 4 * u64 * M_rb + 4 * eta64) / R.ρMin
    have hMintNN : 0 ≤ M_int := rat_div_nonneg (ratSq_nonneg _) hρPos
    let intErr := 32 * u64 * M_int + (32 + 4 / R.ρMin) * eta64
    have hintNN : 0 ≤ intErr := by
      dsimp only [intErr]
      have h1 := Rat.mul_nonneg (by grind : 0 ≤ 32 * u64) hMintNN
      have h2 := Rat.mul_nonneg
        (by have := rat_div_nonneg (by decide : (0 : Rat) ≤ 4) hρPos; grind : 0 ≤ 32 + 4 / R.ρMin)
        heNN
      grind
    have hlipNN := Rat.mul_nonneg R.hMβ hdbNN
    change 0 ≤ R.M_β * δbar + bdyErr + endErr + intErr
    grind
  unfold l0LeafDualFpErr
  let M_rh := l0LeafMrHat R
  let M_yt := (n : Rat) * R.M_y * M_rh
  have hMytNN : 0 ≤ M_yt := Rat.mul_nonneg (Rat.mul_nonneg hnNN R.hMy) hmrhNN
  let ytErr := (n : Rat) * (20 * u64 * M_yt + 20 * eta64)
  have hytNN : 0 ≤ ytErr :=
    Rat.mul_nonneg hnNN (by have := Rat.mul_nonneg (by grind : 0 ≤ 20 * u64) hMytNN; grind)
  let M_tt := (n : Rat) * ratSq M_rh
  have hMttNN : 0 ≤ M_tt := Rat.mul_nonneg hnNN (ratSq_nonneg _)
  let ttErr := (n : Rat) * (20 * u64 * M_tt + 20 * eta64)
  have httNN : 0 ≤ ttErr :=
    Rat.mul_nonneg hnNN (by have := Rat.mul_nonneg (by grind : 0 ≤ 20 * u64) hMttNN; grind)
  let halfTtErr := (1 / 2) * ttErr + 4 * u64 * ((1 / 2) * (M_tt + ttErr)) + 4 * eta64
  have hhttNN : 0 ≤ halfTtErr := by
    dsimp only [halfTtErr]
    have h1 := Rat.mul_nonneg
      (rat_div_nonneg (by decide : (0 : Rat) ≤ 1) (by decide : (0 : Rat) < 2)) httNN
    have h2 := Rat.mul_nonneg (by grind : 0 ≤ 4 * u64)
      (Rat.mul_nonneg
        (rat_div_nonneg (by decide : (0 : Rat) ≤ 1) (by decide : (0 : Rat) < 2))
        (by grind : 0 ≤ M_tt + ttErr))
    grind
  let M_df := M_yt + ytErr + (1 / 2) * (M_tt + ttErr) + halfTtErr
  have hMdfNN : 0 ≤ M_df := by
    dsimp only [M_df]
    have h1 := Rat.mul_nonneg
      (rat_div_nonneg (by decide : (0 : Rat) ≤ 1) (by decide : (0 : Rat) < 2))
      (by grind : 0 ≤ M_tt + ttErr)
    grind
  let dualFitErr := ytErr + halfTtErr + 4 * u64 * M_df + 4 * eta64
  have hdfNN : 0 ≤ dualFitErr := by
    dsimp only [dualFitErr]; have := Rat.mul_nonneg (by grind : 0 ≤ 4 * u64) hMdfNN; grind
  let M_l0s := (p : Rat) * M_lam0
  have hMl0sNN : 0 ≤ M_l0s := Rat.mul_nonneg hpNN hMlam0
  let lam0Err := (p : Rat) * (8 * u64 * M_l0s + 8 * eta64)
  have hl0NN : 0 ≤ lam0Err :=
    Rat.mul_nonneg hpNN (by have := Rat.mul_nonneg (by grind : 0 ≤ 8 * u64) hMl0sNN; grind)
  let M_v := (n : Rat) * R.M_X * M_rh
  have hMvNN : 0 ≤ M_v := Rat.mul_nonneg (Rat.mul_nonneg hnNN R.hMX) hmrhNN
  let M_cj1 := (M_v + l0LeafDualDotErr R + R.M_lam) * R.M_β +
    ratSq (R.M_ρ * R.M_β + 4 * u64 * R.M_ρ * R.M_β + 4 * eta64) / R.ρMin +
    l0LeafHalfConjErr R
  have hMcjNN : 0 ≤ M_cj1 := by
    dsimp only [M_cj1]
    have h1 := Rat.mul_nonneg (by have := R.hMlam; grind : 0 ≤ M_v + l0LeafDualDotErr R + R.M_lam)
      R.hMβ
    have h2 := rat_div_nonneg
      (ratSq_nonneg (R.M_ρ * R.M_β + 4 * u64 * R.M_ρ * R.M_β + 4 * eta64)) hρPos
    grind
  let conjErr := (p : Rat) * (l0LeafHalfConjErr R + 8 * u64 * ((p : Rat) * M_cj1) + 8 * eta64)
  have hcjNN : 0 ≤ conjErr :=
    Rat.mul_nonneg hpNN
      (by have := Rat.mul_nonneg (by grind : 0 ≤ 8 * u64) (Rat.mul_nonneg hpNN hMcjNN); grind)
  let M_base := M_df + dualFitErr + M_l0s + lam0Err
  have hMbNN : 0 ≤ M_base := by dsimp only [M_base]; grind
  let baseErr := dualFitErr + lam0Err + 4 * u64 * M_base + 4 * eta64
  have hbeNN : 0 ≤ baseErr := by
    dsimp only [baseErr]; have := Rat.mul_nonneg (by grind : 0 ≤ 4 * u64) hMbNN; grind
  let M_D := M_base + baseErr + (p : Rat) * M_cj1 + conjErr
  have hMDNN : 0 ≤ M_D := by
    dsimp only [M_D]; have := Rat.mul_nonneg hpNN hMcjNN; grind
  have hlast := Rat.mul_nonneg (by grind : 0 ≤ 4 * u64) hMDNN
  change 0 ≤ baseErr + conjErr + 4 * u64 * M_D + 4 * eta64
  grind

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
    have := R.hrhoHi j; dsimp only [B_a, leafBwenProb]; grind
  have hcMaxPos : 0 < R.c_max := by
    have hp1 := R.hDims.2.2.1
    have h0 : 0 < B_a.curv ⟨0, by omega⟩ := B_a.curv_pos ⟨0, by omega⟩
    have hle := hcurvLe ⟨0, by omega⟩
    grind
  have hDualGapExact := bwen_primal_subopt_to_dual_gap B_a R.hlamNN hρPos R.hrhoLo hcurvLe
    hβFeas hSub
  have hδ0NN : 0 ≤ l0LeafDeltaR0 R := by
    unfold l0LeafDeltaR0
    have h1 := Rat.mul_nonneg (Rat.mul_nonneg (Rat.mul_nonneg (by decide : (0 : Rat) ≤ 4)
      (Rat.natCast_nonneg (a := p))) (Rat.le_of_lt u64_pos)) R.M_r_nonneg
    have h2 := Rat.mul_nonneg (Rat.mul_nonneg (by decide : (0 : Rat) ≤ 4)
      (Rat.natCast_nonneg (a := p))) (Rat.le_of_lt eta64_pos)
    grind
  have hδ0Le : R_a.M_r + l0LeafDeltaR0 R ≤ l0LeafMrHat R := by
    change R.M_r + l0LeafDeltaR0 R ≤ R.M_r + l0LeafDeltaRMax R
    unfold l0LeafDeltaR0 l0LeafDeltaRMax
    have h1 := Rat.mul_nonneg (Rat.mul_nonneg (Rat.natCast_nonneg (a := p))
      (Rat.le_of_lt u64_pos)) R.M_r_nonneg
    have h2 := Rat.mul_nonneg (Rat.natCast_nonneg (a := p)) (Rat.le_of_lt eta64_pos)
    grind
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
    dsimp only [B_a] at hDualGapExact hLip hL0Gap
    grind
  have hHit := l0LeafIterBound_hit R hρPos hcMaxPos hFloor hK
  have h1uPos : (0 : Rat) < 1 + 4 * u64 := by have := u64_pos; grind
  have hCcdNN : 0 ≤ l0LeafCcdDualFloor R := by
    unfold l0LeafCcdDualFloor bwenCycleFactorQ
    have hcNN : 0 ≤ bwenCycleRatioC p R.ρMin R.L := by
      unfold bwenCycleRatioC
      exact rat_div_nonneg (Rat.mul_nonneg (by have := Rat.natCast_nonneg (a := p); grind)
        (ratSq_nonneg R.L)) (rat_mul_pos hρPos hρPos)
    have h1qPos : 0 < 1 - bwenCycleRatioC p R.ρMin R.L / (1 + bwenCycleRatioC p R.ρMin R.L) := by
      have h1c : 0 < 1 + bwenCycleRatioC p R.ρMin R.L := by grind
      have hne : 1 + bwenCycleRatioC p R.ρMin R.L ≠ 0 := by grind
      have heq : 1 - bwenCycleRatioC p R.ρMin R.L / (1 + bwenCycleRatioC p R.ρMin R.L) =
          1 / (1 + bwenCycleRatioC p R.ρMin R.L) := by grind
      rw [heq]; exact rat_div_pos (by decide) h1c
    exact Rat.mul_nonneg
      (rat_div_nonneg (Rat.mul_nonneg (by have := Rat.natCast_nonneg (a := p); grind)
        R.c_max_nonneg) hρPos)
      (rat_div_nonneg (l0LeafECyc_nonneg R hρPos) h1qPos)
  have hThNN : 0 ≤ l0LeafDualThetaErr R := by
    unfold l0LeafDualThetaErr
    exact Rat.mul_nonneg
      (Rat.mul_nonneg (by have := Rat.natCast_nonneg (a := n); grind : 0 ≤ 2 * (n : Rat))
        (l0LeafMrHat_nonneg R)) hδ0NN
  have hPFpNN := l0LeafPrimalFpErr_nonneg R hMlam0
  have hDFpNN := l0LeafDualFpErr_nonneg R hρPos hMlam0
  have hGnn : 0 ≤ (1 + 4 * u64) *
      (l0LeafCcdDualFloor R + l0LeafDualThetaErr R +
        l0LeafPrimalFpErr R M_lam0 + l0LeafDualFpErr R M_lam0) :=
    Rat.mul_nonneg (Rat.le_of_lt h1uPos) (by grind)
  by_cases hle : bestPHi ≤ D_lo
  · have hg := hGap.1 hle
    unfold l0LeafFpFloor at hFloor; grind
  · have hlt : D_lo < bestPHi := by grind
    have hg := hGap.2 hlt
    have hbd : bestPHi - D_lo ≤
        (4 * (p : Rat) * R.c_max / R.ρMin) *
          (ratPow (bwenCycleFactorQ p R.ρMin R.L) K * l0LeafH0 R) +
        (l0LeafCcdDualFloor R + l0LeafDualThetaErr R +
          l0LeafPrimalFpErr R M_lam0 + l0LeafDualFpErr R M_lam0) := by grind
    have hmul := Rat.mul_le_mul_of_nonneg_left hbd (Rat.le_of_lt h1uPos)
    dsimp only at hHit
    unfold l0LeafFpFloor at hHit
    grind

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
