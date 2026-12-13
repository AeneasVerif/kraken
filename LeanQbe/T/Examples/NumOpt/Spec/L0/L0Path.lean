/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.NumOpt.Spec.L0.L0CardDuality
import Init.Grind
meta import LeanQbe.T.Native.Std3Guard

/-!
# `NumOpt.Spec.L0Path`: Globally-Optimal Cardinality-Capped (`‖β‖₀ ≤ q`) & Regularization Paths

Pure Tier-0 (`Init`-only, `0` Mathlib, `<= std3`) exact theory for cardinality and `λ₀`
regularization paths over `L0BwenProb`:
1. **Exact Closed-Form `q = 1` Solution (`l0_card_singleton_opt`, zero BnB nodes!)**:
   For `‖β‖₀ ≤ 1`, the exact global minimizer is attained over the `p + 1` closed-form candidates
   `{0} ∪ {singletonVec P j | j : Fin p}` using `BwenProblem.coordTarget`!
2. **Cardinality Path & Exact Infimum Monotonicity (`l0_card_path_monotone`,
   `l0_card_infimum_monotone`, `l0_card_warm_start_valid`)**:
   - If `β^(q)` is `tol`-optimal for `‖β‖₀ ≤ q` and `q₁ ≤ q₂`, then
     `P(β^(q₂)) ≤ P(β^(q₁)) + tol`.
   - Exact infimum monotonicity `P*(1) ≥ P*(2) ≥ ... ≥ P*(Q)` (both via lower bounds and via
     exact `tol = 0` minimizers).
   - Regularization-path monotonicity (`l0_reg_path_obj_monotone`) and uniform-`λ₀` support
     antitonicity (`l0_reg_path_support_antitone`: larger `λ₀` yields sparser exact solutions).
3. **Full Certified Cardinality Path (`L0CardPathCertified`) & Sequential Cascade Composition
   (`l0_card_path_of_steps`, `l0_card_path_of_singleton_and_stacks`)**:
   Composes per-step closed BnB stacks (optionally anchored by zero-node `bestSingleton` at
   `q = 1`) into a single certified cardinality path over `q ∈ 1..Q`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.NumOpt.Spec

/-! ## 1. Closed-Form `q = 1` Singleton Subproblems (Zero BnB Nodes) -/

/-- Zero vector in `RVec p`. -/
@[expose] public def zeroVec {p : Nat} : RVec p := fun _ => 0

namespace L0BwenProb

variable {m p : Nat} (P : L0BwenProb m p)

/-- Closed-form optimal `1`-coordinate candidate along coordinate `j` starting from `zeroVec`:
`setCoord zeroVec j (P.coordTarget zeroVec j)`. -/
@[expose] public def singletonVec (j : Fin p) : RVec p :=
  setCoord zeroVec j (P.coordTarget zeroVec j)

/-- Exact closed-form best `‖β‖₀ ≤ 1` vector across `{zeroVec} ∪ {singletonVec j | j : Fin p}`. -/
@[expose] public def bestSingleton : RVec p :=
  (List.finRange p).foldl
    (fun acc j =>
      let cand := P.singletonVec j
      if P.primalL0Obj cand < P.primalL0Obj acc then cand else acc)
    zeroVec

/-- Update the `ℓ₀` penalty vector of `P` while keeping the underlying `BwenProblem` fixed. -/
@[expose] public def withLam0 (lam0' : RVec p) (hlam0' : ∀ j, 0 ≤ lam0' j) : L0BwenProb m p where
  toBwenProblem := P.toBwenProblem
  lam0 := lam0'
  hlam0 := hlam0'
  hzero := P.hzero

public section

theorem zeroVec_boxFeas : P.BoxFeas zeroVec :=
  fun j => P.hzero j

theorem zeroVec_supportCount : supportCount (zeroVec (p := p)) = 0 :=
  supportCount_zero

theorem primalL0Obj_zeroVec : P.primalL0Obj zeroVec = (1 / 2) * normSq P.y := by
  unfold primalL0Obj primalL0Coord zeroVec BwenProblem.res BwenProblem.matVec vecSub
  have hres : (fun i : Fin m => P.y i - finSum fun j : Fin p => P.X i j * 0) = P.y := by
    funext i
    have hz : finSum (fun j : Fin p => P.X i j * (0 : Rat)) = 0 := by
      rw [finSum_congr (g := fun _ => (0 : Rat)) (fun _ => by grind), finSum_zero]
    rw [hz]; grind
  have hpen : finSum (fun j : Fin p =>
      (if (0 : Rat) = 0 then 0 else P.lam0 j) + P.penCoord j 0) = 0 := by
    rw [finSum_congr (g := fun _ => (0 : Rat)) (fun j => by
      rw [P.penCoord_zero j]; simp; grind), finSum_zero]
  rw [hres, hpen]; grind

theorem supportCount_setCoord_zeroVec_le_one (j : Fin p) (z : Rat) :
    supportCount (setCoord zeroVec j z) ≤ 1 := by
  unfold supportCount zeroVec
  have hcongr :
      finCount (fun i => if setCoord (fun _ => (0 : Rat)) j z i = 0 then false else true) =
      finCount (fun i => if i = j then (if z = 0 then false else true) else false) :=
    finCount_congr fun i => by
      unfold setCoord
      by_cases hij : i = j <;> simp [hij]
  rw [hcongr]
  have hu := finCount_update (fun (_ : Fin p) => false) j (if z = 0 then false else true)
  rw [finCount_false] at hu
  have hle : (if (if z = 0 then false else true) = true then 1 else 0) ≤ 1 := by
    by_cases hz : z = 0 <;> simp [hz]
  simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero, Nat.zero_add] at hu
  omega

/-- Every vector with `supportCount β ≤ 1` is either `zeroVec` or a single-coordinate perturbation
`setCoord zeroVec j (β j)` with `β j ≠ 0`. -/
public theorem supportCount_le_one_cases {β : RVec p} (hcard : supportCount β ≤ 1) :
    β = zeroVec ∨ ∃ j : Fin p, β j ≠ 0 ∧ β = setCoord zeroVec j (β j) := by
  by_cases h0 : supportCount β = 0
  · left
    have hall := (supportCount_eq_zero_iff β).mp h0
    funext j; exact hall j
  · right
    have hex : ∃ j : Fin p, β j ≠ 0 := by
      by_cases h : ∃ j : Fin p, β j ≠ 0
      · exact h
      · exfalso
        have hall : ∀ j : Fin p, β j = 0 := by
          intro j
          by_cases hj : β j = 0
          · exact hj
          · exact False.elim (h ⟨j, hj⟩)
        exact h0 ((supportCount_eq_zero_iff β).mpr hall)
    rcases hex with ⟨j, hjnz⟩
    refine ⟨j, hjnz, ?_⟩
    funext k
    unfold setCoord zeroVec
    by_cases hkj : k = j
    · subst hkj; simp
    · simp only [hkj, ↓reduceIte]
      by_cases hk0 : β k = 0
      · exact hk0
      · exfalso
        let f : Fin p → Bool := fun i => (i == j) || (i == k)
        have hf_cnt : finCount f = 2 := by
          have h1 : finCount (fun i : Fin p => i == j) = 1 := by
            have hc : finCount (fun i : Fin p => i == j) =
                finCount (fun i : Fin p => if i = j then true else false) :=
              finCount_congr fun i => by by_cases h : i = j <;> simp [h]
            rw [hc]
            have hu := finCount_update (fun (_ : Fin p) => false) j true
            rw [finCount_false] at hu
            simp only [Bool.false_eq_true, ↓reduceIte] at hu; omega
          have h2 : finCount (fun i : Fin p => i == k) = 1 := by
            have hc : finCount (fun i : Fin p => i == k) =
                finCount (fun i : Fin p => if i = k then true else false) :=
              finCount_congr fun i => by by_cases h : i = k <;> simp [h]
            rw [hc]
            have hu := finCount_update (fun (_ : Fin p) => false) k true
            rw [finCount_false] at hu
            simp only [Bool.false_eq_true, ↓reduceIte] at hu; omega
          have hdisj : ∀ i : Fin p, (i == j) = true → (i == k) = false := by
            intro i hi
            have hij : i = j := beq_iff_eq.mp hi
            have hne : i ≠ k := fun hik => hkj (hik.symm.trans hij)
            exact beq_false_of_ne hne
          change finCount (fun i => (i == j) || (i == k)) = 2
          rw [finCount_add_disjoint _ _ hdisj, h1, h2]
        have hle : finCount f ≤ supportCount β := by
          unfold supportCount
          refine finCount_le fun i hi => ?_
          change ((i == j) || (i == k)) = true at hi
          by_cases hij : i = j
          · subst hij; simp [hjnz]
          · have hik : i = k := by
              cases h1 : (i == j) with
              | true => exact absurd (beq_iff_eq.mp h1) hij
              | false =>
                simp only [h1, Bool.false_or] at hi
                exact beq_iff_eq.mp hi
            subst hik; simp [hk0]
        omega

theorem singletonVec_boxFeas (j : Fin p) : P.BoxFeas (P.singletonVec j) :=
  P.toBwenProblem.setCoord_boxFeas P.zeroVec_boxFeas j
    (P.toBwenProblem.coordTarget_boxFeas zeroVec j)

theorem singletonVec_supportCount_le_one (j : Fin p) :
    supportCount (P.singletonVec j) ≤ 1 :=
  supportCount_setCoord_zeroVec_le_one j _

theorem primalL0Obj_setCoord_zeroVec (j : Fin p) (z : Rat) :
    P.primalL0Obj (setCoord zeroVec j z) =
      P.obj (setCoord zeroVec j z) + (if z = 0 then 0 else P.lam0 j) := by
  unfold primalL0Obj BwenProblem.obj primalL0Coord
  rw [finSum_add]
  have hl0 : finSum (fun i => if setCoord zeroVec j z i = 0 then 0 else P.lam0 i) =
      (if z = 0 then 0 else P.lam0 j) := by
    have hc : finSum (fun i => if setCoord zeroVec j z i = 0 then 0 else P.lam0 i) =
        finSum (fun i => if i = j then (if z = 0 then 0 else P.lam0 j) else 0) :=
      finSum_congr fun i => by
        unfold setCoord zeroVec
        by_cases hij : i = j <;> simp [hij]
    rw [hc, finSum_ite_eq]
  rw [hl0]; grind

/-- Along any single coordinate `j`, `singletonVec P j` dominates EVERY nonzero box-feasible
single-coordinate vector `setCoord zeroVec j z`. -/
public theorem singletonVec_coord_opt (j : Fin p) {z : Rat}
    (hz : P.lo j ≤ z ∧ z ≤ P.hi j) (hnz : z ≠ 0) :
    P.primalL0Obj (P.singletonVec j) ≤ P.primalL0Obj (setCoord zeroVec j z) := by
  unfold singletonVec
  rw [P.primalL0Obj_setCoord_zeroVec j (P.coordTarget zeroVec j),
    P.primalL0Obj_setCoord_zeroVec j z]
  have hmin := P.toBwenProblem.coordTarget_is_coord_min zeroVec j hz
  have hl0 := P.hlam0 j
  simp only [hnz, ↓reduceIte]
  by_cases ht0 : P.coordTarget zeroVec j = 0 <;> simp only [ht0, ↓reduceIte] <;> grind

/-- **Exact Closed-Form `q = 1` Cardinality Optimality (`<= std3`, zero BnB nodes!):**
`bestSingleton P` is box-feasible, satisfies `‖bestSingleton P‖₀ ≤ 1`, belongs to the explicit
`(p + 1)`-element candidate family `{zeroVec} ∪ {singletonVec P j | j : Fin p}`, and is an
**exact global minimizer** (`tol = 0`) over ALL box-feasible `β` with `‖β‖₀ ≤ 1`! -/
public theorem l0_card_singleton_opt :
    P.BoxFeas P.bestSingleton ∧
    supportCount P.bestSingleton ≤ 1 ∧
    (P.bestSingleton = zeroVec ∨ ∃ j : Fin p, P.bestSingleton = P.singletonVec j) ∧
    P.primalL0Obj P.bestSingleton ≤ P.primalL0Obj zeroVec ∧
    (∀ j : Fin p, P.primalL0Obj P.bestSingleton ≤ P.primalL0Obj (P.singletonVec j)) ∧
    (∀ β : RVec p, P.BoxFeas β → supportCount β ≤ 1 →
      P.primalL0Obj P.bestSingleton ≤ P.primalL0Obj β) := by
  let step : RVec p → Fin p → RVec p := fun acc j =>
    let cand := P.singletonVec j
    if P.primalL0Obj cand < P.primalL0Obj acc then cand else acc
  have hfold : ∀ (l : List (Fin p)) (init : RVec p),
      (init = zeroVec ∨ ∃ j : Fin p, init = P.singletonVec j) →
      let res := l.foldl step init
      (res = zeroVec ∨ ∃ j : Fin p, res = P.singletonVec j) ∧
      P.primalL0Obj res ≤ P.primalL0Obj init ∧
      (∀ j ∈ l, P.primalL0Obj res ≤ P.primalL0Obj (P.singletonVec j)) := by
    intro l
    induction l with
    | nil =>
      intro init hinit
      exact ⟨hinit, Rat.le_refl, fun _ hm => by cases hm⟩
    | cons a t ih =>
      intro init hinit
      simp only [List.foldl_cons]
      have hstep_mem : step init a = zeroVec ∨ ∃ j : Fin p, step init a = P.singletonVec j := by
        dsimp only [step]
        split
        · exact Or.inr ⟨a, rfl⟩
        · exact hinit
      have hstep_le_init : P.primalL0Obj (step init a) ≤ P.primalL0Obj init := by
        dsimp only [step]; split <;> grind
      have hstep_le_a : P.primalL0Obj (step init a) ≤ P.primalL0Obj (P.singletonVec a) := by
        dsimp only [step]; split <;> grind
      have hres := ih (step init a) hstep_mem
      refine ⟨hres.1, by have := hres.2.1; grind, fun j hj => ?_⟩
      simp only [List.mem_cons] at hj
      rcases hj with rfl | hjt
      · have := hres.2.1; grind
      · exact hres.2.2 j hjt
  have hall := hfold (List.finRange p) zeroVec (Or.inl rfl)
  have hmem : P.bestSingleton = zeroVec ∨ ∃ j : Fin p, P.bestSingleton = P.singletonVec j :=
    hall.1
  have hfeas : P.BoxFeas P.bestSingleton := by
    rcases hmem with h0 | ⟨j, hj⟩
    · rw [h0]; exact P.zeroVec_boxFeas
    · rw [hj]; exact P.singletonVec_boxFeas j
  have hcard : supportCount P.bestSingleton ≤ 1 := by
    rcases hmem with h0 | ⟨j, hj⟩
    · rw [h0, zeroVec_supportCount]; omega
    · rw [hj]; exact P.singletonVec_supportCount_le_one j
  have hle0 : P.primalL0Obj P.bestSingleton ≤ P.primalL0Obj zeroVec := hall.2.1
  have hlej : ∀ j : Fin p, P.primalL0Obj P.bestSingleton ≤ P.primalL0Obj (P.singletonVec j) :=
    fun j => hall.2.2 j (List.mem_finRange j)
  refine ⟨hfeas, hcard, hmem, hle0, hlej, ?_⟩
  intro β hβ hβc
  rcases supportCount_le_one_cases hβc with rfl | ⟨j, hjnz, hβeq⟩
  · exact hle0
  · have hcoord := P.singletonVec_coord_opt j (hβ j) hjnz
    rw [← hβeq] at hcoord
    have hj := hlej j
    grind

end
end L0BwenProb

/-! ## 2. Cardinality Path Monotonicity, Infimum Monotonicity, & Regularization Paths -/

/-- Single-cardinality `tol`-optimality certificate at cap `q` (`‖β‖₀ ≤ q`). -/
@[expose] public def L0CardOptAt {m p : Nat} (P : L0BwenProb m p) (q : Nat)
    (tol : Rat) (β : RVec p) : Prop :=
  P.BoxFeas β ∧ supportCount β ≤ q ∧
    ∀ γ : RVec p, P.BoxFeas γ → supportCount γ ≤ q → P.primalL0Obj β - P.primalL0Obj γ ≤ tol

/-- Lower-bound predicate for the cardinality-`q` feasible region (`L ≤ P*(q)`). -/
@[expose] public def IsCardLowerBound {m p : Nat} (P : L0BwenProb m p) (q : Nat)
    (L : Rat) : Prop :=
  ∀ γ : RVec p, P.BoxFeas γ → supportCount γ ≤ q → L ≤ P.primalL0Obj γ

/-- Full certified cardinality path predicate over `q = 1, ..., Q`:
every step `q ∈ [1, Q]` is box-feasible, satisfies `‖path q‖₀ ≤ q`, and is globally `tol`-optimal
for `‖γ‖₀ ≤ q`. -/
@[expose] public def L0CardPathCertified {m p : Nat} (P : L0BwenProb m p) (Q : Nat)
    (tol : Rat) (path : Nat → RVec p) : Prop :=
  ∀ q : Nat, 1 ≤ q → q ≤ Q → L0CardOptAt P q tol (path q)

public section

/-- `bestSingleton P` immediately certifies `L0CardOptAt P 1 tol` for any `0 ≤ tol`. -/
public theorem l0_card_singleton_opt_at {m p : Nat} (P : L0BwenProb m p) {tol : Rat}
    (htol : 0 ≤ tol) : L0CardOptAt P 1 tol P.bestSingleton := by
  have hs := P.l0_card_singleton_opt
  refine ⟨hs.1, hs.2.1, fun γ hγ hγc => ?_⟩
  have hle := hs.2.2.2.2.2 γ hγ hγc
  grind

/-- **Cardinality Path `tol`-Monotonicity (`<= std3`):**
If `β₁` is `tol₁`-optimal for `‖β‖₀ ≤ q₁`, `β₂` is `tol₂`-optimal for `‖β‖₀ ≤ q₂`, and `q₁ ≤ q₂`,
then `primalL0Obj P β₂ ≤ primalL0Obj P β₁ + tol₂`. -/
public theorem l0_card_path_monotone {m p : Nat} {P : L0BwenProb m p}
    {q₁ q₂ : Nat} {tol₁ tol₂ : Rat} {β₁ β₂ : RVec p}
    (h1 : L0CardOptAt P q₁ tol₁ β₁) (h2 : L0CardOptAt P q₂ tol₂ β₂) (hq : q₁ ≤ q₂) :
    P.primalL0Obj β₂ ≤ P.primalL0Obj β₁ + tol₂ := by
  have hopt := h2.2.2 β₁ h1.1 (Nat.le_trans h1.2.1 hq)
  grind

/-- **Exact Infimum & Exact-Minimizer Monotonicity (`P*(1) ≥ P*(2) ≥ ... ≥ P*(Q)`, `<= std3`):**
1. Every lower bound `L` at cardinality `q₂` is a lower bound at any `q₁ ≤ q₂` (`P*(q₂) ≤ P*(q₁)`).
2. For exact (`tol = 0`) minimizers `β₁, β₂` at `q₁ ≤ q₂`, `P(β₂) ≤ P(β₁)`. -/
public theorem l0_card_infimum_monotone {m p : Nat} (P : L0BwenProb m p) {q₁ q₂ : Nat}
    (hq : q₁ ≤ q₂) :
    (∀ L : Rat, IsCardLowerBound P q₂ L → IsCardLowerBound P q₁ L) ∧
    (∀ β₁ β₂ : RVec p, L0CardOptAt P q₁ 0 β₁ → L0CardOptAt P q₂ 0 β₂ →
      P.primalL0Obj β₂ ≤ P.primalL0Obj β₁) := by
  refine ⟨fun L hL γ hγ hγc => hL γ hγ (Nat.le_trans hγc hq), fun β₁ β₂ h1 h2 => ?_⟩
  have hm := l0_card_path_monotone h1 h2 hq
  grind

/-- **Path Warm-Start Inheritance (`<= std3`):**
Any feasible incumbent `β_prev` at cardinality `q₁` is immediately a valid warm-start incumbent
for `L0CardOpenStackInv` at any larger cardinality `q₂ ≥ q₁`! -/
public theorem l0_card_warm_start_valid {m p : Nat} (P : L0BwenProb m p)
    {q₁ q₂ : Nat} (hq : q₁ ≤ q₂) {β_prev : RVec p} {P_hi tol : Rat}
    (hfeas : P.BoxFeas β_prev) (hcard : supportCount β_prev ≤ q₁)
    (hP : P.primalL0Obj β_prev ≤ P_hi) :
    L0CardOpenStackInv P q₂ β_prev P_hi tol [fun _ => .undec] :=
  l0_card_stack_init P q₂ β_prev P_hi tol hfeas (Nat.le_trans hcard hq) hP

/-- **Regularization Path Objective Monotonicity (`<= std3`):**
Pointwise increasing `lam0` (`∀ j, lam0₁ j ≤ lam0₂ j`) pointwise increases `primalL0Obj`, hence
for any `tol`-optimal solutions `β₁` (at `lam0₁`) and `β₂` (at `lam0₂`) under the same cap `q`,
`P₁(β₁) ≤ P₂(β₂) + tol`. -/
public theorem l0_reg_path_obj_monotone {m p : Nat} (P : L0BwenProb m p)
    (lam0₁ lam0₂ : RVec p) (h1 : ∀ j, 0 ≤ lam0₁ j) (h2 : ∀ j, 0 ≤ lam0₂ j)
    (hle : ∀ j, lam0₁ j ≤ lam0₂ j) :
    (∀ β : RVec p, (P.withLam0 lam0₁ h1).primalL0Obj β ≤ (P.withLam0 lam0₂ h2).primalL0Obj β) ∧
    (∀ q : Nat, ∀ tol : Rat, ∀ β₁ β₂ : RVec p,
      L0CardOptAt (P.withLam0 lam0₁ h1) q tol β₁ →
      (P.withLam0 lam0₂ h2).BoxFeas β₂ → supportCount β₂ ≤ q →
      (P.withLam0 lam0₁ h1).primalL0Obj β₁ ≤ (P.withLam0 lam0₂ h2).primalL0Obj β₂ + tol) := by
  have hpt : ∀ β : RVec p,
      (P.withLam0 lam0₁ h1).primalL0Obj β ≤ (P.withLam0 lam0₂ h2).primalL0Obj β := by
    intro β
    unfold L0BwenProb.primalL0Obj L0BwenProb.primalL0Coord L0BwenProb.withLam0
    have hsum : finSum (fun j => (if β j = 0 then 0 else lam0₁ j) + P.penCoord j (β j)) ≤
        finSum (fun j => (if β j = 0 then 0 else lam0₂ j) + P.penCoord j (β j)) :=
      finSum_le fun j => by
        have hj := hle j
        by_cases hz : β j = 0 <;> simp only [hz, ↓reduceIte] <;> grind
    grind
  refine ⟨hpt, fun q tol β₁ β₂ hopt1 hfeas2 hcard2 => ?_⟩
  have hfeas1 : (P.withLam0 lam0₁ h1).BoxFeas β₂ := hfeas2
  have h12 := hopt1.2.2 β₂ hfeas1 hcard2
  have h22 := hpt β₂
  grind

/-- **Uniform `λ₀` Regularization Path Support Antitonicity (`<= std3`):**
For uniform `ℓ₀` penalties `c₁ < c₂` (`0 ≤ c₁`), exact (`tol = 0`) global minimizers `β₁, β₂`
on the same `BwenProblem` satisfy `supportCount β₂ ≤ supportCount β₁` (larger `λ₀` ⇒ sparser). -/
public theorem l0_reg_path_support_antitone {m p : Nat} (P : L0BwenProb m p)
    {c₁ c₂ : Rat} (hc1 : 0 ≤ c₁) (hlt : c₁ < c₂) {q : Nat} {β₁ β₂ : RVec p}
    (hopt1 : L0CardOptAt (P.withLam0 (fun _ => c₁) (fun _ => hc1)) q 0 β₁)
    (hopt2 : L0CardOptAt (P.withLam0 (fun _ => c₂) (fun _ => by grind)) q 0 β₂) :
    supportCount β₂ ≤ supportCount β₁ := by
  have hsplit : ∀ (c : Rat) (hc : 0 ≤ c) (β : RVec p),
      (P.withLam0 (fun _ => c) (fun _ => hc)).primalL0Obj β =
        P.obj β + (supportCount β : Rat) * c := by
    intro c hc β
    unfold L0BwenProb.primalL0Obj L0BwenProb.primalL0Coord L0BwenProb.withLam0 BwenProblem.obj
    rw [finSum_add]
    have hcnt : finSum (fun j => if β j = 0 then (0 : Rat) else c) =
        (supportCount β : Rat) * c := by
      unfold supportCount
      rw [← finSum_ite_bool_const _ c]
      refine finSum_congr fun j => ?_
      by_cases h0 : β j = 0 <;> simp [h0]
    rw [hcnt]; grind
  have h12 := hopt1.2.2 β₂ hopt2.1 hopt2.2.1
  have h21 := hopt2.2.2 β₁ hopt1.1 hopt1.2.1
  rw [hsplit c₁ hc1 β₁, hsplit c₁ hc1 β₂] at h12
  rw [hsplit c₂ (by grind) β₂, hsplit c₂ (by grind) β₁] at h21
  have hmul : ((supportCount β₂ : Rat) - (supportCount β₁ : Rat)) * (c₂ - c₁) ≤ 0 := by grind
  by_cases hle : supportCount β₂ ≤ supportCount β₁
  · exact hle
  · exfalso
    have hgt_nat : supportCount β₁ < supportCount β₂ := by omega
    have hgt_rat : (supportCount β₁ : Rat) < (supportCount β₂ : Rat) :=
      Rat.natCast_lt_natCast.mpr hgt_nat
    have hpos := rat_mul_pos (by grind : 0 < (supportCount β₂ : Rat) - (supportCount β₁ : Rat))
      (by grind : 0 < c₂ - c₁)
    grind

/-! ## 3. Sequential Cascade Composition for `L0CardPathCertified` -/

/-- Any certified path satisfies pairwise `tol`-monotonicity along `1 ≤ q₁ ≤ q₂ ≤ Q`. -/
public theorem l0_card_path_certified_monotone {m p : Nat} {P : L0BwenProb m p} {Q : Nat}
    {tol : Rat} {path : Nat → RVec p} (hcert : L0CardPathCertified P Q tol path)
    {q₁ q₂ : Nat} (hq1 : 1 ≤ q₁) (hq12 : q₁ ≤ q₂) (hq2 : q₂ ≤ Q) :
    P.primalL0Obj (path q₂) ≤ P.primalL0Obj (path q₁) + tol :=
  l0_card_path_monotone (hcert q₁ hq1 (Nat.le_trans hq12 hq2))
    (hcert q₂ (Nat.le_trans hq1 hq12) hq2) hq12

/-- Base step (`Q = 1`): `bestSingleton P` certifies a length-`1` cardinality path (zero BnB!). -/
public theorem l0_card_path_base_singleton {m p : Nat} (P : L0BwenProb m p) {tol : Rat}
    (htol : 0 ≤ tol) :
    L0CardPathCertified P 1 tol (fun _ => P.bestSingleton) := by
  intro q hq1 hqle
  have heq : q = 1 := by omega
  subst heq
  exact l0_card_singleton_opt_at P htol

/-- Inductive cascade step: appending a closed BnB stack witness at `Q + 1` extends a certified
path of length `Q` to length `Q + 1`. -/
public theorem l0_card_path_extend {m p : Nat} {P : L0BwenProb m p} {Q : Nat}
    {tol P_hi : Rat} {path : Nat → RVec p} {β_next : RVec p}
    (hprev : L0CardPathCertified P Q tol path)
    (hnext : L0CardOpenStackInv P (Q + 1) β_next P_hi tol []) :
    L0CardPathCertified P (Q + 1) tol (fun q => if q = Q + 1 then β_next else path q) := by
  intro q hq1 hqle
  by_cases hlast : q = Q + 1
  · subst hlast
    simp only [↓reduceIte]
    exact l0_card_stack_empty_global_opt hnext
  · simp only [hlast, ↓reduceIte]
    exact hprev q hq1 (by omega)

/-- **Sequential Cascade Composition Theorem (`<= std3`):**
Given closed BnB stack witnesses `L0CardOpenStackInv P q (path q) (P_hi q) tol []` for every
`q ∈ 1..Q`, `path` satisfies `L0CardPathCertified P Q tol path` AND pairwise `tol`-monotonicity
across all `1 ≤ q₁ ≤ q₂ ≤ Q`! -/
public theorem l0_card_path_of_steps {m p : Nat} (P : L0BwenProb m p) (Q : Nat)
    (tol : Rat) (path : Nat → RVec p) (P_hi : Nat → Rat)
    (hsteps : ∀ q : Nat, 1 ≤ q → q ≤ Q → L0CardOpenStackInv P q (path q) (P_hi q) tol []) :
    L0CardPathCertified P Q tol path ∧
      (∀ q₁ q₂ : Nat, 1 ≤ q₁ → q₁ ≤ q₂ → q₂ ≤ Q →
        P.primalL0Obj (path q₂) ≤ P.primalL0Obj (path q₁) + tol) := by
  have hcert : L0CardPathCertified P Q tol path := fun q hq1 hqle =>
    l0_card_stack_empty_global_opt (hsteps q hq1 hqle)
  exact ⟨hcert, fun _ _ hq1 hq12 hq2 => l0_card_path_certified_monotone hcert hq1 hq12 hq2⟩

/-- **Hybrid Cascade Composition (`q = 1` Closed-Form + `q = 2..Q` BnB Stacks, `<= std3`):**
Combines zero-node `bestSingleton P` at `q = 1` with closed BnB stacks at `q ∈ 2..Q` into a
full `L0CardPathCertified P Q tol path` certificate! -/
public theorem l0_card_path_of_singleton_and_stacks {m p : Nat} (P : L0BwenProb m p) (Q : Nat)
    {tol : Rat} (htol : 0 ≤ tol) (path : Nat → RVec p) (P_hi : Nat → Rat)
    (h1 : path 1 = P.bestSingleton)
    (hsteps : ∀ q : Nat, 2 ≤ q → q ≤ Q → L0CardOpenStackInv P q (path q) (P_hi q) tol []) :
    L0CardPathCertified P Q tol path ∧
      (∀ q₁ q₂ : Nat, 1 ≤ q₁ → q₁ ≤ q₂ → q₂ ≤ Q →
        P.primalL0Obj (path q₂) ≤ P.primalL0Obj (path q₁) + tol) := by
  have hcert : L0CardPathCertified P Q tol path := by
    intro q hq1 hqle
    by_cases hqeq : q = 1
    · subst hqeq; rw [h1]; exact l0_card_singleton_opt_at P htol
    · exact l0_card_stack_empty_global_opt (hsteps q (by omega) hqle)
  exact ⟨hcert, fun _ _ hq1 hq12 hq2 => l0_card_path_certified_monotone hcert hq1 hq12 hq2⟩

end

#assert_std3 L0BwenProb.primalL0Obj_zeroVec
#assert_std3 L0BwenProb.supportCount_le_one_cases
#assert_std3 L0BwenProb.singletonVec_coord_opt
#assert_std3 L0BwenProb.l0_card_singleton_opt
#assert_std3 l0_card_singleton_opt_at
#assert_std3 l0_card_path_monotone
#assert_std3 l0_card_infimum_monotone
#assert_std3 l0_card_warm_start_valid
#assert_std3 l0_reg_path_obj_monotone
#assert_std3 l0_reg_path_support_antitone
#assert_std3 l0_card_path_certified_monotone
#assert_std3 l0_card_path_base_singleton
#assert_std3 l0_card_path_extend
#assert_std3 l0_card_path_of_steps
#assert_std3 l0_card_path_of_singleton_and_stacks

end LeanQbe.T.Examples.NumOpt.Spec
