/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.NumOpt.Proofs.L0.L0VerifiedSolverSpecs
import LeanQbe.T.Examples.NumOpt.Proofs.Convex.CheckerHelpers
import Init.Grind
meta import LeanQbe.T.Native.Std3Guard

/-!
# `NumOpt.Proofs.L0Solver.MathHelpers`: Pure `UnifiedProb` `ℓ₀` Duality & Stack-Invariant Lemmas

Pure (`<= std3`) math & sizing lemmas shared by `Proofs/L0Solver/*` and `L0Proc`:
1. `unifiedL0_penCoord_zero`, `unifiedL0_obj_of_unifiedObj` (when `L0ValidProb P lam0`).
2. `unifiedL0_node_weak_duality` and `unifiedL0_screen_fix0_sound` from `L0NodeDualCert`.
3. `unifiedL0_stack_init`, `unifiedL0_stack_incumbent_update`, `unifiedL0_stack_prune`,
   `unifiedL0_stack_screen_partial`, `unifiedL0_stack_branch`, `unifiedL0_stack_empty_global_opt`.
4. `bwenL0VsolvWorkBytes` sizing and bitvector arithmetic helpers.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.NumOpt.Proofs.L0Solver.MathHelpers

open LeanQbe.T LeanQbe.T.Examples.NumOpt.Spec
open LeanQbe.T.Examples.NumOpt.Proofs.CheckerSpecs
open LeanQbe.T.Examples.NumOpt.Proofs.CheckerHelpers
open LeanQbe.T.Examples.NumOpt.Proofs.L0VerifiedSolverSpecs

public section

theorem unifiedL0_penCoord_zero (P : UnifiedProb) (j : Fin P.p) : P.penCoord j 0 = 0 := by
  unfold UnifiedProb.penCoord ratPosPart ratNegPart ratSq
  simp; grind

theorem unifiedL0_dot_matVec (P : UnifiedProb) (β : RVec P.p) (θ : RVec P.n) :
    dot (P.matVec β) θ = finSum (fun j : Fin P.p => β j * P.xtVec θ j) := by
  unfold dot UnifiedProb.matVec UnifiedProb.xtVec UnifiedProb.col
  have h1 : finSum (fun i : Fin P.n => finSum (fun j : Fin P.p => P.X i j * β j) * θ i) =
      finSum (fun i : Fin P.n => finSum (fun j : Fin P.p => P.X i j * β j * θ i)) := by
    refine finSum_congr fun i => ?_
    have hmul : finSum (fun j : Fin P.p => P.X i j * β j) * θ i =
        θ i * finSum (fun j : Fin P.p => P.X i j * β j) := by grind
    rw [hmul, ← finSum_mul_left]
    exact finSum_congr fun j => by grind
  rw [h1, finSum_swap]
  refine finSum_congr fun j => ?_
  unfold dot
  rw [← finSum_mul_left]
  exact finSum_congr fun i => by grind

private theorem finSum_eq_one {k : Nat} (hk : k = 1) (f : Fin k → Rat) :
    finSum f = f ⟨0, by omega⟩ := by
  subst hk; unfold finSum
  change (0 : Rat) + f ⟨0, by decide⟩ = f ⟨0, by decide⟩
  grind

theorem unifiedL0_obj_of_unifiedObj {P : UnifiedProb} {lam0 : RVec P.p}
    (hval : L0ValidProb P lam0) (β : RVec P.p) (s : Fin P.effNg → Rat) :
    unifiedL0Obj P lam0 β =
      P.unifiedObj β s + finSum (fun j : Fin P.p => if β j = 0 then 0 else lam0 j) := by
  rcases hval with ⟨hng, hkind, _, _⟩
  unfold unifiedL0Obj UnifiedProb.unifiedObj
  have heff : P.effNg = 1 := by unfold UnifiedProb.effNg; simp [hng]
  have hblk : finSum (fun g : Fin P.effNg => P.blockPen g β (s g)) =
      finSum (fun j : Fin P.p => P.penCoord j (β j)) := by
    rw [finSum_eq_one heff]
    unfold UnifiedProb.blockPen
    rw [hkind ⟨0, by omega⟩]
    have hg0 : P.g0 ⟨0, by omega⟩ = 0 := P.hgPtr0
    have hg1 : P.g1 ⟨0, by omega⟩ = P.p := by
      unfold UnifiedProb.g1
      have hlast := P.hgPtrLast
      have heq : (⟨0, by omega⟩ : Fin P.effNg).succ =
          ⟨if P.ng == 0 then 1 else P.ng, Nat.lt_succ_self _⟩ := by
        apply Fin.ext; simp [hng]
      rw [heq]; exact hlast
    rw [hg0, hg1]
    unfold rangeSum
    exact finSum_congr fun j => by
      have hj : 0 ≤ j.val ∧ j.val < P.p := ⟨Nat.zero_le _, j.isLt⟩
      simp [hj]
  rw [hblk, finSum_add]; grind

/-- **Weak Duality for `L0NodeDualCert` on `UnifiedProb` (`<= std3`):**
For any `β` with `P.BoxFeas β` and `Consistent assign β`, `D_lo ≤ unifiedL0Obj P lam0 β`. -/
theorem unifiedL0_node_weak_duality {P : UnifiedProb} {lam0 : RVec P.p}
    {assign : Fin P.p → NodeState} {θ : RVec P.n} {D_lo : Rat}
    (hcert : L0NodeDualCert P lam0 assign θ D_lo)
    {β : RVec P.p} (hβ : P.BoxFeas β) (hcons : Consistent assign β) :
    D_lo ≤ unifiedL0Obj P lam0 β := by
  rcases hcert with ⟨C, hC, hD⟩
  unfold unifiedL0Obj
  have hsq : (1 / 2) * normSq (P.res β) - (dot P.y θ - (1 / 2) * normSq θ) =
      (1 / 2) * normSq (vecSub (P.res β) θ) - dot (P.matVec β) θ := by
    have hdot : dot (P.res β) θ = dot P.y θ - dot (P.matVec β) θ := by
      unfold dot UnifiedProb.res vecSub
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
  rw [unifiedL0_dot_matVec P β θ] at hsq
  have h1 : 0 ≤ (1 / 2) * normSq (vecSub (P.res β) θ) :=
    Rat.mul_nonneg (rat_div_nonneg (by decide) (by decide)) (normSq_nonneg _)
  have hcoord : ∀ j : Fin P.p,
      (if assign j = .fixed1 then lam0 j else 0) -
        (match assign j with
         | .fixed0 => 0
         | .fixed1 => C j
         | .undec => max 0 (C j - lam0 j)) ≤
      (if β j = 0 then 0 else lam0 j) + P.penCoord j (β j) - β j * P.xtVec θ j := by
    intro j
    cases ha : assign j with
    | fixed0 =>
      have hz : β j = 0 := (hcons j).1 ha
      rw [hz, unifiedL0_penCoord_zero P j]; simp; grind
    | fixed1 =>
      have hnz : β j ≠ 0 := (hcons j).2 ha
      have hcj := hC j (by rw [ha]; intro h; cases h) (β j) (hβ j).1 (hβ j).2
      simp only [hnz, ↓reduceIte]; grind
    | undec =>
      by_cases hz : β j = 0
      · rw [hz, unifiedL0_penCoord_zero P j]
        simp only [↓reduceIte]
        have hm := L0BwenProb.rat_max_ge_left 0 (C j - lam0 j)
        grind
      · have hcj := hC j (by rw [ha]; intro h; cases h) (β j) (hβ j).1 (hβ j).2
        simp only [hz, ↓reduceIte]
        have hm := L0BwenProb.rat_max_ge_right 0 (C j - lam0 j)
        grind
  have hsum := finSum_le hcoord
  rw [finSum_sub, finSum_sub] at hsum
  clear hC hβ hcons hcoord
  grind

/-- Coordinate screening soundness on `UnifiedProb`: if `assign j = .undec` and `cj + G < lam0 j`
with `G ≥ U - D_lo`, then every box-feasible `β` consistent with `assign` and
`unifiedL0Obj P lam0 β ≤ U` satisfies `β j = 0`. -/
theorem unifiedL0_screen_fix0_sound {P : UnifiedProb} {lam0 : RVec P.p}
    {assign : Fin P.p → NodeState} {θ : RVec P.n} {D_lo U G : Rat}
    (hcert : L0NodeDualCert P lam0 assign θ D_lo)
    {β : RVec P.p} (hβ : P.BoxFeas β) (hcons : Consistent assign β)
    (hU : unifiedL0Obj P lam0 β ≤ U) (hG : U - D_lo ≤ G)
    (j : Fin P.p) (hundec : assign j = .undec)
    (cj : Rat)
    (hcj : ∀ z : Rat, loSat (P.lo j) z → hiSat (P.hi j) z → P.xtVec θ j * z ≤ P.penCoord j z + cj)
    (hscr : cj + G < lam0 j) :
    β j = 0 := by
  by_cases h0 : β j = 0
  · exact h0
  · exfalso
    rcases hcert with ⟨C, hC, hD⟩
    -- Replace `C j` by `cj` and switch `assign j` from `.undec` to `.fixed1`!
    let a1 := setAssign assign j .fixed1
    let C1 : Fin P.p → Rat := fun k => if k = j then cj else C k
    have hcert1 : L0NodeDualCert P lam0 a1 θ (D_lo + (lam0 j - cj)) := by
      refine ⟨C1, ?_, ?_⟩
      · intro k hkne z hlo hhi
        dsimp only [C1]
        by_cases hkj : k = j
        · subst hkj; simp only [↓reduceIte]; exact hcj z hlo hhi
        · simp only [hkj, ↓reduceIte]
          have hne' : assign k ≠ .fixed0 := by
            intro h; apply hkne; unfold a1 setAssign; simp [hkj, h]
          exact hC k hne' z hlo hhi
      · -- Compare `∑ fixed1 lam0 - ∑ conj` between `assign` and `a1`:
        have hdiff_lam : finSum (fun k : Fin P.p => if a1 k = .fixed1 then lam0 k else 0) -
            finSum (fun k : Fin P.p => if assign k = .fixed1 then lam0 k else 0) = lam0 j := by
          rw [← finSum_sub]
          have hc : finSum (fun k : Fin P.p =>
              (if a1 k = .fixed1 then lam0 k else 0) -
              (if assign k = .fixed1 then lam0 k else 0)) =
            finSum (fun k : Fin P.p => if k = j then lam0 j else 0) :=
            finSum_congr fun k => by
              unfold a1 setAssign
              by_cases hkj : k = j
              · subst hkj; simp [hundec]; grind
              · simp [hkj]; grind
          rw [hc, finSum_ite_eq]
        have hdiff_conj : finSum (fun k : Fin P.p =>
              match a1 k with
              | .fixed0 => 0
              | .fixed1 => C1 k
              | .undec => max 0 (C1 k - lam0 k)) -
            finSum (fun k : Fin P.p =>
              match assign k with
              | .fixed0 => 0
              | .fixed1 => C k
              | .undec => max 0 (C k - lam0 k)) =
            cj - max 0 (C j - lam0 j) := by
          rw [← finSum_sub]
          have hc : finSum (fun k : Fin P.p =>
              (match a1 k with
               | .fixed0 => 0
               | .fixed1 => C1 k
               | .undec => max 0 (C1 k - lam0 k)) -
              (match assign k with
               | .fixed0 => 0
               | .fixed1 => C k
               | .undec => max 0 (C k - lam0 k))) =
            finSum (fun k : Fin P.p => if k = j then cj - max 0 (C j - lam0 j) else 0) :=
            finSum_congr fun k => by
              unfold a1 setAssign; dsimp only [C1]
              by_cases hkj : k = j
              · subst hkj; simp [hundec]
              · simp [hkj]; grind
          rw [hc, finSum_ite_eq]
        have hm0 := L0BwenProb.rat_max_ge_left 0 (C j - lam0 j)
        have hlin : ∀ (d y0 s1 s2 c1 c2 l0 cj0 m0 : Rat),
            d ≤ y0 + s1 - c1 → s2 - s1 = l0 → c2 - c1 = cj0 - m0 → 0 ≤ m0 →
            d + (l0 - cj0) ≤ y0 + s2 - c2 := fun _ _ _ _ _ _ _ _ _ _ _ _ _ => by grind
        exact hlin D_lo (dot P.y θ - (1 / 2) * normSq θ) _ _ _ _ (lam0 j) cj _
          hD hdiff_lam hdiff_conj hm0
    have hcons1 : Consistent a1 β := consistent_setAssign_fixed1 hcons h0
    have hw1 := unifiedL0_node_weak_duality hcert1 hβ hcons1
    grind

/-! ## 2. Open-Stack Partition Invariant Steps on `UnifiedProb` -/

theorem unifiedL0_stack_init {P : UnifiedProb} {lam0 β_best : RVec P.p} {P_hi tol : Rat}
    (hfeas : P.BoxFeas β_best) (hP : unifiedL0Obj P lam0 β_best ≤ P_hi) :
    UnifiedL0OpenStackInv P lam0 β_best P_hi tol [fun _ => .undec] :=
  ⟨hfeas, hP, fun β _ => Or.inl ⟨fun _ => .undec, by simp, consistent_all_undec β⟩⟩

theorem unifiedL0_stack_incumbent_update {P : UnifiedProb} {lam0 β_best β_new : RVec P.p}
    {P_hi P_hi_new tol : Rat} {stack : List (Fin P.p → NodeState)}
    (hinv : UnifiedL0OpenStackInv P lam0 β_best P_hi tol stack)
    (hfeas : P.BoxFeas β_new) (hPnew : unifiedL0Obj P lam0 β_new ≤ P_hi_new)
    (hle : P_hi_new ≤ P_hi) :
    UnifiedL0OpenStackInv P lam0 β_new P_hi_new tol stack := by
  refine ⟨hfeas, hPnew, fun β hβ => ?_⟩
  rcases hinv.2.2 β hβ with hopen | hcert
  · exact Or.inl hopen
  · exact Or.inr (by grind)

theorem unifiedL0_stack_prune {P : UnifiedProb} {lam0 β_best : RVec P.p}
    {P_hi tol D_lo : Rat} {a : Fin P.p → NodeState} {rest : List (Fin P.p → NodeState)}
    (hinv : UnifiedL0OpenStackInv P lam0 β_best P_hi tol (a :: rest))
    (θ : RVec P.n) (hcert : L0NodeDualCert P lam0 a θ D_lo) (hprune : P_hi - D_lo ≤ tol) :
    UnifiedL0OpenStackInv P lam0 β_best P_hi tol rest := by
  refine ⟨hinv.1, hinv.2.1, fun β hβ => ?_⟩
  rcases hinv.2.2 β hβ with ⟨b, hb, hcons⟩ | hok
  · simp only [List.mem_cons] at hb
    rcases hb with rfl | hrest
    · have hw := unifiedL0_node_weak_duality hcert hβ hcons
      exact Or.inr (by grind)
    · exact Or.inl ⟨b, hrest, hcons⟩
  · exact Or.inr hok

theorem unifiedL0_stack_screen_fix0 {P : UnifiedProb} {lam0 β_best : RVec P.p}
    {P_hi tol D_lo G : Rat} {a a' : Fin P.p → NodeState} {rest : List (Fin P.p → NodeState)}
    (hinv : UnifiedL0OpenStackInv P lam0 β_best P_hi tol (a :: rest))
    (htol : 0 ≤ tol) (θ : RVec P.n) (hcert : L0NodeDualCert P lam0 a θ D_lo)
    (hG : P_hi - D_lo ≤ G)
    (hstep : ∀ j : Fin P.p, a' j = a j ∨
      (a j = .undec ∧ a' j = .fixed0 ∧
       ∃ cj : Rat,
         (∀ z : Rat, loSat (P.lo j) z → hiSat (P.hi j) z → P.xtVec θ j * z ≤ P.penCoord j z + cj) ∧
         cj + G < lam0 j)) :
    UnifiedL0OpenStackInv P lam0 β_best P_hi tol (a' :: rest) := by
  refine ⟨hinv.1, hinv.2.1, fun β hβ => ?_⟩
  rcases hinv.2.2 β hβ with ⟨b, hb, hcons⟩ | hok
  · simp only [List.mem_cons] at hb
    rcases hb with rfl | hrest
    · by_cases hU : unifiedL0Obj P lam0 β ≤ P_hi
      · refine Or.inl ⟨a', by simp, fun j => ?_⟩
        rcases hstep j with heq | ⟨hu, hf0, cj, hcj, hscr⟩
        · rw [heq]; exact hcons j
        · rw [hf0]
          have hz := unifiedL0_screen_fix0_sound hcert hβ hcons hU hG j hu cj hcj hscr
          exact ⟨fun _ => hz, fun h => (by cases h)⟩
      · exact Or.inr (by grind)
    · exact Or.inl ⟨b, List.mem_cons_of_mem _ hrest, hcons⟩
  · exact Or.inr hok

theorem unifiedL0_stack_branch {P : UnifiedProb} {lam0 β_best : RVec P.p}
    {P_hi tol : Rat} {a : Fin P.p → NodeState} {rest : List (Fin P.p → NodeState)}
    (hinv : UnifiedL0OpenStackInv P lam0 β_best P_hi tol (a :: rest)) (j : Fin P.p) :
    UnifiedL0OpenStackInv P lam0 β_best P_hi tol
      (setAssign a j .fixed0 :: setAssign a j .fixed1 :: rest) := by
  refine ⟨hinv.1, hinv.2.1, fun β hβ => ?_⟩
  rcases hinv.2.2 β hβ with ⟨b, hb, hcons⟩ | hok
  · simp only [List.mem_cons] at hb
    rcases hb with rfl | hrest
    · by_cases h0 : β j = 0
      · exact Or.inl ⟨setAssign b j .fixed0, by simp, consistent_setAssign_fixed0 hcons h0⟩
      · exact Or.inl ⟨setAssign b j .fixed1, by simp, consistent_setAssign_fixed1 hcons h0⟩
    · exact Or.inl ⟨b, by simp [hrest], hcons⟩
  · exact Or.inr hok

theorem unifiedL0_stack_empty_global_opt {P : UnifiedProb} {lam0 β_best : RVec P.p}
    {P_hi tol : Rat}
    (hinv : UnifiedL0OpenStackInv P lam0 β_best P_hi tol []) :
    P.BoxFeas β_best ∧
    unifiedL0Obj P lam0 β_best ≤ P_hi ∧
    ∀ β : RVec P.p, P.BoxFeas β →
      unifiedL0Obj P lam0 β_best - unifiedL0Obj P lam0 β ≤ tol := by
  refine ⟨hinv.1, hinv.2.1, fun β hβ => ?_⟩
  rcases hinv.2.2 β hβ with ⟨_, hmem, _⟩ | hok
  · simp at hmem
  · have hP := hinv.2.1; grind

/-! ## 3. Sizing Arithmetic Helpers -/

theorem bwenL0VsolvWorkBytes_eq_zero_of_bad {n p : Nat}
    (hbad : n = 0 ∨ p = 0 ∨ n > bwenMaxDim ∨ p > l0VsolvMaxP) :
    bwenL0VsolvWorkBytes n p = 0 := by
  unfold bwenL0VsolvWorkBytes
  have hcond : (n == 0 || p == 0 || n > bwenMaxDim || p > l0VsolvMaxP) = true := by
    simp only [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq]
    rcases hbad with h | h | h | h <;> simp [h]
  simp only [hcond, ↓reduceIte]

theorem bwenL0VsolvWorkBytes_eq_of_valid {n p : Nat}
    (hn1 : 1 ≤ n) (hnM : n ≤ bwenMaxDim) (hp1 : 1 ≤ p) (hpM : p ≤ l0VsolvMaxP) :
    bwenL0VsolvWorkBytes n p =
      bwenOutHdrBytes + p * 8 + bwenAlign8 104 + bwenAlign8 160 +
      2 * n * 8 + p * 8 + n * 8 + n * 8 + bwenAlign8 p + (p + 2) * bwenAlign8 p := by
  unfold bwenL0VsolvWorkBytes
  have hfalse : (n == 0 || p == 0 || n > bwenMaxDim || p > l0VsolvMaxP) = false := by
    simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne, decide_eq_false_iff_not]
    omega
  simp only [hfalse, Bool.false_eq_true, ↓reduceIte]

theorem bwenL0VsolvWorkBytes_lt_2_50 (n p : Nat) : bwenL0VsolvWorkBytes n p < 2 ^ 50 := by
  unfold bwenL0VsolvWorkBytes bwenMaxDim l0VsolvMaxP bwenOutHdrBytes bwenAlign8
  split
  · decide
  · rename_i h
    simp only [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq, not_or] at h
    have hn : n ≤ 1048576 := by omega
    have hp : p ≤ 4096 := by omega
    dsimp only
    have hpp : (p + 2) * (((p + 7) / 8) * 8) ≤ 4098 * 4104 :=
      Nat.mul_le_mul (by omega) (by omega)
    omega

end

#assert_std3 unifiedL0_obj_of_unifiedObj
#assert_std3 unifiedL0_node_weak_duality
#assert_std3 unifiedL0_screen_fix0_sound
#assert_std3 unifiedL0_stack_init
#assert_std3 unifiedL0_stack_incumbent_update
#assert_std3 unifiedL0_stack_prune
#assert_std3 unifiedL0_stack_screen_fix0
#assert_std3 unifiedL0_stack_branch
#assert_std3 unifiedL0_stack_empty_global_opt

end LeanQbe.T.Examples.NumOpt.Proofs.L0Solver.MathHelpers
