/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.NumOpt.Proofs.L0.L0VerifiedSolverSpecs
import LeanQbe.T.Examples.NumOpt.Proofs.Convex.CheckerHelpers
import LeanQbe.T.FlatLemmas
import LeanQbe.T.Examples.GrindCheckers.Common.ProofPrelude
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

private local instance : Std.Associative (α := Rat) (· + ·) := ⟨Rat.add_assoc⟩
private local instance : Std.Commutative (α := Rat) (· + ·) := ⟨Rat.add_comm⟩
private local instance : Std.Associative (α := Rat) (· * ·) := ⟨Rat.mul_assoc⟩
private local instance : Std.Commutative (α := Rat) (· * ·) := ⟨Rat.mul_comm⟩

private theorem mh_sub_le {a b c d : Rat} (h1 : a ≤ b) (h2 : d ≤ c) : a - c ≤ b - d := by
  rw [Rat.sub_eq_add_neg, Rat.sub_eq_add_neg]
  exact Rat.le_trans (Rat.add_le_add_right.mpr h1) (Rat.add_le_add_left.mpr (Rat.neg_le_neg h2))

public section

theorem unifiedL0_penCoord_zero (P : UnifiedProb) (j : Fin P.p) : P.penCoord j 0 = 0 := by
  unfold UnifiedProb.penCoord ratPosPart ratNegPart ratSq
  have h0 : (0 : Rat) ≤ 0 := Rat.le_refl
  simp only [h0, ↓reduceIte, show -(0 : Rat) = 0 from rfl, Rat.mul_zero, Rat.add_zero]

theorem unifiedL0_dot_matVec (P : UnifiedProb) (β : RVec P.p) (θ : RVec P.n) :
    dot (P.matVec β) θ = finSum (fun j : Fin P.p => β j * P.xtVec θ j) := by
  unfold dot UnifiedProb.matVec UnifiedProb.xtVec UnifiedProb.col
  have h1 : finSum (fun i : Fin P.n => finSum (fun j : Fin P.p => P.X i j * β j) * θ i) =
      finSum (fun i : Fin P.n => finSum (fun j : Fin P.p => P.X i j * β j * θ i)) :=
    finSum_congr fun i => by
      rw [Rat.mul_comm _ (θ i), ← finSum_mul_left]; exact finSum_congr fun _ => by ac_rfl
  rw [h1, finSum_swap]; refine finSum_congr fun j => ?_
  unfold dot; rw [← finSum_mul_left]; exact finSum_congr fun _ => by ac_rfl

private theorem finSum_eq_one {k : Nat} (hk : k = 1) (f : Fin k → Rat) :
    finSum f = f ⟨0, hk ▸ Nat.zero_lt_one⟩ := by
  subst hk; exact Rat.zero_add (f ⟨0, Nat.zero_lt_one⟩)

theorem unifiedL0_obj_of_unifiedObj {P : UnifiedProb} {lam0 : RVec P.p}
    (hval : L0ValidProb P lam0) (β : RVec P.p) (s : Fin P.effNg → Rat) :
    unifiedL0Obj P lam0 β =
      P.unifiedObj β s + finSum (fun j : Fin P.p => if β j = 0 then 0 else lam0 j) := by
  rcases hval with ⟨hng, hkind, _, _⟩
  unfold unifiedL0Obj UnifiedProb.unifiedObj
  have heff : P.effNg = 1 := by unfold UnifiedProb.effNg; simp [hng]
  let g0 : Fin P.effNg := ⟨0, heff ▸ Nat.zero_lt_one⟩
  have hblk : finSum (fun g : Fin P.effNg => P.blockPen g β (s g)) =
      finSum (fun j : Fin P.p => P.penCoord j (β j)) := by
    rw [finSum_eq_one heff]; unfold UnifiedProb.blockPen
    have hg0 : P.g0 g0 = 0 := P.hgPtr0
    have hg1 : P.g1 g0 = P.p := by
      unfold UnifiedProb.g1
      have heq : g0.succ = ⟨if P.ng == 0 then 1 else P.ng, Nat.lt_succ_self _⟩ := by
        apply Fin.ext; simp [g0, hng]
      rw [heq]; exact P.hgPtrLast
    rw [hkind g0, hg0, hg1]; unfold rangeSum
    exact finSum_congr fun j => by
      have hj : 0 ≤ j.val ∧ j.val < P.p := ⟨Nat.zero_le _, j.isLt⟩; simp [hj]
  rw [hblk, finSum_add]; ac_rfl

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
      unfold dot UnifiedProb.res vecSub; rw [← finSum_sub]
      exact finSum_congr fun _ => by
        rw [Rat.sub_eq_add_neg, Rat.add_mul, Rat.neg_mul, ← Rat.sub_eq_add_neg]
    have hns : normSq (vecSub (P.res β) θ) =
        normSq (P.res β) - 2 * dot (P.res β) θ + normSq θ := by
      unfold normSq dot vecSub ratSq
      have h1 : finSum (fun i => (P.res β i - θ i) * (P.res β i - θ i)) =
          finSum (fun i => P.res β i * P.res β i + ((-2) * (P.res β i * θ i) + θ i * θ i)) :=
        finSum_congr fun _ => by grind
      rw [h1, finSum_add, finSum_add, finSum_mul_left]; grind
    rw [hns, hdot]; grind
  rw [unifiedL0_dot_matVec P β θ] at hsq
  have h1 : 0 ≤ (1 / 2) * normSq (vecSub (P.res β) θ) :=
    Rat.mul_nonneg (rat_div_nonneg (by decide) (by decide)) (normSq_nonneg _)
  have hcoord : ∀ j : Fin P.p,
      (if assign j = .fixed1 then lam0 j else 0) -
        (match assign j with
         | .fixed0 => 0 | .fixed1 => C j | .undec => max 0 (C j - lam0 j)) ≤
      (if β j = 0 then 0 else lam0 j) + P.penCoord j (β j) - β j * P.xtVec θ j := fun j => by
    cases ha : assign j with
    | fixed0 =>
      rw [(hcons j).1 ha, unifiedL0_penCoord_zero P j]; simp [Rat.zero_mul, Rat.add_zero]
    | fixed1 =>
      have hnz : β j ≠ 0 := (hcons j).2 ha
      have hcj := hC j (by rw [ha]; intro h; cases h) (β j) (hβ j).1 (hβ j).2
      simp only [hnz, ↓reduceIte]; grind
    | undec =>
      by_cases hz : β j = 0
      · rw [hz, unifiedL0_penCoord_zero P j]; simp only [↓reduceIte]
        have hm := L0BwenProb.rat_max_ge_left 0 (C j - lam0 j); grind
      · have hcj := hC j (by rw [ha]; intro h; cases h) (β j) (hβ j).1 (hβ j).2
        simp only [hz, ↓reduceIte]
        have hm := L0BwenProb.rat_max_ge_right 0 (C j - lam0 j); grind
  have hsum := finSum_le hcoord
  rw [finSum_sub, finSum_sub] at hsum; clear hC hβ hcons hcoord; grind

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
    let a1 := setAssign assign j .fixed1
    let C1 : Fin P.p → Rat := fun k => if k = j then cj else C k
    have hcert1 : L0NodeDualCert P lam0 a1 θ (D_lo + (lam0 j - cj)) := by
      refine ⟨C1, ?_, ?_⟩
      · intro k hkne z hlo hhi; dsimp only [C1]
        by_cases hkj : k = j
        · subst hkj; simp only [↓reduceIte]; exact hcj z hlo hhi
        · simp only [hkj, ↓reduceIte]
          exact hC k (fun h => hkne (by unfold a1 setAssign; simp [hkj, h])) z hlo hhi
      · have hdiff_lam : finSum (fun k : Fin P.p => if a1 k = .fixed1 then lam0 k else 0) -
            finSum (fun k : Fin P.p => if assign k = .fixed1 then lam0 k else 0) = lam0 j := by
          rw [← finSum_sub]
          have hc : finSum (fun k : Fin P.p =>
              (if a1 k = .fixed1 then lam0 k else 0) -
              (if assign k = .fixed1 then lam0 k else 0)) =
            finSum (fun k : Fin P.p => if k = j then lam0 j else 0) :=
            finSum_congr fun k => by
              unfold a1 setAssign
              by_cases hkj : k = j
              · subst hkj; simp [hundec, Rat.sub_eq_add_neg, Rat.add_zero]
              · simp [hkj, Rat.sub_self]
          rw [hc, finSum_ite_eq]
        have hdiff_conj : finSum (fun k : Fin P.p =>
              match a1 k with
              | .fixed0 => 0 | .fixed1 => C1 k | .undec => max 0 (C1 k - lam0 k)) -
            finSum (fun k : Fin P.p =>
              match assign k with
              | .fixed0 => 0 | .fixed1 => C k | .undec => max 0 (C k - lam0 k)) =
            cj - max 0 (C j - lam0 j) := by
          rw [← finSum_sub]
          have hc : finSum (fun k : Fin P.p =>
              (match a1 k with
               | .fixed0 => 0 | .fixed1 => C1 k | .undec => max 0 (C1 k - lam0 k)) -
              (match assign k with
               | .fixed0 => 0 | .fixed1 => C k | .undec => max 0 (C k - lam0 k))) =
            finSum (fun k : Fin P.p => if k = j then cj - max 0 (C j - lam0 j) else 0) :=
            finSum_congr fun k => by
              unfold a1 setAssign; dsimp only [C1]
              by_cases hkj : k = j
              · subst hkj; simp [hundec]
              · simp [hkj, Rat.sub_self]
          rw [hc, finSum_ite_eq]
        have hm0 := L0BwenProb.rat_max_ge_left 0 (C j - lam0 j)
        have hlin : ∀ (d y0 s1 s2 c1 c2 l0 cj0 m0 : Rat),
            d ≤ y0 + s1 - c1 → s2 - s1 = l0 → c2 - c1 = cj0 - m0 → 0 ≤ m0 →
            d + (l0 - cj0) ≤ y0 + s2 - c2 := fun _ _ _ _ _ _ _ _ _ _ _ _ _ => by grind
        exact hlin D_lo (dot P.y θ - (1 / 2) * normSq θ) _ _ _ _ (lam0 j) cj _
          hD hdiff_lam hdiff_conj hm0
    have hw1 := unifiedL0_node_weak_duality hcert1 hβ (consistent_setAssign_fixed1 hcons h0)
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
  · exact Or.inr (Rat.le_trans (mh_sub_le hle Rat.le_refl) hcert)

theorem unifiedL0_stack_prune {P : UnifiedProb} {lam0 β_best : RVec P.p}
    {P_hi tol D_lo : Rat} {a : Fin P.p → NodeState} {rest : List (Fin P.p → NodeState)}
    (hinv : UnifiedL0OpenStackInv P lam0 β_best P_hi tol (a :: rest))
    (θ : RVec P.n) (hcert : L0NodeDualCert P lam0 a θ D_lo) (hprune : P_hi - D_lo ≤ tol) :
    UnifiedL0OpenStackInv P lam0 β_best P_hi tol rest := by
  refine ⟨hinv.1, hinv.2.1, fun β hβ => ?_⟩
  rcases hinv.2.2 β hβ with ⟨b, hb, hcons⟩ | hok
  · simp only [List.mem_cons] at hb
    rcases hb with rfl | hrest
    · exact Or.inr (Rat.le_trans
        (mh_sub_le Rat.le_refl (unifiedL0_node_weak_duality hcert hβ hcons)) hprune)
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
      · have hle : P_hi - unifiedL0Obj P lam0 β ≤ 0 := by
          have h1 := mh_sub_le (Rat.le_refl (a := P_hi)) (Rat.le_of_lt (Rat.not_le.mp hU))
          rwa [Rat.sub_self] at h1
        exact Or.inr (Rat.le_trans hle htol)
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
  · exact Rat.le_trans (mh_sub_le hinv.2.1 Rat.le_refl) hok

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
    exact ⟨⟨⟨Nat.ne_of_gt hn1, Nat.ne_of_gt hp1⟩, Nat.not_lt.mpr hnM⟩, Nat.not_lt.mpr hpM⟩
  simp only [hfalse, Bool.false_eq_true, ↓reduceIte]

theorem bwenL0VsolvWorkBytes_lt_2_50 (n p : Nat) : bwenL0VsolvWorkBytes n p < 2 ^ 50 := by
  unfold bwenL0VsolvWorkBytes bwenMaxDim l0VsolvMaxP bwenOutHdrBytes bwenAlign8
  split
  · decide
  · rename_i h
    simp only [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq, not_or] at h
    have hn : n ≤ 1048576 := Nat.not_lt.mp h.1.2
    have hp : p ≤ 4096 := Nat.not_lt.mp h.2
    have ha : (p + 7) / 8 * 8 ≤ (4096 + 7) / 8 * 8 :=
      Nat.mul_le_mul_right 8 (Nat.div_le_div_right (c := 8) (Nat.add_le_add_right hp 7))
    exact Nat.lt_of_le_of_lt (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add
      (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add
        (Nat.add_le_add (Nat.le_refl 64) (Nat.mul_le_mul_right 8 hp))
        (Nat.le_refl _)) (Nat.le_refl _))
        (Nat.mul_le_mul_right 8 (Nat.mul_le_mul_left 2 hn)))
        (Nat.mul_le_mul_right 8 hp))
        (Nat.mul_le_mul_right 8 hn)) (Nat.mul_le_mul_right 8 hn)) ha)
        (Nat.mul_le_mul (Nat.add_le_add_right hp 2) ha)) (by decide)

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


namespace Kit

open Std Std.ExtHashMap LeanQbe.T LeanQbe.T.FC LeanQbe.T.FC.Ext FC.Head LeanQbe.T.Frontend.C0
open LeanQbe.T.Examples.NumOpt.Proofs
open LeanQbe.T.Examples.GrindCheckers.Common
open scoped LeanQbe.T.FC LeanQbe.T.FC.Wnf
open Float.Model

public theorem bv64_add1_of_lt {a : BitVec 64} {bound lim : Nat}
    (hlt : a.toNat < bound) (hb : bound ≤ lim) (hlim : lim < 2 ^ 64) :
    (a + 1#64).toNat = a.toNat + 1 := by
  rw [BitVec.toNat_add, BitVec.toNat_ofNat]
  exact Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.le_trans hlt hb) hlim)
public theorem bv64_addr_col_row (base j nB i : BitVec 64) {n : Nat} (hPn : nB.toNat = n) :
    base + j * nB * 8#64 + i * 8#64 = base + BitVec.ofNat 64 (8 * (j.toNat * n + i.toNat)) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat, hPn,
    Nat.add_mod_mod, Nat.mod_add_mod, Nat.mul_mod_mod, Nat.mod_mul_mod]
  congr 1
  rw [Nat.add_assoc, Nat.mul_add, Nat.mul_comm (j.toNat * n) 8, Nat.mul_comm i.toNat 8]
public theorem bv64_addr_i8 (base j : BitVec 64) :
    base + j = base + BitVec.ofNat 64 (1 * j.toNat) := by
  rw [Nat.one_mul, BitVec.ofNat_toNat, BitVec.setWidth_eq]
public theorem bv64_addr_zero (base : BitVec 64) : base = base + BitVec.ofNat 64 (8 * 0) := by simp
public theorem bv64_mul8_eq (j : BitVec 64) : j * 8#64 = BitVec.ofNat 64 (8 * j.toNat) := by
  apply BitVec.eq_of_toNat_eq; simp [Nat.mul_comm]
public theorem bwenCertOutMem_split_tmp (p : BitVec 64) (s : BwenCertOutStruct) :
    BwenCertOutMem p s =
      (cell64 (p + 32#64) s.tmp_lo ⋆ cell64 (p + 40#64) s.tmp_hi ⋆
        (array64 p [s.D_lo, s.P_hi, s.gap_hi, s.rad_hi] ⋆
         array64 (p + 48#64) [s.certified, s.screenedCount, s.errCode])) := by
  unfold BwenCertOutMem BwenCertOutStruct.toWords
  rw [array64_split_at p _ 4 (by simp), array64_split_add p _ 4 2 (by simp)]
  simp only [List.take_succ_cons, List.take_zero, List.drop_succ_cons, List.drop_zero]
  change (array64 p [s.D_lo, s.P_hi, s.gap_hi, s.rad_hi] ⋆
      ((cell64 (p + 32#64) s.tmp_lo ⋆
        (cell64 (p + 32#64 + 8#64) s.tmp_hi ⋆ emp)) ⋆
       array64 (p + 48#64) [s.certified, s.screenedCount, s.errCode])) = _
  rw [BitVec.add_assoc p 32#64 8#64, show (32#64 : BitVec 64) + 8#64 = 40#64 from rfl, sep_emp]
  ac_rfl
public theorem col_take_len {xWs : List (BitVec 64)} {n p j : Nat}
    (hlen : xWs.length = n * p) (hj : j < p) :
    ((xWs.drop (j * n)).take n).length = n := by
  rw [List.length_take, List.length_drop, hlen]
  have h1 : j * n + n ≤ n * p := by
    have h2 : (j + 1) * n ≤ p * n := Nat.mul_le_mul_right n (Nat.succ_le_of_lt hj)
    rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm p n] at h2
    exact h2
  exact Nat.min_eq_left (Nat.le_sub_of_add_le' h1)
public theorem dot_col_eq_xtVec {P : UnifiedProb} {xWs thetaWs : List (BitVec 64)}
    {j : Fin P.p} {n' : Nat} (heq : n' = P.n)
    (hx : ∀ i : Fin P.n, f64ValRat (xWs.getD (j.val * P.n + i.val) 0#64) = P.X i j) :
    dot (fun i : Fin n' => f64ValRat (((xWs.drop (j.val * P.n)).take P.n).getD i.val 0#64))
      (fun i : Fin n' => f64ValRat (thetaWs.getD i.val 0#64)) =
    P.xtVec (fun i : Fin P.n => f64ValRat (thetaWs.getD i.val 0#64)) j := by
  subst heq; unfold dot UnifiedProb.xtVec UnifiedProb.col
  refine finSum_congr fun i => ?_; dsimp only
  have hget : ((xWs.drop (j.val * P.n)).take P.n).getD i.val 0#64 =
      xWs.getD (j.val * P.n + i.val) 0#64 := by
    simp only [List.getD_eq_getElem?_getD, List.getElem?_take, List.getElem?_drop,
      i.isLt, ↓reduceIte]
  rw [hget, hx i]
public theorem dot_eq_prob_y {n : Nat} {yWs thetaWs : List (BitVec 64)} {y : RVec n}
    (hn : ∀ i : Fin n, f64ValRat (yWs.getD i.val 0#64) = y i)
    {n' : Nat} (heq : n' = n) :
    dot (fun i : Fin n' => f64ValRat (yWs.getD i.val 0#64))
      (fun i : Fin n' => f64ValRat (thetaWs.getD i.val 0#64)) =
      dot y (fun i : Fin n => f64ValRat (thetaWs.getD i.val 0#64)) := by
  subst heq; unfold dot; exact finSum_congr fun i => by dsimp only; rw [hn i]
public theorem l0StateMem_split_cert (stPtr : BitVec 64) (st : BwenL0VsolvStateStruct) :
    BwenL0VsolvStateMem stPtr st = (BwenCertOutMem stPtr st.cert ⋆ array64 (stPtr + 72#64)
          [st.pBetaBest, st.pBetaCand, st.pThetaCand, st.pRCand, st.pWork2n,
           st.pCurAssign, st.pStackBuf, st.bestPHi, st.minDLo, st.maxGapHi,
           st.nodesExplored]) := by
  unfold BwenL0VsolvStateMem BwenL0VsolvStateStruct.toWords BwenCertOutMem
  rw [array64_split_at stPtr _ 9 (by simp)]
  have h1 : (st.cert.toWords ++ [st.pBetaBest, st.pBetaCand, st.pThetaCand, st.pRCand,
      st.pWork2n, st.pCurAssign, st.pStackBuf, st.bestPHi, st.minDLo, st.maxGapHi,
      st.nodesExplored]).take 9 = st.cert.toWords := by
    rw [List.take_left' (by rfl)]
  have h2 : (st.cert.toWords ++ [st.pBetaBest, st.pBetaCand, st.pThetaCand, st.pRCand,
      st.pWork2n, st.pCurAssign, st.pStackBuf, st.bestPHi, st.minDLo, st.maxGapHi,
      st.nodesExplored]).drop 9 = [st.pBetaBest, st.pBetaCand, st.pThetaCand, st.pRCand,
      st.pWork2n, st.pCurAssign, st.pStackBuf, st.bestPHi, st.minDLo, st.maxGapHi,
      st.nodesExplored] := by
    rw [List.drop_left' (by rfl)]
  rw [h1, h2]
public theorem lccd_decodeHi_some {hiW : BitVec 64} {v : Rat}
    (h : decodeHiBound hiW = some (some v)) : f64IsFinite hiW = true ∧ f64ValRat hiW = v := by
  unfold decodeHiBound at h
  by_cases hf : f64IsFinite hiW = true
  · simp only [hf, ↓reduceIte, Option.some.injEq] at h; exact ⟨hf, h⟩
  · simp only [hf, Bool.false_eq_true, ↓reduceIte] at h; split at h <;> cases h
public theorem lccd_decodeLo_some {loW : BitVec 64} {v : Rat}
    (h : decodeLoBound loW = some (some v)) : f64IsFinite loW = true ∧ f64ValRat loW = v := by
  unfold decodeLoBound at h
  by_cases hf : f64IsFinite loW = true
  · simp only [hf, ↓reduceIte, Option.some.injEq] at h; exact ⟨hf, h⟩
  · simp only [hf, Bool.false_eq_true, ↓reduceIte] at h; split at h <;> cases h
public theorem list_lt {α : Type} {xs : List α} (n : Nat) {i : Nat}
    (hlen : xs.length = n) (hi : i < n) : i < xs.length := hlen ▸ hi
public theorem nat_lt_of_lt_succ_ne {a b : Nat} (hlt : a < b + 1) (hne : a ≠ b) : a < b :=
  Nat.lt_of_le_of_ne (Nat.le_of_lt_succ hlt) hne
public theorem nat_sub_succ_lt {a b : Nat} (h : a < b) : b - (a + 1) < b - a :=
  Nat.sub_lt_sub_left h (Nat.lt_succ_self a)
public theorem normSq_congr_dim {n n' : Nat} (heq : n' = n) (thetaWs : List (BitVec 64)) :
    normSq (fun i : Fin n' => f64ValRat (thetaWs.getD i.val 0#64)) =
      normSq (fun i : Fin n => f64ValRat (thetaWs.getD i.val 0#64)) := by
  subst heq; rfl
public theorem p2_4e_le : 4 * eta64 ≤ pow2Z (-1073) := by
  unfold eta64
  rw [show (4 : Rat) = pow2Z ((2 : Nat) : Int) by rw [pow2Z_ofNat_eq 2]; decide, ← pow2Z_add]
  exact Rat.le_refl
public theorem p2_4u_le : 4 * u64 ≤ pow2Z (-51) := by
  unfold u64
  rw [show (4 : Rat) = pow2Z ((2 : Nat) : Int) by rw [pow2Z_ofNat_eq 2]; decide, ← pow2Z_add]
  exact Rat.le_refl
public theorem p2_8e_le : 8 * eta64 ≤ pow2Z (-1072) := by
  unfold eta64
  rw [show (8 : Rat) = pow2Z ((3 : Nat) : Int) by rw [pow2Z_ofNat_eq 3]; decide, ← pow2Z_add]
  exact Rat.le_refl
public theorem p2_8u_le : 8 * u64 ≤ pow2Z (-50) := by
  unfold u64
  rw [show (8 : Rat) = pow2Z ((3 : Nat) : Int) by rw [pow2Z_ofNat_eq 3]; decide, ← pow2Z_add]
  exact Rat.le_refl
public theorem p2_m {x y : Rat} {a b : Int} (hx0 : 0 ≤ x) (hy0 : 0 ≤ y) (hx : x ≤ pow2Z a)
    (hy : y ≤ pow2Z b) (c : Int) (h : decide (a + b ≤ c) = true) : x * y ≤ pow2Z c :=
  Rat.le_trans (Rat.le_trans (Rat.mul_le_mul_of_nonneg_right hx hy0)
    (Rat.mul_le_mul_of_nonneg_left hy (Rat.le_trans hx0 hx)))
    (pow2Z_add a b ▸ pow2Z_le_of_le (of_decide_eq_true h))
public theorem p2_nat_le (m k : Nat) (h : Nat.ble m (2 ^ k) = true) :
    OfNat.ofNat (α := Rat) m ≤ pow2Z (k : Int) := by
  change (m : Rat) ≤ pow2Z (k : Int)
  rw [pow2Z_ofNat_eq k]; exact Rat.natCast_le_natCast.mpr (Nat.le_of_ble_eq_true h)
public theorem p2_s {x y : Rat} {a b : Int} (hx : x ≤ pow2Z a) (hy : y ≤ pow2Z b) (c : Int)
    (h : decide (a ≤ c - 1 ∧ b ≤ c - 1 ∧ (c - 1) + 1 ≤ c) = true) : x + y ≤ pow2Z c := by
  have ⟨h1, h2, h3⟩ := of_decide_eq_true h
  have hs := Rat.le_trans (Rat.add_le_add_right.mpr (Rat.le_trans hx (pow2Z_le_of_le h1)))
    (Rat.add_le_add_left.mpr (Rat.le_trans hy (pow2Z_le_of_le h2)))
  have h2e : pow2Z (c - 1) + pow2Z (c - 1) = pow2Z ((c - 1) + 1) := by
    have h2 : (2 : Rat) = 1 + 1 := by
      change ((2 : Nat) : Rat) = (1 : Nat) + (1 : Nat); rw [← Rat.natCast_add]
    rw [show pow2Z (c - 1) + pow2Z (c - 1) = 2 * pow2Z (c - 1) by
        rw [h2, Rat.add_mul, Rat.one_mul],
      show (2 : Rat) = pow2Z ((1 : Nat) : Int) by rw [pow2Z_ofNat_eq 1]; rfl,
      ← pow2Z_add, Int.add_comm]; rfl
  exact Rat.le_trans hs (h2e ▸ pow2Z_le_of_le h3)
public theorem pow2Z_16u_le : 16 * u64 ≤ pow2Z (-49) := by
  unfold u64
  rw [show (16 : Rat) = pow2Z ((4 : Nat) : Int) by rw [pow2Z_ofNat_eq 4]; decide, ← pow2Z_add]
  exact Rat.le_refl
public theorem r_abs_of_nonneg {x : Rat} (hx : 0 ≤ x) : x.abs = x := by
  rw [rat_abs_eq, ite_eq_left hx]
public theorem r_add_le {a b c d : Rat} (h1 : a ≤ b) (h2 : c ≤ d) : a + c ≤ b + d :=
  Rat.le_trans (Rat.add_le_add_right.mpr h1) (Rat.add_le_add_left.mpr h2)
public theorem r_al {a b c : Rat} (h : a ≤ b) : c + a ≤ c + b := Rat.add_le_add_left.mpr h
public theorem r_an {a b : Rat} (ha : 0 ≤ a) (hb : 0 ≤ b) : 0 ≤ a + b := Rat.add_nonneg ha hb
public theorem r_ar {a b c : Rat} (h : a ≤ b) : a + c ≤ b + c := Rat.add_le_add_right.mpr h
public theorem r_eta_nn : 0 ≤ eta64 := Rat.le_of_lt eta64_pos
public theorem r_frac_add_frac (a b d c : Nat) (h : a + b = c) :
    OfNat.ofNat (α := Rat) a / OfNat.ofNat d + OfNat.ofNat b / OfNat.ofNat d =
      OfNat.ofNat c / OfNat.ofNat d := by
  change (a : Rat) / (d : Rat) + (b : Rat) / (d : Rat) = (c : Rat) / (d : Rat)
  rw [Rat.div_def, Rat.div_def, Rat.div_def, ← Rat.add_mul, ← Rat.natCast_add, h]
public theorem r_frac_eq_nat (a b c : Nat) (h : (Nat.ble 1 b && (a == c * b)) = true) :
    OfNat.ofNat (α := Rat) a / OfNat.ofNat b = OfNat.ofNat c := by
  have ⟨hb, heq⟩ := Bool.and_eq_true_iff.mp h; change (a : Rat) / (b : Rat) = (c : Rat)
  have h1 : (a : Rat) = (c : Rat) * (b : Rat) := by rw [← Rat.natCast_mul, beq_iff_eq.mp heq]
  rw [h1, Rat.mul_div_cancel (Rat.ne_of_gt (Rat.natCast_pos.mpr (Nat.le_of_ble_eq_true hb)))]
public theorem r_frac_le_frac (a b c d : Nat)
    (h : (Nat.ble 1 b && Nat.ble 1 d && Nat.ble (a * d) (c * b)) = true) :
    OfNat.ofNat (α := Rat) a / OfNat.ofNat b ≤ OfNat.ofNat c / OfNat.ofNat d := by
  have ⟨h1, h3⟩ := Bool.and_eq_true_iff.mp h; have ⟨hb, hd⟩ := Bool.and_eq_true_iff.mp h1
  change (a : Rat) / (b : Rat) ≤ (c : Rat) / (d : Rat)
  rw [rat_div_le_iff (Rat.natCast_pos.mpr (Nat.le_of_ble_eq_true hb)), Rat.div_def, Rat.mul_assoc,
    Rat.mul_comm ((d : Rat)⁻¹), ← Rat.mul_assoc, ← Rat.div_def,
    rat_le_div_iff (Rat.natCast_pos.mpr (Nat.le_of_ble_eq_true hd)),
    ← Rat.natCast_mul, ← Rat.natCast_mul]
  exact Rat.natCast_le_natCast.mpr (Nat.le_of_ble_eq_true h3)
public theorem r_frac_le_nat (a b c : Nat) (h : (Nat.ble 1 b && Nat.ble a (c * b)) = true) :
    OfNat.ofNat (α := Rat) a / OfNat.ofNat b ≤ OfNat.ofNat c := by
  have ⟨hb, hle⟩ := Bool.and_eq_true_iff.mp h; change (a : Rat) / (b : Rat) ≤ (c : Rat)
  rw [rat_div_le_iff (Rat.natCast_pos.mpr (Nat.le_of_ble_eq_true hb)), ← Rat.natCast_mul]
  exact Rat.natCast_le_natCast.mpr (Nat.le_of_ble_eq_true hle)
public theorem r_frac_nn (a b : Nat) : (0 : Rat) ≤ OfNat.ofNat a / OfNat.ofNat b := by
  change (0 : Rat) ≤ (a : Rat) / (b : Rat)
  rcases Nat.eq_zero_or_pos b with rfl | hb
  · rw [Rat.div_def, show ((0 : Nat) : Rat) = 0 from rfl, Rat.inv_zero, Rat.mul_zero]
    exact Rat.le_refl
  · exact rat_div_nonneg (Rat.natCast_nonneg (a := a)) (Rat.natCast_pos.mpr hb)
public theorem r_le_add_l {a b : Rat} (ha : 0 ≤ a) : b ≤ a + b := by
  have := Rat.add_le_add_right (c := b).mpr ha; rwa [Rat.zero_add] at this
public theorem r_le_add_r {a b : Rat} (hb : 0 ≤ b) : a ≤ a + b := by
  have := Rat.add_le_add_left (c := a).mpr hb; rwa [Rat.add_zero] at this
public theorem r_ml {a b c : Rat} (h : a ≤ b) (hc : 0 ≤ c) : c * a ≤ c * b :=
  Rat.mul_le_mul_of_nonneg_left h hc
public theorem r_mn {a b : Rat} (ha : 0 ≤ a) (hb : 0 ≤ b) : 0 ≤ a * b := Rat.mul_nonneg ha hb
public theorem r_mr {a b c : Rat} (h : a ≤ b) (hc : 0 ≤ c) : a * c ≤ b * c :=
  Rat.mul_le_mul_of_nonneg_right h hc
public theorem r_mul_le_of_le_one {c x : Rat} (hc : c ≤ 1) (hx : 0 ≤ x) : c * x ≤ x := by
  have := Rat.mul_le_mul_of_nonneg_right hc hx; rwa [Rat.one_mul] at this
public theorem r_nat_add (a b c : Nat) (h : a + b = c) :
    OfNat.ofNat (α := Rat) a + OfNat.ofNat b = OfNat.ofNat c := by
  change (a : Rat) + (b : Rat) = (c : Rat); rw [← Rat.natCast_add, h]
public theorem r_nat_mul (a b c : Nat) (h : a * b = c) :
    OfNat.ofNat (α := Rat) a * OfNat.ofNat b = OfNat.ofNat c := by
  change (a : Rat) * (b : Rat) = (c : Rat); rw [← Rat.natCast_mul, h]
public theorem r_nn {n : Nat} : (0 : Rat) ≤ (n : Rat) := Rat.natCast_nonneg
public theorem r_sub_add_eq (a b c : Rat) : a - b - c = a - (b + c) := by
  rw [Rat.sub_eq_add_neg, Rat.sub_eq_add_neg, Rat.sub_eq_add_neg, Rat.neg_add, Rat.add_assoc]
public theorem r_sub_mul (a b c : Rat) : (a - b) * c = a * c - b * c := by
  rw [Rat.sub_eq_add_neg, Rat.add_mul, Rat.neg_mul, ← Rat.sub_eq_add_neg]
public theorem r_tr {a b c : Rat} (h1 : a ≤ b) (h2 : b ≤ c) : a ≤ c := Rat.le_trans h1 h2
public theorem r_u64_nn : 0 ≤ u64 := Rat.le_of_lt u64_pos
public theorem rangeSum_full {p : Nat} (f : Fin p → Rat) : rangeSum 0 p f = finSum f := by
  unfold rangeSum; exact finSum_congr fun k => by
    have hk : 0 ≤ k.val ∧ k.val < p := ⟨Nat.zero_le _, k.isLt⟩; simp [hk]
public theorem rangeSum_zero {p : Nat} (f : Fin p → Rat) : rangeSum 0 0 f = 0 := by
  unfold rangeSum; rw [finSum_congr (g := fun _ => (0 : Rat)) (fun _ => by simp), finSum_zero]
public theorem wp_blocks_get_here {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {ts : List Ty} {ss : List (List Ty)} {b : Tup Val ts → Expr Val Cont rs}
    {bs : Blocks Val Cont rs ss} {xs : Tup Val ts} (h : wp Γ Q X (b xs) m) :
    wp Γ Q X ((Blocks.cons b bs).get Member.here xs) m := h
public theorem wp_jnz_f {rs : List Ty} {Γ : Env} {Q : Post rs} {X : XPost} {m : Mem 64}
    {c : Arg Val .bool} {t e : Expr Val Cont rs} (hc : c.val = false) (he : wp Γ Q X e m) :
    wp Γ Q X (.jnz c t e) m := ⟨fun h => Bool.noConfusion (hc.symm.trans h), fun _ => he⟩
public theorem wp_jnz_t {rs : List Ty} {Γ : Env} {Q : Post rs} {X : XPost} {m : Mem 64}
    {c : Arg Val .bool} {t e : Expr Val Cont rs} (hc : c.val = true) (ht : wp Γ Q X t m) :
    wp Γ Q X (.jnz c t e) m := ⟨fun _ => ht, fun h => nomatch hc.symm.trans h⟩
public theorem wp_ld_f64 {rs : List Ty} {Γ : Env} {Q : Post rs} {X : XPost} {m : Mem 64}
    (base : BitVec 64) (xs : List (BitVec 64)) (i : Nat) {R : Mem 64 → Prop}
    {a : Arg Val i64} {k : Val f64 → Expr Val Cont rs}
    (hm : (array64 base xs ⋆ R) m) (ha : a.val = base + BitVec.ofNat 64 (8 * i))
    (hi : i < xs.length) (hk : wp Γ Q X (k (xs[i]'hi)) m) : wp Γ Q X (.load f64 a k) m :=
  ⟨xs[i]'hi, ha ▸ loadVal_array64 hi hm, hk⟩
public theorem wp_ld_f64_eq {rs : List Ty} {Γ : Env} {Q : Post rs} {X : XPost} {m : Mem 64}
    (base : BitVec 64) (xs : List (BitVec 64)) (i : Nat) (v : BitVec 64) {R : Mem 64 → Prop}
    {a : Arg Val i64} {k : Val f64 → Expr Val Cont rs}
    (hm : (array64 base xs ⋆ R) m) (ha : a.val = base + BitVec.ofNat 64 (8 * i))
    (hi : i < xs.length) (hv : xs[i]'hi = v) (hk : wp Γ Q X (k v) m) :
    wp Γ Q X (.load f64 a k) m := ⟨v, hv ▸ ha ▸ loadVal_array64 hi hm, hk⟩
public theorem wp_ld_i64 {rs : List Ty} {Γ : Env} {Q : Post rs} {X : XPost} {m : Mem 64}
    (base : BitVec 64) (xs : List (BitVec 64)) (i : Nat) {R : Mem 64 → Prop}
    {a : Arg Val i64} {k : Val i64 → Expr Val Cont rs}
    (hm : (array64 base xs ⋆ R) m) (ha : a.val = base + BitVec.ofNat 64 (8 * i))
    (hi : i < xs.length) (hk : wp Γ Q X (k (xs[i]'hi)) m) : wp Γ Q X (.load i64 a k) m :=
  ⟨xs[i]'hi, ha ▸ loadVal_array64 hi hm, hk⟩
public theorem wp_ld_i64_eq {rs : List Ty} {Γ : Env} {Q : Post rs} {X : XPost} {m : Mem 64}
    (base : BitVec 64) (xs : List (BitVec 64)) (i : Nat) (v : BitVec 64) {R : Mem 64 → Prop}
    {a : Arg Val i64} {k : Val i64 → Expr Val Cont rs}
    (hm : (array64 base xs ⋆ R) m) (ha : a.val = base + BitVec.ofNat 64 (8 * i))
    (hi : i < xs.length) (hv : xs[i]'hi = v) (hk : wp Γ Q X (k v) m) :
    wp Γ Q X (.load i64 a k) m := ⟨v, hv ▸ ha ▸ loadVal_array64 hi hm, hk⟩
public theorem wp_ld_i8 {rs : List Ty} {Γ : Env} {Q : Post rs} {X : XPost} {m : Mem 64}
    (base : BitVec 64) (xs : List (BitVec 8)) (i : Nat) {R : Mem 64 → Prop}
    {a : Arg Val i64} {k : Val i8 → Expr Val Cont rs}
    (hm : (array (t := i8) base xs ⋆ R) m) (ha : a.val = base + BitVec.ofNat 64 (1 * i))
    (hi : i < xs.length) (hk : wp Γ Q X (k (xs[i]'hi)) m) : wp Γ Q X (.load i8 a k) m :=
  ⟨xs[i]'hi, ha ▸ loadVal_array (t := i8) (by decide) hi hm, hk⟩
public theorem wp_st_f64 {rs : List Ty} {Γ : Env} {Q : Post rs} {X : XPost} {m : Mem 64}
    (base : BitVec 64) (xs : List (BitVec 64)) (i : Nat) {R : Mem 64 → Prop}
    {v : Arg Val f64} {a : Arg Val i64} {cont : Expr Val Cont rs}
    (hm : (array64 base xs ⋆ R) m) (ha : a.val = base + BitVec.ofNat 64 (8 * i))
    (hi : i < xs.length) (hk : ∀ m', (array64 base (xs.set i v.val) ⋆ R) m' → wp Γ Q X cont m') :
    wp Γ Q X (.store (t := f64) v a cont) m :=
  let ⟨hok, hst⟩ := store_array64 v.val hi hm; ⟨ha ▸ hok, hk _ (ha ▸ hst)⟩
public theorem wp_st_f64_eq {rs : List Ty} {Γ : Env} {Q : Post rs} {X : XPost} {m : Mem 64}
    (base : BitVec 64) (xs xs' : List (BitVec 64)) (i : Nat) {R : Mem 64 → Prop}
    {v : Arg Val f64} {a : Arg Val i64} {cont : Expr Val Cont rs}
    (hm : (array64 base xs ⋆ R) m) (ha : a.val = base + BitVec.ofNat 64 (8 * i))
    (hi : i < xs.length) (hxs : xs.set i v.val = xs')
    (hk : ∀ m', (array64 base xs' ⋆ R) m' → wp Γ Q X cont m') :
    wp Γ Q X (.store (t := f64) v a cont) m :=
  let ⟨hok, hst⟩ := store_array64 v.val hi hm; ⟨ha ▸ hok, hk _ (hxs ▸ ha ▸ hst)⟩
public theorem wp_st_i64 {rs : List Ty} {Γ : Env} {Q : Post rs} {X : XPost} {m : Mem 64}
    (base : BitVec 64) (xs : List (BitVec 64)) (i : Nat) {R : Mem 64 → Prop}
    {v : Arg Val i64} {a : Arg Val i64} {cont : Expr Val Cont rs}
    (hm : (array64 base xs ⋆ R) m) (ha : a.val = base + BitVec.ofNat 64 (8 * i))
    (hi : i < xs.length)
    (hk : ∀ m', (array64 base (xs.set i v.val) ⋆ R) m' → wp Γ Q X cont m') :
    wp Γ Q X (.store (t := i64) v a cont) m :=
  let ⟨hok, hst⟩ := store_array64 v.val hi hm
  ⟨ha ▸ hok, hk _ (ha ▸ hst)⟩
public theorem wp_st_i8 {rs : List Ty} {Γ : Env} {Q : Post rs} {X : XPost} {m : Mem 64}
    (base : BitVec 64) (xs : List (BitVec 8)) (i : Nat) {R : Mem 64 → Prop}
    {v : Arg Val i8} {a : Arg Val i64} {cont : Expr Val Cont rs}
    (hm : (array (t := i8) base xs ⋆ R) m) (ha : a.val = base + BitVec.ofNat 64 (1 * i))
    (hi : i < xs.length)
    (hk : ∀ m', (array (t := i8) base (xs.set i v.val) ⋆ R) m' → wp Γ Q X cont m') :
    wp Γ Q X (.store (t := i8) v a cont) m :=
  let ⟨hok, hst⟩ := store_array (t := i8) v.val (by decide) hi hm
  ⟨ha ▸ hok, hk _ (ha ▸ hst)⟩
public theorem bv64_addr_idx (base j : BitVec 64) :
    base + j * 8#64 = base + BitVec.ofNat 64 (8 * j.toNat) := congrArg (base + ·) (bv64_mul8_eq j)
public theorem r_sub_le {a b c d : Rat} (h1 : a ≤ b) (h2 : d ≤ c) : a - c ≤ b - d := by
  rw [Rat.sub_eq_add_neg, Rat.sub_eq_add_neg]; exact r_add_le h1 (Rat.neg_le_neg h2)
public theorem r_frac_add_nat (a d b c : Nat) (h : (Nat.ble 1 d && (a + b * d == c)) = true) :
    OfNat.ofNat (α := Rat) a / OfNat.ofNat d + OfNat.ofNat b = OfNat.ofNat c / OfNat.ofNat d := by
  have ⟨hd, heq⟩ := Bool.and_eq_true_iff.mp h
  change (a : Rat) / (d : Rat) + (b : Rat) = (c : Rat) / (d : Rat)
  have hb : (b : Rat) = ((b * d : Nat) : Rat) / (d : Rat) :=
    (r_frac_eq_nat (b * d) d b (Bool.and_eq_true_iff.mpr ⟨hd, beq_iff_eq.mpr rfl⟩)).symm
  rw [hb]; exact r_frac_add_frac a (b * d) d c (beq_iff_eq.mp heq)
public theorem r_frac_mul_nat (a b c d : Nat) (h : (Nat.ble 1 b && (a * c == d * b)) = true) :
    OfNat.ofNat (α := Rat) a / OfNat.ofNat b * OfNat.ofNat c = OfNat.ofNat d := by
  change (a : Rat) / (b : Rat) * (c : Rat) = (d : Rat)
  rw [Rat.div_def, Rat.mul_assoc, Rat.mul_comm ((b : Rat)⁻¹), ← Rat.mul_assoc, ← Rat.div_def,
    ← Rat.natCast_mul]
  exact r_frac_eq_nat (a * c) b d h
public theorem r_sub_le_self {a b : Rat} (hb : 0 ≤ b) : a - b ≤ a := by
  rw [Rat.sub_right_le_iff_le_add]; exact r_le_add_r hb
public theorem r_ce_nn (c : Nat) : 0 ≤ OfNat.ofNat c * eta64 :=
  r_mn (Rat.natCast_nonneg (a := c)) r_eta_nn
public theorem r_two_mul (a : Rat) : 2 * a = a + a := by
  rw [← r_nat_add 1 1 2 rfl, Rat.add_mul, Rat.one_mul]
public theorem p2_4u_le_one : 4 * u64 ≤ 1 :=
  r_tr p2_4u_le (pow2Z_le_of_le (by decide : (-51 : Int) ≤ 0))
public theorem p2_add_3half_half {x y : Rat} {a b : Int} (hx : x ≤ (3 / 2) * pow2Z a)
    (hy : y ≤ (1 / 2) * pow2Z a) (hab : decide (a + 1 ≤ b) = true) : x + y ≤ pow2Z b := by
  refine r_tr ?_ (pow2Z_le_of_le (of_decide_eq_true hab)); rw [pow2Z_add_one]
  exact r_tr (r_add_le hx hy) (by
    rw [← Rat.add_mul, r_frac_add_frac 3 1 2 4 rfl, r_frac_eq_nat 4 2 2 rfl]; exact Rat.le_refl)
public theorem r_abs_add {a b Ma Mb : Rat} (ha : a.abs ≤ Ma) (hb : b.abs ≤ Mb) :
    (a + b).abs ≤ Ma + Mb := r_tr (rat_abs_add_le a b) (r_add_le ha hb)
public theorem r_abs_sub {x y a b : Rat} (hx : x.abs ≤ a) (hy : y.abs ≤ b) :
    (x - y).abs ≤ a + b := by
  rw [Rat.sub_eq_add_neg]; exact r_tr (rat_abs_add_le x (-y)) (r_add_le hx (by rwa [rat_abs_neg]))
public theorem rat_abs_le_max_of_mem {x lo hi : Rat} (hlo : lo ≤ x) (hhi : x ≤ hi) :
    x.abs ≤ if lo.abs > hi.abs then lo.abs else hi.abs := by
  have hloA : -lo.abs ≤ lo := (rat_abs_le_iff.mp (Rat.le_refl (a := lo.abs))).1
  have hhiA : hi ≤ hi.abs := (rat_abs_le_iff.mp (Rat.le_refl (a := hi.abs))).2
  by_cases hgt : lo.abs > hi.abs
  · rw [ite_eq_left hgt, rat_abs_le_iff]
    exact ⟨r_tr hloA hlo, r_tr hhi (r_tr hhiA (Rat.le_of_lt hgt))⟩
  · rw [ite_eq_right hgt, rat_abs_le_iff]
    have hle : lo.abs ≤ hi.abs :=
      match @Rat.le_total lo.abs hi.abs with
      | Or.inl h => h
      | Or.inr h =>
        if heq : lo.abs = hi.abs then heq ▸ Rat.le_refl
        else False.elim (hgt (Rat.lt_iff_le_and_ne.mpr ⟨h, fun h2 => heq h2.symm⟩))
    exact ⟨r_tr (Rat.neg_le_neg hle) (r_tr hloA hlo), r_tr hhi hhiA⟩
public theorem ldm_err_bump {M : Rat} (hM0 : 0 ≤ M) :
    (4 * u64 * M + 4 * eta64) + (6 * u64 * M + eta64 + 4 * eta64) ≤ 20 * u64 * M + 20 * eta64 := by
  have h10 : 4 * u64 * M + 6 * u64 * M = 10 * u64 * M := by
    rw [← Rat.add_mul, ← Rat.add_mul, r_nat_add 4 6 10 rfl]
  have h9 : 4 * eta64 + eta64 + 4 * eta64 = 9 * eta64 := by
    rw [show 4 * eta64 + eta64 + 4 * eta64 = (4 + 1 + 4) * eta64 by
      rw [Rat.add_mul, Rat.add_mul, Rat.one_mul], r_nat_add 4 1 5 rfl, r_nat_add 5 4 9 rfl]
  rw [show (4 * u64 * M + 4 * eta64) + (6 * u64 * M + eta64 + 4 * eta64) =
    (4 * u64 * M + 6 * u64 * M) + (4 * eta64 + eta64 + 4 * eta64) by ac_rfl, h10, h9]
  exact r_add_le (r_mr (r_mr (by decide) r_u64_nn) hM0) (r_mr (by decide) r_eta_nn)
public theorem p2_32u_le : 32 * u64 ≤ pow2Z (-48) :=
  p2_m (by decide) r_u64_nn (p2_nat_le 32 5 rfl) (by unfold u64; exact Rat.le_refl) (-48) rfl
public theorem r_cu_nn (c : Nat) : 0 ≤ OfNat.ofNat c * u64 :=
  r_mn (Rat.natCast_nonneg (a := c)) r_u64_nn
public theorem r_abs_of_band {x e M d : Rat} (he : e.abs ≤ M)
    (hlo : e - d ≤ x) (hhi : x ≤ e + d) : x.abs ≤ M + d := by
  have ⟨he1, he2⟩ := rat_abs_le_iff.mp he; refine rat_abs_le_iff.mpr ⟨?_, r_tr hhi (r_ar he2)⟩
  rw [Rat.neg_add, ← Rat.sub_eq_add_neg]; exact r_tr (r_sub_le he1 Rat.le_refl) hlo
public theorem r_add_half (a : Rat) : a + (1 / 2) * a = (3 / 2) * a := by
  have h : (1 : Rat) + 1 / 2 = 3 / 2 := by rw [Rat.add_comm]; exact r_frac_add_nat 1 2 1 3 rfl
  rw [← h, Rat.add_mul, Rat.one_mul]
public theorem r_add_quarter (a : Rat) : a + (1 / 4) * a = (5 / 4) * a := by
  have h : (1 : Rat) + 1 / 4 = 5 / 4 := by rw [Rat.add_comm]; exact r_frac_add_nat 1 4 1 5 rfl
  rw [← h, Rat.add_mul, Rat.one_mul]
public theorem r_half_mul_two (a : Rat) : (1 / 2) * (2 * a) = a := by
  rw [← Rat.mul_assoc, r_frac_mul_nat 1 2 2 1 rfl, Rat.one_mul]
public theorem r_nat_mul_frac (c a b d : Nat) (h : (Nat.ble 1 b && (a * c == d * b)) = true) :
    OfNat.ofNat (α := Rat) c * (OfNat.ofNat a / OfNat.ofNat b) = OfNat.ofNat d := by
  rw [Rat.mul_comm]; exact r_frac_mul_nat a b c d h
public theorem n_mul_20e_le {k : Nat} (hk : k ≤ bwenMaxDim) :
    (k : Rat) * (20 * eta64) ≤ pow2Z (-1050) := by
  have hk20 : (k : Rat) ≤ pow2Z 20 := by
    rw [show (20 : Int) = ((20 : Nat) : Int) from rfl, pow2Z_ofNat_eq 20]
    exact Rat.natCast_le_natCast.mpr hk
  have h1 : (20 : Rat) * eta64 ≤ pow2Z (-1070) :=
    p2_m (by decide : (0 : Rat) ≤ 20) r_eta_nn (p2_nat_le 20 5 rfl)
      (by unfold eta64; exact Rat.le_refl) (-1070) rfl
  exact p2_m r_nn (r_ce_nn 20) hk20 h1 (-1050) rfl
public theorem n_mul_20u_le {k : Nat} (hk : k ≤ bwenMaxDim) :
    (k : Rat) * (20 * u64) ≤ 1 / 4 := by
  have hk20 : (k : Rat) ≤ pow2Z 20 := by
    rw [show (20 : Int) = ((20 : Nat) : Int) from rfl, pow2Z_ofNat_eq 20]
    exact Rat.natCast_le_natCast.mpr hk
  have h1 : (20 : Rat) * u64 ≤ pow2Z (-48) :=
    p2_m (by decide : (0 : Rat) ≤ 20) r_u64_nn (p2_nat_le 20 5 rfl)
      (by unfold u64; exact Rat.le_refl) (-48) rfl
  have h2 := p2_m r_nn (r_cu_nn 20) hk20 h1 (-28) rfl
  have hq : pow2Z (-2) = (1 : Rat) / 4 := by
    have hm : (4 : Rat) * pow2Z (-2) = 1 := by
      rw [show (4 : Rat) = ((2 ^ 2 : Nat) : Rat) by decide, ← pow2Z_ofNat_eq 2, ← pow2Z_add]; rfl
    have h4 := congrArg ((4 : Rat)⁻¹ * ·) hm
    rw [← Rat.mul_assoc, Rat.inv_mul_cancel 4 (by decide), Rat.one_mul, Rat.mul_one] at h4
    rw [h4, Rat.div_def, Rat.one_mul]
  exact r_tr h2 (hq ▸ pow2Z_le_of_le (by decide))
public theorem p2_half_of_le {x : Rat} {a b : Int} (hx : x ≤ pow2Z a)
    (h : decide (a + 1 ≤ b) = true) : x ≤ (1 / 2) * pow2Z b := by
  have h1 : pow2Z (a + 1) ≤ pow2Z b := pow2Z_le_of_le (of_decide_eq_true h)
  rw [pow2Z_add_one] at h1; have h2 := r_ml h1 (r_frac_nn 1 2)
  rw [r_half_mul_two] at h2; exact r_tr hx h2
public theorem ldm_signed_prep {M : Rat} {k K : Nat}
    (hkLt : k < K) (hK : K ≤ bwenMaxDim) (hM0 : 0 ≤ M) (hM : M ≤ pow2Z 900) :
    (k : Rat) * (20 * u64 * M + 20 * eta64) + (4 * u64 * M + 4 * eta64) ≤
      (1 / 2) * M + pow2Z (-1049) ∧
    (3 / 2) * M + pow2Z (-1049) ≤ pow2Z 901 ∧
    4 * u64 * ((3 / 2) * M + pow2Z (-1049)) ≤ 6 * u64 * M + eta64 := by
  have hkM : k ≤ bwenMaxDim := Nat.le_trans (Nat.le_of_lt hkLt) hK
  have hku : (k : Rat) * (20 * u64) ≤ 1 / 4 := n_mul_20u_le hkM
  have hkEta : (k : Rat) * (20 * eta64) ≤ pow2Z (-1050) := n_mul_20e_le hkM
  have h4uQ : 4 * u64 ≤ 1 / 4 := by
    have hq : pow2Z (-2) = (1 : Rat) / 4 := by
      have hm : (4 : Rat) * pow2Z (-2) = 1 := by
        rw [show (4 : Rat) = ((2 ^ 2 : Nat) : Rat) by decide, ← pow2Z_ofNat_eq 2, ← pow2Z_add]
        rfl
      have h4 := congrArg ((4 : Rat)⁻¹ * ·) hm
      rw [← Rat.mul_assoc, Rat.inv_mul_cancel 4 (by decide), Rat.one_mul, Rat.mul_one] at h4
      rw [h4, Rat.div_def, Rat.one_mul]
    exact r_tr p2_4u_le (hq ▸ pow2Z_le_of_le (by decide))
  have hErr : (k : Rat) * (20 * u64 * M + 20 * eta64) + (4 * u64 * M + 4 * eta64) ≤
      (1 / 2) * M + pow2Z (-1049) := by
    rw [Rat.mul_add, ← Rat.mul_assoc (k : Rat) (20 * u64)]; have ha := r_mr hku hM0
    have hb := r_mr h4uQ hM0
    have hc := p2_s hkEta p2_4e_le (-1049) rfl; have h1 := r_add_le (r_add_le ha hb) hc
    have hqq : (1 : Rat) / 4 * M + (1 : Rat) / 4 * M = (1 / 2) * M := by
      rw [← Rat.add_mul, r_frac_add_frac 1 1 4 2 rfl, show (2 : Rat) / 4 = 1 / 2 by
          rw [Rat.div_def, Rat.div_def, Rat.one_mul, ← r_nat_mul 2 2 4 rfl, Rat.inv_mul_rev,
            ← Rat.mul_assoc, Rat.mul_inv_cancel 2 (by decide), Rat.one_mul]]
    change ((k : Rat) * (20 * u64) * M + 4 * u64 * M) + ((k : Rat) * (20 * eta64) + 4 * eta64) ≤
      (1 / 4 * M + 1 / 4 * M) + pow2Z (-1049) at h1
    rw [hqq] at h1; refine r_tr ?_ h1
    rw [show (k : Rat) * (20 * u64) * M + (k : Rat) * (20 * eta64) + (4 * u64 * M + 4 * eta64) =
      ((k : Rat) * (20 * u64) * M + 4 * u64 * M) + ((k : Rat) * (20 * eta64) + 4 * eta64) by
      ac_rfl]
    exact Rat.le_refl
  have h901 : (3 / 2) * M + pow2Z (-1049) ≤ pow2Z 901 :=
    p2_add_3half_half (r_ml hM (r_frac_nn 3 2)) (p2_half_of_le Rat.le_refl (b := 900) rfl) rfl
  have h4uSum : 4 * u64 * ((3 / 2) * M + pow2Z (-1049)) ≤ 6 * u64 * M + eta64 := by
    rw [Rat.mul_add]
    have h1 : 4 * u64 * ((3 / 2) * M) = 6 * u64 * M := by
      rw [show 4 * u64 * ((3 / 2) * M) = (4 * (3 / 2)) * (u64 * M) by ac_rfl,
        r_nat_mul_frac 4 3 2 6 rfl, Rat.mul_assoc]
    have h2 : 4 * u64 * pow2Z (-1049) ≤ eta64 := by
      rw [show (eta64 : Rat) = pow2Z (-1075) from rfl]
      exact p2_m (r_cu_nn 4) (Rat.le_of_lt (pow2Z_pos (-1049))) p2_4u_le Rat.le_refl (-1075) rfl
    rw [h1]; exact r_al h2
  exact ⟨hErr, h901, h4uSum⟩
public theorem p2_4u_le_half : 4 * u64 ≤ 1 / 2 := by
  have h := p2_half_of_le p2_4u_le (b := 0) rfl
  rwa [show pow2Z (0 : Int) = 1 from rfl, Rat.mul_one] at h

end Kit

end LeanQbe.T.Examples.NumOpt.Proofs.L0Solver.MathHelpers
