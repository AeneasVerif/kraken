/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.NumOpt.Proofs.L0.L0Card.CompleteSpecs
public import LeanQbe.T.Examples.NumOpt.Proofs.L0.L0Card.DfsTopMHelpers
import LeanQbe.T.Examples.NumOpt.Proofs.L0.L0Card.MathHelpers
meta import LeanQbe.T.Native.Std3Guard

/-!
# `NumOpt.Proofs.L0Card.DfsCompInv`: Pure DFS Completeness Invariants (`M = 1`)

Shared pure completeness invariants (`DfsCompPoolMin`), objective nonnegativity, and transition
lemmas for `bwen_l0_card_dfs_core` completeness (`M = 1`, BOTH `.atMost K` & `.exact K`,
`<= std3`, zero `sorry`, zero `maxHeartbeats` overrides).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.NumOpt.Proofs.L0Card.DfsCompInv

open LeanQbe.T LeanQbe.T.Examples.NumOpt.Spec
open LeanQbe.T.Examples.NumOpt.Proofs
open LeanQbe.T.Examples.NumOpt.Proofs.CheckerSpecs
open LeanQbe.T.Examples.NumOpt.Proofs.L0CardSpecs
open LeanQbe.T.Examples.NumOpt.Proofs.L0Card.MathHelpers
open LeanQbe.T.Examples.NumOpt.Proofs.L0Card.DfsTopMHelpers
open LeanQbe.T.Examples.NumOpt.Proofs.L0Card.CompleteSpecs

@[expose] public section

/-- Combined `minDLo`-finiteness and uncovered-witness invariant for `M = 1` completeness. -/
def DfsCompPoolMin (P : UnifiedProb) (lam0 : RVec P.p) (mode : CardMode)
    (stL : BwenL0CardStateStruct) (sbL : L0CardBufs)
    (stk : List (Fin P.p → NodeState)) : Prop :=
  (stL.minDLo = ivPInfBits ∨ f64IsFinite stL.minDLo = true) ∧
  (f64IsFinite stL.minDLo = true → stL.poolLen = 1#64) ∧
  (f64IsFinite stL.minDLo = false →
    StrictUncoveredInv P lam0 mode stL.poolLen.toNat
      (f64ValRat (sbL.poolPHiWs.getD 0 0#64)) stk)

end

public section

theorem unifiedL0Obj_nonneg {P : UnifiedProb} {lam0 : RVec P.p}
    (hl0 : L0CardValidProb P lam0) (β : RVec P.p) :
    0 ≤ unifiedL0Obj P lam0 β := by
  unfold unifiedL0Obj
  have h1 : 0 ≤ (1 / 2 : Rat) * normSq (P.res β) :=
    Rat.mul_nonneg (by grind) (normSq_nonneg _)
  have h2 : 0 ≤ finSum (fun j : Fin P.p =>
      (if β j = 0 then 0 else lam0 j) + P.penCoord j (β j)) := by
    refine finSum_nonneg fun j => ?_
    have hl : 0 ≤ if β j = 0 then 0 else lam0 j := by
      split; exact Rat.le_refl; exact (hl0.2.2.2 j).2.2
    have hp : 0 ≤ P.penCoord j (β j) := by
      unfold UnifiedProb.penCoord
      have hlp := Rat.mul_nonneg (P.hlamPos j) (rat_posPart_nonneg (β j))
      have hln := Rat.mul_nonneg (P.hlamNeg j) (rat_negPart_nonneg (β j))
      have h2p : (0 : Rat) < 2 := by grind
      have hr := Rat.mul_nonneg (rat_div_nonneg (P.hrho j) h2p) (ratSq_nonneg (β j))
      grind
    grind
  grind

theorem dfsCompPoolMin_root {P : UnifiedProb} {lam0 : RVec P.p} {mode : CardMode}
    {stL : BwenL0CardStateStruct} {sbL : L0CardBufs}
    (hInf : stL.minDLo = ivPInfBits) :
    DfsCompPoolMin P lam0 mode stL sbL [fun _ => .undec] := by
  refine ⟨Or.inl hInf, fun hf => ?_, fun _ β _ _ _ => ?_⟩
  · rw [hInf] at hf; exact absurd hf (by decide)
  · exact ⟨fun _ => .undec, List.mem_cons_self, fun _ =>
      ⟨(fun h => nomatch h), (fun h => nomatch h)⟩⟩

theorem dfsCompPoolMin_insert_m1 {P : UnifiedProb} {lam0 : RVec P.p} {mode : CardMode}
    {st1 st2 : BwenL0CardStateStruct} {sb1 sb2 : L0CardBufs}
    {stk : List (Fin P.p → NodeState)}
    (hInv : DfsCompPoolMin P lam0 mode st1 sb1 stk)
    (hMinEq : st2.minDLo = st1.minDLo)
    (hLen2 : st2.poolLen = 1#64)
    (hLe1 : st1.poolLen.toNat = 1 →
      f64ValRat (sb2.poolPHiWs.getD 0 0#64) ≤ f64ValRat (sb1.poolPHiWs.getD 0 0#64)) :
    DfsCompPoolMin P lam0 mode st2 sb2 stk := by
  refine ⟨hMinEq ▸ hInv.1, fun _ => hLen2, fun hnf β hBox hCard hLe => ?_⟩
  rw [hMinEq] at hnf
  refine hInv.2.2 hnf β hBox hCard fun hl1 => ?_
  have h1 : st2.poolLen.toNat = 1 := by rw [hLen2]; rfl
  exact Rat.le_trans (hLe h1) (hLe1 hl1)

theorem dfsCompPoolMin_prune_finite {P : UnifiedProb} {lam0 : RVec P.p} {mode : CardMode}
    {st2 : BwenL0CardStateStruct} {sb : L0CardBufs}
    {stk : List (Fin P.p → NodeState)}
    (hLen : st2.poolLen = 1#64) (hFin : f64IsFinite st2.minDLo = true) :
    DfsCompPoolMin P lam0 mode st2 sb stk :=
  ⟨Or.inr hFin, fun _ => hLen, fun hnf => by rw [hFin] at hnf; cases hnf⟩

theorem dfsCompPoolMin_min_upd_finite {st : BwenL0CardStateStruct} {dLo minD : BitVec 64}
    (hOr : st.minDLo = ivPInfBits ∨ f64IsFinite st.minDLo = true)
    (hDF : f64IsFinite dLo = true)
    (hUpd : minD = if fcmpLeaf .lt .d dLo st.minDLo then dLo else st.minDLo) :
    f64IsFinite minD = true := by
  rw [hUpd]
  rcases hOr with hInf | hFin
  · rw [hInf, fcmpLeaf_lt_pinf_of_finite hDF]; simp [hDF]
  · split; exact hDF; exact hFin

theorem dfsCompPoolMin_screen {P : UnifiedProb} {lam0 : RVec P.p} {mode : CardMode}
    {st : BwenL0CardStateStruct} {sb1 sb2 : L0CardBufs}
    {a a' : Fin P.p → NodeState} {rest : List (Fin P.p → NodeState)}
    {θ : RVec P.n} {μ D_lo G : Rat} {C : Fin P.p → Rat}
    (hInv : DfsCompPoolMin P lam0 mode st sb1 (a :: rest))
    (hLen1 : st.poolLen = 1#64)
    (hPhiEq : sb2.poolPHiWs = sb1.poolPHiWs)
    (hcert : L0CardNodeDualCert P lam0 a mode.cap θ μ D_lo C)
    (hG : f64ValRat (sb1.poolPHiWs.getD 0 0#64) - D_lo ≤ G)
    (hscr : ∀ j : Fin P.p,
      a' j = a j ∨
      (a j = .undec ∧ a' j = .fixed0 ∧ C j + G < lam0 j + μ) ∨
      (a j = .undec ∧ a' j = .fixed1 ∧ lam0 j + μ + G < C j)) :
    DfsCompPoolMin P lam0 mode st sb2 (a' :: rest) := by
  refine ⟨hInv.1, hInv.2.1, fun hnf => ?_⟩
  rw [hPhiEq]
  have h1 : st.poolLen.toNat = 1 := by rw [hLen1]; rfl
  have hs := hInv.2.2 hnf; rw [h1] at hs ⊢
  exact strictUncoveredInv_screen hcert hG hscr hs

theorem dfsCompPoolMin_infeasible_zero_box {P : UnifiedProb} {lam0 : RVec P.p} {mode : CardMode}
    {st : BwenL0CardStateStruct} {sb : L0CardBufs}
    {a : Fin P.p → NodeState} {rest : List (Fin P.p → NodeState)}
    (hInv : DfsCompPoolMin P lam0 mode st sb (a :: rest))
    (q : Fin P.p) (hf1 : a q = .fixed1) (hlo : P.lo q = some 0) (hhi : P.hi q = some 0) :
    DfsCompPoolMin P lam0 mode st sb rest := by
  refine ⟨hInv.1, hInv.2.1, fun hnf β hBox hCard hLe => ?_⟩
  obtain ⟨ν, hmem, hcons⟩ := hInv.2.2 hnf β hBox hCard hLe
  rcases List.mem_cons.mp hmem with rfl | hrest
  · have hnz := (hcons q).2 hf1
    have ⟨hl, hh⟩ := hBox q
    rw [hlo] at hl; rw [hhi] at hh
    exact absurd (by dsimp only [loSat, hiSat] at hl hh; grind) hnz
  · exact ⟨ν, hrest, hcons⟩

theorem dfsCompPoolMin_infeasible_gt {P : UnifiedProb} {lam0 : RVec P.p} {mode : CardMode}
    {st : BwenL0CardStateStruct} {sb : L0CardBufs}
    {a : Fin P.p → NodeState} {rest : List (Fin P.p → NodeState)}
    (hInv : DfsCompPoolMin P lam0 mode st sb (a :: rest))
    (hgt : mode.cap < nodeFixed1Count a) :
    DfsCompPoolMin P lam0 mode st sb rest := by
  refine ⟨hInv.1, hInv.2.1, fun hnf β hBox hCard hLe => ?_⟩
  obtain ⟨ν, hmem, hcons⟩ := hInv.2.2 hnf β hBox hCard hLe
  rcases List.mem_cons.mp hmem with rfl | hrest
  · have hle := consistent_fixed1_le_supportCount hcons
    have hcap : supportCount β ≤ mode.cap := by
      cases mode with
      | atMost K => exact hCard
      | exact K => unfold CardFeas at hCard; simp [CardMode.cap]; omega
    omega
  · exact ⟨ν, hrest, hcons⟩

theorem dfsCompPoolMin_exact_infeasible_lt {P : UnifiedProb} {lam0 : RVec P.p} {K : Nat}
    {st : BwenL0CardStateStruct} {sb : L0CardBufs}
    {a : Fin P.p → NodeState} {rest : List (Fin P.p → NodeState)}
    (hInv : DfsCompPoolMin P lam0 (.exact K) st sb (a :: rest))
    (hlt : nodeFixed1Count a + nodeUndecCount a < K) :
    DfsCompPoolMin P lam0 (.exact K) st sb rest := by
  refine ⟨hInv.1, hInv.2.1, fun hnf β hBox hCard hLe => ?_⟩
  obtain ⟨ν, hmem, hcons⟩ := hInv.2.2 hnf β hBox hCard hLe
  rcases List.mem_cons.mp hmem with rfl | hrest
  · have hle := consistent_supportCount_le_fixed1_add_undec hcons
    unfold CardFeas at hCard; omega
  · exact ⟨ν, hrest, hcons⟩

theorem dfsCompPoolMin_collapse0 {P : UnifiedProb} {lam0 : RVec P.p} {mode : CardMode}
    {st : BwenL0CardStateStruct} {sb1 sb2 : L0CardBufs}
    {a : Fin P.p → NodeState} {rest : List (Fin P.p → NodeState)}
    (hInv : DfsCompPoolMin P lam0 mode st sb1 (a :: rest))
    (hPhiEq : sb2.poolPHiWs = sb1.poolPHiWs)
    (heq : nodeFixed1Count a = mode.cap) :
    DfsCompPoolMin P lam0 mode st sb2 (collapseUndecTo0 a :: rest) := by
  refine ⟨hInv.1, hInv.2.1, fun hnf β hBox hCard hLe => ?_⟩
  rw [hPhiEq] at hLe
  obtain ⟨ν, hmem, hcons⟩ := hInv.2.2 hnf β hBox hCard hLe
  rcases List.mem_cons.mp hmem with hEq | hrest
  · rw [hEq] at hcons
    have hcap : supportCount β ≤ mode.cap := by
      cases mode with
      | atMost K => exact hCard
      | exact K => unfold CardFeas at hCard; simp [CardMode.cap]; omega
    exact ⟨collapseUndecTo0 a, List.mem_cons_self,
      (l0_card_collapse_eq heq hcons (by omega)).2⟩
  · exact ⟨ν, List.mem_cons_of_mem _ hrest, hcons⟩

theorem dfsCompPoolMin_collapse1 {P : UnifiedProb} {lam0 : RVec P.p} {K : Nat}
    {st : BwenL0CardStateStruct} {sb1 sb2 : L0CardBufs}
    {a : Fin P.p → NodeState} {rest : List (Fin P.p → NodeState)}
    (hInv : DfsCompPoolMin P lam0 (.exact K) st sb1 (a :: rest))
    (hPhiEq : sb2.poolPHiWs = sb1.poolPHiWs)
    (heq : nodeFixed1Count a + nodeUndecCount a = K) :
    DfsCompPoolMin P lam0 (.exact K) st sb2 (collapseUndecTo1 a :: rest) := by
  refine ⟨hInv.1, hInv.2.1, fun hnf β hBox hCard hLe => ?_⟩
  rw [hPhiEq] at hLe
  obtain ⟨ν, hmem, hcons⟩ := hInv.2.2 hnf β hBox hCard hLe
  rcases List.mem_cons.mp hmem with hEq | hrest
  · rw [hEq] at hcons
    exact ⟨collapseUndecTo1 a, List.mem_cons_self,
      (l0_card_exact_collapse_to1 heq hcons (by unfold CardFeas at hCard; omega)).2⟩
  · exact ⟨ν, List.mem_cons_of_mem _ hrest, hcons⟩

theorem dfsCompPoolMin_branch {P : UnifiedProb} {lam0 : RVec P.p} {mode : CardMode}
    {st : BwenL0CardStateStruct} {sb1 sb2 : L0CardBufs}
    {a : Fin P.p → NodeState} {rest : List (Fin P.p → NodeState)}
    (j : Fin P.p) {sa sb : NodeState}
    (hInv : DfsCompPoolMin P lam0 mode st sb1 (a :: rest))
    (hPhiEq : sb2.poolPHiWs = sb1.poolPHiWs)
    (hord : (sa = .fixed0 ∧ sb = .fixed1) ∨ (sa = .fixed1 ∧ sb = .fixed0)) :
    DfsCompPoolMin P lam0 mode st sb2 (setAssign a j sb :: setAssign a j sa :: rest) := by
  refine ⟨hInv.1, hInv.2.1, fun hnf β hBox hCard hLe => ?_⟩
  rw [hPhiEq] at hLe
  obtain ⟨ν, hmem, hcons⟩ := hInv.2.2 hnf β hBox hCard hLe
  rcases List.mem_cons.mp hmem with hEq | hrest
  · rw [hEq] at hcons
    by_cases hz : β j = 0
    · have hc0 : Consistent (setAssign a j .fixed0) β := fun q => by
        unfold setAssign; by_cases hqj : q = j
        · subst hqj; simp only [↓reduceIte]; exact ⟨(fun _ => hz), (fun h => nomatch h)⟩
        · simp only [hqj, ↓reduceIte]; exact hcons q
      rcases hord with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨setAssign a j .fixed0, List.mem_cons_of_mem _ List.mem_cons_self, hc0⟩
      · exact ⟨setAssign a j .fixed0, List.mem_cons_self, hc0⟩
    · have hc1 : Consistent (setAssign a j .fixed1) β := fun q => by
        unfold setAssign; by_cases hqj : q = j
        · subst hqj; simp only [↓reduceIte]; exact ⟨(fun h => nomatch h), (fun _ => hz)⟩
        · simp only [hqj, ↓reduceIte]; exact hcons q
      rcases hord with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨setAssign a j .fixed1, List.mem_cons_self, hc1⟩
      · exact ⟨setAssign a j .fixed1, List.mem_cons_of_mem _ List.mem_cons_self, hc1⟩
  · exact ⟨ν, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hrest), hcons⟩

theorem cardStackPotential_branch_comm {p : Nat} (K : Nat) {a a' : Fin p → NodeState}
    {j : Fin p} {sa sb : NodeState}
    (h0 : ∀ k : Fin p, a k = .fixed0 → a' k = .fixed0)
    (h1 : ∀ k : Fin p, a k = .fixed1 → a' k = .fixed1)
    (hu : 1 ≤ undecCount a) (hkA : nodeFixed1Count a < K)
    (hj : a' j = .undec) (hk' : nodeFixed1Count a' ≤ K)
    (hord : (sa = .fixed0 ∧ sb = .fixed1) ∨ (sa = .fixed1 ∧ sb = .fixed0))
    (rest : List (Fin p → NodeState)) :
    1 + cardStackPotential K (setAssign a' j sb :: setAssign a' j sa :: rest) ≤
      cardStackPotential K (a :: rest) := by
  have hbase := cardStackPotential_screen_branch_le_any K h0 h1 hu hkA hj hk' rest
  rcases hord with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · simp only [cardStackPotential] at hbase ⊢; omega
  · exact hbase

theorem stackDepthInv_branch_both {p : Nat} {slot slot' : Nat → Fin p → NodeState} {sp : Nat}
    {a a' : Fin p → NodeState} {j : Fin p} {sa sb : NodeState}
    (hInv : StackDepthInv slot sp)
    (hDepthA : undecCount a + sp ≤ p)
    (h0 : ∀ k : Fin p, a k = .fixed0 → a' k = .fixed0)
    (h1 : ∀ k : Fin p, a k = .fixed1 → a' k = .fixed1)
    (hj : a' j = .undec)
    (hord : (sa = .fixed0 ∧ sb = .fixed1) ∨ (sa = .fixed1 ∧ sb = .fixed0))
    (hKeep : ∀ k : Nat, k < sp → slot' k = slot k)
    (hCa : slot' sp = setAssign a' j sa)
    (hCb : slot' (sp + 1) = setAssign a' j sb) :
    StackDepthInv slot' (sp + 2) := by
  have huLe : undecCount a' ≤ undecCount a :=
    undecCount_le_of_screen fun k hne => by
      cases hak : a k with
      | fixed0 => exact absurd (hne.symm.trans (h0 k hak)) (by decide)
      | fixed1 => exact absurd (hne.symm.trans (h1 k hak)) (by decide)
      | undec => rfl
  have hsa : sa ≠ .undec := by rcases hord with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> decide
  have hsb : sb ≠ .undec := by rcases hord with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> decide
  have hua := undecCount_setAssign_nonundec hj hsa
  have hub := undecCount_setAssign_nonundec hj hsb
  have hup := undecCount_pos_of_undec hj
  intro k hk
  by_cases hlt : k < sp
  · rw [hKeep k hlt]; exact hInv k hlt
  · by_cases heq : k = sp
    · subst heq; rw [hCa]; omega
    · have hk1 : k = sp + 1 := by omega
      subst hk1; rw [hCb]; omega

theorem undecCount_eq_nodeUndecCount {p : Nat} (a : Fin p → NodeState) :
    undecCount a = nodeUndecCount a := by
  unfold undecCount nodeUndecCount finCount
  have aux : ∀ (l : List (Fin p)) (acc : Nat),
      acc + (l.filter (fun j => decide (a j = .undec))).length =
        l.foldl (fun acc j => if (a j == .undec) then acc + 1 else acc) acc := fun l => by
    induction l with
    | nil => intro acc; simp
    | cons x xs ih =>
      intro acc; simp only [List.filter_cons, List.foldl_cons]
      cases h : a x with
      | undec =>
        simp only [decide_true, beq_self_eq_true, ↓reduceIte, List.length_cons]
        have := ih (acc + 1); omega
      | fixed0 =>
        simp only [show ¬(NodeState.fixed0 = .undec) by decide, decide_false,
          show (NodeState.fixed0 == .undec) = false by decide, Bool.false_eq_true, ↓reduceIte]
        exact ih acc
      | fixed1 =>
        simp only [show ¬(NodeState.fixed1 = .undec) by decide, decide_false,
          show (NodeState.fixed1 == .undec) = false by decide, Bool.false_eq_true, ↓reduceIte]
        exact ih acc
  exact (Nat.zero_add _).symm.trans (aux (List.finRange p) 0)

theorem l0CardPtEq_fields (st0 : BwenL0CardStateStruct) (stX : BwenL0CardStateStruct)
    (h : L0CardPtEq stX st0) :
    stX.pPoolPHi = st0.pPoolPHi ∧ stX.pPoolBeta = st0.pPoolBeta ∧
    stX.pBetaCand = st0.pBetaCand ∧ stX.pThetaCand = st0.pThetaCand ∧
    stX.pRCand = st0.pRCand ∧ stX.pWork2n = st0.pWork2n ∧
    stX.pCjBuf = st0.pCjBuf ∧ stX.pGBuf = st0.pGBuf ∧
    stX.pCurAssign = st0.pCurAssign ∧ stX.pStackBuf = st0.pStackBuf :=
  ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1,
    h.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.1⟩

#assert_std3 unifiedL0Obj_nonneg
#assert_std3 dfsCompPoolMin_screen
#assert_std3 dfsCompPoolMin_branch
#assert_std3 cardStackPotential_branch_comm
#assert_std3 stackDepthInv_branch_both

end

end LeanQbe.T.Examples.NumOpt.Proofs.L0Card.DfsCompInv
