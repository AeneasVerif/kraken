/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Sundance.Proofs.Check.HelpersSubLiaBb1
import LeanQbe.T.FlatLemmas
import LeanQbe.T.Logic.Bytes
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.Std.RegionBytes

/-!
# FrameCalc WP Proofs: Iterative LIA Branch-and-Bound Checker (`HelpersSubLiaBb2`)

Verifies (`set_option framecalc.check true`, `<= std3`, `0` sorry, `0` warnings):
- `sc_check_sub_lia_bb` (iterative post-order DFS calling verified `sc_check_bb_leaf` and closing
  via `liaBbTree_sound`!)
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.Sundance.Proofs.Check

open Std Std.ExtHashMap LeanQbe.T LeanQbe.T.FC LeanQbe.T.FC.RegionBytes
open LeanQbe.T.Examples.Cpc.SmtLib2
open LeanQbe.T.Examples.Cpc.Wire
open LeanQbe.T.Examples.Sundance.Ref
open LeanQbe.T.Examples.Sundance.Spec
open LeanQbe.T.Examples.Sundance.Spec.Check
open LeanQbe.T.Examples.Sundance.Check.SubCcLfk
open LeanQbe.T.Examples.Sundance.Proofs.Lib
open scoped LeanQbe.T.FC

public section

/-! ## 1. Pure LIA B&B DFS Stack Invariant & Transition Lemmas -/

private noncomputable def bbAssumps (prob : SundanceProb) (M : Model (probToSig prob))
    (pathWs : List (BitVec 64)) (d : Nat) : List Prop :=
  (List.range d).reverse.map fun k =>
    bbPathEntryProp prob M (defaultVarEnv M)
      (pathWs.getD (3 * k) 0#64).toNat
      (pathWs.getD (3 * k + 1) 0#64).toInt
      (pathWs.getD (3 * k + 2) 0#64).toNat

private theorem bbAssumps_zero (prob : SundanceProb) (M : Model (probToSig prob))
    (pathWs : List (BitVec 64)) : bbAssumps prob M pathWs 0 = [] := rfl

private theorem bbAssumps_succ (prob : SundanceProb) (M : Model (probToSig prob))
    (pathWs : List (BitVec 64)) (d : Nat) :
    bbAssumps prob M pathWs (d + 1) =
      bbPathEntryProp prob M (defaultVarEnv M)
        (pathWs.getD (3 * d) 0#64).toNat
        (pathWs.getD (3 * d + 1) 0#64).toInt
        (pathWs.getD (3 * d + 2) 0#64).toNat ::
      bbAssumps prob M pathWs d := by
  unfold bbAssumps
  rw [List.range_succ, List.reverse_append, List.reverse_singleton, List.singleton_append,
    List.map_cons]

private theorem bbAssumps_congr (prob : SundanceProb) (M : Model (probToSig prob))
    {p1 p2 : List (BitVec 64)} {d : Nat}
    (h : ∀ k < d,
      p1.getD (3 * k) 0#64 = p2.getD (3 * k) 0#64 ∧
      p1.getD (3 * k + 1) 0#64 = p2.getD (3 * k + 1) 0#64 ∧
      p1.getD (3 * k + 2) 0#64 = p2.getD (3 * k + 2) 0#64) :
    bbAssumps prob M p1 d = bbAssumps prob M p2 d := by
  unfold bbAssumps
  apply List.map_congr_left
  intro k hk
  have hlt : k < d := List.mem_range.mp (List.mem_reverse.mp hk)
  obtain ⟨h0, h1, h2⟩ := h k hlt
  rw [h0, h1, h2]

private def BbDfsInv (prob : SundanceProb) (nodes : Array BbTreeNode) (rootIdx : Nat)
    (M : Model (probToSig prob))
    (dfsIdx dfsSt pathWs : List (BitVec 64)) (sp depth : Nat) : Prop :=
  sp ≤ 32 ∧ depth ≤ 32 ∧
  (sp = 0 → depth = 0 ∧ BbTreeValid (probToDag prob) M (defaultVarEnv M) nodes rootIdx []) ∧
  (0 < sp →
    (dfsIdx.getD 0 0#64).toNat = rootIdx ∧
    (∀ j < sp, (dfsIdx.getD j 0#64).toNat < nodes.size ∧ (dfsSt.getD j 0#64).toNat ≤ 2) ∧
    (∀ j, j + 1 < sp →
      ∃ nd, nodes[(dfsIdx.getD j 0#64).toNat]? = some nd ∧ nd.tag = .splitInt ∧
        nd.w4.toNat < (dfsIdx.getD j 0#64).toNat ∧
        nd.w5.toNat < (dfsIdx.getD j 0#64).toNat ∧
        (∃ vn sr, prob.nodes[nd.w1.toNat]? = some vn ∧
          prob.sorts[vn.sortId.toNat]? = some sr ∧ sr.kind = .int) ∧
        (((dfsSt.getD j 0#64).toNat = 1 ∧
          (dfsIdx.getD (j + 1) 0#64).toNat = nd.w4.toNat ∧
          (pathWs.getD (3 * j) 0#64).toNat = nd.w1.toNat ∧
          (pathWs.getD (3 * j + 1) 0#64).toInt = bbSplitBound prob.lits nd ∧
          (pathWs.getD (3 * j + 2) 0#64).toNat = 0) ∨
         ((dfsSt.getD j 0#64).toNat = 2 ∧
          (dfsIdx.getD (j + 1) 0#64).toNat = nd.w5.toNat ∧
          (pathWs.getD (3 * j) 0#64).toNat = nd.w1.toNat ∧
          (pathWs.getD (3 * j + 1) 0#64).toInt = bbSplitBound prob.lits nd + 1 ∧
          (pathWs.getD (3 * j + 2) 0#64).toNat = 1 ∧
          BbTreeValid (probToDag prob) M (defaultVarEnv M) nodes nd.w4.toNat
            ((evalIntNode prob M (defaultVarEnv M) nd.w1.toNat ≤ bbSplitBound prob.lits nd) ::
              bbAssumps prob M pathWs j)))) ∧
    (((dfsSt.getD (sp - 1) 0#64).toNat = 0 ∧ depth = sp - 1) ∨
     ((dfsSt.getD (sp - 1) 0#64).toNat = 1 ∧ depth = sp ∧
       ∃ nd, nodes[(dfsIdx.getD (sp - 1) 0#64).toNat]? = some nd ∧ nd.tag = .splitInt ∧
         nd.w4.toNat < (dfsIdx.getD (sp - 1) 0#64).toNat ∧
         nd.w5.toNat < (dfsIdx.getD (sp - 1) 0#64).toNat ∧
         (∃ vn sr, prob.nodes[nd.w1.toNat]? = some vn ∧
           prob.sorts[vn.sortId.toNat]? = some sr ∧ sr.kind = .int) ∧
         BbTreeValid (probToDag prob) M (defaultVarEnv M) nodes nd.w4.toNat
           ((evalIntNode prob M (defaultVarEnv M) nd.w1.toNat ≤ bbSplitBound prob.lits nd) ::
             bbAssumps prob M pathWs (sp - 1))) ∨
     ((dfsSt.getD (sp - 1) 0#64).toNat = 2 ∧ depth = sp ∧
       ∃ nd, nodes[(dfsIdx.getD (sp - 1) 0#64).toNat]? = some nd ∧ nd.tag = .splitInt ∧
         BbTreeValid (probToDag prob) M (defaultVarEnv M) nodes
           (dfsIdx.getD (sp - 1) 0#64).toNat (bbAssumps prob M pathWs (sp - 1)))))

private theorem bbDfsInv_init {prob : SundanceProb} {nodes : Array BbTreeNode} {rootIdx : Nat}
    (M : Model (probToSig prob)) {dfsIdx dfsSt pathWs : List (BitVec 64)}
    (hrootLt : rootIdx < nodes.size)
    (h0i : (dfsIdx.getD 0 0#64).toNat = rootIdx) (h0s : (dfsSt.getD 0 0#64).toNat = 0) :
    BbDfsInv prob nodes rootIdx M dfsIdx dfsSt pathWs 1 0 := by
  refine ⟨by omega, by omega, fun h => by omega, fun _ => ⟨h0i, ?_, ?_, Or.inl ⟨h0s, rfl⟩⟩⟩
  · intro j hj; have : j = 0 := by omega
    subst this; exact ⟨by omega, by omega⟩
  · intro j hj; omega

private theorem bbDfsInv_pop {prob : SundanceProb} (hwf : ProbDagWf prob) (htyp : ProbTyped prob)
    {nodes : Array BbTreeNode} {rootIdx : Nat} (M : Model (probToSig prob))
    {dfsIdx dfsSt pathWs : List (BitVec 64)} {sp depth : Nat}
    (hinv : BbDfsInv prob nodes rootIdx M dfsIdx dfsSt pathWs sp depth)
    (hspPos : 0 < sp)
    (htopV : BbTreeValid (probToDag prob) M (defaultVarEnv M) nodes
      (dfsIdx.getD (sp - 1) 0#64).toNat (bbAssumps prob M pathWs (sp - 1))) :
    BbDfsInv prob nodes rootIdx M dfsIdx dfsSt pathWs (sp - 1) (sp - 1) := by
  obtain ⟨hspLe, _, _, hpos⟩ := hinv
  obtain ⟨hroot0, hbounds, hchain, _⟩ := hpos hspPos
  refine ⟨by omega, by omega, ?_, ?_⟩
  · intro hsp0
    have hsp1 : sp = 1 := by omega
    subst hsp1
    refine ⟨rfl, ?_⟩
    simpa only [Nat.sub_self, hroot0, bbAssumps_zero] using htopV
  · intro hsp'Pos
    refine ⟨hroot0, fun j hj => hbounds j (by omega), fun j hj => hchain j (by omega), ?_⟩
    obtain ⟨nd, hnd, htag, hl, hr, ⟨vn, sr, hvn, hsr, hint⟩, hst⟩ :=
      hchain (sp - 2) (by omega)
    have hsp2 : sp - 1 - 1 = sp - 2 := by omega
    have hsp1 : sp - 2 + 1 = sp - 1 := by omega
    rw [hsp2]
    rcases hst with ⟨hs1, hidx, hp0, hp1, hp2⟩ | ⟨hs2, hidx, hp0, hp1, hp2, hvl⟩
    · right; left
      refine ⟨hs1, by omega, nd, hnd, htag, hl, hr, ⟨vn, sr, hvn, hsr, hint⟩, ?_⟩
      rw [hsp1] at hidx
      rw [← hidx]
      have hass : bbAssumps prob M pathWs (sp - 1) =
          (evalIntNode prob M (defaultVarEnv M) nd.w1.toNat ≤ bbSplitBound prob.lits nd) ::
            bbAssumps prob M pathWs (sp - 2) := by
        rw [show sp - 1 = (sp - 2) + 1 by omega, bbAssumps_succ]
        congr 1
        unfold bbPathEntryProp
        rw [hp0, hp1, hp2]; simp
      rwa [hass] at htopV
    · right; right
      refine ⟨hs2, by omega, nd, hnd, htag, ?_⟩
      rw [hsp1] at hidx
      have hvr : BbTreeValid (probToDag prob) M (defaultVarEnv M) nodes nd.w5.toNat
          ((bbSplitBound prob.lits nd + 1 ≤ evalIntNode prob M (defaultVarEnv M) nd.w1.toNat) ::
            bbAssumps prob M pathWs (sp - 2)) := by
        rw [← hidx]
        have hass : bbAssumps prob M pathWs (sp - 1) =
            (bbSplitBound prob.lits nd + 1 ≤ evalIntNode prob M (defaultVarEnv M) nd.w1.toNat) ::
              bbAssumps prob M pathWs (sp - 2) := by
          rw [show sp - 1 = (sp - 2) + 1 by omega, bbAssumps_succ]
          congr 1
          unfold bbPathEntryProp
          rw [hp0, hp1, hp2]; simp
        rwa [hass] at htopV
      exact bbTreeValid_splitInt hwf htyp M (defaultVarEnv M) hnd htag hl hr hvn hsr hint hvl hvr

private theorem list_getD_set_eq {α : Type _} (xs : List α) (i : Nat) (v d : α)
    (hi : i < xs.length) : (xs.set i v).getD i d = v := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_set_self hi, Option.getD_some]

private theorem list_getD_set_ne {α : Type _} (xs : List α) (i j : Nat) (v d : α)
    (hne : j ≠ i) : (xs.set i v).getD j d = xs.getD j d := by
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
    List.getElem?_set_ne (Ne.symm hne)]

private theorem bbDfsInv_push_left {prob : SundanceProb} {nodes : Array BbTreeNode} {rootIdx : Nat}
    (M : Model (probToSig prob)) {dfsIdx dfsSt pathWs : List (BitVec 64)} {sp depth : Nat}
    {nd : BbTreeNode} {vn : NodeRec} {sr : SortRec} {kval : BitVec 64}
    (hinv : BbDfsInv prob nodes rootIdx M dfsIdx dfsSt pathWs sp depth)
    (hspPos : 0 < sp) (hspLt : sp < 32) (hdepLt : depth < 32)
    (hidxLen : dfsIdx.length = 32) (hstLen : dfsSt.length = 32) (hpwLen : pathWs.length = 96)
    (hph0 : (dfsSt.getD (sp - 1) 0#64).toNat = 0)
    (hnd : nodes[(dfsIdx.getD (sp - 1) 0#64).toNat]? = some nd) (htag : nd.tag = .splitInt)
    (hl : nd.w4.toNat < (dfsIdx.getD (sp - 1) 0#64).toNat)
    (hr : nd.w5.toNat < (dfsIdx.getD (sp - 1) 0#64).toNat)
    (hvn : prob.nodes[nd.w1.toNat]? = some vn)
    (hsr : prob.sorts[vn.sortId.toNat]? = some sr) (hint : sr.kind = .int)
    (hkval : kval.toInt = bbSplitBound prob.lits nd) :
    let dfsIdx' := dfsIdx.set sp (BitVec.ofNat 64 nd.w4.toNat)
    let dfsSt' := (dfsSt.set (sp - 1) 1#64).set sp 0#64
    let pathWs' := ((pathWs.set (3 * depth) (BitVec.ofNat 64 nd.w1.toNat)).set
      (3 * depth + 1) kval).set (3 * depth + 2) 0#64
    BbDfsInv prob nodes rootIdx M dfsIdx' dfsSt' pathWs' (sp + 1) (depth + 1) := by
  obtain ⟨_, _, _, hpos⟩ := hinv
  obtain ⟨hroot0, hbounds, hchain, htop⟩ := hpos hspPos
  have hdepEq : depth = sp - 1 := by
    rcases htop with ⟨_, h⟩ | ⟨h1, _, _⟩ | ⟨h2, _, _⟩
    · exact h
    · omega
    · omega
  have htopLt := (hbounds (sp - 1) (by omega)).1
  have hnd4Lt : nd.w4.toNat < nodes.size := by omega
  have hw4_64 : (BitVec.ofNat 64 nd.w4.toNat).toNat = nd.w4.toNat := by
    rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (lt_trans (UInt32.toNat_lt_size _) (by decide))
  have hw1_64 : (BitVec.ofNat 64 nd.w1.toNat).toNat = nd.w1.toNat := by
    rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (lt_trans (UInt32.toNat_lt_size _) (by decide))
  intro dfsIdx' dfsSt' pathWs'
  have hpSame : ∀ k < sp - 1,
      pathWs'.getD (3 * k) 0#64 = pathWs.getD (3 * k) 0#64 ∧
      pathWs'.getD (3 * k + 1) 0#64 = pathWs.getD (3 * k + 1) 0#64 ∧
      pathWs'.getD (3 * k + 2) 0#64 = pathWs.getD (3 * k + 2) 0#64 := by
    intro k hk
    dsimp only [pathWs']
    refine ⟨?_, ?_, ?_⟩ <;>
      (rw [list_getD_set_ne _ _ _ _ _ (by omega), list_getD_set_ne _ _ _ _ _ (by omega),
        list_getD_set_ne _ _ _ _ _ (by omega)])
  refine ⟨by omega, by omega, fun h => by omega, fun _ => ⟨?_, ?_, ?_, Or.inl ⟨?_, by omega⟩⟩⟩
  · dsimp only [dfsIdx']; rw [list_getD_set_ne _ _ _ _ _ (by omega)]; exact hroot0
  · intro j hj
    by_cases hjeq : j = sp
    · subst hjeq
      dsimp only [dfsIdx', dfsSt']
      rw [list_getD_set_eq _ _ _ _ (by omega), list_getD_set_eq _ _ _ _ (by simp [hstLen]; omega)]
      exact ⟨by rw [hw4_64]; exact hnd4Lt, by decide⟩
    · dsimp only [dfsIdx', dfsSt']
      rw [list_getD_set_ne _ _ _ _ _ hjeq, list_getD_set_ne _ _ _ _ _ hjeq]
      by_cases hjt : j = sp - 1
      · subst hjt; rw [list_getD_set_eq _ _ _ _ (by omega)]
        exact ⟨htopLt, by decide⟩
      · rw [list_getD_set_ne _ _ _ _ _ hjt]; exact hbounds j (by omega)
  · intro j hj
    by_cases hjeq : j = sp - 1
    · subst hjeq
      dsimp only [dfsIdx', dfsSt', pathWs']
      rw [list_getD_set_ne _ _ _ _ _ (by omega)]
      refine ⟨nd, hnd, htag, hl, hr, ⟨vn, sr, hvn, hsr, hint⟩, Or.inl ?_⟩
      rw [list_getD_set_ne _ _ _ _ _ (by omega), list_getD_set_eq _ _ _ _ (by omega),
        show sp - 1 + 1 = sp by omega, list_getD_set_eq _ _ _ _ (by omega), hdepEq]
      refine ⟨rfl, hw4_64, ?_, ?_, ?_⟩
      · rw [list_getD_set_ne _ _ _ _ _ (by omega), list_getD_set_ne _ _ _ _ _ (by omega),
          list_getD_set_eq _ _ _ _ (by omega)]; exact hw1_64
      · rw [list_getD_set_ne _ _ _ _ _ (by omega),
          list_getD_set_eq _ _ _ _ (by simp [hpwLen]; omega)]; exact hkval
      · rw [list_getD_set_eq _ _ _ _ (by simp [hpwLen]; omega)]; rfl
    · have hjlt : j + 1 < sp := by omega
      obtain ⟨ndj, hndj, htj, hlj, hrj, htyj, hstj⟩ := hchain j hjlt
      have hidxj : dfsIdx'.getD j 0#64 = dfsIdx.getD j 0#64 :=
        list_getD_set_ne _ _ _ _ _ (by omega)
      have hidxj1 : dfsIdx'.getD (j + 1) 0#64 = dfsIdx.getD (j + 1) 0#64 :=
        list_getD_set_ne _ _ _ _ _ (by omega)
      have hstjEq : dfsSt'.getD j 0#64 = dfsSt.getD j 0#64 := by
        dsimp only [dfsSt']
        rw [list_getD_set_ne _ _ _ _ _ (by omega), list_getD_set_ne _ _ _ _ _ (by omega)]
      obtain ⟨hp0, hp1, hp2⟩ := hpSame j (by omega)
      rw [hidxj, hidxj1, hstjEq, hp0, hp1, hp2]
      refine ⟨ndj, hndj, htj, hlj, hrj, htyj, ?_⟩
      rcases hstj with h1 | ⟨h2, ha, hb, hc, hd, hv⟩
      · exact Or.inl h1
      · refine Or.inr ⟨h2, ha, hb, hc, hd, ?_⟩
        rw [bbAssumps_congr prob M (fun k hk => hpSame k (by omega))]; exact hv
  · dsimp only [dfsSt']; rw [show sp + 1 - 1 = sp by omega,
      list_getD_set_eq _ _ _ _ (by simp [hstLen]; omega)]; rfl

private theorem bbDfsInv_push_right {prob : SundanceProb} {nodes : Array BbTreeNode} {rootIdx : Nat}
    (M : Model (probToSig prob)) {dfsIdx dfsSt pathWs : List (BitVec 64)} {sp depth : Nat}
    {nd : BbTreeNode} {vn : NodeRec} {sr : SortRec} {kval1 : BitVec 64}
    (hinv : BbDfsInv prob nodes rootIdx M dfsIdx dfsSt pathWs sp depth)
    (hspPos : 0 < sp) (hspLt : sp < 32)
    (hidxLen : dfsIdx.length = 32) (hstLen : dfsSt.length = 32) (hpwLen : pathWs.length = 96)
    (hph1 : (dfsSt.getD (sp - 1) 0#64).toNat = 1)
    (hnd : nodes[(dfsIdx.getD (sp - 1) 0#64).toNat]? = some nd) (htag : nd.tag = .splitInt)
    (hl : nd.w4.toNat < (dfsIdx.getD (sp - 1) 0#64).toNat)
    (hr : nd.w5.toNat < (dfsIdx.getD (sp - 1) 0#64).toNat)
    (hvn : prob.nodes[nd.w1.toNat]? = some vn)
    (hsr : prob.sorts[vn.sortId.toNat]? = some sr) (hint : sr.kind = .int)
    (hkval1 : kval1.toInt = bbSplitBound prob.lits nd + 1) :
    let dfsIdx' := dfsIdx.set sp (BitVec.ofNat 64 nd.w5.toNat)
    let dfsSt' := (dfsSt.set (sp - 1) 2#64).set sp 0#64
    let pathWs' := ((pathWs.set (3 * (depth - 1)) (BitVec.ofNat 64 nd.w1.toNat)).set
      (3 * (depth - 1) + 1) kval1).set (3 * (depth - 1) + 2) 1#64
    BbDfsInv prob nodes rootIdx M dfsIdx' dfsSt' pathWs' (sp + 1) depth := by
  obtain ⟨_, _, _, hpos⟩ := hinv
  obtain ⟨hroot0, hbounds, hchain, htop⟩ := hpos hspPos
  have ⟨hdepEq, hvl⟩ : depth = sp ∧
      BbTreeValid (probToDag prob) M (defaultVarEnv M) nodes nd.w4.toNat
        ((evalIntNode prob M (defaultVarEnv M) nd.w1.toNat ≤ bbSplitBound prob.lits nd) ::
          bbAssumps prob M pathWs (sp - 1)) := by
    rcases htop with ⟨h0, _⟩ | ⟨_, hd, nd', hnd', _, _, _, _, hvl'⟩ | ⟨h2, _, _⟩
    · omega
    · rw [hnd, Option.some.injEq] at hnd'; subst hnd'; exact ⟨hd, hvl'⟩
    · omega
  have htopLt := (hbounds (sp - 1) (by omega)).1
  have hnd5Lt : nd.w5.toNat < nodes.size := by omega
  have hw5_64 : (BitVec.ofNat 64 nd.w5.toNat).toNat = nd.w5.toNat := by
    rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (lt_trans (UInt32.toNat_lt_size _) (by decide))
  have hw1_64 : (BitVec.ofNat 64 nd.w1.toNat).toNat = nd.w1.toNat := by
    rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (lt_trans (UInt32.toNat_lt_size _) (by decide))
  intro dfsIdx' dfsSt' pathWs'
  have hpSame : ∀ k < sp - 1,
      pathWs'.getD (3 * k) 0#64 = pathWs.getD (3 * k) 0#64 ∧
      pathWs'.getD (3 * k + 1) 0#64 = pathWs.getD (3 * k + 1) 0#64 ∧
      pathWs'.getD (3 * k + 2) 0#64 = pathWs.getD (3 * k + 2) 0#64 := by
    intro k hk
    dsimp only [pathWs']
    refine ⟨?_, ?_, ?_⟩ <;>
      (rw [list_getD_set_ne _ _ _ _ _ (by omega), list_getD_set_ne _ _ _ _ _ (by omega),
        list_getD_set_ne _ _ _ _ _ (by omega)])
  refine ⟨by omega, by omega, fun h => by omega, fun _ => ⟨?_, ?_, ?_, Or.inl ⟨?_, by omega⟩⟩⟩
  · dsimp only [dfsIdx']; rw [list_getD_set_ne _ _ _ _ _ (by omega)]; exact hroot0
  · intro j hj
    by_cases hjeq : j = sp
    · subst hjeq
      dsimp only [dfsIdx', dfsSt']
      rw [list_getD_set_eq _ _ _ _ (by omega), list_getD_set_eq _ _ _ _ (by simp [hstLen]; omega)]
      exact ⟨by rw [hw5_64]; exact hnd5Lt, by decide⟩
    · dsimp only [dfsIdx', dfsSt']
      rw [list_getD_set_ne _ _ _ _ _ hjeq, list_getD_set_ne _ _ _ _ _ hjeq]
      by_cases hjt : j = sp - 1
      · subst hjt; rw [list_getD_set_eq _ _ _ _ (by omega)]
        exact ⟨htopLt, by decide⟩
      · rw [list_getD_set_ne _ _ _ _ _ hjt]; exact hbounds j (by omega)
  · intro j hj
    by_cases hjeq : j = sp - 1
    · subst hjeq
      dsimp only [dfsIdx', dfsSt', pathWs']
      rw [list_getD_set_ne _ _ _ _ _ (by omega)]
      refine ⟨nd, hnd, htag, hl, hr, ⟨vn, sr, hvn, hsr, hint⟩, Or.inr ?_⟩
      rw [list_getD_set_ne _ _ _ _ _ (by omega), list_getD_set_eq _ _ _ _ (by omega),
        show sp - 1 + 1 = sp by omega, list_getD_set_eq _ _ _ _ (by omega), hdepEq]
      refine ⟨rfl, hw5_64, ?_, ?_, ?_, ?_⟩
      · rw [list_getD_set_ne _ _ _ _ _ (by omega), list_getD_set_ne _ _ _ _ _ (by omega),
          list_getD_set_eq _ _ _ _ (by omega)]; exact hw1_64
      · rw [list_getD_set_ne _ _ _ _ _ (by omega),
          list_getD_set_eq _ _ _ _ (by simp [hpwLen]; omega)]; exact hkval1
      · rw [list_getD_set_eq _ _ _ _ (by simp [hpwLen]; omega)]; rfl
      · have hpwEq : ((pathWs.set (3 * (sp - 1)) (BitVec.ofNat 64 nd.w1.toNat)).set
            (3 * (sp - 1) + 1) kval1).set (3 * (sp - 1) + 2) 1#64 = pathWs' := by
          dsimp only [pathWs']; rw [hdepEq]
        rw [hpwEq, bbAssumps_congr prob M (fun k hk => hpSame k (by omega))]; exact hvl
    · have hjlt : j + 1 < sp := by omega
      obtain ⟨ndj, hndj, htj, hlj, hrj, htyj, hstj⟩ := hchain j hjlt
      have hidxj : dfsIdx'.getD j 0#64 = dfsIdx.getD j 0#64 :=
        list_getD_set_ne _ _ _ _ _ (by omega)
      have hidxj1 : dfsIdx'.getD (j + 1) 0#64 = dfsIdx.getD (j + 1) 0#64 :=
        list_getD_set_ne _ _ _ _ _ (by omega)
      have hstjEq : dfsSt'.getD j 0#64 = dfsSt.getD j 0#64 := by
        dsimp only [dfsSt']
        rw [list_getD_set_ne _ _ _ _ _ (by omega), list_getD_set_ne _ _ _ _ _ (by omega)]
      obtain ⟨hp0, hp1, hp2⟩ := hpSame j (by omega)
      rw [hidxj, hidxj1, hstjEq, hp0, hp1, hp2]
      refine ⟨ndj, hndj, htj, hlj, hrj, htyj, ?_⟩
      rcases hstj with h1 | ⟨h2, ha, hb, hc, hd, hv⟩
      · exact Or.inl h1
      · refine Or.inr ⟨h2, ha, hb, hc, hd, ?_⟩
        rw [bbAssumps_congr prob M (fun k hk => hpSame k (by omega))]; exact hv
  · dsimp only [dfsSt']; rw [show sp + 1 - 1 = sp by omega,
      list_getD_set_eq _ _ _ _ (by simp [hstLen]; omega)]; rfl

private theorem bb_split_bound_kval {prob : SundanceProb} {nd : BbTreeNode}
    {mag kval : BitVec 64} {sgn : BitVec 64}
    (hmagLt : mag.toNat < 0x10000000000000)
    (hmagEq : mag.toNat = (prob.lits.getD nd.w2.toNat 0).toNat)
    (hsgnEq : sgn.toNat = nd.w3.toNat)
    (hkval : kval = if sgn = 0#64 then mag else -mag) :
    kval.toInt = bbSplitBound prob.lits nd ∧
    (kval + 1#64).toInt = bbSplitBound prob.lits nd + 1 := by
  have hmagInt : mag.toInt = (mag.toNat : Int) := by
    rw [BitVec.toInt_eq_toNat_of_lt (by omega)]
  have hnegInt : (-mag).toInt = -(mag.toNat : Int) := by
    rw [BitVec.toInt_neg, hmagInt, Int.bmod_eq_of_le_mul_two (by omega) (by omega)]
  have hkeq : kval.toInt = bbSplitBound prob.lits nd := by
    unfold bbSplitBound; dsimp only
    by_cases h0 : sgn = 0#64
    · have hw3 : nd.w3 = 0 := UInt32.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq (by
        change nd.w3.toNat = 0; rw [← hsgnEq, h0]; rfl))
      simp only [h0, ↓reduceIte] at hkval
      rw [hkval, hmagInt, hmagEq, hw3]; simp
    · have hw3ne : (nd.w3 == 0) = false := beq_false_of_ne fun h =>
        h0 (BitVec.eq_of_toNat_eq (by rw [hsgnEq, h]; rfl))
      simp only [h0, ↓reduceIte] at hkval
      rw [hkval, hnegInt, hmagEq, hw3ne]; simp
  refine ⟨hkeq, ?_⟩
  have hbound : -0x10000000000000 ≤ kval.toInt ∧ kval.toInt < 0x10000000000000 := by
    by_cases h0 : sgn = 0#64 <;> simp only [h0, ↓reduceIte] at hkval <;> rw [hkval]
    · rw [hmagInt]; omega
    · rw [hnegInt]; omega
  rw [BitVec.toInt_add, show (1#64).toInt = 1 from rfl, hkeq]
  exact Int.bmod_eq_of_le_mul_two (by omega) (by omega)

private theorem bb_route_ok {opc flags : UInt16}
    (ho : opc.toNat = 0x0087) (hf : flags.toNat = 0) :
    routeAuxSubKind opc flags = some .liaBb := by
  have ho' : opc = 0x0087 := u16_eq_of_toNat (by simpa using ho)
  have hf' : flags = 0 := u16_eq_of_toNat (by simpa using hf)
  subst ho' hf'; rfl

private theorem bb_subLiaBbArgs_ok {step : DecodedStep} {a0 a1 a2 : UInt32}
    (hf : step.hdr.flags.toNat = 0) (hsz : step.args.size = 3)
    (h0 : step.args[0]? = some a0) (h1 : step.args[1]? = some a1)
    (h2 : step.args[2]? = some a2) :
    step.subLiaBbArgs? = some ⟨a0.toNat, a1.toNat, a2.toNat⟩ := by
  unfold DecodedStep.subLiaBbArgs?
  have hf0 : step.hdr.flags = 0 := u16_eq_of_toNat (by simpa using hf)
  simp only [hsz, ↓reduceDIte, hf0, beq_self_eq_true, ↓reduceIte]
  rw [Array.getElem?_eq_getElem (by omega), Option.some.injEq] at h0 h1 h2
  rw [h0, h1, h2]

/-! ## 2. Workspace Carving & Call Wrapper for `sc_check_sub_lia_bb` -/

private theorem bb_subwork_carve {st : SundanceStateView} {probBytes certBytes : List UInt8}
    {factTerms scopeWs litMapWs : List (BitVec 32)} {R : Mem 64 → Prop} {mem : Mem 64}
    (hge : 2048 ≤ st.subWorkLen.toNat) (hlt : st.subWorkLen.toNat < 2 ^ 32)
    (hm : (CheckMem st probBytes certBytes factTerms scopeWs litMapWs ⋆ R) mem) :
    let baseW := st.workPtr + st.subWorkOff
    ∃ (dfsIdx dfsSt pathWs : List (BitVec 64)) (F : Mem 64 → Prop),
      dfsIdx.length = 32 ∧ dfsSt.length = 32 ∧ pathWs.length = 96 ∧
      (SundanceStateAt st.workPtr st ⋆ bytes st.probPtr probBytes ⋆ bytes st.certPtr certBytes ⋆
        array (t := i32) (st.workPtr + st.factOff) factTerms ⋆
        array (t := i64) baseW dfsIdx ⋆ array (t := i64) (baseW + 256#64) dfsSt ⋆
        array (t := i64) (baseW + 512#64) pathWs ⋆
        region (baseW + 1280#64) (st.subWorkLen.toNat - 1280) ⋆ F) mem ∧
      ∀ (di' ds' pw' : List (BitVec 64)) (m' : Mem 64),
        di'.length = 32 → ds'.length = 32 → pw'.length = 96 →
        (SundanceStateAt st.workPtr st ⋆ bytes st.probPtr probBytes ⋆ bytes st.certPtr certBytes ⋆
          array (t := i32) (st.workPtr + st.factOff) factTerms ⋆
          array (t := i64) baseW di' ⋆ array (t := i64) (baseW + 256#64) ds' ⋆
          array (t := i64) (baseW + 512#64) pw' ⋆
          region (baseW + 1280#64) (st.subWorkLen.toNat - 1280) ⋆ F) m' →
        (CheckMem st probBytes certBytes factTerms scopeWs litMapWs ⋆ R) m' := by
  intro baseW
  have h1 : (region baseW st.subWorkLen.toNat ⋆
      (SundanceStateAt st.workPtr st ⋆ bytes st.probPtr probBytes ⋆ bytes st.certPtr certBytes ⋆
        array (t := i32) (st.workPtr + st.factOff) factTerms ⋆
        array (t := i32) (st.workPtr + st.scopeOff) scopeWs ⋆
        array (t := i32) (st.workPtr + st.litMapOff) litMapWs ⋆ R)) mem := by
    unfold CheckMem at hm; framecalc using hm
  obtain ⟨di, hdiL, h2⟩ := region_carve_array64_frame (cnt := 32) (by omega) (by omega) h1
  have h2' : (region (baseW + 256#64) (st.subWorkLen.toNat - 256) ⋆
      (array (t := i64) baseW di ⋆ SundanceStateAt st.workPtr st ⋆ bytes st.probPtr probBytes ⋆
        bytes st.certPtr certBytes ⋆ array (t := i32) (st.workPtr + st.factOff) factTerms ⋆
        array (t := i32) (st.workPtr + st.scopeOff) scopeWs ⋆
        array (t := i32) (st.workPtr + st.litMapOff) litMapWs ⋆ R)) mem := by
    rw [array64_eq_array] at h2; framecalc using h2
  obtain ⟨ds, hdsL, h3⟩ := region_carve_array64_frame (cnt := 32) (by omega) (by omega) h2'
  have hp512 : baseW + 256#64 + BitVec.ofNat 64 (8 * 32) = baseW + 512#64 := by
    change baseW + BitVec.ofNat 64 256 + BitVec.ofNat 64 256 = baseW + BitVec.ofNat 64 512
    exact ptr_add_ofNat_assoc baseW 256 256
  rw [hp512, array64_eq_array] at h3
  have h3' : (region (baseW + 512#64) (st.subWorkLen.toNat - 512) ⋆
      (array (t := i64) baseW di ⋆ array (t := i64) (baseW + 256#64) ds ⋆
        SundanceStateAt st.workPtr st ⋆ bytes st.probPtr probBytes ⋆ bytes st.certPtr certBytes ⋆
        array (t := i32) (st.workPtr + st.factOff) factTerms ⋆
        array (t := i32) (st.workPtr + st.scopeOff) scopeWs ⋆
        array (t := i32) (st.workPtr + st.litMapOff) litMapWs ⋆ R)) mem := by
    have : st.subWorkLen.toNat - 256 - 8 * 32 = st.subWorkLen.toNat - 512 := by omega
    rw [this] at h3; framecalc using h3
  obtain ⟨pw, hpwL, h4⟩ := region_carve_array64_frame (cnt := 96) (by omega) (by omega) h3'
  have hp1280 : baseW + 512#64 + BitVec.ofNat 64 (8 * 96) = baseW + 1280#64 := by
    change baseW + BitVec.ofNat 64 512 + BitVec.ofNat 64 768 = baseW + BitVec.ofNat 64 1280
    exact ptr_add_ofNat_assoc baseW 512 768
  have hsub1280 : st.subWorkLen.toNat - 512 - 8 * 96 = st.subWorkLen.toNat - 1280 := by omega
  rw [hp1280, hsub1280, array64_eq_array] at h4
  refine ⟨di, ds, pw,
    array (t := i32) (st.workPtr + st.scopeOff) scopeWs ⋆
    array (t := i32) (st.workPtr + st.litMapOff) litMapWs ⋆ R,
    hdiL, hdsL, hpwL, by framecalc using h4, ?_⟩
  intro di' ds' pw' m' hdi' hds' hpw' hm'
  have ha : (array64 baseW di' ⋆ (array64 (baseW + 256#64) ds' ⋆ (array64 (baseW + 512#64) pw' ⋆
      (region (baseW + 1280#64) (st.subWorkLen.toNat - 1280) ⋆
        SundanceStateAt st.workPtr st ⋆ bytes st.probPtr probBytes ⋆ bytes st.certPtr certBytes ⋆
        array (t := i32) (st.workPtr + st.factOff) factTerms ⋆
        array (t := i32) (st.workPtr + st.scopeOff) scopeWs ⋆
        array (t := i32) (st.workPtr + st.litMapOff) litMapWs ⋆ R)))) m' := by
    simp only [array64_eq_array]; framecalc using hm'
  have hb := sep_mono (fun _ h => array64_to_region_len hdi' (by decide) h) ha
  change (region baseW 256 ⋆ _) m' at hb
  have hc : (array64 (baseW + 256#64) ds' ⋆ (region baseW 256 ⋆
      (array64 (baseW + 512#64) pw' ⋆ (region (baseW + 1280#64) (st.subWorkLen.toNat - 1280) ⋆
        SundanceStateAt st.workPtr st ⋆ bytes st.probPtr probBytes ⋆ bytes st.certPtr certBytes ⋆
        array (t := i32) (st.workPtr + st.factOff) factTerms ⋆
        array (t := i32) (st.workPtr + st.scopeOff) scopeWs ⋆
        array (t := i32) (st.workPtr + st.litMapOff) litMapWs ⋆ R)))) m' := by framecalc using hb
  have hd := sep_mono (fun _ h => array64_to_region_len hds' (by decide) h) hc
  change (region (baseW + 256#64) 256 ⋆ _) m' at hd
  have he : (array64 (baseW + 512#64) pw' ⋆ (region baseW 256 ⋆ region (baseW + 256#64) 256 ⋆
      region (baseW + 1280#64) (st.subWorkLen.toNat - 1280) ⋆
        SundanceStateAt st.workPtr st ⋆ bytes st.probPtr probBytes ⋆ bytes st.certPtr certBytes ⋆
        array (t := i32) (st.workPtr + st.factOff) factTerms ⋆
        array (t := i32) (st.workPtr + st.scopeOff) scopeWs ⋆
        array (t := i32) (st.workPtr + st.litMapOff) litMapWs ⋆ R)) m' := by framecalc using hd
  have hf := sep_mono (fun _ h => array64_to_region_len hpw' (by decide) h) he
  change (region (baseW + 512#64) 768 ⋆ _) m' at hf
  have hg : (((region baseW 256 ⋆ region (baseW + 256#64) 256) ⋆ region (baseW + 512#64) 768) ⋆
      region (baseW + 1280#64) (st.subWorkLen.toNat - 1280) ⋆
        SundanceStateAt st.workPtr st ⋆ bytes st.probPtr probBytes ⋆ bytes st.certPtr certBytes ⋆
        array (t := i32) (st.workPtr + st.factOff) factTerms ⋆
        array (t := i32) (st.workPtr + st.scopeOff) scopeWs ⋆
        array (t := i32) (st.workPtr + st.litMapOff) litMapWs ⋆ R) m' := by framecalc using hf
  rw [region_merge_of_sum rfl (show 256 + 256 = 512 from rfl) (by decide),
    region_merge_of_sum rfl (show 512 + 768 = 1280 from rfl) (by decide)] at hg
  have hh : ((region baseW 1280 ⋆ region (baseW + 1280#64) (st.subWorkLen.toNat - 1280)) ⋆
      (SundanceStateAt st.workPtr st ⋆ bytes st.probPtr probBytes ⋆ bytes st.certPtr certBytes ⋆
        array (t := i32) (st.workPtr + st.factOff) factTerms ⋆
        array (t := i32) (st.workPtr + st.scopeOff) scopeWs ⋆
        array (t := i32) (st.workPtr + st.litMapOff) litMapWs ⋆ R)) m' := by framecalc using hg
  rw [region_merge_of_sum rfl (by omega : 1280 + (st.subWorkLen.toNat - 1280) = st.subWorkLen.toNat)
    (by omega)] at hh
  unfold CheckMem; framecalc using hh

private theorem wp_check_bb_leaf_at {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    (hLeaf : Γ.Has "sc_check_bb_leaf" scCheckBbLeafSpec)
    {st : SundanceStateView} {prob : SundanceProb} {cert : SundanceCert}
    {probBytes certBytes : List UInt8} {factTerms : List (BitVec 32)}
    {pathWs : List (BitVec 64)} {stepIdx idx nodeOff leafWLen : Nat}
    {step : DecodedStep} {nodes : Array BbTreeNode} {nd : BbTreeNode}
    {soff nodePtr pathPtr depth leafWork : BitVec 64} {R : Mem 64 → Prop}
    {k : Tup Val [i64] → Expr Val Cont [i64]}
    (hprob : decodeProbBytes? probBytes = some prob) (hwf : ProbDagWf prob)
    (htyp : ProbTyped prob) (hcert : decodeCertBytes? certBytes = some cert)
    (hcdag : CertDagWf prob cert) (hnpn : st.nProbNodes.toNat = prob.nodes.size)
    (hcs : st.curStep.toNat = stepIdx) (hstep : cert.steps[stepIdx]? = some step)
    (hconcl : step.hdr.concl.toNat < prob.nodes.size) (hft : factTerms.length = cert.steps.size)
    (hsoff : soff.toNat = cert.hdr.layout.stepOff +
      4 * stepWordOff certBytes cert.hdr.layout.stepOff stepIdx)
    (hnd : nodes[idx]? = some nd) (htag : nd.tag = .leafLfk)
    (hnodePtr : nodePtr = st.certPtr + BitVec.ofNat 64 nodeOff)
    (hnodeEnd : nodeOff + 24 ≤ certBytes.length)
    (hw1 : (rd32Bs certBytes (nodeOff + 4)).toNat = nd.w1.toNat)
    (hw2 : (rd32Bs certBytes (nodeOff + 8)).toNat = nd.w2.toNat)
    (hw3 : (rd32Bs certBytes (nodeOff + 12)).toNat = nd.w3.toNat)
    (hw4 : (rd32Bs certBytes (nodeOff + 16)).toNat = nd.w4.toNat)
    (hdepLe : depth.toNat ≤ 32) (h3dLe : 3 * depth.toNat ≤ pathWs.length)
    (hpwLe : pathWs.length ≤ 96)
    (hlwAdd : leafWork + BitVec.ofNat 64 leafWLen = st.workPtr + st.subWorkOff + st.subWorkLen)
    (hlwLe : leafWLen ≤ st.subWorkLen.toNat) (hsw32 : st.subWorkLen.toNat < 2 ^ 32)
    (hm : (SundanceStateAt st.workPtr st ⋆ bytes st.probPtr probBytes ⋆
      bytes st.certPtr certBytes ⋆ array (t := i32) (st.workPtr + st.factOff) factTerms ⋆
      array (t := i64) pathPtr pathWs ⋆ region leafWork leafWLen ⋆ R) m)
    (hk : ∀ rc m', (rc = 0#64 ∨ rc = 1#64) →
      (SundanceStateAt st.workPtr st ⋆ bytes st.probPtr probBytes ⋆
        bytes st.certPtr certBytes ⋆ array (t := i32) (st.workPtr + st.factOff) factTerms ⋆
        array (t := i64) pathPtr pathWs ⋆ region leafWork leafWLen ⋆ R) m' →
      (rc = 1#64 →
        ∀ (M : Model (probToSig prob)), evalProb prob M →
          (∀ k < stepIdx, let raw := factTerms.getD k 0xFFFFFFFF#32
            raw ≠ 0xFFFFFFFF#32 → raw.toNat < prob.nodes.size →
            evalBoolNode (probToDag prob) M (defaultVarEnv M) (UInt32.ofBitVec raw)) →
          ¬ evalBoolNode (probToDag prob) M (defaultVarEnv M) step.hdr.concl →
          BbTreeValid (probToDag prob) M (defaultVarEnv M) nodes idx
            (bbAssumps prob M pathWs depth.toNat)) →
      wp Γ Q X (k (rc, ())) m') :
    wp Γ Q X (.call (as := [i64, i64, i64, i64, i64, i64]) (bs := [i64]) "sc_check_bb_leaf"
      (Arg.var st.workPtr, Arg.var soff, Arg.var nodePtr, Arg.var pathPtr,
       Arg.var depth, Arg.var leafWork, ()) k) m := by
  simp only [wp]
  exact ⟨fun r m' => wp Γ Q X (k r) m', X,
    hLeaf (st.workPtr, soff, nodePtr, pathPtr, depth, leafWork, ()) m _ X
      ⟨st, prob, cert, probBytes, certBytes, factTerms, pathWs, stepIdx, step, nodes, idx, nd,
       leafWLen, R, rfl, hprob, hwf, htyp, hcert, hcdag, hnpn, hcs, hstep, hconcl, hft, hsoff,
       hnd, htag, ⟨nodeOff, hnodePtr, hnodeEnd, hw1, hw2, hw3, hw4⟩, hdepLe, h3dLe, hpwLe,
       hlwAdd, hlwLe, hsw32, hm, hk⟩,
    fun _ _ h => h, fun _ _ _ _ h => h⟩

private theorem rd32Bs_sliceBytes_eq {bs : List UInt8} {off len k : Nat} (hk : k + 4 ≤ len) :
    rd32Bs (sliceBytes bs off len) k = rd32Bs bs (off + k) := by
  unfold rd32Bs sliceBytes
  have h1 : ∀ r < 4, ((bs.drop off).take len).getD (k + r) 0 = bs.getD (off + k + r) 0 := by
    intro r hr
    simp only [List.getD_eq_getElem?_getD,
      List.getElem?_take_of_lt (by omega : k + r < len), List.getElem?_drop]
    exact congrArg (fun idx => bs[idx]?.getD 0) (by omega)
  have h0 := h1 0 (by decide); simp only [Nat.add_zero] at h0
  rw [h0, h1 1 (by decide), h1 2 (by decide), h1 3 (by decide)]

private theorem bb_dfs_init_stores {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    {baseW rootIdx : BitVec 64} {di ds : List (BitVec 64)} {R : Mem 64 → Prop}
    {k : Expr Val Cont [i64]}
    (hdi : di.length = 32) (hds : ds.length = 32)
    (hm : (array (t := i64) baseW di ⋆ array (t := i64) (baseW + 256#64) ds ⋆ R) m)
    (hk : ∀ m', (array (t := i64) baseW (di.set 0 rootIdx) ⋆
      array (t := i64) (baseW + 256#64) (ds.set 0 0#64) ⋆ R) m' → wp Γ Q X k m') :
    wp Γ Q X (.let_ (Op.mk (.sext 32 64) (Arg.imm 0, ())) fun p0 =>
      .let_ (Op.mk (.mul i64) (Arg.var p0.fst, Arg.imm 8, ())) fun p1 =>
      .let_ (Op.mk (.add i64) (Arg.var baseW, Arg.var p1.fst, ())) fun p2 =>
      .store (t := i64) (Arg.var rootIdx) (Arg.var p2.fst)
      (.let_ (Op.mk (.sext 32 64) (Arg.imm 0, ())) fun q0 =>
      .let_ (Op.mk (.mul i64) (Arg.var q0.fst, Arg.imm 8, ())) fun q1 =>
      .let_ (Op.mk (.add i64) (Arg.var (baseW + 256#64), Arg.var q1.fst, ())) fun q2 =>
      .store (t := i64) (Arg.imm 0) (Arg.var q2.fst) k)) m := by
  sym => fsteps_nogrp; tactic => apply hk; framecalc

private def BbDfsLoopMem (st : SundanceStateView) (probBytes certBytes : List UInt8)
    (factTerms : List (BitVec 32)) (baseW : BitVec 64) (F : Mem 64 → Prop)
    (di ds pw : List (BitVec 64)) (ml : Mem 64) : Prop :=
  di.length = 32 ∧ ds.length = 32 ∧ pw.length = 96 ∧
  (SundanceStateAt st.workPtr st ⋆ bytes st.probPtr probBytes ⋆ bytes st.certPtr certBytes ⋆
    array (t := i32) (st.workPtr + st.factOff) factTerms ⋆
    array (t := i64) baseW di ⋆ array (t := i64) (baseW + 256#64) ds ⋆
    array (t := i64) (baseW + 512#64) pw ⋆
    region (baseW + 1280#64) (st.subWorkLen.toNat - 1280) ⋆ F) ml

private theorem bb_dfs_loop_end {prob : SundanceProb} {cert : SundanceCert}
    {factTerms : List (BitVec 32)} {stepIdx : Nat} {step : DecodedStep}
    {args : SubLiaBbArgs} {nodes : Array BbTreeNode}
    (hwf : ProbDagWf prob) (htyp : ProbTyped prob)
    (hstep : cert.steps[stepIdx]? = some step) (hconclLt : step.hdr.concl.toNat < prob.nodes.size)
    (hroute : routeAuxSubKind step.hdr.opc step.hdr.flags = some .liaBb)
    (hargs : step.subLiaBbArgs? = some args)
    (hdec : decodeBbTree? cert.aux args.treeOff args.nNodes = some nodes)
    (hroot : ∀ (M : Model (probToSig prob)), evalProb prob M →
      (∀ k < stepIdx, let raw := factTerms.getD k 0xFFFFFFFF#32
        raw ≠ 0xFFFFFFFF#32 → raw.toNat < prob.nodes.size →
        evalBoolNode (probToDag prob) M (defaultVarEnv M) (UInt32.ofBitVec raw)) →
      ¬ evalBoolNode (probToDag prob) M (defaultVarEnv M) step.hdr.concl →
      BbTreeValid (probToDag prob) M (defaultVarEnv M) nodes args.rootIdx []) :
    (∃ (step : DecodedStep) (args : SubLiaBbArgs) (nodes : Array BbTreeNode),
      cert.steps[stepIdx]? = some step ∧
      routeAuxSubKind step.hdr.opc step.hdr.flags = some .liaBb ∧
      step.subLiaBbArgs? = some args ∧
      decodeBbTree? cert.aux args.treeOff args.nNodes = some nodes) ∧
    StepConclSound prob cert factTerms stepIdx := by
  refine ⟨⟨step, args, nodes, hstep, hroute, hargs, hdec⟩,
    stepConclSound_of_probDag hwf htyp hstep hconclLt fun M hM hF =>
      Classical.byContradiction fun hnc =>
        liaBbTree_sound (probToDag prob) M (defaultVarEnv M) nodes args.rootIdx []
          (hroot M hM hF hnc) (fun _ h => nomatch h)⟩

private def BbDfsStructInv (nodes : Array BbTreeNode) (di ds : List (BitVec 64))
    (sp depth : Nat) : Prop :=
  sp ≤ 32 ∧ depth ≤ 32 ∧
  (∀ j < sp, (di.getD j 0#64).toNat < nodes.size ∧ (ds.getD j 0#64).toNat ≤ 2) ∧
  (∀ j, j + 1 < sp →
    ∃ nd, nodes[(di.getD j 0#64).toNat]? = some nd ∧ nd.tag = .splitInt ∧
      ((ds.getD j 0#64).toNat = 1 ∨ (ds.getD j 0#64).toNat = 2)) ∧
  (0 < sp →
    ((ds.getD (sp - 1) 0#64).toNat = 0 ∧ depth = sp - 1) ∨
    (((ds.getD (sp - 1) 0#64).toNat = 1 ∨ (ds.getD (sp - 1) 0#64).toNat = 2) ∧ depth = sp ∧
      ∃ nd, nodes[(di.getD (sp - 1) 0#64).toNat]? = some nd ∧ nd.tag = .splitInt))

private theorem bbDfsStructInv_init {nodes : Array BbTreeNode} {di ds : List (BitVec 64)}
    {rootIdx : Nat} (hroot : rootIdx < nodes.size)
    (h0i : (di.getD 0 0#64).toNat = rootIdx) (h0s : (ds.getD 0 0#64).toNat = 0) :
    BbDfsStructInv nodes di ds 1 0 := by
  refine ⟨by omega, by omega, ?_, fun _ h => by omega, fun _ => Or.inl ⟨h0s, rfl⟩⟩
  intro j hj
  have hj0 : j = 0 := by omega
  subst hj0
  rw [h0i, h0s]; exact ⟨hroot, by decide⟩

private theorem bbDfsStructInv_pop {nodes : Array BbTreeNode} {di ds : List (BitVec 64)}
    {sp depth : Nat} (h : BbDfsStructInv nodes di ds sp depth) (hsp : 0 < sp) :
    BbDfsStructInv nodes di ds (sp - 1) (sp - 1) := by
  obtain ⟨hspLe, _, hb, hc, _⟩ := h
  refine ⟨by omega, by omega, fun j hj => hb j (by omega), fun j hj => hc j (by omega), ?_⟩
  intro hpos'
  obtain ⟨nd, hnd, htag, h12⟩ := hc (sp - 2) (by omega)
  right; rw [show sp - 1 - 1 = sp - 2 by omega]
  exact ⟨h12, rfl, nd, hnd, htag⟩

private theorem bbDfsStructInv_push {nodes : Array BbTreeNode} {di ds : List (BitVec 64)}
    {sp depth childIdx : Nat} {newPh : BitVec 64} {nd : BbTreeNode}
    (h : BbDfsStructInv nodes di ds sp depth) (hsp : 0 < sp) (hspLt : sp < 32)
    (hdiL : di.length = 32) (hdsL : ds.length = 32)
    (hch : childIdx < nodes.size) (hch64 : childIdx < 2 ^ 64)
    (hph : newPh.toNat = 1 ∨ newPh.toNat = 2)
    (hnd : nodes[(di.getD (sp - 1) 0#64).toNat]? = some nd) (htag : nd.tag = .splitInt) :
    BbDfsStructInv nodes (di.set sp (BitVec.ofNat 64 childIdx))
      ((ds.set (sp - 1) newPh).set sp 0#64) (sp + 1) sp := by
  obtain ⟨_, _, hb, hc, _⟩ := h
  have hchN : (BitVec.ofNat 64 childIdx).toNat = childIdx := by
    rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt hch64
  refine ⟨by omega, by omega, ?_, ?_, fun _ => Or.inl ⟨?_, by omega⟩⟩
  · intro j hj
    by_cases hje : j = sp
    · subst hje
      rw [list_getD_set_eq _ _ _ _ (by omega), list_getD_set_eq _ _ _ _ (by simp [hdsL]; omega),
        hchN]
      exact ⟨hch, by decide⟩
    · rw [list_getD_set_ne _ _ _ _ _ hje, list_getD_set_ne _ _ _ _ _ hje]
      by_cases hjt : j = sp - 1
      · subst hjt; rw [list_getD_set_eq _ _ _ _ (by omega)]
        exact ⟨(hb (sp - 1) (by omega)).1, by omega⟩
      · rw [list_getD_set_ne _ _ _ _ _ hjt]; exact hb j (by omega)
  · intro j hj
    by_cases hje : j = sp - 1
    · subst hje
      rw [list_getD_set_ne _ _ _ _ _ (by omega), list_getD_set_ne _ _ _ _ _ (by omega),
        list_getD_set_eq _ _ _ _ (by omega)]
      exact ⟨nd, hnd, htag, hph⟩
    · rw [list_getD_set_ne _ _ _ _ _ (by omega), list_getD_set_ne _ _ _ _ _ (by omega),
        list_getD_set_ne _ _ _ _ _ (by omega)]
      exact hc j (by omega)
  · rw [show sp + 1 - 1 = sp by omega, list_getD_set_eq _ _ _ _ (by simp [hdsL]; omega)]; rfl

private theorem wp_let_cmp_ugt_imm_split {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    {a b : BitVec 64} {eT eF : Expr Val Cont [i64]}
    (hT : b.toNat < a.toNat → wp Γ Q X eT m) (hF : a.toNat ≤ b.toNat → wp Γ Q X eF m) :
    wp Γ Q X (.let_ (Op.mk (.cmp .ugt i64 .bool (by decide)) (Arg.var a, Arg.imm b, ()))
      fun ⟨c, ⟨⟩⟩ => .jnz (Arg.var c) eT eF) m := by
  sym =>
    fsteps_nogrp
    · tactic => exact hT (by bv_omega)
    · tactic => exact hF (by bv_omega)

private theorem wp_let_sub_imm {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    {a b : BitVec 64} {k : Tup Val [i64] → Expr Val Cont [i64]}
    (hk : wp Γ Q X (k (a - b, ())) m) :
    wp Γ Q X (.let_ (Op.mk (.sub i64) (Arg.var a, Arg.imm b, ())) k) m := by
  sym => fsteps_nogrp; tactic => exact hk

private theorem wp_let_kval_ternary {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    {sgn mag : BitVec 64} {k : Tup Val [i64] → Expr Val Cont [i64]}
    (hk : wp Γ Q X (k (if sgn = 0#64 then mag else -mag, ())) m) :
    wp Γ Q X (.group (sig := [[i64]]) (fun _ => .cons (fun x => k x) .nil) fun J =>
      .let_ (Op.mk (.cmp .eq i64 .bool (by decide)) (Arg.var sgn, Arg.imm 0, ())) fun r =>
      .jnz (Arg.var r.fst) (.jump J.fst (Arg.var mag, ()))
        (.let_ (Op.mk (.neg i64) (Arg.var mag, ())) fun nm =>
          .jump J.fst (Arg.var nm.fst, ()))) m := by
  refine wp_join_grp_mem (fun x => x = (if sgn = 0#64 then mag else -mag, PUnit.unit)) ?_ ?_
  · rintro ⟨kv, ⟨⟩⟩ heq; cases heq; exact hk
  · rintro J hJ
    sym =>
      fsteps_nogrp
      · tactic => have h0 : sgn = 0#64 := (by assumption); simp [h0]
      · tactic => have hne : sgn ≠ 0#64 := (by assumption); simp [hne]

private theorem wp_let_add_imm_bb {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    {a b : BitVec 64} {k : Tup Val [i64] → Expr Val Cont [i64]}
    (hk : wp Γ Q X (k (a + b, ())) m) :
    wp Γ Q X (.let_ (Op.mk (.add i64) (Arg.var a, Arg.imm b, ())) k) m := by
  sym => fsteps_nogrp; tactic => exact hk

private theorem wp_join_grp2 {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    {P : BitVec 64 → BitVec 64 → Mem 64 → Prop}
    {body : Tup Val [i64, i64] → Expr Val Cont [i64]}
    {e : Tup Cont [[i64, i64]] → Expr Val Cont [i64]}
    (hbody : ∀ a b m', P a b m' → wp Γ Q X (body (a, b, ())) m')
    (he : ∀ Js : Tup Cont [[i64, i64]],
      (∀ a b m', P a b m' → Js.fst (a, b, ()) m') → wp Γ Q X (e Js) m) :
    wp Γ Q X (.group (sig := [[i64, i64]]) (fun _ => .cons body .nil) e) m := by
  simp only [wp]
  rintro ⟨J, ⟨⟩⟩ hCl
  exact he (J, ()) fun a b m' hp => hCl.1 (a, b, ()) m' (hbody a b m' hp)

private theorem wp_join_grp2_fwd {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    {Jout : Cont [i64, i64]}
    {e : Tup Cont [[i64, i64]] → Expr Val Cont [i64]}
    (he : ∀ Js : Tup Cont [[i64, i64]],
      (∀ a b m', Jout (a, b, ()) m' → Js.fst (a, b, ()) m') → wp Γ Q X (e Js) m) :
    wp Γ Q X (.group (sig := [[i64, i64]])
      (fun _ => .cons (fun p => .jump Jout (Arg.var p.fst, Arg.var p.snd.fst, ())) .nil) e) m :=
  wp_join_grp2 (P := fun a b m' => Jout (a, b, ()) m') (fun _ _ _ h => h) he

private theorem wp_bb_load_sub1_i64 {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    {arrPtr spBv : BitVec 64} {xs : List (BitVec 64)} {R : Mem 64 → Prop}
    {k : BitVec 64 → Expr Val Cont [i64]}
    (hspPos : 0 < spBv.toNat) (hspLe : spBv.toNat ≤ xs.length) (hlen : xs.length ≤ 32)
    (hm : (array (t := i64) arrPtr xs ⋆ R) m)
    (hk : wp Γ Q X (k (xs.getD (spBv.toNat - 1) 0#64)) m) :
    wp Γ Q X (.let_ (Op.mk (.sub i64) (Arg.var spBv, Arg.imm 1, ())) fun s1 =>
      .let_ (Op.mk (.mul i64) (Arg.var s1.fst, Arg.imm 8, ())) fun o1 =>
      .let_ (Op.mk (.add i64) (Arg.var arrPtr, Arg.var o1.fst, ())) fun p1 =>
      .load i64 (Arg.var p1.fst) k) m := by
  sym =>
    fsteps_nogrp
    tactic =>
      have heq : ((spBv - 1#64) * 8#64).toNat / 8 = spBv.toNat - 1 := by
        simp only [BitVec.toNat_mul, BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
      have hget : xs[((spBv - 1#64) * 8#64).toNat / 8]'(by omega) =
          xs.getD (spBv.toNat - 1) 0#64 := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some]
        have hcongr : ∀ a b (ha : a < xs.length) (hb : b < xs.length),
            a = b → xs[a]'ha = xs[b]'hb := by rintro a _ _ _ rfl; rfl
        exact hcongr _ _ _ _ heq
      simpa only [hget] using hk

private theorem wp_bb_phase0_stores {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    {baseW spBv depBv varTid kval lidx : BitVec 64}
    {di ds pw : List (BitVec 64)} {R : Mem 64 → Prop} {Js : Cont [i64, i64]}
    (h0 : Q (0#64, ()) m)
    (hspPos : 0 < spBv.toNat) (hdi : di.length = 32) (hds : ds.length = 32) (hpw : pw.length = 96)
    (hm : (array (t := i64) baseW di ⋆ array (t := i64) (baseW + 256#64) ds ⋆
      array (t := i64) (baseW + 512#64) pw ⋆ R) m)
    (hJ : spBv.toNat < 32 → depBv.toNat < 32 → ∀ m',
      (array (t := i64) baseW (di.set spBv.toNat lidx) ⋆
        array (t := i64) (baseW + 256#64) ((ds.set (spBv.toNat - 1) 1#64).set spBv.toNat 0#64) ⋆
        array (t := i64) (baseW + 512#64)
          (((pw.set (3 * depBv.toNat) varTid).set (3 * depBv.toNat + 1) kval).set
            (3 * depBv.toNat + 2) 0#64) ⋆ R) m' →
      Js (spBv + 1#64, depBv + 1#64, ()) m') :
    wp Γ Q X (.let_ (Op.mk (.cmp .uge i64 .bool (by decide))
      (Arg.var spBv, Arg.imm 32, ())) fun r =>
      .jnz (Arg.var r.fst) (.ret (Arg.imm 0, ()))
      (.let_ (Op.mk (.cmp .uge i64 .bool (by decide)) (Arg.var depBv, Arg.imm 32, ())) fun r2 =>
      .jnz (Arg.var r2.fst) (.ret (Arg.imm 0, ()))
      (.let_ (Op.mk (.sub i64) (Arg.var spBv, Arg.imm 1, ())) fun s1 =>
      .let_ (Op.mk (.mul i64) (Arg.var s1.fst, Arg.imm 8, ())) fun o1 =>
      .let_ (Op.mk (.add i64) (Arg.var (baseW + 256#64), Arg.var o1.fst, ())) fun p1 =>
      .store (t := i64) (Arg.imm 1) (Arg.var p1.fst)
      (.let_ (Op.mk (.mul i64) (Arg.var depBv, Arg.imm 3, ())) fun d0 =>
      .let_ (Op.mk (.mul i64) (Arg.var d0.fst, Arg.imm 8, ())) fun o2 =>
      .let_ (Op.mk (.add i64) (Arg.var (baseW + 512#64), Arg.var o2.fst, ())) fun p2 =>
      .store (t := i64) (Arg.var varTid) (Arg.var p2.fst)
      (.let_ (Op.mk (.mul i64) (Arg.var depBv, Arg.imm 3, ())) fun d1 =>
      .let_ (Op.mk (.add i64) (Arg.var d1.fst, Arg.imm 1, ())) fun d1a =>
      .let_ (Op.mk (.mul i64) (Arg.var d1a.fst, Arg.imm 8, ())) fun o3 =>
      .let_ (Op.mk (.add i64) (Arg.var (baseW + 512#64), Arg.var o3.fst, ())) fun p3 =>
      .store (t := i64) (Arg.var kval) (Arg.var p3.fst)
      (.let_ (Op.mk (.mul i64) (Arg.var depBv, Arg.imm 3, ())) fun d2 =>
      .let_ (Op.mk (.add i64) (Arg.var d2.fst, Arg.imm 2, ())) fun d2a =>
      .let_ (Op.mk (.mul i64) (Arg.var d2a.fst, Arg.imm 8, ())) fun o4 =>
      .let_ (Op.mk (.add i64) (Arg.var (baseW + 512#64), Arg.var o4.fst, ())) fun p4 =>
      .store (t := i64) (Arg.imm 0) (Arg.var p4.fst)
      (.let_ (Op.mk (.add i64) (Arg.var depBv, Arg.imm 1, ())) fun dep1 =>
      .let_ (Op.mk (.mul i64) (Arg.var spBv, Arg.imm 8, ())) fun o5 =>
      .let_ (Op.mk (.add i64) (Arg.var baseW, Arg.var o5.fst, ())) fun p5 =>
      .store (t := i64) (Arg.var lidx) (Arg.var p5.fst)
      (.let_ (Op.mk (.mul i64) (Arg.var spBv, Arg.imm 8, ())) fun o6 =>
      .let_ (Op.mk (.add i64) (Arg.var (baseW + 256#64), Arg.var o6.fst, ())) fun p6 =>
      .store (t := i64) (Arg.imm 0) (Arg.var p6.fst)
      (.let_ (Op.mk (.add i64) (Arg.var spBv, Arg.imm 1, ())) fun sp1 =>
      .jump Js (Arg.var sp1.fst, Arg.var dep1.fst, ())))))))))) m := by
  sym =>
    fsteps_nogrp
    · tactic => bv_omega
    · tactic => bv_omega
    · tactic =>
        have hspLt : spBv.toNat < 32 := by bv_omega
        have hdepLt : depBv.toNat < 32 := by bv_omega
        have he1 : ((spBv - 1#64) * 8#64).toNat / 8 = spBv.toNat - 1 := by
          simp only [BitVec.toNat_mul, BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
        have he2 : (spBv * 8#64).toNat / 8 = spBv.toNat := by
          simp only [BitVec.toNat_mul, BitVec.toNat_ofNat]; omega
        have hd0 : (depBv * 3#64 * 8#64).toNat / 8 = 3 * depBv.toNat := by
          simp only [BitVec.toNat_mul, BitVec.toNat_ofNat]; omega
        have hd1 : ((depBv * 3#64 + 1#64) * 8#64).toNat / 8 = 3 * depBv.toNat + 1 := by
          simp only [BitVec.toNat_mul, BitVec.toNat_add, BitVec.toNat_ofNat]; omega
        have hd2 : ((depBv * 3#64 + 2#64) * 8#64).toNat / 8 = 3 * depBv.toNat + 2 := by
          simp only [BitVec.toNat_mul, BitVec.toNat_add, BitVec.toNat_ofNat]; omega
        simp only [he1, he2, hd0, hd1, hd2] at *
        framecalc

private theorem wp_bb_phase1_stores {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    {baseW spBv depBv varTid kval ridx : BitVec 64}
    {di ds pw : List (BitVec 64)} {R : Mem 64 → Prop} {Js : Cont [i64, i64]}
    (h0 : Q (0#64, ()) m)
    (hspPos : 0 < spBv.toNat) (hdepLe : depBv.toNat ≤ 32)
    (hdi : di.length = 32) (hds : ds.length = 32) (hpw : pw.length = 96)
    (hm : (array (t := i64) baseW di ⋆ array (t := i64) (baseW + 256#64) ds ⋆
      array (t := i64) (baseW + 512#64) pw ⋆ R) m)
    (hJ : spBv.toNat < 32 → 0 < depBv.toNat → ∀ m',
      (array (t := i64) baseW (di.set spBv.toNat ridx) ⋆
        array (t := i64) (baseW + 256#64) ((ds.set (spBv.toNat - 1) 2#64).set spBv.toNat 0#64) ⋆
        array (t := i64) (baseW + 512#64)
          (((pw.set (3 * (depBv.toNat - 1)) varTid).set
              (3 * (depBv.toNat - 1) + 1) (kval + 1#64)).set
            (3 * (depBv.toNat - 1) + 2) 1#64) ⋆ R) m' →
      Js (spBv + 1#64, depBv, ()) m') :
    wp Γ Q X (.let_ (Op.mk (.cmp .uge i64 .bool (by decide))
      (Arg.var spBv, Arg.imm 32, ())) fun r =>
      .jnz (Arg.var r.fst) (.ret (Arg.imm 0, ()))
      (.let_ (Op.mk (.cmp .eq i64 .bool (by decide)) (Arg.var depBv, Arg.imm 0, ())) fun r2 =>
      .jnz (Arg.var r2.fst) (.ret (Arg.imm 0, ()))
      (.let_ (Op.mk (.sub i64) (Arg.var spBv, Arg.imm 1, ())) fun s1 =>
      .let_ (Op.mk (.mul i64) (Arg.var s1.fst, Arg.imm 8, ())) fun o1 =>
      .let_ (Op.mk (.add i64) (Arg.var (baseW + 256#64), Arg.var o1.fst, ())) fun p1 =>
      .store (t := i64) (Arg.imm 2) (Arg.var p1.fst)
      (.let_ (Op.mk (.sub i64) (Arg.var depBv, Arg.imm 1, ())) fun dm0 =>
      .let_ (Op.mk (.mul i64) (Arg.var dm0.fst, Arg.imm 3, ())) fun d0 =>
      .let_ (Op.mk (.mul i64) (Arg.var d0.fst, Arg.imm 8, ())) fun o2 =>
      .let_ (Op.mk (.add i64) (Arg.var (baseW + 512#64), Arg.var o2.fst, ())) fun p2 =>
      .store (t := i64) (Arg.var varTid) (Arg.var p2.fst)
      (.let_ (Op.mk (.sub i64) (Arg.var depBv, Arg.imm 1, ())) fun dm1 =>
      .let_ (Op.mk (.mul i64) (Arg.var dm1.fst, Arg.imm 3, ())) fun d1 =>
      .let_ (Op.mk (.add i64) (Arg.var d1.fst, Arg.imm 1, ())) fun d1a =>
      .let_ (Op.mk (.mul i64) (Arg.var d1a.fst, Arg.imm 8, ())) fun o3 =>
      .let_ (Op.mk (.add i64) (Arg.var (baseW + 512#64), Arg.var o3.fst, ())) fun p3 =>
      .let_ (Op.mk (.add i64) (Arg.var kval, Arg.imm 1, ())) fun kv1 =>
      .store (t := i64) (Arg.var kv1.fst) (Arg.var p3.fst)
      (.let_ (Op.mk (.sub i64) (Arg.var depBv, Arg.imm 1, ())) fun dm2 =>
      .let_ (Op.mk (.mul i64) (Arg.var dm2.fst, Arg.imm 3, ())) fun d2 =>
      .let_ (Op.mk (.add i64) (Arg.var d2.fst, Arg.imm 2, ())) fun d2a =>
      .let_ (Op.mk (.mul i64) (Arg.var d2a.fst, Arg.imm 8, ())) fun o4 =>
      .let_ (Op.mk (.add i64) (Arg.var (baseW + 512#64), Arg.var o4.fst, ())) fun p4 =>
      .store (t := i64) (Arg.imm 1) (Arg.var p4.fst)
      (.let_ (Op.mk (.mul i64) (Arg.var spBv, Arg.imm 8, ())) fun o5 =>
      .let_ (Op.mk (.add i64) (Arg.var baseW, Arg.var o5.fst, ())) fun p5 =>
      .store (t := i64) (Arg.var ridx) (Arg.var p5.fst)
      (.let_ (Op.mk (.mul i64) (Arg.var spBv, Arg.imm 8, ())) fun o6 =>
      .let_ (Op.mk (.add i64) (Arg.var (baseW + 256#64), Arg.var o6.fst, ())) fun p6 =>
      .store (t := i64) (Arg.imm 0) (Arg.var p6.fst)
      (.let_ (Op.mk (.add i64) (Arg.var spBv, Arg.imm 1, ())) fun sp1 =>
      .jump Js (Arg.var sp1.fst, Arg.var depBv, ())))))))))) m := by
  sym =>
    fsteps_nogrp
    · tactic => bv_omega
    · tactic => bv_omega
    · tactic =>
        have hspLt : spBv.toNat < 32 := by bv_omega
        have hdepPos : 0 < depBv.toNat := by bv_omega
        have he1 : ((spBv - 1#64) * 8#64).toNat / 8 = spBv.toNat - 1 := by
          simp only [BitVec.toNat_mul, BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
        have he2 : (spBv * 8#64).toNat / 8 = spBv.toNat := by
          simp only [BitVec.toNat_mul, BitVec.toNat_ofNat]; omega
        have hd0 : ((depBv - 1#64) * 3#64 * 8#64).toNat / 8 = 3 * (depBv.toNat - 1) := by
          simp only [BitVec.toNat_mul, BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
        have hd1 : (((depBv - 1#64) * 3#64 + 1#64) * 8#64).toNat / 8 =
            3 * (depBv.toNat - 1) + 1 := by
          simp only [BitVec.toNat_mul, BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat]
          omega
        have hd2 : (((depBv - 1#64) * 3#64 + 2#64) * 8#64).toNat / 8 =
            3 * (depBv.toNat - 1) + 2 := by
          simp only [BitVec.toNat_mul, BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat]
          omega
        simp only [he1, he2, hd0, hd1, hd2] at *
        framecalc

private theorem wp_bb_phase2_step {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    {spBv depBv : BitVec 64} {Js : Cont [i64, i64]}
    (h0 : Q (0#64, ()) m)
    (hJ : 0 < depBv.toNat → Js (spBv - 1#64, depBv - 1#64, ()) m) :
    wp Γ Q X (.let_ (Op.mk (.cmp .eq i64 .bool (by decide)) (Arg.var depBv, Arg.imm 0, ())) fun r =>
      .jnz (Arg.var r.fst) (.ret (Arg.imm 0, ()))
      (.let_ (Op.mk (.sub i64) (Arg.var depBv, Arg.imm 1, ())) fun dep1 =>
      .let_ (Op.mk (.sub i64) (Arg.var spBv, Arg.imm 1, ())) fun sp1 =>
      .jump Js (Arg.var sp1.fst, Arg.var dep1.fst, ()))) m := by
  sym => fsteps_nogrp; tactic => bv_omega

private theorem wp_bb_exit_ret {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    {spBv : BitVec 64} (h1 : spBv = 0#64 → Q (1#64, ()) m) (h0 : Q (0#64, ()) m) :
    wp Γ Q X (.group (sig := [[i64]])
      (fun _ => .cons (fun p => .ret (Arg.var p.1, ())) .nil) fun Jr =>
      .let_ (Op.mk (.cmp .eq i64 .bool (by decide)) (Arg.var spBv, Arg.imm 0, ())) fun c =>
      .jnz (Arg.var c.fst) (.jump Jr.fst (Arg.imm 1, ()))
        (.jump Jr.fst (Arg.imm 0, ()))) m := by
  refine wp_ret_val_grp fun Jr hJr => ?_
  sym =>
    fsteps_nogrp
    · tactic => exact h1 (by assumption)
    · tactic => exact h0

private theorem bb_leaf_inv_step {prob : SundanceProb} {nodes : Array BbTreeNode}
    {factTerms : List (BitVec 32)} {stepIdx rootIdx : Nat} {concl : TermId}
    {di ds pw : List (BitVec 64)} {spBv depBv : BitVec 64}
    (hwf : ProbDagWf prob) (htyp : ProbTyped prob)
    (hspPos : 0 < spBv.toNat) (hdepSp1 : depBv.toNat = spBv.toNat - 1)
    (hSt : BbDfsStructInv nodes di ds spBv.toNat depBv.toNat)
    (hInvAll : ∀ (M : Model (probToSig prob)), evalProb prob M →
      (∀ k < stepIdx, let raw := factTerms.getD k 0xFFFFFFFF#32
        raw ≠ 0xFFFFFFFF#32 → raw.toNat < prob.nodes.size →
        evalBoolNode (probToDag prob) M (defaultVarEnv M) (UInt32.ofBitVec raw)) →
      ¬ evalBoolNode (probToDag prob) M (defaultVarEnv M) concl →
      BbDfsInv prob nodes rootIdx M di ds pw spBv.toNat depBv.toNat)
    (hokL : ∀ (M : Model (probToSig prob)), evalProb prob M →
      (∀ k < stepIdx, let raw := factTerms.getD k 0xFFFFFFFF#32
        raw ≠ 0xFFFFFFFF#32 → raw.toNat < prob.nodes.size →
        evalBoolNode (probToDag prob) M (defaultVarEnv M) (UInt32.ofBitVec raw)) →
      ¬ evalBoolNode (probToDag prob) M (defaultVarEnv M) concl →
      BbTreeValid (probToDag prob) M (defaultVarEnv M) nodes
        (di.getD (spBv.toNat - 1) 0#64).toNat (bbAssumps prob M pw depBv.toNat)) :
    BbDfsStructInv nodes di ds (spBv - 1#64).toNat depBv.toNat ∧
    ∀ (M : Model (probToSig prob)), evalProb prob M →
      (∀ k < stepIdx, let raw := factTerms.getD k 0xFFFFFFFF#32
        raw ≠ 0xFFFFFFFF#32 → raw.toNat < prob.nodes.size →
        evalBoolNode (probToDag prob) M (defaultVarEnv M) (UInt32.ofBitVec raw)) →
      ¬ evalBoolNode (probToDag prob) M (defaultVarEnv M) concl →
      BbDfsInv prob nodes rootIdx M di ds pw (spBv - 1#64).toNat depBv.toNat := by
  have hspSub : (spBv - 1#64).toNat = spBv.toNat - 1 := by
    rw [bv64_sub_toNat_eq (by change 1 ≤ spBv.toNat; omega)]; rfl
  rw [hspSub, hdepSp1]
  refine ⟨bbDfsStructInv_pop hSt hspPos, fun M hM hF hnc => ?_⟩
  have hok := hokL M hM hF hnc; rw [hdepSp1] at hok
  exact bbDfsInv_pop hwf htyp M (hInvAll M hM hF hnc) hspPos hok

private theorem bb_phase0_inv_step {prob : SundanceProb} {nodes : Array BbTreeNode}
    {factTerms : List (BitVec 32)} {stepIdx rootIdx : Nat} {concl : TermId}
    {di ds pw : List (BitVec 64)} {spBv depBv varTidBv lidxBv kvalBv : BitVec 64}
    {nd : BbTreeNode} {vn : NodeRec} {sr : SortRec}
    (hspPos : 0 < spBv.toNat) (hspLt32 : spBv.toNat < 32) (hdepLt32 : depBv.toNat < 32)
    (hdiL : di.length = 32) (hdsL : ds.length = 32) (hpwL : pw.length = 96)
    (hph0 : ds.getD (spBv.toNat - 1) 0#64 = 0#64)
    (hndAt : nodes[(di.getD (spBv.toNat - 1) 0#64).toNat]? = some nd) (hsplit : nd.tag = .splitInt)
    (hl : nd.w4.toNat < (di.getD (spBv.toNat - 1) 0#64).toNat)
    (hr : nd.w5.toNat < (di.getD (spBv.toNat - 1) 0#64).toNat)
    (hlN : nd.w4.toNat < nodes.size)
    (hvtEq : varTidBv = BitVec.ofNat 64 nd.w1.toNat)
    (hlEq : lidxBv = BitVec.ofNat 64 nd.w4.toNat)
    (hvn : prob.nodes[nd.w1.toNat]? = some vn)
    (hsr : prob.sorts[vn.sortId.toNat]? = some sr) (hint : sr.kind = .int)
    (hkval0 : kvalBv.toInt = bbSplitBound prob.lits nd)
    (hSt : BbDfsStructInv nodes di ds spBv.toNat depBv.toNat)
    (hInvAll : ∀ (M : Model (probToSig prob)), evalProb prob M →
      (∀ k < stepIdx, let raw := factTerms.getD k 0xFFFFFFFF#32
        raw ≠ 0xFFFFFFFF#32 → raw.toNat < prob.nodes.size →
        evalBoolNode (probToDag prob) M (defaultVarEnv M) (UInt32.ofBitVec raw)) →
      ¬ evalBoolNode (probToDag prob) M (defaultVarEnv M) concl →
      BbDfsInv prob nodes rootIdx M di ds pw spBv.toNat depBv.toNat) :
    let di' := di.set spBv.toNat lidxBv
    let ds' := (ds.set (spBv.toNat - 1) 1#64).set spBv.toNat 0#64
    let pw' := ((pw.set (3 * depBv.toNat) varTidBv).set (3 * depBv.toNat + 1) kvalBv).set
      (3 * depBv.toNat + 2) 0#64
    BbDfsStructInv nodes di' ds' (spBv + 1#64).toNat (depBv + 1#64).toNat ∧
    ∀ (M : Model (probToSig prob)), evalProb prob M →
      (∀ k < stepIdx, let raw := factTerms.getD k 0xFFFFFFFF#32
        raw ≠ 0xFFFFFFFF#32 → raw.toNat < prob.nodes.size →
        evalBoolNode (probToDag prob) M (defaultVarEnv M) (UInt32.ofBitVec raw)) →
      ¬ evalBoolNode (probToDag prob) M (defaultVarEnv M) concl →
      BbDfsInv prob nodes rootIdx M di' ds' pw' (spBv + 1#64).toNat (depBv + 1#64).toNat := by
  have hsp1 : (spBv + 1#64).toNat = spBv.toNat + 1 := bv64_toNat_add_one (by omega)
  have hdep1 : (depBv + 1#64).toNat = depBv.toNat + 1 := bv64_toNat_add_one (by omega)
  have hdepSp1 : depBv.toNat = spBv.toNat - 1 := by
    rcases hSt.2.2.2.2 hspPos with ⟨_, h⟩ | ⟨h12, _, _⟩
    · exact h
    · rw [hph0] at h12; simp at h12
  have hl64 : nd.w4.toNat < 2 ^ 64 := lt_trans (UInt32.toNat_lt_size _) (by decide)
  refine ⟨?_, fun M hM hF hnc => ?_⟩
  · rw [hsp1, hdep1, hdepSp1, show spBv.toNat - 1 + 1 = spBv.toNat by omega, hlEq]
    exact bbDfsStructInv_push hSt hspPos hspLt32 hdiL hdsL hlN hl64 (Or.inl rfl) hndAt hsplit
  · rw [hsp1, hdep1, hvtEq, hlEq]
    exact bbDfsInv_push_left M (hInvAll M hM hF hnc) hspPos hspLt32 hdepLt32
      hdiL hdsL hpwL (by rw [hph0]; rfl) hndAt hsplit hl hr hvn hsr hint hkval0

private theorem bb_phase1_inv_step {prob : SundanceProb} {nodes : Array BbTreeNode}
    {factTerms : List (BitVec 32)} {stepIdx rootIdx : Nat} {concl : TermId}
    {di ds pw : List (BitVec 64)} {spBv depBv varTidBv ridxBv kvalBv : BitVec 64}
    {nd : BbTreeNode} {vn : NodeRec} {sr : SortRec}
    (hspPos : 0 < spBv.toNat) (hspLt32 : spBv.toNat < 32)
    (hdiL : di.length = 32) (hdsL : ds.length = 32) (hpwL : pw.length = 96)
    (hph1 : ds.getD (spBv.toNat - 1) 0#64 = 1#64)
    (hndAt : nodes[(di.getD (spBv.toNat - 1) 0#64).toNat]? = some nd) (hsplit : nd.tag = .splitInt)
    (hl : nd.w4.toNat < (di.getD (spBv.toNat - 1) 0#64).toNat)
    (hr : nd.w5.toNat < (di.getD (spBv.toNat - 1) 0#64).toNat)
    (hrN : nd.w5.toNat < nodes.size)
    (hvtEq : varTidBv = BitVec.ofNat 64 nd.w1.toNat)
    (hrEq : ridxBv = BitVec.ofNat 64 nd.w5.toNat)
    (hvn : prob.nodes[nd.w1.toNat]? = some vn)
    (hsr : prob.sorts[vn.sortId.toNat]? = some sr) (hint : sr.kind = .int)
    (hkval1 : (kvalBv + 1#64).toInt = bbSplitBound prob.lits nd + 1)
    (hSt : BbDfsStructInv nodes di ds spBv.toNat depBv.toNat)
    (hInvAll : ∀ (M : Model (probToSig prob)), evalProb prob M →
      (∀ k < stepIdx, let raw := factTerms.getD k 0xFFFFFFFF#32
        raw ≠ 0xFFFFFFFF#32 → raw.toNat < prob.nodes.size →
        evalBoolNode (probToDag prob) M (defaultVarEnv M) (UInt32.ofBitVec raw)) →
      ¬ evalBoolNode (probToDag prob) M (defaultVarEnv M) concl →
      BbDfsInv prob nodes rootIdx M di ds pw spBv.toNat depBv.toNat) :
    let di' := di.set spBv.toNat ridxBv
    let ds' := (ds.set (spBv.toNat - 1) 2#64).set spBv.toNat 0#64
    let pw' := ((pw.set (3 * (depBv.toNat - 1)) varTidBv).set
      (3 * (depBv.toNat - 1) + 1) (kvalBv + 1#64)).set (3 * (depBv.toNat - 1) + 2) 1#64
    BbDfsStructInv nodes di' ds' (spBv + 1#64).toNat depBv.toNat ∧
    ∀ (M : Model (probToSig prob)), evalProb prob M →
      (∀ k < stepIdx, let raw := factTerms.getD k 0xFFFFFFFF#32
        raw ≠ 0xFFFFFFFF#32 → raw.toNat < prob.nodes.size →
        evalBoolNode (probToDag prob) M (defaultVarEnv M) (UInt32.ofBitVec raw)) →
      ¬ evalBoolNode (probToDag prob) M (defaultVarEnv M) concl →
      BbDfsInv prob nodes rootIdx M di' ds' pw' (spBv + 1#64).toNat depBv.toNat := by
  have hsp1 : (spBv + 1#64).toNat = spBv.toNat + 1 := bv64_toNat_add_one (by omega)
  have hdepEqSp : depBv.toNat = spBv.toNat := by
    rcases hSt.2.2.2.2 hspPos with ⟨h0, _⟩ | ⟨_, h, _⟩
    · rw [hph1] at h0; simp at h0
    · exact h
  have hr64 : nd.w5.toNat < 2 ^ 64 := lt_trans (UInt32.toNat_lt_size _) (by decide)
  refine ⟨?_, fun M hM hF hnc => ?_⟩
  · rw [hsp1, hdepEqSp, hrEq]
    exact bbDfsStructInv_push hSt hspPos hspLt32 hdiL hdsL hrN hr64 (Or.inr rfl) hndAt hsplit
  · rw [hsp1, hvtEq, hrEq]
    exact bbDfsInv_push_right M (hInvAll M hM hF hnc) hspPos hspLt32
      hdiL hdsL hpwL (by rw [hph1]; rfl) hndAt hsplit hl hr hvn hsr hint hkval1

private theorem bb_phase2_inv_step {prob : SundanceProb} {nodes : Array BbTreeNode}
    {factTerms : List (BitVec 32)} {stepIdx rootIdx : Nat} {concl : TermId}
    {di ds pw : List (BitVec 64)} {spBv depBv : BitVec 64}
    (hwf : ProbDagWf prob) (htyp : ProbTyped prob)
    (hspPos : 0 < spBv.toNat) (hdepPos : 0 < depBv.toNat)
    (hphNe0 : ds.getD (spBv.toNat - 1) 0#64 ≠ 0#64)
    (hphNe1 : ds.getD (spBv.toNat - 1) 0#64 ≠ 1#64)
    (hSt : BbDfsStructInv nodes di ds spBv.toNat depBv.toNat)
    (hInvAll : ∀ (M : Model (probToSig prob)), evalProb prob M →
      (∀ k < stepIdx, let raw := factTerms.getD k 0xFFFFFFFF#32
        raw ≠ 0xFFFFFFFF#32 → raw.toNat < prob.nodes.size →
        evalBoolNode (probToDag prob) M (defaultVarEnv M) (UInt32.ofBitVec raw)) →
      ¬ evalBoolNode (probToDag prob) M (defaultVarEnv M) concl →
      BbDfsInv prob nodes rootIdx M di ds pw spBv.toNat depBv.toNat) :
    BbDfsStructInv nodes di ds (spBv - 1#64).toNat (depBv - 1#64).toNat ∧
    ∀ (M : Model (probToSig prob)), evalProb prob M →
      (∀ k < stepIdx, let raw := factTerms.getD k 0xFFFFFFFF#32
        raw ≠ 0xFFFFFFFF#32 → raw.toNat < prob.nodes.size →
        evalBoolNode (probToDag prob) M (defaultVarEnv M) (UInt32.ofBitVec raw)) →
      ¬ evalBoolNode (probToDag prob) M (defaultVarEnv M) concl →
      BbDfsInv prob nodes rootIdx M di ds pw (spBv - 1#64).toNat (depBv - 1#64).toNat := by
  have hspSub : (spBv - 1#64).toNat = spBv.toNat - 1 := by
    rw [bv64_sub_toNat_eq (by change 1 ≤ spBv.toNat; omega)]; rfl
  have hdepSub : (depBv - 1#64).toNat = depBv.toNat - 1 := by
    rw [bv64_sub_toNat_eq (by change 1 ≤ depBv.toNat; omega)]; rfl
  have hdepEqSp : depBv.toNat = spBv.toNat := by
    rcases hSt.2.2.2.2 hspPos with ⟨h0, _⟩ | ⟨_, h, _⟩
    · exact absurd (BitVec.eq_of_toNat_eq h0) hphNe0
    · exact h
  rw [hspSub, hdepSub, hdepEqSp]
  refine ⟨bbDfsStructInv_pop hSt hspPos, fun M hM hF hnc => ?_⟩
  have hinvM := hInvAll M hM hF hnc
  have htopV : BbTreeValid (probToDag prob) M (defaultVarEnv M) nodes
      (di.getD (spBv.toNat - 1) 0#64).toNat (bbAssumps prob M pw (spBv.toNat - 1)) := by
    obtain ⟨_, _, _, hpos⟩ := hinvM
    rcases (hpos hspPos).2.2.2 with ⟨h0, _⟩ | ⟨h1, _, _⟩ | ⟨_, _, _, _, _, hv⟩
    · exact absurd (BitVec.eq_of_toNat_eq h0) hphNe0
    · exact absurd (BitVec.eq_of_toNat_eq h1) hphNe1
    · exact hv
  exact bbDfsInv_pop hwf htyp M hinvM hspPos htopV

private theorem bb_bv64_eq_of_u32 {x : BitVec 64} {u : UInt32} (h : x.toNat = u.toNat) :
    x = BitVec.ofNat 64 u.toNat :=
  BitVec.eq_of_toNat_eq (by
    rw [h, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (lt_trans (UInt32.toNat_lt_size _) (by decide))])

private theorem bb_aoff_toNat {soff npBv : BitVec 64} {np : Nat}
    (hnp : npBv.toNat = np) (hfit : soff.toNat + 4 * (4 + np) < 2 ^ 64) :
    (soff + (4#64 + npBv) * 4#64).toNat = soff.toNat + 4 * (4 + np) := by
  have h4np : (4#64 + npBv).toNat = 4 + np := by
    rw [bv64_add_toNat_eq (by change 4 + npBv.toNat < 2 ^ 64; omega)]; change 4 + _ = _; omega
  have hm4 : ((4#64 + npBv) * 4#64).toNat = 4 * (4 + np) := by
    rw [bv64_mul_toNat_eq (by rw [h4np]; change _ * 4 < 2 ^ 64; omega), h4np]
    change _ * 4 = _; omega
  rw [bv64_add_toNat_eq (by rw [hm4]; omega), hm4]

private theorem bb_step_arg_eq (certBytes : List UInt8) (ao : BitVec 64) (p : Nat)
    (h : ao.toNat = p) :
    (rd32Bv64 certBytes ao.toNat).toNat = (rd32Bs certBytes p).toNat := by
  rw [rd32Bv64_toNat, h]

private theorem bb_rd32_nd_eq (ndBs : List UInt8) {certBytes aux : List UInt8} {p q : Nat}
    (k : BitVec 64) {u : UInt32} (hrd : rd32Bs ndBs k.toNat = rd32Bs certBytes p)
    (haux : rd32Bs aux q = rd32Bs certBytes p) (hu : u = rd32Bs aux q) :
    (rd32Bv64 ndBs k.toNat).toNat = u.toNat := by
  rw [rd32Bv64_toNat, hrd, ← haux, ← hu]

private theorem bb_nd_slice_mem {st : SundanceStateView} {probBytes certBytes aux : List UInt8}
    {factTerms : List (BitVec 32)} {di ds pw : List (BitVec 64)} {Fbb : Mem 64 → Prop} {ml : Mem 64}
    {baseW auxBase treeOff idxBv : BitVec 64} {auxOff auxLen : Nat}
    (htreePtrEq : st.certPtr + auxBase + treeOff =
      st.certPtr + BitVec.ofNat 64 (auxOff + treeOff.toNat))
    (hauxEq : aux = sliceBytes certBytes auxOff auxLen)
    (hnodeOff : auxOff + treeOff.toNat + 24 * idxBv.toNat + 24 ≤ certBytes.length)
    (hauxFit : treeOff.toNat + 24 * idxBv.toNat + 24 ≤ auxLen)
    (hclen60 : certBytes.length < 2 ^ 60)
    (hmL : (SundanceStateAt st.workPtr st ⋆ bytes st.probPtr probBytes ⋆
      bytes st.certPtr certBytes ⋆ array (t := i32) (st.workPtr + st.factOff) factTerms ⋆
      array (t := i64) baseW di ⋆ array (t := i64) (baseW + 256#64) ds ⋆
      array (t := i64) (baseW + 512#64) pw ⋆
      region (baseW + 1280#64) (st.subWorkLen.toNat - 1280) ⋆ Fbb) ml) :
    let ndBs := sliceBytes certBytes (auxOff + treeOff.toNat + 24 * idxBv.toNat) 24
    st.certPtr + auxBase + treeOff + idxBv * 24#64 =
      st.certPtr + BitVec.ofNat 64 (auxOff + treeOff.toNat + 24 * idxBv.toNat) ∧
    ndBs.length = 24 ∧
    (∃ RndL, (bytes (st.certPtr + auxBase + treeOff + idxBv * 24#64) ndBs ⋆ RndL) ml) ∧
    (∀ k, k + 4 ≤ 24 →
      rd32Bs ndBs k = rd32Bs certBytes (auxOff + treeOff.toNat + 24 * idxBv.toNat + k)) ∧
    (∀ k, k + 4 ≤ 24 →
      rd32Bs aux (treeOff.toNat + 24 * idxBv.toNat + k) =
      rd32Bs certBytes (auxOff + treeOff.toNat + 24 * idxBv.toNat + k)) := by
  have hnptrEq : st.certPtr + auxBase + treeOff + idxBv * 24#64 =
      st.certPtr + BitVec.ofNat 64 (auxOff + treeOff.toNat + 24 * idxBv.toNat) := by
    have h24 : idxBv * 24#64 = BitVec.ofNat 64 (24 * idxBv.toNat) := BitVec.eq_of_toNat_eq (by
      rw [bv64_mul_toNat_eq (by change idxBv.toNat * 24 < 2 ^ 64; omega)]
      change idxBv.toNat * 24 = (24 * idxBv.toNat) % 2 ^ 64
      rw [Nat.mod_eq_of_lt (by omega)]; exact Nat.mul_comm _ _)
    rw [htreePtrEq, h24, ptr_add_ofNat_assoc]
  have hndSp := bytes_split_sliceBytes st.certPtr certBytes
    (auxOff + treeOff.toNat + 24 * idxBv.toNat) 24 hnodeOff (by omega)
  refine ⟨hnptrEq, by simp [sliceBytes]; omega, ?_, fun k hk => rd32Bs_sliceBytes_eq hk,
    fun k hk => by rw [hauxEq, rd32Bs_sliceBytes_eq (by omega)]; congr 1; omega⟩
  have hcbL : (bytes st.certPtr certBytes ⋆
      (SundanceStateAt st.workPtr st ⋆ bytes st.probPtr probBytes ⋆
        array (t := i32) (st.workPtr + st.factOff) factTerms ⋆
        array (t := i64) baseW di ⋆ array (t := i64) (baseW + 256#64) ds ⋆
        array (t := i64) (baseW + 512#64) pw ⋆
        region (baseW + 1280#64) (st.subWorkLen.toNat - 1280) ⋆ Fbb)) ml := by
    framecalc using hmL
  rw [hndSp] at hcbL; rw [hnptrEq]; exact ⟨_, by framecalc using hcbL⟩

private theorem wp_bb_tag_scan_loop {Γ : Env} {Q : Post [i64]} {X : XPost} {mem : Mem 64}
    {treePtr nNodes : BitVec 64} {certBytes aux treeBytes : List UInt8}
    {auxOff treeOff : Nat} {Rtr : Mem 64 → Prop} {k : Expr Val Cont [i64]}
    (hRd32 : Γ.Has "sc_rd32" scRd32Spec)
    (hret0M : Q (0#64, ()) mem)
    (hnnLe : nNodes.toNat ≤ 4096)
    (htreeBytes : treeBytes = sliceBytes certBytes (auxOff + treeOff) (24 * nNodes.toNat))
    (htreeBLen : treeBytes.length = 24 * nNodes.toNat)
    (hauxEq : aux = sliceBytes certBytes auxOff aux.length)
    (htreeFit : treeOff + 24 * nNodes.toNat ≤ aux.length)
    (htreeMem : (bytes treePtr treeBytes ⋆ Rtr) mem)
    (hk : (∀ j < nNodes.toNat, (rd32Bs aux (treeOff + 24 * j)).toNat ≤ 1) → wp Γ Q X k mem) :
    wp Γ Q X (.group (sig := [[i64]]) (fun Js => .cons (fun p =>
      .let_ (Op.mk (.cmp .ult i64 .bool (by decide)) (Arg.var p.fst, Arg.var nNodes, ())) fun p1 =>
      .jnz (Arg.var p1.fst)
        (.let_ (Op.mk (.mul i64) (Arg.var p.fst, Arg.imm 24, ())) fun p2 =>
        .call (as := [i64, i64]) (bs := [i64]) "sc_rd32" (Arg.var treePtr, Arg.var p2.fst, ())
          fun p3 =>
        .let_ (Op.mk (.cmp .ugt i64 .bool (by decide)) (Arg.var p3.fst, Arg.imm 1, ())) fun p4 =>
        .jnz (Arg.var p4.fst) (.ret (Arg.imm 0, ()))
          (.let_ (Op.mk (.add i64) (Arg.var p.fst, Arg.imm 1, ())) fun p5 =>
          .jump Js.fst (Arg.var p5.fst, ())))
        k) .nil)
      (fun Js => .jump Js.fst (Arg.imm 0, ()))) mem := by
  refine wp_loop_inv (ts := [i64]) (fun (i, ()) ml => ml = mem ∧ i.toNat ≤ nNodes.toNat ∧
      ∀ j < i.toNat, (rd32Bs aux (treeOff + 24 * j)).toNat ≤ 1)
    (fun (i, ()) _ => nNodes.toNat - i.toNat)
    (fun Jt hJt => hJt (0#64, ()) mem ⟨rfl, Nat.zero_le _, fun _ h => by change _ < 0 at h; omega⟩)
    ?_
  rintro Jt ⟨iBv, ⟨⟩⟩ ml ⟨hmlEq, hiLe, htags⟩ ihT; subst ml; try dsimp only [Blocks.get]
  refine wp_let_cmp_ult_split (fun hiLt => ?_) (fun hiGe => ?_)
  · dsimp only at hiLt
    have hi24 : (iBv * 24#64).toNat = 24 * iBv.toNat := by
      rw [bv64_mul_toNat_eq (by change iBv.toNat * 24 < _; omega)]; change _ * 24 = _; omega
    refine wp_let_mul_imm ?_; dsimp only
    refine wp_rd32_at hRd32 htreeMem (by rw [htreeBLen]; omega)
      (by change (iBv * 24#64).toNat + 4 ≤ _; rw [hi24, htreeBLen]; omega) ?_
    have htgEq : (rd32Bv64 treeBytes (iBv * 24#64).toNat).toNat =
        (rd32Bs aux (treeOff + 24 * iBv.toNat)).toNat := by
      rw [rd32Bv64_toNat, hi24, htreeBytes]
      rw [rd32Bs_sliceBytes_eq (by omega), hauxEq, rd32Bs_sliceBytes_eq (by omega), Nat.add_assoc]
    generalize hgtg : rd32Bv64 treeBytes (iBv * 24#64).toNat = tgBv
    rw [hgtg] at htgEq; clear hgtg; dsimp only
    refine wp_let_cmp_ugt_imm_ret0 hret0M fun htgLe => ?_; change tgBv.toNat ≤ 1 at htgLe
    refine wp_let_add_imm_bb ?_; dsimp only; simp only [wp]
    have hin := bv64_toNat_add_one (x := iBv) (by omega)
    refine ihT (iBv + 1#64, ()) mem (by dsimp only; rw [hin]; omega)
      ⟨rfl, by omega, fun j hj => by by_cases hje : j = iBv.toNat; · subst hje; omega
                                     · exact htags j (by omega)⟩
  · dsimp only at hiGe
    exact hk (fun j hj => htags j (by omega))

private theorem wp_bb_read_prob_secs {Γ : Env} {Q : Post [i64]} {X : XPost} {mem : Mem 64}
    {prob : SundanceProb} {probBytes : List UInt8} {probPtr : BitVec 64} {Rpb : Mem 64 → Prop}
    {k : Tup Val [i64] → Tup Val [i64] → Tup Val [i64] → Tup Val [i64] → Expr Val Cont [i64]}
    (hProbSec : Γ.Has "sc_prob_section_off" scProbSectionOffSpec)
    (hRd32 : Γ.Has "sc_rd32" scRd32Spec)
    (hpv : ProbWireView probBytes prob)
    (hpbMem : (bytes probPtr probBytes ⋆ Rpb) mem)
    (hk : ∀ sortOff nodeOff litOff nLit : BitVec 64,
      sortOff.toNat = prob.hdr.layout.sortOff → nodeOff.toNat = prob.hdr.layout.nodeOff →
      litOff.toNat = prob.hdr.layout.litOff → nLit.toNat = prob.lits.size →
      wp Γ Q X (k (sortOff, ()) (nodeOff, ()) (litOff, ()) (nLit, ())) mem) :
    wp Γ Q X (.call (as := [i64, i64]) (bs := [i64]) "sc_prob_section_off"
        (Arg.var probPtr, Arg.imm 0, ()) fun p0 =>
      .call (as := [i64, i64]) (bs := [i64]) "sc_prob_section_off"
        (Arg.var probPtr, Arg.imm 2, ()) fun p1 =>
      .call (as := [i64, i64]) (bs := [i64]) "sc_prob_section_off"
        (Arg.var probPtr, Arg.imm 4, ()) fun p2 =>
      .call (as := [i64, i64]) (bs := [i64]) "sc_rd32"
        (Arg.var probPtr, Arg.imm 24, ()) fun p3 =>
      k p0 p1 p2 p3) mem := by
  have hplen60 := hpv.len_lt; have hplen64 := hpv.len_64; have hph := hpv.hdr_eq
  have hsoB := hpv.sort_bound; have hnoB := hpv.node_bound; have hloB := hpv.lit_bound
  refine wp_probSec_imm hProbSec hpbMem hplen64 hplen60 ?_
  refine wp_probSec_imm hProbSec hpbMem hplen64 hplen60 ?_
  refine wp_probSec_imm hProbSec hpbMem hplen64 hplen60 ?_
  refine wp_rd32_imm hRd32 hpbMem hplen60 (by change 24 + 4 ≤ _; omega) ?_
  have hsoEq := probSecOff_bv64_toNat hph 0#64 (by change prob.hdr.layout.sortOff < _; omega)
  have hnoEq := probSecOff_bv64_toNat hph 2#64 (by change prob.hdr.layout.nodeOff < _; omega)
  have hloEq := probSecOff_bv64_toNat hph 4#64 (by change prob.hdr.layout.litOff < _; omega)
  have hnlEq := rd32Bv64_eq_of_off 24#64 rfl hpv.nLit_eq
  exact hk _ _ _ _ hsoEq hnoEq hloEq hnlEq

private theorem wp_bb_split_read_and_check {Γ : Env} {Q : Post [i64]} {X : XPost} {ml : Mem 64}
    {st : SundanceStateView} {prob : SundanceProb} {probBytes certBytes aux ndBs : List UInt8}
    {nd : BbTreeNode} {nptr idxBv nodeOff sortOff litOff nLit : BitVec 64}
    {auxOff treeOff : Nat} {RndL RpbL Rc48 : Mem 64 → Prop}
    {k : Tup Val [i64] → Tup Val [i64] → Tup Val [i64] → Tup Val [i64] → Expr Val Cont [i64]}
    (hRd32 : Γ.Has "sc_rd32" scRd32Spec) (hRd64 : Γ.Has "sc_rd64" scRd64Spec)
    (hpv : ProbWireView probBytes prob) (hwf : ProbDagWf prob)
    (hnpn : st.nProbNodes.toNat = prob.nodes.size)
    (hsoEq : sortOff.toNat = prob.hdr.layout.sortOff)
    (hnoEq : nodeOff.toNat = prob.hdr.layout.nodeOff)
    (hloEq : litOff.toNat = prob.hdr.layout.litOff)
    (hnlEq : nLit.toNat = prob.lits.size)
    (hndBLen : ndBs.length = 24)
    (hrdNd : ∀ o, o + 4 ≤ 24 →
      rd32Bs ndBs o = rd32Bs certBytes (auxOff + treeOff + 24 * idxBv.toNat + o))
    (hauxRd : ∀ o, o + 4 ≤ 24 →
      rd32Bs aux (treeOff + 24 * idxBv.toNat + o) =
      rd32Bs certBytes (auxOff + treeOff + 24 * idxBv.toNat + o))
    (hndW1 : nd.w1 = rd32Bs aux (treeOff + 24 * idxBv.toNat + 4))
    (hndW2 : nd.w2 = rd32Bs aux (treeOff + 24 * idxBv.toNat + 8))
    (hndW3 : nd.w3 = rd32Bs aux (treeOff + 24 * idxBv.toNat + 12))
    (hndW4 : nd.w4 = rd32Bs aux (treeOff + 24 * idxBv.toNat + 16))
    (hndW5 : nd.w5 = rd32Bs aux (treeOff + 24 * idxBv.toNat + 20))
    (hndMemL : (bytes nptr ndBs ⋆ RndL) ml)
    (hc48L : (cell64 (st.workPtr + 48#64) st.nProbNodes ⋆ Rc48) ml)
    (hpbMemL : (bytes st.probPtr probBytes ⋆ RpbL) ml)
    (hret0L : Q (0#64, ()) ml)
    (hk : ∀ varTidBv lidxBv ridxBv kval : BitVec 64,
      varTidBv.toNat = nd.w1.toNat → lidxBv.toNat = nd.w4.toNat → ridxBv.toNat = nd.w5.toNat →
      lidxBv.toNat < idxBv.toNat → ridxBv.toNat < idxBv.toNat →
      varTidBv.toNat < prob.nodes.size →
      (∃ vn sr, prob.nodes[nd.w1.toNat]? = some vn ∧ prob.sorts[vn.sortId.toNat]? = some sr ∧
        sr.kind = .int) →
      kval.toInt = bbSplitBound prob.lits nd ∧ (kval + 1#64).toInt = bbSplitBound prob.lits nd + 1 →
      wp Γ Q X (k (varTidBv, ()) (lidxBv, ()) (ridxBv, ()) (kval, ())) ml) :
    wp Γ Q X (.call (as := [i64, i64]) (bs := [i64]) "sc_rd32" (Arg.var nptr, Arg.imm 4, ())
        fun p0 =>
      .call (as := [i64, i64]) (bs := [i64]) "sc_rd32" (Arg.var nptr, Arg.imm 8, ()) fun p1 =>
      .call (as := [i64, i64]) (bs := [i64]) "sc_rd32" (Arg.var nptr, Arg.imm 12, ()) fun p2 =>
      .call (as := [i64, i64]) (bs := [i64]) "sc_rd32" (Arg.var nptr, Arg.imm 16, ()) fun p3 =>
      .call (as := [i64, i64]) (bs := [i64]) "sc_rd32" (Arg.var nptr, Arg.imm 20, ()) fun p4 =>
      .let_ (Op.mk (.cmp .uge i64 .bool (by decide)) (Arg.var p3.fst, Arg.var idxBv, ())) fun p5 =>
      .jnz (Arg.var p5.fst) (.ret (Arg.imm 0, ()))
      (.let_ (Op.mk (.cmp .uge i64 .bool (by decide)) (Arg.var p4.fst, Arg.var idxBv, ())) fun p6 =>
      .jnz (Arg.var p6.fst) (.ret (Arg.imm 0, ()))
      (.let_ (Op.mk (.add i64) (Arg.var st.workPtr, Arg.imm 48, ())) fun p7 =>
      .load i64 (Arg.var p7.fst) fun ld =>
      .let_ (Op.mk (.cmp .uge i64 .bool (by decide)) (Arg.var p0.fst, Arg.var ld, ())) fun p8 =>
      .jnz (Arg.var p8.fst) (.ret (Arg.imm 0, ()))
      (.let_ (Op.mk (.mul i64) (Arg.var p0.fst, Arg.imm 16, ())) fun p9 =>
      .let_ (Op.mk (.add i64) (Arg.var nodeOff, Arg.var p9.fst, ())) fun p10 =>
      .let_ (Op.mk (.add i64) (Arg.var p10.fst, Arg.imm 12, ())) fun p11 =>
      .call (as := [i64, i64]) (bs := [i64]) "sc_rd32"
        (Arg.var st.probPtr, Arg.var p11.fst, ()) fun p12 =>
      .let_ (Op.mk (.mul i64) (Arg.var p12.fst, Arg.imm 16, ())) fun p13 =>
      .let_ (Op.mk (.add i64) (Arg.var sortOff, Arg.var p13.fst, ())) fun p14 =>
      .let_ (Op.mk (.add i64) (Arg.var p14.fst, Arg.imm 4, ())) fun p15 =>
      .call (as := [i64, i64]) (bs := [i64]) "sc_rd32"
        (Arg.var st.probPtr, Arg.var p15.fst, ()) fun p16 =>
      .let_ (Op.mk (.cmp .ne i64 .bool (by decide)) (Arg.var p16.fst, Arg.imm 1, ())) fun p17 =>
      .jnz (Arg.var p17.fst) (.ret (Arg.imm 0, ()))
      (.let_ (Op.mk (.cmp .uge i64 .bool (by decide)) (Arg.var p1.fst, Arg.var nLit, ())) fun p18 =>
      .jnz (Arg.var p18.fst) (.ret (Arg.imm 0, ()))
      (.let_ (Op.mk (.cmp .ugt i64 .bool (by decide)) (Arg.var p2.fst, Arg.imm 1, ())) fun p19 =>
      .jnz (Arg.var p19.fst) (.ret (Arg.imm 0, ()))
      (.let_ (Op.mk (.mul i64) (Arg.var p1.fst, Arg.imm 8, ())) fun p20 =>
      .let_ (Op.mk (.add i64) (Arg.var litOff, Arg.var p20.fst, ())) fun p21 =>
      .call (as := [i64, i64]) (bs := [i64]) "sc_rd64"
        (Arg.var st.probPtr, Arg.var p21.fst, ()) fun p22 =>
      .let_ (Op.mk (.cmp .uge i64 .bool (by decide))
        (Arg.var p22.fst, Arg.imm 0x10000000000000, ())) fun p23 =>
      .jnz (Arg.var p23.fst) (.ret (Arg.imm 0, ()))
      (.group (sig := [[i64]]) (fun _ => .cons (fun x => k p0 p3 p4 x) .nil)
        fun J =>
        .let_ (Op.mk (.cmp .eq i64 .bool (by decide)) (Arg.var p2.fst, Arg.imm 0, ())) fun r =>
        .jnz (Arg.var r.fst) (.jump J.fst (Arg.var p22.fst, ()))
          (.let_ (Op.mk (.neg i64) (Arg.var p22.fst, ())) fun nm =>
            .jump J.fst (Arg.var nm.fst, ())))))))))) ml := by
  have hplen60 := hpv.len_lt; have hsoB := hpv.sort_bound
  have hnoB := hpv.node_bound; have hloB := hpv.lit_bound
  refine wp_rd32_imm hRd32 hndMemL (by omega) (by change 4 + 4 ≤ _; omega) ?_
  refine wp_rd32_imm hRd32 hndMemL (by omega) (by change 8 + 4 ≤ _; omega) ?_
  refine wp_rd32_imm hRd32 hndMemL (by omega) (by change 12 + 4 ≤ _; omega) ?_
  refine wp_rd32_imm hRd32 hndMemL (by omega) (by change 16 + 4 ≤ _; omega) ?_
  refine wp_rd32_imm hRd32 hndMemL (by omega) (by change 20 + 4 ≤ _; omega) ?_
  have hw1E := bb_rd32_nd_eq ndBs 4#64 (hrdNd 4 (by decide)) (hauxRd 4 (by decide)) hndW1
  have hw2E := bb_rd32_nd_eq ndBs 8#64 (hrdNd 8 (by decide)) (hauxRd 8 (by decide)) hndW2
  have hw3E := bb_rd32_nd_eq ndBs 12#64 (hrdNd 12 (by decide)) (hauxRd 12 (by decide)) hndW3
  have hw4E := bb_rd32_nd_eq ndBs 16#64 (hrdNd 16 (by decide)) (hauxRd 16 (by decide)) hndW4
  have hw5E := bb_rd32_nd_eq ndBs 20#64 (hrdNd 20 (by decide)) (hauxRd 20 (by decide)) hndW5
  generalize hgvtid : rd32Bv64 ndBs (4#64).toNat = varTidBv
  generalize hgflit : rd32Bv64 ndBs (8#64).toNat = flitBv
  generalize hgsgn : rd32Bv64 ndBs (12#64).toNat = sgnBv
  generalize hglidx : rd32Bv64 ndBs (16#64).toNat = lidxBv
  generalize hgridx : rd32Bv64 ndBs (20#64).toNat = ridxBv
  rw [hgvtid] at hw1E; rw [hgflit] at hw2E; rw [hgsgn] at hw3E
  rw [hglidx] at hw4E; rw [hgridx] at hw5E
  clear hgvtid hgflit hgsgn hglidx hgridx; dsimp only
  refine wp_let_cmp_uge_ret0 hret0L fun hlidxLt => ?_
  refine wp_let_cmp_uge_ret0 hret0L fun hridxLt => ?_
  refine wp_load_cell64_off hc48L ?_; refine wp_let_cmp_uge_ret0 hret0L fun hvtLt => ?_
  obtain ⟨vn, hvnAt, hvnSid⟩ := hpv.node_sortId varTidBv.toNat (by omega)
  have hvo12 : (nodeOff + varTidBv * 16#64 + 12#64).toNat =
      prob.hdr.layout.nodeOff + 16 * varTidBv.toNat + 12 := by
    rw [bv64_add_mul16_add_toNat_fast (by rw [hnoEq]; change _ + _ + 12 < _; omega), hnoEq]; rfl
  refine wp_let_mul_imm ?_; dsimp only; refine wp_let_add_var ?_; dsimp only
  refine wp_let_add_imm_rd32 hRd32 hpbMemL hplen60
    (by change (nodeOff + varTidBv * 16#64 + 12#64).toNat + 4 ≤ _; rw [hvo12]; omega) ?_
  have hvsidE : (rd32Bv64 probBytes (nodeOff + varTidBv * 16#64 + 12#64).toNat).toNat =
      vn.sortId.toNat := by rw [rd32Bv64_toNat, hvo12, ← hvnSid]
  generalize hgvsid : rd32Bv64 probBytes (nodeOff + varTidBv * 16#64 + 12#64).toNat = vsidBv
  rw [hgvsid] at hvsidE; clear hgvsid; dsimp only
  have hvsidLt : vsidBv.toNat < prob.sorts.size := by
    rw [hvsidE]
    exact (hwf.1.2 varTidBv.toNat (by change _ < prob.nodes.size; omega) vn hvnAt).2.1
  obtain ⟨sr, hsrAt, hsrK, _⟩ := hpv.sort_get vsidBv.toNat hvsidLt
  have hso4 : (sortOff + vsidBv * 16#64 + 4#64).toNat =
      prob.hdr.layout.sortOff + 16 * vsidBv.toNat + 4 := by
    rw [bv64_add_mul16_add_toNat_fast (by rw [hsoEq]; change _ + _ + 4 < _; omega), hsoEq]; rfl
  refine wp_let_mul_imm ?_; dsimp only; refine wp_let_add_var ?_; dsimp only
  refine wp_let_add_imm_rd32 hRd32 hpbMemL hplen60
    (by change (sortOff + vsidBv * 16#64 + 4#64).toNat + 4 ≤ _; rw [hso4]; omega) ?_
  have hskE : (rd32Bv64 probBytes (sortOff + vsidBv * 16#64 + 4#64).toNat).toNat =
      sr.kind.toUInt32.toNat := by rw [rd32Bv64_toNat, hso4, ← hsrK]
  generalize hgsk : rd32Bv64 probBytes (sortOff + vsidBv * 16#64 + 4#64).toNat = skBv
  rw [hgsk] at hskE; clear hgsk; dsimp only
  refine wp_let_cmp_ne_imm_ret0 hret0L fun hsk1 => ?_
  have hsrInt : sr.kind = .int := sortKind_eq_int (by rw [← hskE, hsk1]; rfl)
  refine wp_let_cmp_uge_ret0 hret0L fun hflitLt => ?_
  refine wp_let_cmp_ugt_imm_ret0 hret0L fun _ => ?_
  have hlo8 : (litOff + flitBv * 8#64).toNat = prob.hdr.layout.litOff + 8 * flitBv.toNat := by
    rw [bv64_add_mul8_toNat_fast (by rw [hloEq]; omega), hloEq]
  refine wp_let_mul_imm ?_; dsimp only; refine wp_let_add_var ?_; dsimp only
  refine wp_rd64_at hRd64 hpbMemL hplen60
    (by change (litOff + flitBv * 8#64).toNat + 8 ≤ _; rw [hlo8]; omega) ?_
  have hlitAt := hpv.lit_get flitBv.toNat (by omega)
  have hmagE : (rd64Bv64 probBytes (litOff + flitBv * 8#64).toNat).toNat =
      (prob.lits.getD nd.w2.toNat 0).toNat := by
    have h1 := rd64Bv64_eq_rd64Bs_of_off probBytes (litOff + flitBv * 8#64)
      (prob.hdr.layout.litOff + 8 * flitBv.toNat) hlo8
    rw [congrArg BitVec.toNat h1, ← hw2E, Array.getD_eq_getD_getElem?, hlitAt]; rfl
  generalize hgmag : rd64Bv64 probBytes (litOff + flitBv * 8#64).toNat = magBv
  rw [hgmag] at hmagE; clear hgmag; dsimp only
  refine wp_let_cmp_uge_imm_ret0 hret0L fun hmagLt => ?_
  change magBv.toNat < 0x10000000000000 at hmagLt; refine wp_let_kval_ternary ?_
  exact hk varTidBv lidxBv ridxBv _ hw1E hw4E hw5E hlidxLt hridxLt (by omega)
    ⟨vn, sr, by rw [← hw1E]; exact hvnAt, by rw [← hvsidE]; exact hsrAt, hsrInt⟩
    (bb_split_bound_kval hmagLt hmagE hw3E rfl)

theorem sc_check_sub_lia_bb_wp (Γ : Env) (hRd32 : Γ.Has "sc_rd32" scRd32Spec)
    (hRd64 : Γ.Has "sc_rd64" scRd64Spec)
    (hProbSec : Γ.Has "sc_prob_section_off" scProbSectionOffSpec)
    (hCertSec : Γ.Has "sc_cert_section_off" scCertSectionOffSpec)
    (hFindStep : Γ.Has "sc_find_step_off" scFindStepOffSpec)
    (hTyped : Γ.Has "sc_check_prob_typed" scCheckProbTypedSpec)
    (hLeaf : Γ.Has "sc_check_bb_leaf" scCheckBbLeafSpec) :
    ∀ xs m Q X, scCheckSubLiaBbSpec xs m Q X → Func.wp Γ sc_check_sub_lia_bb_body xs m Q X := by
  rintro ⟨statePtr, stepIdxBv, ⟨⟩⟩ mem Q X
    ⟨st, prob, cert, probBytes, certBytes, factTerms, scopeWs, litMapWs, R,
     hstPtr, hsiEq, hstepLt, hinv, hm, hQ⟩
  subst hstPtr; unfold Func.wp sc_check_sub_lia_bb_body
  obtain ⟨hprob, hcert, hcdag, _, _, _, _, _, hnpn, _, _, _, _, hftLen, _, _, _, _, _, _, _, _⟩ :=
    hinv
  have hwf : ProbDagWf prob := hcdag.1
  have hpv := ProbWireView.of_decode hprob; have hcv := CertWireView.of_decode hcert
  have hplen60 := hpv.len_lt; have hplen64 := hpv.len_64; have hph := hpv.hdr_eq
  have hclen60 := hcv.len_lt; have hclen64 := hcv.len_64; have hch := hcv.hdr_eq
  have hstepB := hcv.step_bound; have hauxB := hcv.aux_bound
  have hswLt32 : cert.hdr.stepWords.toNat < 2 ^ 32 := UInt32.toNat_lt_size _
  have hret0 : ∀ m', (CheckMem st probBytes certBytes factTerms scopeWs litMapWs ⋆ R) m' →
      Q (0#64, ()) m' := fun m' hm' => hQ 0#64 m' (Or.inl rfl) hm' (fun hc => absurd hc (by decide))
  have hret0M : Q (0#64, ()) mem := hret0 mem hm
  obtain ⟨⟨_, hcell0⟩, ⟨_, hcell16⟩, ⟨_, hcell32⟩, ⟨_, hcell48⟩, ⟨_, hcell104⟩, ⟨_, hcell112⟩⟩ :=
    sundanceStateAt_fields (m := mem) (by unfold CheckMem at hm; framecalc using hm)
  obtain ⟨Rcb, hcbMem⟩ : ∃ Rcb, (bytes st.certPtr certBytes ⋆ Rcb) mem :=
    ⟨_, by unfold CheckMem at hm; framecalc using hm⟩
  obtain ⟨Rpb, hpbMem⟩ : ∃ Rpb, (bytes st.probPtr probBytes ⋆ Rpb) mem :=
    ⟨_, by unfold CheckMem at hm; framecalc using hm⟩
  dsimp only; refine wp_load_cell64_0 hcell0 ?_; refine wp_load_cell64_off hcell16 ?_
  refine wp_certSec_imm hCertSec hcbMem hclen64 hclen60 ?_
  refine wp_rd32_imm hRd32 hcbMem hclen60 (by change 32 + 4 ≤ _; omega) ?_
  refine wp_certSec_imm hCertSec hcbMem hclen64 hclen60 ?_
  refine wp_rd32_imm hRd32 hcbMem hclen60 (by change 44 + 4 ≤ _; omega) ?_
  have hstoEq := certSecOff_bv64_toNat hch 5#64 (by change cert.hdr.layout.stepOff < _; omega)
  have habEq := certSecOff_bv64_toNat hch 6#64 (by change cert.hdr.layout.auxOff < _; omega)
  have hswEq := rd32Bv64_eq_of_off 32#64 rfl hcv.stepWords_eq
  have haxEq := rd32Bv64_eq_of_off 44#64 rfl hcv.auxBytes_eq
  generalize hgso : BitVec.ofNat 64 (certSecOff (certHdrFromBs certBytes).layout
    (5#64).toNat) = stepOff
  generalize hgsw : rd32Bv64 certBytes (32#64).toNat = stepWords
  generalize hgab : BitVec.ofNat 64 (certSecOff (certHdrFromBs certBytes).layout
    (6#64).toNat) = auxBase
  generalize hgax : rd32Bv64 certBytes (44#64).toNat = auxBytes
  rw [hgso] at hstoEq; rw [hgsw] at hswEq; rw [hgab] at habEq; rw [hgax] at haxEq
  clear hgso hgsw hgab hgax; dsimp only
  change stepOff.toNat = cert.hdr.layout.stepOff at hstoEq
  change auxBase.toNat = cert.hdr.layout.auxOff at habEq
  refine wp_findStep_at hFindStep hcbMem (by omega) (by omega) hclen60 fun soff hsoffOk => ?_
  refine wp_let_cmp_eq_imm_ret0 hret0M fun hsoffNe => ?_
  obtain ⟨pos, hposEq, hposEnd, hsoffVal⟩ := hsoffOk hsoffNe
  have hsoffStep : soff.toNat = cert.hdr.layout.stepOff +
      4 * stepWordOff certBytes cert.hdr.layout.stepOff stepIdxBv.toNat := by
    rw [hsoffVal, BitVec.toNat_ofNat, hstoEq, Nat.mod_eq_of_lt (by omega), hposEq, hstoEq]
  obtain ⟨step, hstepAt, hwEnd, hopcW, hflgW, hconclW, hnpW, hnaW, _, hargSz, _, hargW, _⟩ :=
    decodeCertBytes?_stepWordOff hcert hstepLt
  refine wp_rd32_at hRd32 hcbMem hclen60 (by change soff.toNat + 4 ≤ _; omega) ?_; dsimp only
  have hs4 : (soff + 4#64).toNat = soff.toNat + 4 := bv64_add_toNat_eq (by change _ + 4 < _; omega)
  have hs8 : (soff + 8#64).toNat = soff.toNat + 8 := bv64_add_toNat_eq (by change _ + 8 < _; omega)
  have hs12 : (soff + 12#64).toNat = soff.toNat + 12 :=
    bv64_add_toNat_eq (by change _ + 12 < _; omega)
  refine wp_let_and_imm ?_; refine wp_let_lshr_imm (n := 16) rfl (by decide) ?_
  refine wp_let_add_imm_rd32 hRd32 hcbMem hclen60
    (by change (soff + 4#64).toNat + 4 ≤ _; rw [hs4]; omega) ?_
  refine wp_let_add_imm_rd32 hRd32 hcbMem hclen60
    (by change (soff + 8#64).toNat + 4 ≤ _; rw [hs8]; omega) ?_
  refine wp_let_add_imm_rd32 hRd32 hcbMem hclen60
    (by change (soff + 12#64).toNat + 4 ≤ _; rw [hs12]; omega) ?_
  dsimp only
  have hopcE := rd32Bv64_u16_of_off soff (by rw [hsoffStep]; omega) hopcW
  have hflgE := rd32Bv64_hi16_u16_of_off soff (by rw [hsoffStep]; omega) hflgW
  have hconclE := rd32Bv64_u32_of_off (soff + 4#64) (by rw [hs4, hsoffStep]; omega) hconclW
  have hnpE := rd32Bv64_u32_of_off (soff + 8#64) (by rw [hs8, hsoffStep]; omega) hnpW
  have hnaE := rd32Bv64_u32_of_off (soff + 12#64) (by rw [hs12, hsoffStep]; omega) hnaW
  generalize hgw0 : rd32Bv64 certBytes soff.toNat = w0Bv
  generalize hgc : rd32Bv64 certBytes (soff + 4).toNat = conclBv
  generalize hgnp : rd32Bv64 certBytes (soff + 8).toNat = npBv
  generalize hgna : rd32Bv64 certBytes (soff + 12).toNat = naBv
  change (rd32Bv64 certBytes soff.toNat &&& 65535#64).toNat = _ at hopcE
  change (rd32Bv64 certBytes soff.toNat >>> (16 : Nat)).toNat = _ at hflgE
  change (rd32Bv64 certBytes (soff + 4).toNat).toNat = _ at hconclE
  change (rd32Bv64 certBytes (soff + 8).toNat).toNat = _ at hnpE
  change (rd32Bv64 certBytes (soff + 12).toNat).toNat = _ at hnaE
  rw [hgw0] at hopcE hflgE; rw [hgc] at hconclE; rw [hgnp] at hnpE; rw [hgna] at hnaE
  clear hgw0 hgc hgnp hgna
  refine wp_let_cmp_ne_imm_ret0 hret0M fun hopcB => ?_
  refine wp_let_cmp_ne_imm_ret0 hret0M fun hflgB => ?_
  refine wp_let_cmp_ne_imm_ret0 hret0M fun hnaB => ?_
  refine wp_load_cell64_off hcell48 ?_; refine wp_let_cmp_uge_ret0 hret0M fun hconclB => ?_
  refine wp_load_cell64_off hcell112 ?_; refine wp_let_cmp_uge_imm_ret0 hret0M fun hswLen32 => ?_
  refine wp_load_cell64_off hcell48 ?_
  have hopcEq : step.hdr.opc.toNat = 0x0087 := by
    have h := congrArg BitVec.toNat hopcB; change (w0Bv &&& 65535#64).toNat = 135 at h; omega
  have hflg0 : step.hdr.flags.toNat = 0 := by
    have h := congrArg BitVec.toNat hflgB; change (w0Bv >>> (16 : Nat)).toNat = 0 at h; omega
  have hnaEq : step.hdr.nArg.toNat = 3 := by rw [← hnaE, hnaB]; rfl
  have hconclLt : step.hdr.concl.toNat < prob.nodes.size := by omega
  have hswLen32' : st.subWorkLen.toNat < 2 ^ 32 := hswLen32; have hroute := bb_route_ok hopcEq hflg0
  refine wp_check_prob_typed_at hTyped hpbMem hprob hwf hnpn fun rTyp hrTyp01 hrTypOk => ?_
  refine wp_let_cmp_eq_imm_ret0 hret0M fun hrTypNe => ?_
  have htyp : ProbTyped prob := hrTypOk (hrTyp01.resolve_left hrTypNe)
  let ao := soff + (4#64 + npBv) * 4#64
  have haoff : ao.toNat = soff.toNat + 4 * (4 + step.hdr.nPrem.toNat) :=
    bb_aoff_toNat hnpE (by omega)
  refine wp_let_aoff ?_; dsimp only
  have ha4 : (ao + 4#64).toNat = ao.toNat + 4 :=
    bv64_add_toNat_eq (by rw [haoff]; change _ + 4 < 2 ^ 64; omega)
  have ha8 : (ao + 8#64).toNat = ao.toNat + 8 :=
    bv64_add_toNat_eq (by rw [haoff]; change _ + 8 < 2 ^ 64; omega)
  refine wp_rd32_at hRd32 hcbMem hclen60 (by change ao.toNat + 4 ≤ _; rw [haoff]; omega) ?_
  dsimp only
  refine wp_let_add_imm_rd32 hRd32 hcbMem hclen60
    (by change (ao + 4#64).toNat + 4 ≤ _; rw [ha4, haoff]; omega) ?_
  refine wp_let_add_imm_rd32 hRd32 hcbMem hclen60
    (by change (ao + 8#64).toNat + 4 ≤ _; rw [ha8, haoff]; omega) ?_
  have harg0 := hargW 0 (by omega); have harg1 := hargW 1 (by omega)
  have harg2 := hargW 2 (by omega)
  let sbase :=
    stepWordOff certBytes cert.hdr.layout.stepOff stepIdxBv.toNat + 4 + step.hdr.nPrem.toNat
  have ha0Eq := bb_step_arg_eq certBytes (soff + (4 + npBv) * 4)
    (cert.hdr.layout.stepOff + (sbase + 0) * 4)
    (by rw [show (soff + (4 + npBv) * 4).toNat = ao.toNat from rfl, haoff, hsoffStep]; omega)
  have ha1Eq := bb_step_arg_eq certBytes (soff + (4 + npBv) * 4 + 4)
    (cert.hdr.layout.stepOff + (sbase + 1) * 4)
    (by rw [show (soff + (4 + npBv) * 4 + 4).toNat = (ao + 4#64).toNat from rfl,
      ha4, haoff, hsoffStep]; omega)
  have ha2Eq := bb_step_arg_eq certBytes (soff + (4 + npBv) * 4 + 8)
    (cert.hdr.layout.stepOff + (sbase + 2) * 4)
    (by rw [show (soff + (4 + npBv) * 4 + 8).toNat = (ao + 8#64).toNat from rfl,
      ha8, haoff, hsoffStep]; omega)
  generalize hgto : rd32Bv64 certBytes (soff + (4 + npBv) * 4).toNat = treeOff
  generalize hgnn : rd32Bv64 certBytes (soff + (4 + npBv) * 4 + 4).toNat = nNodes
  generalize hgri : rd32Bv64 certBytes (soff + (4 + npBv) * 4 + 8).toNat = rootIdx
  rw [hgto] at ha0Eq; rw [hgnn] at ha1Eq; rw [hgri] at ha2Eq
  clear hgto hgnn hgri ha4 ha8 haoff ao; dsimp only
  refine wp_let_cmp_eq_imm_ret0 hret0M fun hnnNe0 => ?_
  refine wp_let_cmp_ugt_imm_ret0 hret0M fun hnnLe => ?_; change nNodes.toNat ≤ 4096 at hnnLe
  refine wp_let_cmp_uge_ret0 hret0M fun hrootLt => ?_
  refine wp_let_cmp_ugt_ret0 hret0M fun htoLe => ?_
  refine wp_let_mul_imm ?_; dsimp only; refine wp_let_sub_ugt_ret0 hret0M fun htreeLenB => ?_
  refine wp_let_add2 ?_; dsimp only
  have hnnPos : 0 < nNodes.toNat := bv64_ne0_toNat_pos hnnNe0
  have htoLe' : treeOff.toNat ≤ cert.hdr.auxBytes.toNat := by omega
  have htreeLen : 24 * nNodes.toNat ≤ cert.hdr.auxBytes.toNat - treeOff.toNat := by
    rw [bv64_sub_toNat_eq (by omega), bv64_mul_toNat_eq (by change nNodes.toNat * 24 < _; omega)]
      at htreeLenB
    change nNodes.toNat * 24 ≤ _ at htreeLenB; omega
  have htreePtrEq := bv64_add_ofNat2_fast st.certPtr auxBase treeOff habEq rfl (by omega)
  let treeBytes := sliceBytes certBytes (cert.hdr.layout.auxOff + treeOff.toNat) (24 * nNodes.toNat)
  have htreeBLen : treeBytes.length = 24 * nNodes.toNat := by
    simp only [treeBytes, sliceBytes, List.length_take, List.length_drop]; omega
  have htreeSp := bytes_split_sliceBytes st.certPtr certBytes
    (cert.hdr.layout.auxOff + treeOff.toNat) (24 * nNodes.toNat) (by omega) (by omega)
  have hauxEq : cert.aux = sliceBytes certBytes cert.hdr.layout.auxOff cert.hdr.auxBytes.toNat :=
    (decodeCertBytes?_elim hcert).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  obtain ⟨Rtr, htreeMem⟩ : ∃ Rtr, (bytes (st.certPtr + auxBase + treeOff) treeBytes ⋆ Rtr) mem := by
    rw [htreeSp] at hcbMem; rw [htreePtrEq]; exact ⟨_, by framecalc using hcbMem⟩
  have hauxLen : cert.aux.length = cert.hdr.auxBytes.toNat := by
    rw [hauxEq]; simp [sliceBytes]; omega
  refine wp_bb_tag_scan_loop hRd32 hret0M hnnLe rfl htreeBLen
    (by rw [hauxLen]; exact hauxEq) (by omega) htreeMem fun htags => ?_
  obtain ⟨nodes, hdecNodes, hnodesSz, hnodesGet⟩ := decodeBbTree?_of_valid cert.aux
    treeOff.toNat nNodes.toNat (by omega) htags
  have hargsOk : step.subLiaBbArgs? = some ⟨treeOff.toNat, nNodes.toNat, rootIdx.toNat⟩ := by
    have h0' := bb_subLiaBbArgs_ok hflg0 (by omega) harg0 harg1 harg2
    rwa [← ha0Eq, ← ha1Eq, ← ha2Eq] at h0'
  refine wp_load_cell64_off hcell112 ?_; refine wp_let_cmp_ult_imm_ret0 hret0M fun hswGe2048 => ?_
  change 2048 ≤ st.subWorkLen.toNat at hswGe2048
  refine wp_bb_read_prob_secs hProbSec hRd32 hpv hpbMem
    fun sortOff nodeOff litOff nLit hsoEq hnoEq hloEq hnlEq => ?_
  refine wp_load_cell64_off hcell32 ?_; refine wp_load_cell64_off hcell104 ?_
  refine wp_let_add_var ?_; dsimp only; refine wp_let_add_imm_bb ?_; dsimp only
  refine wp_let_add_imm_bb ?_; dsimp only; refine wp_let_add_imm_bb ?_; dsimp only
  obtain ⟨di0, ds0, pw0, Fbb, hdi0L, hds0L, hpw0L, hmCarv, hUnCarv⟩ :=
    bb_subwork_carve hswGe2048 hswLen32' hm
  let baseW := st.workPtr + st.subWorkOff
  have hstInit : (array (t := i64) baseW di0 ⋆ array (t := i64) (baseW + 256#64) ds0 ⋆
      (SundanceStateAt st.workPtr st ⋆ bytes st.probPtr probBytes ⋆ bytes st.certPtr certBytes ⋆
        array (t := i32) (st.workPtr + st.factOff) factTerms ⋆
        array (t := i64) (baseW + 512#64) pw0 ⋆
        region (baseW + 1280#64) (st.subWorkLen.toNat - 1280) ⋆ Fbb)) mem := by
    framecalc using hmCarv
  refine bb_dfs_init_stores hdi0L hds0L hstInit fun m0 hm0 => ?_
  have hm0' : BbDfsLoopMem st probBytes certBytes factTerms baseW Fbb
      (di0.set 0 rootIdx) (ds0.set 0 0#64) pw0 m0 :=
    ⟨by simp [hdi0L], by simp [hds0L], hpw0L, by framecalc using hm0⟩
  refine wp_loop_inv (ts := [i64, i64, i64])
    (fun (sp, depth, budget, ()) ml =>
      ∃ di ds pw, BbDfsLoopMem st probBytes certBytes factTerms baseW Fbb di ds pw ml ∧
        BbDfsStructInv nodes di ds sp.toNat depth.toNat ∧
        ∀ (M : Model (probToSig prob)), evalProb prob M →
          (∀ k < stepIdxBv.toNat, let raw := factTerms.getD k 0xFFFFFFFF#32
            raw ≠ 0xFFFFFFFF#32 → raw.toNat < prob.nodes.size →
            evalBoolNode (probToDag prob) M (defaultVarEnv M) (UInt32.ofBitVec raw)) →
          ¬ evalBoolNode (probToDag prob) M (defaultVarEnv M) step.hdr.concl →
          BbDfsInv prob nodes rootIdx.toNat M di ds pw sp.toNat depth.toNat)
    (fun (_, _, budget, ()) _ => budget.toNat)
    (by rintro Jd hJd; simp only [wp]
        have hrootSz : rootIdx.toNat < nodes.size := by rw [hnodesSz]; exact hrootLt
        have h0i : ((di0.set 0 rootIdx).getD 0 0#64).toNat = rootIdx.toNat :=
          congrArg BitVec.toNat (list_getD_set_eq _ _ _ _ (by omega))
        have h0s : ((ds0.set 0 0#64).getD 0 0#64).toNat = 0 := by
          rw [list_getD_set_eq _ _ _ _ (by omega)]; rfl
        exact hJd (1#64, 0#64, 512#64, ()) m0 ⟨_, _, _, hm0',
          bbDfsStructInv_init hrootSz h0i h0s, fun M _ _ _ => bbDfsInv_init M hrootSz h0i h0s⟩) ?_
  rintro Jd ⟨spBv, depBv, budBv, ⟨⟩⟩ ml ⟨di, ds, pw, ⟨hdiL, hdsL, hpwL, hmL⟩, hSt, hInvAll⟩ ihD
  try dsimp only [Blocks.get]
  have hret0L : Q (0#64, ()) ml := hret0 ml (hUnCarv di ds pw ml hdiL hdsL hpwL hmL)
  refine wp_join_grp_mem (fun () => spBv = 0#64 ∨ budBv = 0#64)
    (fun _ _ => wp_bb_exit_ret (fun hsp0 =>
      hQ 1#64 ml (Or.inr rfl) (hUnCarv di ds pw ml hdiL hdsL hpwL hmL) fun _ =>
        bb_dfs_loop_end hwf htyp hstepAt hconclLt hroute hargsOk hdecNodes fun M hM hF hnc =>
          ((hInvAll M hM hF hnc).2.2.1 (by dsimp only at hsp0; rw [hsp0]; rfl)).2) hret0L) ?_
  rintro Jexit hJexit
  refine wp_let_cmp_ugt_imm_split (fun hspPos => ?_) (fun hsp0 => by
    dsimp only at hsp0; change spBv.toNat ≤ 0 at hsp0
    simp only [wp]; exact hJexit () (Or.inl (BitVec.eq_of_toNat_eq (by change _ = 0; omega))))
  refine wp_let_cmp_ugt_imm_split (fun hbudPos => ?_) (fun hbud0 => by
    dsimp only at hbud0; change budBv.toNat ≤ 0 at hbud0
    simp only [wp]; exact hJexit () (Or.inr (BitVec.eq_of_toNat_eq (by change _ = 0; omega))))
  dsimp only at hspPos hbudPos
  change 0 < spBv.toNat at hspPos; change 0 < budBv.toNat at hbudPos
  have hspLe : spBv.toNat ≤ 32 := hSt.1; have hdepLe : depBv.toNat ≤ 32 := hSt.2.1
  have hidxLt : (di.getD (spBv.toNat - 1) 0#64).toNat < nNodes.toNat := by
    rw [← hnodesSz]; exact (hSt.2.2.1 (spBv.toNat - 1) (by omega)).1
  have htopSt := hSt.2.2.2.2 hspPos
  have hmDi : (array (t := i64) baseW di ⋆ (SundanceStateAt st.workPtr st ⋆
      bytes st.probPtr probBytes ⋆ bytes st.certPtr certBytes ⋆
      array (t := i32) (st.workPtr + st.factOff) factTerms ⋆
      array (t := i64) (baseW + 256#64) ds ⋆ array (t := i64) (baseW + 512#64) pw ⋆
      region (baseW + 1280#64) (st.subWorkLen.toNat - 1280) ⋆ Fbb)) ml := by framecalc using hmL
  have hmDs : (array (t := i64) (baseW + 256#64) ds ⋆ (SundanceStateAt st.workPtr st ⋆
      bytes st.probPtr probBytes ⋆ bytes st.certPtr certBytes ⋆
      array (t := i32) (st.workPtr + st.factOff) factTerms ⋆
      array (t := i64) baseW di ⋆ array (t := i64) (baseW + 512#64) pw ⋆
      region (baseW + 1280#64) (st.subWorkLen.toNat - 1280) ⋆ Fbb)) ml := by framecalc using hmL
  refine wp_let_sub_imm ?_; dsimp only
  refine wp_bb_load_sub1_i64 hspPos (by omega) (by omega) hmDi ?_
  refine wp_bb_load_sub1_i64 hspPos (by omega) (by omega) hmDs ?_
  refine wp_let_mul_imm ?_; dsimp only; refine wp_let_add_var ?_; dsimp only
  let idxBv := di.getD (spBv.toNat - 1) 0#64; let phBv := ds.getD (spBv.toNat - 1) 0#64
  let bud1 := budBv - 1#64; have hidxLt' : idxBv.toNat < nNodes.toNat := hidxLt
  have hbudLt : bud1.toNat < budBv.toNat := by
    dsimp only [bud1]; rw [bv64_sub_toNat_eq (by change 1 ≤ budBv.toNat; omega)]
    change budBv.toNat - 1 < budBv.toNat; omega
  obtain ⟨nd, hndAt, hndTag, hndW1, hndW2, hndW3, hndW4, hndW5⟩ := hnodesGet idxBv.toNat hidxLt'
  have hnodeOff : cert.hdr.layout.auxOff + treeOff.toNat + 24 * idxBv.toNat + 24 ≤
      certBytes.length := by omega
  let ndBs := sliceBytes certBytes (cert.hdr.layout.auxOff + treeOff.toNat + 24 * idxBv.toNat) 24
  obtain ⟨hnptrEq, hndBLen, ⟨RndL, hndMemL⟩, hrdNd, hauxRd⟩ :=
    bb_nd_slice_mem htreePtrEq hauxEq hnodeOff (by omega) hclen60 hmL
  refine wp_rd32_imm hRd32 hndMemL (by omega) (by change 0 + 4 ≤ _; omega) ?_
  have htgN : (rd32Bv64 ndBs (0 : BitVec 64).toNat).toNat = nd.tag.toUInt32.toNat := by
    rw [rd32Bv64_toNat, show (0 : BitVec 64).toNat = 0 from rfl, hrdNd 0 (by decide),
      Nat.add_zero, hndTag, hauxEq, rd32Bs_sliceBytes_eq (by omega), Nat.add_assoc]
  generalize hgtg2 : rd32Bv64 ndBs (0 : BitVec 64).toNat = tagBv
  rw [hgtg2] at htgN; clear hgtg2; dsimp only
  refine wp_join_grp2 (P := fun sp' dep' m' =>
      ∃ di' ds' pw', BbDfsLoopMem st probBytes certBytes factTerms baseW Fbb di' ds' pw' m' ∧
        BbDfsStructInv nodes di' ds' sp'.toNat dep'.toNat ∧
        ∀ (M : Model (probToSig prob)), evalProb prob M →
          (∀ k < stepIdxBv.toNat, let raw := factTerms.getD k 0xFFFFFFFF#32
            raw ≠ 0xFFFFFFFF#32 → raw.toNat < prob.nodes.size →
            evalBoolNode (probToDag prob) M (defaultVarEnv M) (UInt32.ofBitVec raw)) →
          ¬ evalBoolNode (probToDag prob) M (defaultVarEnv M) step.hdr.concl →
          BbDfsInv prob nodes rootIdx.toNat M di' ds' pw' sp'.toNat dep'.toNat)
    (fun sp' dep' m' hP => ihD (sp', dep', bud1, ()) m' hbudLt hP) ?_
  rintro Js hJs; refine wp_let_cmp_eq_imm_split (fun htag0 => ?_) (fun htagNe0 => ?_)
  · have hleafTag : nd.tag = .leafLfk := by
      have h0 : nd.tag.toUInt32.toNat = 0 := by rw [← htgN, htag0]; rfl
      cases ht : nd.tag <;> simp [ht, BbNodeTag.toUInt32] at h0; rfl
    have hdepSp1 : depBv.toNat = spBv.toNat - 1 := by
      rcases htopSt with ⟨_, h⟩ | ⟨_, _, nd', hnd', htg'⟩
      · exact h
      · rw [hndAt, Option.some.injEq] at hnd'; subst hnd'; rw [hleafTag] at htg'; cases htg'
    have hlwAdd : baseW + 1280#64 + BitVec.ofNat 64 (st.subWorkLen.toNat - 1280) =
        st.workPtr + st.subWorkOff + st.subWorkLen := by
      dsimp only [baseW]; rw [show (1280#64 : BitVec 64) = BitVec.ofNat 64 1280 from rfl,
        ptr_add_ofNat_assoc, show 1280 + (st.subWorkLen.toNat - 1280) =
        st.subWorkLen.toNat by omega]; simp only [BitVec.ofNat_toNat, BitVec.setWidth_eq]
    have hmLeaf : (SundanceStateAt st.workPtr st ⋆ bytes st.probPtr probBytes ⋆
        bytes st.certPtr certBytes ⋆ array (t := i32) (st.workPtr + st.factOff) factTerms ⋆
        array (t := i64) (baseW + 512#64) pw ⋆
        region (baseW + 1280#64) (st.subWorkLen.toNat - 1280) ⋆
        (array (t := i64) baseW di ⋆ array (t := i64) (baseW + 256#64) ds ⋆ Fbb)) ml := by
      framecalc using hmL
    refine wp_check_bb_leaf_at hLeaf hprob hwf htyp hcert hcdag hnpn hsiEq.symm
      hstepAt hconclLt hftLen hsoffStep hndAt hleafTag hnptrEq hnodeOff
      (by rw [← hauxRd 4 (by decide), ← hndW1]) (by rw [← hauxRd 8 (by decide), ← hndW2])
      (by rw [← hauxRd 12 (by decide), ← hndW3]) (by rw [← hauxRd 16 (by decide), ← hndW4])
      hdepLe (by omega) (by omega) hlwAdd (by omega) hswLen32' hmLeaf
      fun rcL mlL h01L hmL' hokL => ?_
    have hmL'' : BbDfsLoopMem st probBytes certBytes factTerms baseW Fbb di ds pw mlL :=
      ⟨hdiL, hdsL, hpwL, by framecalc using hmL'⟩
    refine wp_let_cmp_eq_imm_ret0
      (hret0 mlL (hUnCarv di ds pw mlL hdiL hdsL hpwL hmL''.2.2.2)) fun hrcNe => ?_
    have hrc1 : rcL = 1#64 := h01L.resolve_left hrcNe
    refine wp_let_sub_imm ?_; dsimp only; simp only [wp]
    obtain ⟨hSt', hInv'⟩ := bb_leaf_inv_step hwf htyp hspPos hdepSp1 hSt hInvAll (hokL hrc1)
    exact hJs (spBv - 1#64) depBv mlL ⟨di, ds, pw, hmL'', hSt', hInv'⟩
  · have hsplitTag : nd.tag = .splitInt := by
      cases ht : nd.tag
      · exfalso; apply htagNe0; apply BitVec.eq_of_toNat_eq; rw [htgN, ht]; rfl
      · rfl
    obtain ⟨_, _, _, ⟨_, hc48L⟩, _, _⟩ :=
      sundanceStateAt_fields (m := ml) (by framecalc using hmL)
    obtain ⟨RpbL, hpbMemL⟩ : ∃ RpbL, (bytes st.probPtr probBytes ⋆ RpbL) ml :=
      ⟨_, by framecalc using hmL⟩
    refine wp_bb_split_read_and_check hRd32 hRd64 hpv hwf hnpn hsoEq hnoEq hloEq hnlEq
      hndBLen hrdNd hauxRd hndW1 hndW2 hndW3 hndW4 hndW5 hndMemL hc48L hpbMemL hret0L
      fun varTidBv lidxBv ridxBv kval hw1E hw4E hw5E hlidxLt hridxLt hvtLt
        ⟨vn, sr, hvnAt, hsrAt, hsrInt⟩ ⟨hkval0, hkval1⟩ => ?_
    have hmArr3 : (array (t := i64) baseW di ⋆ array (t := i64) (baseW + 256#64) ds ⋆
        array (t := i64) (baseW + 512#64) pw ⋆ (SundanceStateAt st.workPtr st ⋆
          bytes st.probPtr probBytes ⋆ bytes st.certPtr certBytes ⋆
          array (t := i32) (st.workPtr + st.factOff) factTerms ⋆
          region (baseW + 1280#64) (st.subWorkLen.toNat - 1280) ⋆ Fbb)) ml := by
      framecalc using hmL
    have hvtEq := bb_bv64_eq_of_u32 hw1E; have hlEq := bb_bv64_eq_of_u32 hw4E
    have hrEq := bb_bv64_eq_of_u32 hw5E; refine wp_join_grp2_fwd fun Js1 hJs1 => ?_
    refine wp_let_cmp_eq_imm_split (fun hph0 => ?_) (fun hphNe0 => ?_)
    · refine wp_bb_phase0_stores hret0L hspPos hdiL hdsL hpwL hmArr3
        fun hspLt32 hdepLt32 m1 hm1 => ?_
      obtain ⟨hSt', hInv'⟩ := bb_phase0_inv_step hspPos hspLt32 hdepLt32 hdiL hdsL hpwL
        hph0 hndAt hsplitTag (by omega) (by omega) (by omega) hvtEq hlEq
        hvnAt hsrAt hsrInt hkval0 hSt hInvAll
      exact hJs1 _ _ _ (hJs (spBv + 1#64) (depBv + 1#64) m1
        ⟨_, _, _, ⟨by simp [hdiL], by simp [hdsL], by simp [hpwL], by framecalc using hm1⟩,
          hSt', hInv'⟩)
    · refine wp_join_grp2_fwd fun Js2 hJs2 => ?_
      refine wp_let_cmp_eq_imm_split (fun hph1 => ?_) (fun hphNe1 => ?_)
      · refine wp_bb_phase1_stores hret0L hspPos hdepLe hdiL hdsL hpwL hmArr3
          fun hspLt32 _ m1 hm1 => ?_
        obtain ⟨hSt', hInv'⟩ := bb_phase1_inv_step hspPos hspLt32 hdiL hdsL hpwL
          hph1 hndAt hsplitTag (by omega) (by omega) (by omega) hvtEq hrEq
          hvnAt hsrAt hsrInt hkval1 hSt hInvAll
        exact hJs2 _ _ _ (hJs1 _ _ _ (hJs (spBv + 1#64) depBv m1
          ⟨_, _, _, ⟨by simp [hdiL], by simp [hdsL], by simp [hpwL], by framecalc using hm1⟩,
            hSt', hInv'⟩))
      · refine wp_bb_phase2_step hret0L fun hdepPos => ?_
        obtain ⟨hSt', hInv'⟩ := bb_phase2_inv_step hwf htyp hspPos hdepPos hphNe0 hphNe1
          hSt hInvAll
        exact hJs2 _ _ _ (hJs1 _ _ _ (hJs (spBv - 1#64) (depBv - 1#64) ml
          ⟨di, ds, pw, ⟨hdiL, hdsL, hpwL, hmL⟩, hSt', hInv'⟩))

end

end LeanQbe.T.Examples.Sundance.Proofs.Check
