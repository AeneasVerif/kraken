/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.X25519_4Bio.ProtocolOrderEvStep

/-!
# Global 6-Window Projection, `x4TokOrder`, and Final FIFO2/3 Output (`ProtocolOrderSpec`)

Lifts the 6 kernel-verified local windows (`w1..w6`) from `ProtocolOrderWin` onto global `x4Toks`,
constructs `x4TokOrder : TokOrderSpec x4InitFifoLens x4Toks`, and proves exact final FIFO2/3
output extraction (`x4_done_fifo2_fifo3`) whenever Core 0 halts under arbitrary interleaving.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.X25519_4Bio

open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa

/-! ## 1. Base-Sum Identities & Generic Window-Embedding Lift -/

private theorem init_sum_push (f : FifoId) :
    x4InitFifoLens.get f + initPushTot 0 f + initPushTot 1 f + initPushTot 2 f +
      initPushTot 3 f = (x4BaseLad 0).get f := by
  rcases fin4_cases f with rfl | rfl | rfl | rfl <;> decide

private theorem init_sum_pop (f : FifoId) :
    initPopTot 0 f + initPopTot 1 f + initPopTot 2 f + initPopTot 3 f =
      (x4BaseLad 0).get f := by
  rcases fin4_cases f with rfl | rfl | rfl | rfl <;> decide

private theorem lad_sum_push (f : FifoId) :
    ladPushTot 0 f + ladPushTot 1 f + ladPushTot 2 f + ladPushTot 3 f =
      (⟨27, 35, 36, 44⟩ : Vec4 Nat).get f := by
  rcases fin4_cases f with rfl | rfl | rfl | rfl <;> decide

private theorem lad_sum_pop (f : FifoId) :
    ladPopTot 0 f + ladPopTot 1 f + ladPopTot 2 f + ladPopTot 3 f =
      (⟨27, 35, 36, 44⟩ : Vec4 Nat).get f := by
  rcases fin4_cases f with rfl | rfl | rfl | rfl <;> decide

private theorem fin_sum_push (f : FifoId) :
    finPushTot 0 f + finPushTot 1 f + finPushTot 2 f + finPushTot 3 f =
      (⟨16, 16, 8, 12⟩ : Vec4 Nat).get f := by
  rcases fin4_cases f with rfl | rfl | rfl | rfl <;> decide

private theorem fin_sum_pop (f : FifoId) :
    finPopTot 0 f + finPopTot 1 f + finPopTot 2 f + finPopTot 3 f =
      (⟨16, 16, 8, 8⟩ : Vec4 Nat).get f := by
  rcases fin4_cases f with rfl | rfl | rfl | rfl <;> decide

private theorem sg_sum_push (f : FifoId) :
    sgPushTot 0 f + sgPushTot 1 f + sgPushTot 2 f + sgPushTot 3 f =
      (⟨1, 4, 4, 5⟩ : Vec4 Nat).get f := by
  rcases fin4_cases f with rfl | rfl | rfl | rfl <;> decide

private theorem sg_sum_pop (f : FifoId) :
    sgPopTot 0 f + sgPopTot 1 f + sgPopTot 2 f + sgPopTot 3 f =
      (⟨1, 4, 4, 5⟩ : Vec4 Nat).get f := by
  rcases fin4_cases f with rfl | rfl | rfl | rfl <;> decide

private theorem sg18_sum_push (f : FifoId) :
    sg18PushTot 0 f + sg18PushTot 1 f + sg18PushTot 2 f + sg18PushTot 3 f =
      (⟨1, 4, 4, 1⟩ : Vec4 Nat).get f := by
  rcases fin4_cases f with rfl | rfl | rfl | rfl <;> decide

private theorem sg18_sum_pop (f : FifoId) :
    sg18PopTot 0 f + sg18PopTot 1 f + sg18PopTot 2 f + sg18PopTot 3 f =
      (⟨1, 4, 4, 5⟩ : Vec4 Nat).get f := by
  rcases fin4_cases f with rfl | rfl | rfl | rfl <;> decide

private theorem last_sum_push (f : FifoId) :
    countTokPush f (lastTpl 0) + countTokPush f (lastTpl 1) +
      countTokPush f (lastTpl 2) + countTokPush f (lastTpl 3) =
      (⟨9, 2, 10, 9⟩ : Vec4 Nat).get f := by
  rcases fin4_cases f with rfl | rfl | rfl | rfl <;> decide

private theorem last_sum_pop (f : FifoId) :
    countTokPop f (lastTpl 0) + countTokPop f (lastTpl 1) +
      countTokPop f (lastTpl 2) + countTokPop f (lastTpl 3) =
      (⟨9, 2, 2, 8⟩ : Vec4 Nat).get f := by
  rcases fin4_cases f with rfl | rfl | rfl | rfl <;> decide

private def vec4Sub (q s : Vec4 Nat) : Vec4 Nat :=
  ⟨q.e0 - s.e0, q.e1 - s.e1, q.e2 - s.e2, q.e3 - s.e3⟩

private theorem vec4Sub_get (q s : Vec4 Nat) (c : CoreId) :
    (vec4Sub q s).get c = q.get c - s.get c := by
  rcases fin4_cases c with rfl | rfl | rfl | rfl <;> rfl

/-- Generic push/pop index match lifted from any certified local window. -/
private theorem win_idx_lift {wToks : CoreId → List IoTok} {initP initG : Vec4 Nat}
    {wEdges : List CEdge} {passes : Nat} {cid : CoreId} {loK hiK : Nat}
    (hchk : checkWinToks wToks initP initG wEdges passes cid loK hiK = true)
    {q s B : Vec4 Nat} (_hge : ∀ c, s.get c ≤ q.get c)
    (hle : ∀ c, q.get c - s.get c ≤ (wToks c).length)
    (hE : ∀ e ∈ wEdges, e.2.1 ≤ (vec4Sub q s).get e.1 → e.2.2.2 ≤ (vec4Sub q s).get e.2.2.1)
    (hloK : loK ≤ q.get cid - s.get cid) (hhiK : q.get cid - s.get cid < hiK)
    (hkW : q.get cid - s.get cid < (wToks cid).length)
    (hkG : q.get cid < (x4Toks cid).length)
    (hTok :
      (∀ f idx, (x4Toks cid)[q.get cid]'hkG = .push f idx →
        ∃ i', (wToks cid)[q.get cid - s.get cid]'hkW = .push f i' ∧ idx = B.get f + i') ∧
      (∀ f idx, (x4Toks cid)[q.get cid]'hkG = .pushAny f idx →
        ∃ i', (wToks cid)[q.get cid - s.get cid]'hkW = .pushAny f i' ∧ idx = B.get f + i') ∧
      (∀ f idx, (x4Toks cid)[q.get cid]'hkG = .pop f idx →
        ∃ i', (wToks cid)[q.get cid - s.get cid]'hkW = .pop f i' ∧ idx = B.get f + i'))
    (hPush : ∀ f, totPush x4InitFifoLens x4Toks q f =
      B.get f + (initP.get f + countTokPush f ((wToks 0).take (q.e0 - s.e0)) +
        countTokPush f ((wToks 1).take (q.e1 - s.e1)) +
        countTokPush f ((wToks 2).take (q.e2 - s.e2)) +
        countTokPush f ((wToks 3).take (q.e3 - s.e3))))
    (hPop : ∀ f, totPop x4Toks q f =
      B.get f + (initG.get f + countTokPop f ((wToks 0).take (q.e0 - s.e0)) +
        countTokPop f ((wToks 1).take (q.e1 - s.e1)) +
        countTokPop f ((wToks 2).take (q.e2 - s.e2)) +
        countTokPop f ((wToks 3).take (q.e3 - s.e3)))) :
    match (x4Toks cid)[q.get cid]'hkG with
    | .push f idx | .pushAny f idx => totPush x4InitFifoLens x4Toks q f = idx
    | .pop f idx => totPop x4Toks q f = idx
    | _ => True := by
  have hS := checkWinToks_sound hchk (q := vec4Sub q s)
    (fun c => by rw [vec4Sub_get]; exact hle c) hE
    (by rw [vec4Sub_get]; exact hloK) (by rw [vec4Sub_get]; exact hhiK)
    (by rw [vec4Sub_get]; exact hkW)
  have hgetEq : (wToks cid)[(vec4Sub q s).get cid]'(by rw [vec4Sub_get]; exact hkW) =
      (wToks cid)[q.get cid - s.get cid]'hkW := by
    simp only [vec4Sub_get]
  rw [hgetEq] at hS
  dsimp only [vec4Sub] at hS
  cases htg : (x4Toks cid)[q.get cid]'hkG with
  | push f idx =>
    obtain ⟨i', hw, rfl⟩ := hTok.1 f idx htg
    rw [hw] at hS; dsimp only; rw [hPush f, hS]
  | pushAny f idx =>
    obtain ⟨i', hw, rfl⟩ := hTok.2.1 f idx htg
    rw [hw] at hS; dsimp only; rw [hPush f, hS]
  | pop f idx =>
    obtain ⟨i', hw, rfl⟩ := hTok.2.2 f idx htg
    rw [hw] at hS; dsimp only; rw [hPop f, hS]
  | _ => trivial

/-- Generic pop-edge closure lifted from any certified local window. -/
private theorem win_popEdge_lift {wToks : CoreId → List IoTok} {initP initG : Vec4 Nat}
    {wEdges activeEdges : List CEdge} {passes : Nat}
    (hchk : checkWinPopEdges wToks initP initG wEdges passes activeEdges = true)
    {q s B : Vec4 Nat} {a b : CoreId} {X Y : Nat}
    (hge : ∀ c, s.get c ≤ q.get c)
    (hle : ∀ c, q.get c - s.get c ≤ (wToks c).length)
    (hE : ∀ e ∈ wEdges, e.2.1 ≤ (vec4Sub q s).get e.1 → e.2.2.2 ≤ (vec4Sub q s).get e.2.2.1)
    (hXge : s.get a < X) (hYge : s.get b ≤ Y)
    (hmem : (a, X - s.get a, b, Y - s.get b) ∈ activeEdges)
    (hqa : q.get a + 1 = X)
    (hkW : X - s.get a - 1 < (wToks a).length)
    {f : FifoId} {i' : Nat} (hpopW : (wToks a)[X - s.get a - 1]'hkW = .pop f i')
    (hltG : totPop x4Toks q f < totPush x4InitFifoLens x4Toks q f)
    (hPush : totPush x4InitFifoLens x4Toks q f =
      B.get f + (initP.get f + countTokPush f ((wToks 0).take (q.e0 - s.e0)) +
        countTokPush f ((wToks 1).take (q.e1 - s.e1)) +
        countTokPush f ((wToks 2).take (q.e2 - s.e2)) +
        countTokPush f ((wToks 3).take (q.e3 - s.e3))))
    (hPop : totPop x4Toks q f =
      B.get f + (initG.get f + countTokPop f ((wToks 0).take (q.e0 - s.e0)) +
        countTokPop f ((wToks 1).take (q.e1 - s.e1)) +
        countTokPop f ((wToks 2).take (q.e2 - s.e2)) +
        countTokPop f ((wToks 3).take (q.e3 - s.e3)))) :
    Y ≤ q.get b := by
  have hYloc := checkWinPopEdges_sound hchk hmem (q := vec4Sub q s)
    (fun c => by rw [vec4Sub_get]; exact hle c) hE
    (by rw [vec4Sub_get]; omega) hkW hpopW
    (by rw [hPush, hPop] at hltG; dsimp only [vec4Sub]; omega)
  rw [vec4Sub_get] at hYloc
  have := hge b
  omega

/-! ## 2. Window Prefix-Count & Token-Lookup Equivalence Helpers -/

private theorem countTokPush_take_app2 (f : FifoId) (a b : List IoTok) (k : Nat) :
    countTokPush f ((a ++ b).take k) =
      if k ≤ a.length then countTokPush f (a.take k)
      else countTokPush f a + countTokPush f (b.take (k - a.length)) := by
  by_cases h : k ≤ a.length
  · simp only [h, ↓reduceIte, List.take_append_of_le_length h]
  · simp only [h, ↓reduceIte, List.take_append, countTokPush_append,
      List.take_of_length_le (Nat.le_of_not_le h)]

private theorem countTokPop_take_app2 (f : FifoId) (a b : List IoTok) (k : Nat) :
    countTokPop f ((a ++ b).take k) =
      if k ≤ a.length then countTokPop f (a.take k)
      else countTokPop f a + countTokPop f (b.take (k - a.length)) := by
  by_cases h : k ≤ a.length
  · simp only [h, ↓reduceIte, List.take_append_of_le_length h]
  · simp only [h, ↓reduceIte, List.take_append, countTokPop_append,
      List.take_of_length_le (Nat.le_of_not_le h)]

private theorem ladTpl_push_all (p : Nat) (cid : CoreId) (f : FifoId) :
    countTokPush f (ladTpl p cid) = ladPushTot cid f := by
  have h := ladTpl_push_parity p cid f (ladTpl p cid).length
  rw [List.take_length,
    List.take_of_length_le (by rw [ladTpl_len, ladTpl_len]; exact Nat.le_refl _)] at h
  exact h

private theorem ladTpl_pop_all (p : Nat) (cid : CoreId) (f : FifoId) :
    countTokPop f (ladTpl p cid) = ladPopTot cid f := by
  have h := ladTpl_pop_parity p cid f (ladTpl p cid).length
  rw [List.take_length,
    List.take_of_length_le (by rw [ladTpl_len, ladTpl_len]; exact Nat.le_refl _)] at h
  exact h

private theorem w1_len (c : CoreId) : (w1Toks c).length = x4LadStart c 2 := by
  simp only [w1Toks, List.length_append, List.length_map, initToks_len, ladTpl_len, x4LadStart]
  omega

private theorem w2_len (c : CoreId) : (w2Toks c).length = 3 * x4R c := by
  simp only [w2Toks, List.length_append, List.length_map, ladTpl_len]; omega

private theorem w3_len (c : CoreId) :
    (w3Toks c).length = 2 * x4R c + x4FinLen c + x4SgR c := by
  have hsg : (sgTpl true c).length = x4SgR c := by
    rcases fin4_cases c with rfl | rfl | rfl | rfl <;> decide
  have hfin : (finTpl c).length = x4FinLen c := by
    rcases fin4_cases c with rfl | rfl | rfl | rfl <;> decide
  simp only [w3Toks, List.length_append, List.length_map, ladTpl_len, hfin, hsg]; omega

private theorem w4_len (c : CoreId) :
    (w4Toks c).length = x4FinLen c + 2 * x4SgR c := by
  have hsg : (sgTpl true c).length = x4SgR c := by
    rcases fin4_cases c with rfl | rfl | rfl | rfl <;> decide
  have hfin : (finTpl c).length = x4FinLen c := by
    rcases fin4_cases c with rfl | rfl | rfl | rfl <;> decide
  simp only [w4Toks, List.length_append, List.length_map, hfin, hsg]; omega

private theorem w5_len (c : CoreId) : (w5Toks c).length = 3 * x4SgR c := by
  have hsg : (sgTpl true c).length = x4SgR c := by
    rcases fin4_cases c with rfl | rfl | rfl | rfl <;> decide
  simp only [w5Toks, List.length_append, List.length_map, hsg]; omega

private theorem w6_len (c : CoreId) :
    (w6Toks c).length = x4SgR c + (sgTpl false c).length + x4LastLen c := by
  have hsg : (sgTpl true c).length = x4SgR c := by
    rcases fin4_cases c with rfl | rfl | rfl | rfl <;> decide
  have hlast : (lastTpl c).length = x4LastLen c := by
    rcases fin4_cases c with rfl | rfl | rfl | rfl <;> decide
  simp only [w6Toks, List.length_append, List.length_map, hsg, hlast]

private theorem w1_counts (c : CoreId) (f : FifoId) {k : Nat} (hk : k ≤ x4LadStart c 2) :
    countTokPush f ((x4Toks c).take k) = countTokPush f ((w1Toks c).take k) ∧
    countTokPop f ((x4Toks c).take k) = countTokPop f ((w1Toks c).take k) := by
  have hRpos : 0 < x4R c := by rcases fin4_cases c with rfl | rfl | rfl | rfl <;> decide
  unfold w1Toks
  by_cases h0 : k ≤ x4L c
  · rw [x4Toks_take_push_init c f h0, x4Toks_take_pop_init c f h0, List.append_assoc,
      List.take_append_of_le_length (by rw [initToks_len]; exact h0)]
    exact ⟨rfl, rfl⟩
  · by_cases h1 : k ≤ x4LadStart c 1
    · have hkEq : k = x4LadStart c 0 + (k - x4L c) := by unfold x4LadStart; omega
      have hloc : k - x4L c ≤ x4R c := by unfold x4LadStart at h1; omega
      rw [hkEq, x4Toks_take_push_lad c f (r := 0) (by decide) hloc,
        x4Toks_take_pop_lad c f (r := 0) (by decide) hloc, ← hkEq]
      rw [List.append_assoc, countTokPush_take_app2, countTokPop_take_app2, initToks_len]
      simp only [h0, ↓reduceIte, initPushTot, initPopTot, Nat.mul_zero, Nat.add_zero]
      rw [List.take_append_of_le_length (by rw [List.length_map, ladTpl_len]; exact hloc),
        countTokPush_take_map_shiftTok, countTokPop_take_map_shiftTok]
      exact ⟨rfl, rfl⟩
    · have hkEq : k = x4LadStart c 1 + (k - x4LadStart c 1) := by omega
      have hloc : k - x4LadStart c 1 ≤ x4R c := by unfold x4LadStart at hk ⊢; omega
      rw [hkEq, x4Toks_take_push_lad c f (r := 1) (by decide) hloc,
        x4Toks_take_pop_lad c f (r := 1) (by decide) hloc, ← hkEq]
      rw [countTokPush_take_app2, countTokPop_take_app2]
      have hlen1 : (initToks c ++ (ladTpl 0 c).map (shiftTok ⟨8, 16, 8, 8⟩)).length =
          x4LadStart c 1 := by
        simp only [List.length_append, List.length_map, initToks_len, ladTpl_len, x4LadStart]
        omega
      rw [hlen1]
      simp only [h1, ↓reduceIte, countTokPush_append, countTokPop_append, countTokPush_map_shiftTok,
        countTokPop_map_shiftTok, initPushTot, initPopTot, ladPushTot, ladPopTot, Nat.mul_one,
        countTokPush_take_map_shiftTok, countTokPop_take_map_shiftTok, ladTpl_push_parity 1,
        ladTpl_pop_parity 1, and_self]

private theorem w2_counts (c : CoreId) (f : FifoId) {r k : Nat} (hr1 : 1 ≤ r) (hr2 : r ≤ 253)
    (hlo : x4LadStart c (r - 1) ≤ k) (hhi : k ≤ x4LadStart c (r + 2)) :
    countTokPush f ((x4Toks c).take k) =
      initPushTot c f + ladPushTot c f * (r - 1) +
        countTokPush f ((w2Toks c).take (k - x4LadStart c (r - 1))) ∧
    countTokPop f ((x4Toks c).take k) =
      initPopTot c f + ladPopTot c f * (r - 1) +
        countTokPop f ((w2Toks c).take (k - x4LadStart c (r - 1))) := by
  cases r with
  | zero => omega
  | succ r' =>
    simp only [Nat.add_sub_cancel] at hlo ⊢
    have hs1 : x4LadStart c (r' + 1) = x4LadStart c r' + x4R c := by
      unfold x4LadStart; rw [Nat.mul_succ]; omega
    have hs2 : x4LadStart c (r' + 2) = x4LadStart c r' + 2 * x4R c := by
      unfold x4LadStart; rw [Nat.mul_add]; omega
    have hs3 : x4LadStart c (r' + 1 + 2) = x4LadStart c r' + 3 * x4R c := by
      unfold x4LadStart; rw [show r' + 1 + 2 = r' + 3 by omega, Nat.mul_add]; omega
    unfold w2Toks
    by_cases h0 : k ≤ x4LadStart c (r' + 1)
    · have hloc : k - x4LadStart c r' ≤ x4R c := by omega
      have hkEq : k = x4LadStart c r' + (k - x4LadStart c r') := by omega
      rw [hkEq, x4Toks_take_push_lad c f (by omega) hloc, x4Toks_take_pop_lad c f (by omega) hloc,
        ← hkEq, List.append_assoc,
        List.take_append_of_le_length (by rw [ladTpl_len]; exact hloc)]
      exact ⟨rfl, rfl⟩
    · by_cases h1 : k ≤ x4LadStart c (r' + 2)
      · have hloc : k - x4LadStart c (r' + 1) ≤ x4R c := by omega
        have hkEq : k = x4LadStart c (r' + 1) + (k - x4LadStart c (r' + 1)) := by omega
        have hsub : k - x4LadStart c r' - x4R c = k - x4LadStart c (r' + 1) := by omega
        have hnotle : ¬(k - x4LadStart c r' ≤ x4R c) := by omega
        rw [hkEq, x4Toks_take_push_lad c f (by omega) hloc, x4Toks_take_pop_lad c f (by omega) hloc,
          ← hkEq, List.append_assoc, countTokPush_take_app2, countTokPop_take_app2, ladTpl_len]
        simp only [hnotle, ↓reduceIte, hsub]
        rw [List.take_append_of_le_length (by rw [List.length_map, ladTpl_len]; exact hloc),
          countTokPush_take_map_shiftTok, countTokPop_take_map_shiftTok,
          ladTpl_push_parity 1, ladTpl_pop_parity 1]
        have hmP : ladPushTot c f * (r' + 1) = ladPushTot c f * r' + ladPushTot c f :=
          Nat.mul_succ _ _
        have hmG : ladPopTot c f * (r' + 1) = ladPopTot c f * r' + ladPopTot c f :=
          Nat.mul_succ _ _
        have haP : countTokPush f (ladTpl 0 c) = ladPushTot c f := rfl
        have haG : countTokPop f (ladTpl 0 c) = ladPopTot c f := rfl
        rw [hmP, hmG, haP, haG]; exact ⟨by omega, by omega⟩
      · have hloc : k - x4LadStart c (r' + 2) ≤ x4R c := by omega
        have hkEq : k = x4LadStart c (r' + 2) + (k - x4LadStart c (r' + 2)) := by omega
        have hlen2 : (ladTpl 0 c ++ (ladTpl 1 c).map (shiftTok ⟨27, 35, 36, 44⟩)).length =
            2 * x4R c := by simp only [List.length_append, List.length_map, ladTpl_len]; omega
        have hnotle : ¬(k - x4LadStart c r' ≤ 2 * x4R c) := by omega
        have hsub : k - x4LadStart c r' - 2 * x4R c = k - x4LadStart c (r' + 2) := by omega
        rw [hkEq, x4Toks_take_push_lad c f (by omega) hloc, x4Toks_take_pop_lad c f (by omega) hloc,
          ← hkEq, countTokPush_take_app2, countTokPop_take_app2, hlen2]
        simp only [hnotle, ↓reduceIte, hsub, countTokPush_append, countTokPop_append,
          countTokPush_map_shiftTok, countTokPop_map_shiftTok, ladTpl_push_all 0, ladTpl_pop_all 0,
          ladTpl_push_all 1, ladTpl_pop_all 1,
          countTokPush_take_map_shiftTok, countTokPop_take_map_shiftTok]
        have hmP : ladPushTot c f * (r' + 2) =
            ladPushTot c f * r' + (ladPushTot c f + ladPushTot c f) := by
          rw [Nat.mul_add]; omega
        have hmG : ladPopTot c f * (r' + 2) =
            ladPopTot c f * r' + (ladPopTot c f + ladPopTot c f) := by
          rw [Nat.mul_add]; omega
        rw [hmP, hmG]; exact ⟨by omega, by omega⟩

private theorem sgTpl_true_len (c : CoreId) : (sgTpl true c).length = x4SgR c := by
  rcases fin4_cases c with rfl | rfl | rfl | rfl <;> decide

private theorem finTpl_len (c : CoreId) : (finTpl c).length = x4FinLen c := by
  rcases fin4_cases c with rfl | rfl | rfl | rfl <;> decide

private theorem lastTpl_len (c : CoreId) : (lastTpl c).length = x4LastLen c := by
  rcases fin4_cases c with rfl | rfl | rfl | rfl <;> decide

private theorem w3_counts (c : CoreId) (f : FifoId) {k : Nat}
    (hlo : x4LadStart c 253 ≤ k) (hhi : k ≤ x4SgPos c 1) :
    countTokPush f ((x4Toks c).take k) =
      initPushTot c f + ladPushTot c f * 253 +
        countTokPush f ((w3Toks c).take (k - x4LadStart c 253)) ∧
    countTokPop f ((x4Toks c).take k) =
      initPopTot c f + ladPopTot c f * 253 +
        countTokPop f ((w3Toks c).take (k - x4LadStart c 253)) := by
  have hs1 : x4LadStart c 254 = x4LadStart c 253 + x4R c := by unfold x4LadStart; omega
  have hs2 : x4FinStart c = x4LadStart c 253 + 2 * x4R c := by unfold x4FinStart x4LadStart; omega
  have hs3 : x4SgStart c = x4LadStart c 253 + 2 * x4R c + x4FinLen c := by
    unfold x4SgStart; omega
  unfold w3Toks
  by_cases h0 : k ≤ x4LadStart c 254
  · have hloc : k - x4LadStart c 253 ≤ x4R c := by omega
    have hkEq : k = x4LadStart c 253 + (k - x4LadStart c 253) := by omega
    rw [hkEq, x4Toks_take_push_lad c f (by decide) hloc, x4Toks_take_pop_lad c f (by decide) hloc,
      ← hkEq, List.append_assoc, List.append_assoc,
      List.take_append_of_le_length (by rw [ladTpl_len]; exact hloc),
      ladTpl_push_parity 1, ladTpl_pop_parity 1]
    exact ⟨rfl, rfl⟩
  · by_cases h1 : k ≤ x4FinStart c
    · have hloc : k - x4LadStart c 254 ≤ x4R c := by omega
      have hkEq : k = x4LadStart c 254 + (k - x4LadStart c 254) := by omega
      have hsub : k - x4LadStart c 253 - x4R c = k - x4LadStart c 254 := by omega
      have hnotle : ¬(k - x4LadStart c 253 ≤ x4R c) := by omega
      rw [hkEq, x4Toks_take_push_lad c f (by decide) hloc, x4Toks_take_pop_lad c f (by decide) hloc,
        ← hkEq, List.append_assoc, List.append_assoc, countTokPush_take_app2, countTokPop_take_app2,
        ladTpl_len]
      simp only [hnotle, ↓reduceIte, hsub, ladTpl_push_all 1, ladTpl_pop_all 1]
      rw [List.take_append_of_le_length (by rw [List.length_map, ladTpl_len]; exact hloc),
        countTokPush_take_map_shiftTok, countTokPop_take_map_shiftTok]
      exact ⟨by omega, by omega⟩
    · by_cases h2 : k ≤ x4SgStart c
      · have hloc : k - x4FinStart c ≤ x4FinLen c := by omega
        have hkEq : k = x4FinStart c + (k - x4FinStart c) := by omega
        have hlen2 : (ladTpl 1 c ++ (ladTpl 0 c).map (shiftTok ⟨27, 35, 36, 44⟩)).length =
            2 * x4R c := by simp only [List.length_append, List.length_map, ladTpl_len]; omega
        have hnotle : ¬(k - x4LadStart c 253 ≤ 2 * x4R c) := by omega
        have hsub : k - x4LadStart c 253 - 2 * x4R c = k - x4FinStart c := by omega
        rw [hkEq, x4Toks_take_push_fin c f hloc, x4Toks_take_pop_fin c f hloc, ← hkEq,
          List.append_assoc (ladTpl 1 c ++ _), countTokPush_take_app2, countTokPop_take_app2, hlen2]
        simp only [hnotle, ↓reduceIte, hsub, countTokPush_append, countTokPop_append,
          countTokPush_map_shiftTok, countTokPop_map_shiftTok, ladTpl_push_all 1, ladTpl_pop_all 1,
          ladTpl_push_all 0, ladTpl_pop_all 0]
        rw [List.take_append_of_le_length (by rw [List.length_map, finTpl_len]; exact hloc),
          countTokPush_take_map_shiftTok, countTokPop_take_map_shiftTok]
        exact ⟨by omega, by omega⟩
      · have hloc : k - x4SgStart c ≤ (sgRoundToks 0 c).length := by
          rw [sgRoundToks_len]; simp only [show (0 : Nat) < 18 by decide, ↓reduceIte]
          unfold x4SgPos at hhi; omega
        have hkEq : k = x4SgPos c 0 + (k - x4SgStart c) := by unfold x4SgPos; omega
        have hlen3 : (ladTpl 1 c ++ (ladTpl 0 c).map (shiftTok ⟨27, 35, 36, 44⟩) ++
            (finTpl c).map (shiftTok ⟨54, 70, 72, 88⟩)).length = 2 * x4R c + x4FinLen c := by
          simp only [List.length_append, List.length_map, ladTpl_len, finTpl_len]; omega
        have hnotle : ¬(k - x4LadStart c 253 ≤ 2 * x4R c + x4FinLen c) := by omega
        have hsub : k - x4LadStart c 253 - (2 * x4R c + x4FinLen c) = k - x4SgStart c := by omega
        rw [hkEq, x4Toks_take_push_sg c f (r := 0) (by decide) hloc,
          x4Toks_take_pop_sg c f (r := 0) (by decide) hloc, ← hkEq,
          countTokPush_take_app2, countTokPop_take_app2, hlen3]
        simp only [hnotle, ↓reduceIte, hsub, countTokPush_append, countTokPop_append,
          countTokPush_map_shiftTok, countTokPop_map_shiftTok, ladTpl_push_all 1, ladTpl_pop_all 1,
          ladTpl_push_all 0, ladTpl_pop_all 0,
          countTokPush_take_map_shiftTok, countTokPop_take_map_shiftTok, finPushTot, finPopTot,
          Nat.mul_zero, Nat.add_zero, show decide ((0 : Nat) < 18) = true from rfl]
        exact ⟨by omega, by omega⟩

private theorem w4_counts (c : CoreId) (f : FifoId) {k : Nat}
    (hlo : x4FinStart c ≤ k) (hhi : k ≤ x4SgPos c 2) :
    countTokPush f ((x4Toks c).take k) =
      initPushTot c f + ladPushTot c f * 255 +
        countTokPush f ((w4Toks c).take (k - x4FinStart c)) ∧
    countTokPop f ((x4Toks c).take k) =
      initPopTot c f + ladPopTot c f * 255 +
        countTokPop f ((w4Toks c).take (k - x4FinStart c)) := by
  unfold w4Toks
  by_cases h0 : k ≤ x4SgStart c
  · have hloc : k - x4FinStart c ≤ x4FinLen c := by unfold x4SgStart at h0; omega
    have hkEq : k = x4FinStart c + (k - x4FinStart c) := by omega
    rw [hkEq, x4Toks_take_push_fin c f hloc, x4Toks_take_pop_fin c f hloc, ← hkEq,
      List.append_assoc, List.take_append_of_le_length (by rw [finTpl_len]; exact hloc)]
    exact ⟨rfl, rfl⟩
  · by_cases h1 : k ≤ x4SgPos c 1
    · have hloc : k - x4SgStart c ≤ (sgRoundToks 0 c).length := by
        rw [sgRoundToks_len]; simp only [show (0 : Nat) < 18 by decide, ↓reduceIte]
        unfold x4SgPos at h1; omega
      have hkEq : k = x4SgPos c 0 + (k - x4SgStart c) := by unfold x4SgPos; omega
      have hnotle : ¬(k - x4FinStart c ≤ x4FinLen c) := by unfold x4SgStart at h0; omega
      have hsub : k - x4FinStart c - x4FinLen c = k - x4SgStart c := by unfold x4SgStart; omega
      rw [hkEq, x4Toks_take_push_sg c f (r := 0) (by decide) hloc,
        x4Toks_take_pop_sg c f (r := 0) (by decide) hloc, ← hkEq,
        List.append_assoc, countTokPush_take_app2, countTokPop_take_app2, finTpl_len]
      simp only [hnotle, ↓reduceIte, hsub, finPushTot, finPopTot, Nat.mul_zero, Nat.add_zero,
        show decide ((0 : Nat) < 18) = true from rfl]
      rw [List.take_append_of_le_length
        (by rw [List.length_map, sgTpl_true_len]; unfold x4SgPos at h1; omega),
        countTokPush_take_map_shiftTok, countTokPop_take_map_shiftTok]
      exact ⟨by omega, by omega⟩
    · have hloc : k - x4SgPos c 1 ≤ (sgRoundToks 1 c).length := by
        rw [sgRoundToks_len]; simp only [show (1 : Nat) < 18 by decide, ↓reduceIte]
        unfold x4SgPos at hhi ⊢; omega
      have hkEq : k = x4SgPos c 1 + (k - x4SgPos c 1) := by omega
      have hlen2 : (finTpl c ++ (sgTpl true c).map (shiftTok ⟨16, 16, 8, 8⟩)).length =
          x4FinLen c + x4SgR c := by
        simp only [List.length_append, List.length_map, finTpl_len, sgTpl_true_len]
      have hnotle : ¬(k - x4FinStart c ≤ x4FinLen c + x4SgR c) := by
        unfold x4SgPos at h1; unfold x4SgStart at h1; omega
      have hsub : k - x4FinStart c - (x4FinLen c + x4SgR c) = k - x4SgPos c 1 := by
        unfold x4SgPos x4SgStart; omega
      rw [hkEq, x4Toks_take_push_sg c f (r := 1) (by decide) hloc,
        x4Toks_take_pop_sg c f (r := 1) (by decide) hloc, ← hkEq,
        countTokPush_take_app2, countTokPop_take_app2, hlen2]
      simp only [hnotle, ↓reduceIte, hsub, countTokPush_append, countTokPop_append,
        countTokPush_map_shiftTok, countTokPop_map_shiftTok, finPushTot, finPopTot,
        sgPushTot, sgPopTot, Nat.mul_one, show decide ((1 : Nat) < 18) = true from rfl,
        countTokPush_take_map_shiftTok, countTokPop_take_map_shiftTok]
      exact ⟨by omega, by omega⟩

private theorem x4LastStart_eq (c : CoreId) :
    x4LastStart c = x4SgPos c 18 + (sgRoundToks 18 c).length := by
  rcases fin4_cases c with rfl | rfl | rfl | rfl <;> decide

private theorem sgRoundToks_18_le (c : CoreId) : (sgRoundToks 18 c).length ≤ x4SgR c := by
  rcases fin4_cases c with rfl | rfl | rfl | rfl <;> decide

private theorem sgTpl_false_take (c : CoreId) {loc : Nat} (h : loc ≤ (sgRoundToks 18 c).length) :
    (sgTpl false c).take loc = (sgTpl true c).take loc := by
  rcases fin4_cases c with rfl | rfl | rfl | rfl
  · rfl
  · have hloc : loc ≤ (sgTpl false 1).length := by
      have : (sgRoundToks 18 1).length = 7 := by decide
      have : (sgTpl false 1).length = 7 := rfl
      omega
    have hcat : sgTpl true 1 = sgTpl false 1 ++ (pushRange 3 5 4 ++ [.evSet 256#24]) := rfl
    rw [hcat, List.take_append_of_le_length hloc]
  · rfl
  · rfl

private theorem w5_counts (c : CoreId) (f : FifoId) {r k : Nat} (hr1 : 1 ≤ r) (hr2 : r ≤ 17)
    (hlo : x4SgPos c (r - 1) ≤ k) (hhi : k ≤ min (x4SgPos c (r + 2)) (x4LastStart c)) :
    countTokPush f ((x4Toks c).take k) =
      initPushTot c f + ladPushTot c f * 255 + finPushTot c f + sgPushTot c f * (r - 1) +
        countTokPush f ((w5Toks c).take (k - x4SgPos c (r - 1))) ∧
    countTokPop f ((x4Toks c).take k) =
      initPopTot c f + ladPopTot c f * 255 + finPopTot c f + sgPopTot c f * (r - 1) +
        countTokPop f ((w5Toks c).take (k - x4SgPos c (r - 1))) := by
  cases r with
  | zero => omega
  | succ r' =>
    simp only [Nat.add_sub_cancel] at hlo ⊢
    have hhi1 : k ≤ x4SgPos c (r' + 3) := Nat.le_trans hhi (Nat.min_le_left _ _)
    have hhi2 : k ≤ x4LastStart c := Nat.le_trans hhi (Nat.min_le_right _ _)
    have hs1 : x4SgPos c (r' + 1) = x4SgPos c r' + x4SgR c := by
      unfold x4SgPos; rw [Nat.mul_succ]; omega
    have hs2 : x4SgPos c (r' + 2) = x4SgPos c r' + 2 * x4SgR c := by
      unfold x4SgPos; rw [Nat.mul_add]; omega
    have hs3 : x4SgPos c (r' + 3) = x4SgPos c r' + 3 * x4SgR c := by
      unfold x4SgPos; rw [Nat.mul_add]; omega
    unfold w5Toks
    by_cases h0 : k ≤ x4SgPos c (r' + 1)
    · have hloc : k - x4SgPos c r' ≤ (sgRoundToks r' c).length := by
        rw [sgRoundToks_len]; simp only [show r' < 18 by omega, ↓reduceIte]; omega
      have hkEq : k = x4SgPos c r' + (k - x4SgPos c r') := by omega
      rw [hkEq, x4Toks_take_push_sg c f (by omega) hloc, x4Toks_take_pop_sg c f (by omega) hloc,
        ← hkEq, List.append_assoc,
        List.take_append_of_le_length (by rw [sgTpl_true_len]; omega)]
      simp only [show decide (r' < 18) = true by simp [show r' < 18 by omega], and_self]
    · by_cases h1 : k ≤ x4SgPos c (r' + 2)
      · have hloc : k - x4SgPos c (r' + 1) ≤ (sgRoundToks (r' + 1) c).length := by
          rw [sgRoundToks_len]; simp only [show r' + 1 < 18 by omega, ↓reduceIte]; omega
        have hkEq : k = x4SgPos c (r' + 1) + (k - x4SgPos c (r' + 1)) := by omega
        have hnotle : ¬(k - x4SgPos c r' ≤ x4SgR c) := by omega
        have hsub : k - x4SgPos c r' - x4SgR c = k - x4SgPos c (r' + 1) := by omega
        rw [hkEq, x4Toks_take_push_sg c f (by omega) hloc, x4Toks_take_pop_sg c f (by omega) hloc,
          ← hkEq, List.append_assoc, countTokPush_take_app2, countTokPop_take_app2, sgTpl_true_len]
        simp only [hnotle, ↓reduceIte, hsub, show decide (r' + 1 < 18) = true by simp [show r' + 1 <
          18 by omega]]
        rw [List.take_append_of_le_length (by rw [List.length_map, sgTpl_true_len]; omega),
          countTokPush_take_map_shiftTok, countTokPop_take_map_shiftTok]
        have hmP : sgPushTot c f * (r' + 1) = sgPushTot c f * r' + sgPushTot c f := Nat.mul_succ _ _
        have hmG : sgPopTot c f * (r' + 1) = sgPopTot c f * r' + sgPopTot c f := Nat.mul_succ _ _
        have haP : countTokPush f (sgTpl true c) = sgPushTot c f := rfl
        have haG : countTokPop f (sgTpl true c) = sgPopTot c f := rfl
        rw [hmP, hmG, haP, haG]; exact ⟨by omega, by omega⟩
      · have hloc : k - x4SgPos c (r' + 2) ≤ (sgRoundToks (r' + 2) c).length := by
          by_cases h18 : r' + 2 < 18
          · rw [sgRoundToks_len]; simp only [h18, ↓reduceIte]; omega
          · have hr18 : r' + 2 = 18 := by omega
            rw [hr18]; have := x4LastStart_eq c; omega
        have htake : (sgTpl (decide (r' + 2 < 18)) c).take (k - x4SgPos c (r' + 2)) =
            (sgTpl true c).take (k - x4SgPos c (r' + 2)) := by
          by_cases h18 : r' + 2 < 18
          · simp [h18]
          · have hr18 : r' + 2 = 18 := by omega
            simp only [h18, decide_false]
            exact sgTpl_false_take c (hr18 ▸ hloc)
        have hkEq : k = x4SgPos c (r' + 2) + (k - x4SgPos c (r' + 2)) := by omega
        have hlen2 : (sgTpl true c ++ (sgTpl true c).map (shiftTok ⟨1, 4, 4, 5⟩)).length =
            2 * x4SgR c := by simp only [List.length_append, List.length_map, sgTpl_true_len]; omega
        have hnotle : ¬(k - x4SgPos c r' ≤ 2 * x4SgR c) := by omega
        have hsub : k - x4SgPos c r' - 2 * x4SgR c = k - x4SgPos c (r' + 2) := by omega
        rw [hkEq, x4Toks_take_push_sg c f (by omega) hloc, x4Toks_take_pop_sg c f (by omega) hloc,
          ← hkEq, countTokPush_take_app2, countTokPop_take_app2, hlen2]
        simp only [hnotle, ↓reduceIte, hsub, countTokPush_append, countTokPop_append,
          countTokPush_map_shiftTok, countTokPop_map_shiftTok, htake,
          countTokPush_take_map_shiftTok, countTokPop_take_map_shiftTok]
        have hmP : sgPushTot c f * (r' + 2) =
            sgPushTot c f * r' + (sgPushTot c f + sgPushTot c f) := by
          rw [Nat.mul_add]; omega
        have hmG : sgPopTot c f * (r' + 2) =
            sgPopTot c f * r' + (sgPopTot c f + sgPopTot c f) := by
          rw [Nat.mul_add]; omega
        have haP : countTokPush f (sgTpl true c) = sgPushTot c f := rfl
        have haG : countTokPop f (sgTpl true c) = sgPopTot c f := rfl
        rw [hmP, hmG, haP, haG]; exact ⟨by omega, by omega⟩

private theorem w6_counts (c : CoreId) (f : FifoId) {k : Nat}
    (hlo : x4SgPos c 17 ≤ k) (hhi : k ≤ x4TotLen c) :
    countTokPush f ((x4Toks c).take k) =
      initPushTot c f + ladPushTot c f * 255 + finPushTot c f + sgPushTot c f * 17 +
        countTokPush f ((w6Toks c).take (k - x4SgPos c 17)) ∧
    countTokPop f ((x4Toks c).take k) =
      initPopTot c f + ladPopTot c f * 255 + finPopTot c f + sgPopTot c f * 17 +
        countTokPop f ((w6Toks c).take (k - x4SgPos c 17)) := by
  have h18 : x4SgPos c 18 = x4SgPos c 17 + x4SgR c := by unfold x4SgPos; omega
  have hlast : x4LastStart c = x4SgPos c 18 + (sgRoundToks 18 c).length := x4LastStart_eq c
  unfold w6Toks
  by_cases h0 : k ≤ x4SgPos c 18
  · have hloc : k - x4SgPos c 17 ≤ (sgRoundToks 17 c).length := by
      rw [sgRoundToks_len]; simp only [show (17 : Nat) < 18 by decide, ↓reduceIte]; omega
    have hkEq : k = x4SgPos c 17 + (k - x4SgPos c 17) := by omega
    rw [hkEq, x4Toks_take_push_sg c f (by decide) hloc, x4Toks_take_pop_sg c f (by decide) hloc,
      ← hkEq, List.append_assoc,
      List.take_append_of_le_length (by rw [sgTpl_true_len]; omega)]
    simp only [show decide ((17 : Nat) < 18) = true from rfl, and_self]
  · by_cases h1 : k ≤ x4LastStart c
    · have hloc : k - x4SgPos c 18 ≤ (sgRoundToks 18 c).length := by omega
      have hkEq : k = x4SgPos c 18 + (k - x4SgPos c 18) := by omega
      have hnotle : ¬(k - x4SgPos c 17 ≤ x4SgR c) := by omega
      have hsub : k - x4SgPos c 17 - x4SgR c = k - x4SgPos c 18 := by omega
      have hlen18 : (sgTpl false c).length = (sgRoundToks 18 c).length := by
        rw [sgRoundToks_eq_shift, List.length_map]; rfl
      rw [hkEq, x4Toks_take_push_sg c f (by decide) hloc, x4Toks_take_pop_sg c f (by decide) hloc,
        ← hkEq, List.append_assoc, countTokPush_take_app2, countTokPop_take_app2, sgTpl_true_len]
      simp only [hnotle, ↓reduceIte, hsub, show decide ((18 : Nat) < 18) = false from rfl]
      rw [List.take_append_of_le_length (by rw [List.length_map, hlen18]; exact hloc),
        countTokPush_take_map_shiftTok, countTokPop_take_map_shiftTok]
      have haP : countTokPush f (sgTpl true c) = sgPushTot c f := rfl
      have haG : countTokPop f (sgTpl true c) = sgPopTot c f := rfl
      rw [haP, haG]; exact ⟨by omega, by omega⟩
    · have hloc : k - x4LastStart c ≤ x4LastLen c := by unfold x4TotLen at hhi; omega
      have hkEq : k = x4LastStart c + (k - x4LastStart c) := by omega
      have hlen2 : (sgTpl true c ++ (sgTpl false c).map (shiftTok ⟨1, 4, 4, 5⟩)).length =
          x4LastStart c - x4SgPos c 17 := by
        have hlen18 : (sgTpl false c).length = (sgRoundToks 18 c).length := by
          rw [sgRoundToks_eq_shift, List.length_map]; rfl
        simp only [List.length_append, List.length_map, sgTpl_true_len, hlen18]; omega
      have hnotle : ¬(k - x4SgPos c 17 ≤ x4LastStart c - x4SgPos c 17) := by omega
      have hsub : k - x4SgPos c 17 - (x4LastStart c - x4SgPos c 17) = k - x4LastStart c := by omega
      rw [hkEq, x4Toks_take_push_last c f hloc, x4Toks_take_pop_last c f hloc, ← hkEq,
        countTokPush_take_app2, countTokPop_take_app2, hlen2]
      simp only [hnotle, ↓reduceIte, hsub, countTokPush_append, countTokPop_append,
        countTokPush_map_shiftTok, countTokPop_map_shiftTok,
        countTokPush_take_map_shiftTok, countTokPop_take_map_shiftTok]
      have haP : countTokPush f (sgTpl true c) = sgPushTot c f := rfl
      have haG : countTokPop f (sgTpl true c) = sgPopTot c f := rfl
      have hbP : countTokPush f (sgTpl false c) = sg18PushTot c f := rfl
      have hbG : countTokPop f (sgTpl false c) = sg18PopTot c f := rfl
      rw [haP, haG, hbP, hbG]; exact ⟨by omega, by omega⟩

/-! ## 3. Causal-Edge Lifting & Token Matching for All 6 Windows -/

private theorem lift_edge {q s : Vec4 Nat} {a b : CoreId} {X Y Xg Yg : Nat}
    (hge : ∀ c, s.get c ≤ q.get c)
    (hX : Xg = s.get a + X) (hY : Yg = s.get b + Y)
    (hC : Xg ≤ q.get a → Yg ≤ q.get b) :
    X ≤ (vec4Sub q s).get a → Y ≤ (vec4Sub q s).get b := by
  intro h
  rw [vec4Sub_get] at h ⊢
  have := hge a; have := hge b
  have h1 := hC (by omega)
  omega

private theorem initEdges_of_causal {q : Vec4 Nat} (hc : X4Causal q) :
    ∀ e ∈ initEdges, e.2.1 ≤ q.get e.1 → e.2.2.2 ≤ q.get e.2.2.1 := by
  intro e hm
  simp only [initEdges, List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hc with ⟨h1, h2, h3, h4, _⟩
  rcases hm with rfl | rfl | rfl | rfl
  · exact h1
  · exact h2
  · exact h3
  · exact h4

private theorem ladEdges_of_causal {q s : Vec4 Nat} (hc : X4Causal q) (hge : ∀ c, s.get c ≤ q.get c)
    {r o0 o1 o2 o3 : Nat} (hr : r < 255) (wE : Bool) (hw : wE = true → 0 < r)
    (ho0 : x4LadStart 0 r = s.e0 + o0) (ho1 : x4LadStart 1 r = s.e1 + o1)
    (ho2 : x4LadStart 2 r = s.e2 + o2) (ho3 : x4LadStart 3 r = s.e3 + o3) :
    ∀ e ∈ ladEdges o0 o1 o2 o3 wE,
      e.2.1 ≤ (vec4Sub q s).get e.1 → e.2.2.2 ≤ (vec4Sub q s).get e.2.2.1 := by
  have hL := hc.2.2.2.2.1 r hr
  rcases hL with ⟨e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12,
    e13, e14, e15, e16, e17, e18, e19, e20, e21, e22, e23, e24⟩
  have hS0 : x4LadStart 0 (r + 1) = s.e0 + (o0 + 74) := by simp [x4LadStart, x4R] at ho0 ⊢; omega
  have hS1 : x4LadStart 1 (r + 1) = s.e1 + (o1 + 61) := by simp [x4LadStart, x4R] at ho1 ⊢; omega
  have hS2 : x4LadStart 2 (r + 1) = s.e2 + (o2 + 73) := by simp [x4LadStart, x4R] at ho2 ⊢; omega
  have hS3 : x4LadStart 3 (r + 1) = s.e3 + (o3 + 89) := by simp [x4LadStart, x4R] at ho3 ⊢; omega
  intro e hm
  simp only [ladEdges, List.mem_append] at hm
  rcases hm with hm1 | hm2
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hm1
    rcases hm1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact lift_edge hge (by simp [Vec4.get]; omega) (by simp [Vec4.get]; omega) e1
    · exact lift_edge hge (by simp [Vec4.get]; omega) (by simp [Vec4.get]; omega) e2
    · exact lift_edge hge (by simp [Vec4.get]; omega) (by simp [Vec4.get]; omega) e3
    · exact lift_edge hge (by simp [Vec4.get]; omega) (by simp [Vec4.get]; omega) e4
    · exact lift_edge hge (by simp [Vec4.get]; omega) (by simp [Vec4.get]; omega) e5
    · exact lift_edge hge (by simp [Vec4.get]; omega) (by simp [Vec4.get]; omega) e6
    · exact lift_edge hge (by simp [Vec4.get]; omega) (by simp [Vec4.get]; omega) e7
    · exact lift_edge hge (by simp [Vec4.get]; omega) (by simp [Vec4.get]; omega) e8
    · exact lift_edge hge (by simp [Vec4.get]; omega) (by simp [Vec4.get]; omega) e9
    · exact lift_edge hge (by simp [Vec4.get]; omega) (by simp [Vec4.get]; omega) e10
    · exact lift_edge hge (by simp [Vec4.get]; omega) (by simp [Vec4.get]; omega) e11
    · exact lift_edge hge (by simp [Vec4.get]; omega) (by simp [Vec4.get]; omega) e12
    · exact lift_edge hge (by simp [Vec4.get]; omega) (by simp [Vec4.get]; omega) e13
    · exact lift_edge hge (by simp [Vec4.get]; omega) (by simp [Vec4.get]; omega) e14
    · exact lift_edge hge (by simp [Vec4.get]; omega) (by simp [Vec4.get]; omega) e15
    · exact lift_edge hge (by simp [Vec4.get]; omega) (by simp [Vec4.get]; omega) e16
    · exact lift_edge hge (by simp [Vec4.get]; omega) (by simp [Vec4.get]; omega) e17
    · exact lift_edge hge (by simp [Vec4.get]; omega) (by simp [Vec4.get]; omega) e18
    · exact lift_edge hge (by simp [Vec4.get]; omega) (by simp [Vec4.get]; omega) e19
    · exact lift_edge hge hS0 hS3 e20
    · exact lift_edge hge hS1 hS3 e21
    · exact lift_edge hge hS2 hS3 e22
  · cases wE with
    | false => simp at hm2
    | true =>
      have hpos := hw rfl
      simp only [↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at hm2
      rcases hm2 with rfl | rfl
      · exact lift_edge hge (by simp [Vec4.get]; omega) (by simp [Vec4.get]; omega) (e23 hpos)
      · exact lift_edge hge (by simp [Vec4.get]; omega) (by simp [Vec4.get]; omega) (e24 hpos)

private theorem finEdges_of_causal {q s : Vec4 Nat} (hc : X4Causal q) (hge : ∀ c, s.get c ≤ q.get c)
    {o0 o1 o2 o3 : Nat} (ho0 : x4FinStart 0 = s.e0 + o0) (ho1 : x4FinStart 1 = s.e1 + o1)
    (ho2 : x4FinStart 2 = s.e2 + o2) (ho3 : x4FinStart 3 = s.e3 + o3) :
    ∀ e ∈ finEdges o0 o1 o2 o3,
      e.2.1 ≤ (vec4Sub q s).get e.1 → e.2.2.2 ≤ (vec4Sub q s).get e.2.2.1 := by
  rcases hc with ⟨_, _, _, _, _, f1, f2, f3, f4, f5, _⟩
  intro e hm
  simp only [finEdges, List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl
  · exact lift_edge hge (by simp [Vec4.get]; omega) (by simp [Vec4.get]; omega) f1
  · exact lift_edge hge (by simp [Vec4.get]; omega) (by simp [Vec4.get]; omega) f2
  · exact lift_edge hge (by simp [Vec4.get]; omega) (by simp [Vec4.get]; omega) f3
  · exact lift_edge hge (by simp [Vec4.get]; omega) (by simp [Vec4.get]; omega) f4
  · exact lift_edge hge (by simp [Vec4.get]; omega) (by simp [Vec4.get]; omega) f5

private theorem sgEdges_of_causal {q s : Vec4 Nat} (hc : X4Causal q) (hge : ∀ c, s.get c ≤ q.get c)
    {r o0 o1 o2 prev1 : Nat} (hr : r < 19)
    (ho0 : x4SgPos 0 r = s.e0 + o0) (ho1 : x4SgPos 1 r = s.e1 + o1) (ho2 : x4SgPos 2 r = s.e2 + o2)
    (hprev : (r = 0 → x4SgStart 1 = s.e1 + prev1) ∧
      (0 < r → x4SgPos 1 (r - 1) + 12 = s.e1 + prev1)) :
    ∀ e ∈ sgEdges o0 o1 o2 prev1,
      e.2.1 ≤ (vec4Sub q s).get e.1 → e.2.2.2 ≤ (vec4Sub q s).get e.2.2.1 := by
  have hS := hc.2.2.2.2.2.2.2.2.2.2.2.1 r hr
  have hf6 := hc.2.2.2.2.2.2.2.2.2.2.1
  rcases hS with ⟨s1, s2, s3, s4, s5, s6⟩
  intro e hm
  simp only [sgEdges, List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl
  · by_cases hr0 : r = 0
    · subst hr0
      exact lift_edge hge (by simp [Vec4.get]; simp [x4SgPos] at ho2; omega) (hprev.1 rfl) hf6
    · exact lift_edge hge (by simp [Vec4.get]; omega) (hprev.2 (by omega)) (s1 (by omega))
  · exact lift_edge hge (by simp [Vec4.get]; omega) (by simp [Vec4.get]; omega) s2
  · exact lift_edge hge (by simp [Vec4.get]; omega) (by simp [Vec4.get]; omega) s3
  · exact lift_edge hge (by simp [Vec4.get]; omega) (by simp [Vec4.get]; omega) s4
  · exact lift_edge hge (by simp [Vec4.get]; omega) (by simp [Vec4.get]; omega) s5
  · exact lift_edge hge (by simp [Vec4.get]; omega) (by simp [Vec4.get]; omega) s6

private theorem lastEdges_of_causal {q s : Vec4 Nat} (hc : X4Causal q) (hge : ∀ c, s.get c ≤
    q.get c)
    {o0 o1 o2 : Nat} (ho0 : x4LastStart 0 = s.e0 + o0) (ho1 : x4LastStart 1 = s.e1 + o1)
    (ho2 : x4LastStart 2 = s.e2 + o2) :
    ∀ e ∈ lastEdges o0 o1 o2,
      e.2.1 ≤ (vec4Sub q s).get e.1 → e.2.2.2 ≤ (vec4Sub q s).get e.2.2.1 := by
  rcases hc.2.2.2.2.2.2.2.2.2.2.2.2 with ⟨l1, l2, l3, l4⟩
  intro e hm
  simp only [lastEdges, List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl
  · exact lift_edge hge (by simp [Vec4.get]; omega) (by simp [Vec4.get]; omega) l1
  · exact lift_edge hge (by simp [Vec4.get]; omega) (by simp [Vec4.get]; omega) l2
  · exact lift_edge hge (by simp [Vec4.get]; omega) (by simp [Vec4.get]; omega) l3
  · exact lift_edge hge (by simp [Vec4.get]; omega) (by simp [Vec4.get]; omega) l4

/-- Causal range bounds for any core `c` in `W1..W6`. -/
private theorem causal_lad_all_ge {q : Vec4 Nat} (hc : X4Causal q) {r : Nat} (hr : r < 255)
    {cid : CoreId} (h : x4LadStart cid (r + 1) ≤ q.get cid) :
    ∀ c : CoreId, x4LadStart c r ≤ q.get c := by
  have h3 : x4LadStart 3 (r + 1) ≤ q.e3 := by
    rcases fin4_cases cid with rfl | rfl | rfl | rfl
    · exact x4Causal_lad_ge3_of_c0 hc hr h
    · exact x4Causal_lad_ge3_of_c1 hc hr h
    · exact x4Causal_lad_ge3_of_c2 hc hr h
    · exact h
  have ⟨h0, h1, h2⟩ := x4Causal_lad_c3_to_all hc hr h3
  intro c
  rcases fin4_cases c with rfl | rfl | rfl | rfl
  · change x4LadStart 0 r ≤ q.e0; omega
  · change x4LadStart 1 r ≤ q.e1; omega
  · change x4LadStart 2 r ≤ q.e2; omega
  · change x4LadStart 3 r ≤ q.e3; simp [x4LadStart, x4R] at h3 ⊢; omega

private theorem causal_sg_all_ge {q : Vec4 Nat} (hc : X4Causal q) {r : Nat} (hr : r < 19)
    {cid : CoreId} (h : (cid = 0 ∧ x4SgPos 0 (r + 1) ≤ q.e0) ∨
      (cid = 1 ∧ x4SgPos 1 (r + 1) ≤ q.e1) ∨ (cid = 2 ∧ x4SgPos 2 (r + 1) ≤ q.e2)) :
    x4SgPos 0 r ≤ q.e0 ∧ x4SgPos 1 r ≤ q.e1 ∧ x4SgPos 2 r ≤ q.e2 ∧ x4TotLen 3 ≤ q.e3 := by
  have hS := hc.2.2.2.2.2.2.2.2.2.2.2.1 r hr
  have hFrom0 : x4SgPos 0 r + 10 ≤ q.e0 →
      x4SgPos 0 r ≤ q.e0 ∧ x4SgPos 1 r ≤ q.e1 ∧ x4SgPos 2 r ≤ q.e2 ∧ x4TotLen 3 ≤ q.e3 :=
        fun h0 => by
    have h1 := hS.2.2.2.1 (by omega)
    have h2 := hS.2.2.2.2.1 h0
    have h3 := (x4Causal_sgStart_c0_to_all hc (by unfold x4SgPos at h0; omega)).2.2
    exact ⟨by omega, by omega, by omega, h3⟩
  rcases h with ⟨rfl, h0⟩ | ⟨rfl, h1⟩ | ⟨rfl, h2⟩
  · exact hFrom0 (by simp [x4SgPos, x4SgR] at h0 ⊢; omega)
  · have h0 := hS.2.2.2.2.2 (by simp [x4SgPos, x4SgR] at h1 ⊢; omega)
    exact hFrom0 (by omega)
  · have h0 := hS.2.2.1 (by simp [x4SgPos, x4SgR] at h2 ⊢; omega)
    have h1 : x4SgPos 1 r ≤ q.e1 := by
      by_cases hr0 : r = 0
      · subst hr0; exact hc.2.2.2.2.2.2.2.2.2.2.1 (by simp [x4SgPos, x4SgR] at h2 ⊢; omega)
      · have := hS.1 (by omega) (by simp [x4SgPos, x4SgR] at h2 ⊢; omega)
        simp [x4SgPos, x4SgR] at this ⊢; omega
    have h3 := (x4Causal_sgStart_c0_to_all hc (by unfold x4SgPos at h0; omega)).2.2
    exact ⟨by omega, h1, by simp [x4SgPos, x4SgR] at h2 ⊢; omega, h3⟩

/-- Combined token-index and pop-edge lift from a single certified local window. -/
private theorem win_both_lift {wToks : CoreId → List IoTok} {initP initG : Vec4 Nat}
    {wEdges activeEdges : List CEdge} {passes : Nat} {cid : CoreId} {loK hiK : Nat}
    (hTokCert : checkWinToks wToks initP initG wEdges passes cid loK hiK = true)
    (hEdgeCert : checkWinPopEdges wToks initP initG wEdges passes activeEdges = true)
    {q s B : Vec4 Nat} (hge : ∀ c, s.get c ≤ q.get c)
    (hle : ∀ c, q.get c - s.get c ≤ (wToks c).length)
    (hE : ∀ e ∈ wEdges, e.2.1 ≤ (vec4Sub q s).get e.1 → e.2.2.2 ≤ (vec4Sub q s).get e.2.2.1)
    (hloK : loK ≤ q.get cid - s.get cid) (hhiK : q.get cid - s.get cid < hiK)
    (hkW : q.get cid - s.get cid < (wToks cid).length)
    (hkG : q.get cid < (x4Toks cid).length)
    (hTok :
      (∀ f idx, (x4Toks cid)[q.get cid]'hkG = .push f idx →
        ∃ i', (wToks cid)[q.get cid - s.get cid]'hkW = .push f i' ∧ idx = B.get f + i') ∧
      (∀ f idx, (x4Toks cid)[q.get cid]'hkG = .pushAny f idx →
        ∃ i', (wToks cid)[q.get cid - s.get cid]'hkW = .pushAny f i' ∧ idx = B.get f + i') ∧
      (∀ f idx, (x4Toks cid)[q.get cid]'hkG = .pop f idx →
        ∃ i', (wToks cid)[q.get cid - s.get cid]'hkW = .pop f i' ∧ idx = B.get f + i'))
    (hPush : ∀ f, totPush x4InitFifoLens x4Toks q f =
      B.get f + (initP.get f + countTokPush f ((wToks 0).take (q.e0 - s.e0)) +
        countTokPush f ((wToks 1).take (q.e1 - s.e1)) +
        countTokPush f ((wToks 2).take (q.e2 - s.e2)) +
        countTokPush f ((wToks 3).take (q.e3 - s.e3))))
    (hPop : ∀ f, totPop x4Toks q f =
      B.get f + (initG.get f + countTokPop f ((wToks 0).take (q.e0 - s.e0)) +
        countTokPop f ((wToks 1).take (q.e1 - s.e1)) +
        countTokPop f ((wToks 2).take (q.e2 - s.e2)) +
        countTokPop f ((wToks 3).take (q.e3 - s.e3))))
    (hMem : ∀ b Y, X4PopEdge cid (q.get cid + 1) b Y →
      s.get b ≤ Y ∧ (cid, q.get cid + 1 - s.get cid, b, Y - s.get b) ∈ activeEdges) :
    (match (x4Toks cid)[q.get cid]'hkG with
     | .push f idx | .pushAny f idx => totPush x4InitFifoLens x4Toks q f = idx
     | .pop f idx => totPop x4Toks q f = idx
     | _ => True) ∧
    (∀ f idx, (x4Toks cid)[q.get cid]'hkG = .pop f idx →
      totPop x4Toks q f < totPush x4InitFifoLens x4Toks q f →
      ∀ b Y, X4PopEdge cid (q.get cid + 1) b Y → Y ≤ q.get b) := by
  refine ⟨win_idx_lift hTokCert hge hle hE hloK hhiK hkW hkG hTok hPush hPop,
    fun f idx hpopG hlt b Y he => ?_⟩
  obtain ⟨i', hpopW, _⟩ := hTok.2.2 f idx hpopG
  obtain ⟨hYge, hmem⟩ := hMem b Y he
  have hsubEq : q.get cid + 1 - s.get cid - 1 = q.get cid - s.get cid := by
    have := hge cid; omega
  exact win_popEdge_lift hEdgeCert hge hle hE (by have := hge cid; omega) hYge hmem rfl
    (by rw [hsubEq]; exact hkW) (by simp only [hsubEq]; exact hpopW) hlt (hPush f) (hPop f)

private theorem shiftTok_rel {B D : Vec4 Nat} {t1 t2 : IoTok}
    (hEq : (∀ f i, t1 = .push f i → t2 = .push f i) ∧
      (∀ f i, t1 = .pushAny f i → t2 = .pushAny f i) ∧
      (∀ f i, t1 = .pop f i → t2 = .pop f i)) :
    (∀ f idx, shiftTok ⟨B.e0 + D.e0, B.e1 + D.e1, B.e2 + D.e2, B.e3 + D.e3⟩ t1 = .push f idx →
      ∃ i', shiftTok D t2 = .push f i' ∧ idx = B.get f + i') ∧
    (∀ f idx, shiftTok ⟨B.e0 + D.e0, B.e1 + D.e1, B.e2 + D.e2, B.e3 + D.e3⟩ t1 = .pushAny f idx →
      ∃ i', shiftTok D t2 = .pushAny f i' ∧ idx = B.get f + i') ∧
    (∀ f idx, shiftTok ⟨B.e0 + D.e0, B.e1 + D.e1, B.e2 + D.e2, B.e3 + D.e3⟩ t1 = .pop f idx →
      ∃ i', shiftTok D t2 = .pop f i' ∧ idx = B.get f + i') := by
  have hBD : ∀ f : FifoId,
      (⟨B.e0 + D.e0, B.e1 + D.e1, B.e2 + D.e2, B.e3 + D.e3⟩ : Vec4 Nat).get f =
        B.get f + D.get f := fun f => by rcases fin4_cases f with rfl | rfl | rfl | rfl <;> rfl
  refine ⟨fun f idx h => ?_, fun f idx h => ?_, fun f idx h => ?_⟩
  · cases t1 with
    | push f' i' =>
      simp only [shiftTok, IoTok.push.injEq] at h
      rcases h with ⟨rfl, rfl⟩
      rw [hEq.1 f' i' rfl]
      exact ⟨D.get f' + i', rfl, by rw [hBD]; omega⟩
    | _ => simp [shiftTok] at h
  · cases t1 with
    | pushAny f' i' =>
      simp only [shiftTok, IoTok.pushAny.injEq] at h
      rcases h with ⟨rfl, rfl⟩
      rw [hEq.2.1 f' i' rfl]
      exact ⟨D.get f' + i', rfl, by rw [hBD]; omega⟩
    | _ => simp [shiftTok] at h
  · cases t1 with
    | pop f' i' =>
      simp only [shiftTok, IoTok.pop.injEq] at h
      rcases h with ⟨rfl, rfl⟩
      rw [hEq.2.2 f' i' rfl]
      exact ⟨D.get f' + i', rfl, by rw [hBD]; omega⟩
    | _ => simp [shiftTok] at h

private theorem id_rel {B : Vec4 Nat} {t : IoTok} :
    (∀ f idx, shiftTok B t = .push f idx → ∃ i', t = .push f i' ∧ idx = B.get f + i') ∧
    (∀ f idx, shiftTok B t = .pushAny f idx → ∃ i', t = .pushAny f i' ∧ idx = B.get f + i') ∧
    (∀ f idx, shiftTok B t = .pop f idx → ∃ i', t = .pop f i' ∧ idx = B.get f + i') := by
  refine ⟨fun f idx h => ?_, fun f idx h => ?_, fun f idx h => ?_⟩ <;>
    cases t <;> simp only [shiftTok, IoTok.push.injEq, IoTok.pushAny.injEq, IoTok.pop.injEq] at h
  all_goals try (rcases h with ⟨rfl, rfl⟩; exact ⟨_, rfl, rfl⟩)
  all_goals contradiction

private theorem getElem_mid {α : Type} {a b c : List α} {i : Nat}
    (ha : a.length ≤ i) (hb : i < a.length + b.length)
    (h1 : i < (a ++ b ++ c).length) (h2 : i - a.length < b.length) :
    (a ++ b ++ c)[i]'h1 = b[i - a.length]'h2 := by
  have hlt : i < (a ++ b).length := by rw [List.length_append]; exact hb
  rw [List.getElem_append_left hlt, List.getElem_append_right ha]

private theorem vec4Zero_get (c : CoreId) : (⟨0, 0, 0, 0⟩ : Vec4 Nat).get c = 0 := by
  rcases fin4_cases c with rfl | rfl | rfl | rfl <;> rfl

private theorem x4LadStart_add (c : CoreId) (a b : Nat) :
    x4LadStart c (a + b) = x4LadStart c a + b * x4R c := by
  unfold x4LadStart; rw [Nat.mul_add, Nat.mul_comm (x4R c) b]; omega

private theorem x4SgPos_add (c : CoreId) (a b : Nat) :
    x4SgPos c (a + b) = x4SgPos c a + b * x4SgR c := by
  unfold x4SgPos; rw [Nat.mul_add, Nat.mul_comm (x4SgR c) b]; omega

private abbrev X4WinStepGoal (q : Vec4 Nat) (cid : CoreId) (hk : q.get cid < (x4Toks cid).length) :
    Prop :=
  (match (x4Toks cid)[q.get cid]'hk with
   | .push f idx | .pushAny f idx => totPush x4InitFifoLens x4Toks q f = idx
   | .pop f idx => totPop x4Toks q f = idx
   | _ => True) ∧
  (∀ f idx, (x4Toks cid)[q.get cid]'hk = .pop f idx →
    totPop x4Toks q f < totPush x4InitFifoLens x4Toks q f →
    ∀ b Y, X4PopEdge cid (q.get cid + 1) b Y → Y ≤ q.get b)

private theorem w1_step {q : Vec4 Nat} (hc : X4Causal q) {cid : CoreId}
    (hk : q.get cid < (x4Toks cid).length) (hact : q.get cid < x4LadStart cid 1) :
    X4WinStepGoal q cid hk := by
  have hle : ∀ c, q.get c ≤ x4LadStart c 2 := fun c => Classical.byContradiction fun hgt => by
    have hge2 : x4LadStart c (1 + 1) ≤ q.get c := Nat.le_of_lt (Nat.lt_of_not_ge hgt)
    have := causal_lad_all_ge hc (r := 1) (by decide) hge2 cid; omega
  have hcert : checkWinToks w1Toks ⟨8, 8, 0, 0⟩ ⟨0, 0, 0, 0⟩ w1Edges 6 cid 0 (x4LadStart cid 1) =
      true := by
    rcases fin4_cases cid with rfl | rfl | rfl | rfl
    · exact w1_toks_cert.1
    · exact w1_toks_cert.2.1
    · exact w1_toks_cert.2.2.1
    · exact w1_toks_cert.2.2.2
  have h0 : ∀ c, (⟨0, 0, 0, 0⟩ : Vec4 Nat).get c ≤ q.get c := fun c => by
    rw [vec4Zero_get]; exact Nat.zero_le _
  have hE : ∀ e ∈ w1Edges, e.2.1 ≤ (vec4Sub q ⟨0, 0, 0, 0⟩).get e.1 →
      e.2.2.2 ≤ (vec4Sub q ⟨0, 0, 0, 0⟩).get e.2.2.1 := by
    intro e hm
    simp only [w1Edges, List.mem_append] at hm
    rcases hm with (hm1 | hm2) | hm3
    · have hsub : vec4Sub q ⟨0, 0, 0, 0⟩ = q := by rcases q with ⟨_, _, _, _⟩; rfl
      rw [hsub]; exact initEdges_of_causal hc e hm1
    · exact ladEdges_of_causal hc h0 (r := 0) (by decide) false (fun h => by cases h)
        rfl rfl rfl rfl e hm2
    · exact ladEdges_of_causal hc h0 (r := 1) (by decide) true (fun _ => by decide)
        rfl rfl rfl rfl e hm3
  have hkW : q.get cid - (⟨0, 0, 0, 0⟩ : Vec4 Nat).get cid < (w1Toks cid).length := by
    rw [w1_len, vec4Zero_get]
    have : x4LadStart cid 1 ≤ x4LadStart cid 2 := by unfold x4LadStart; omega
    omega
  refine win_both_lift (s := ⟨0, 0, 0, 0⟩) (B := ⟨0, 0, 0, 0⟩) hcert w1_edges_cert
    h0 (fun c => by rw [w1_len, vec4Zero_get]; have := hle c; omega) hE
    (Nat.zero_le _) (by rw [vec4Zero_get, Nat.sub_zero]; exact hact) hkW hk ?_ ?_ ?_ ?_
  · have hzero : (⟨0, 0, 0, 0⟩ : Vec4 Nat).get cid = 0 := by
      rcases fin4_cases cid with rfl | rfl | rfl | rfl <;> rfl
    have hgetZ : (w1Toks cid)[q.get cid - (⟨0, 0, 0, 0⟩ : Vec4 Nat).get cid]'hkW =
        (w1Toks cid)[q.get cid]'(by simpa [hzero] using hkW) := by simp only [hzero, Nat.sub_zero]
    rw [hgetZ]
    by_cases hI : q.get cid < x4L cid
    · rw [x4Toks_getElem_init cid hI hk]
      have hwI : (w1Toks cid)[q.get cid]'(by simpa [hzero] using hkW) =
          (initToks cid)[q.get cid]'(by rw [initToks_len]; exact hI) := by
        unfold w1Toks
        rw [List.getElem_append_left (by simp only [List.length_append, initToks_len]; omega),
          List.getElem_append_left (by rw [initToks_len]; exact hI)]
      rw [hwI]
      refine ⟨fun f idx h => ⟨idx, h, by rw [vec4Zero_get, Nat.zero_add]⟩,
        fun f idx h => ⟨idx, h, by rw [vec4Zero_get, Nat.zero_add]⟩,
        fun f idx h => ⟨idx, h, by rw [vec4Zero_get, Nat.zero_add]⟩⟩
    · have hloc : q.get cid - x4L cid < x4R cid := by unfold x4LadStart at hact; omega
      have hkeq : q.get cid = x4LadStart cid 0 + (q.get cid - x4L cid) := by
        unfold x4LadStart; omega
      have hG : (x4Toks cid)[q.get cid]'hk =
          shiftTok (x4BaseLad 0) ((ladTpl 254 cid)[q.get cid -
            x4L cid]'(by rw [ladTpl_len]; exact hloc)) := by
        have h1 : (x4Toks cid)[q.get cid]'hk = (x4Toks cid)[x4LadStart cid 0 + (q.get cid -
          x4L cid)]'(hkeq ▸ hk) := by
          simp only [← hkeq]
        rw [h1, x4Toks_getElem_lad cid (r := 0) (by decide) hloc _]
      have hW : (w1Toks cid)[q.get cid]'(by simpa [hzero] using hkW) =
          shiftTok ⟨8, 16, 8, 8⟩ ((ladTpl 0 cid)[q.get cid -
            x4L cid]'(by rw [ladTpl_len]; exact hloc)) := by
        unfold w1Toks
        rw [getElem_mid (by rw [initToks_len]; omega)
          (by rw [initToks_len, List.length_map, ladTpl_len]; omega) _
          (by rw [initToks_len, List.length_map, ladTpl_len]; exact hloc)]
        simp only [initToks_len, List.getElem_map]
      rw [hG, hW]
      exact shiftTok_rel (B := ⟨0, 0, 0, 0⟩) (D := ⟨8, 16, 8, 8⟩)
        (ladTpl_pushPop_eq 254 0 cid _ _ _)
  · intro f
    have h0 := (w1_counts 0 f (hle 0)).1; have h1 := (w1_counts 1 f (hle 1)).1
    have h2 := (w1_counts 2 f (hle 2)).1; have h3 := (w1_counts 3 f (hle 3)).1
    unfold totPush
    change x4InitFifoLens.get f + countTokPush f ((x4Toks 0).take (q.get 0)) +
      countTokPush f ((x4Toks 1).take (q.get 1)) + countTokPush f ((x4Toks 2).take (q.get 2)) +
      countTokPush f ((x4Toks 3).take (q.get 3)) = _
    rw [vec4Zero_get, Nat.zero_add, h0, h1, h2, h3]; rfl
  · intro f
    have h0 := (w1_counts 0 f (hle 0)).2; have h1 := (w1_counts 1 f (hle 1)).2
    have h2 := (w1_counts 2 f (hle 2)).2; have h3 := (w1_counts 3 f (hle 3)).2
    unfold totPop
    change countTokPop f ((x4Toks 0).take (q.get 0)) + countTokPop f ((x4Toks 1).take (q.get 1)) +
      countTokPop f ((x4Toks 2).take (q.get 2)) + countTokPop f ((x4Toks 3).take (q.get 3)) = _
    rw [vec4Zero_get, Nat.zero_add, Nat.zero_add, h0, h1, h2, h3]; rfl
  · intro b Y he
    have hsz : (⟨0, 0, 0, 0⟩ : Vec4 Nat).get cid = 0 := by
      rcases fin4_cases cid with rfl | rfl | rfl | rfl <;> rfl
    have hsb : (⟨0, 0, 0, 0⟩ : Vec4 Nat).get b = 0 := by
      rcases fin4_cases b with rfl | rfl | rfl | rfl <;> rfl
    refine ⟨by omega, ?_⟩
    rw [hsz, hsb, Nat.sub_zero, Nat.sub_zero]
    rcases he with ⟨rfl, hX, rfl, rfl⟩ | ⟨rfl, hX, rfl, rfl⟩ | ⟨rfl, hX, rfl, rfl⟩ |
      ⟨r, hr, hL⟩ | ⟨rfl, hX, rfl, rfl⟩ | ⟨rfl, hX, rfl, rfl⟩ | ⟨rfl, hX, rfl, rfl⟩ |
      ⟨rfl, hX, rfl, rfl⟩ | ⟨r, hr, hS⟩ | ⟨rfl, hX, rfl, rfl⟩ | ⟨rfl, hX, rfl, rfl⟩ |
      ⟨rfl, hX, rfl, rfl⟩ | ⟨rfl, hX, rfl, rfl⟩
    · rw [hX]; decide
    · rw [hX]; decide
    · rw [hX]; decide
    · have hr0 : r = 0 := by
        rcases hL with ⟨rfl, hX, rfl, rfl⟩ | ⟨rfl, hX, rfl, rfl⟩ | ⟨rfl, hX, rfl, rfl⟩ |
          ⟨rfl, hX, rfl, rfl⟩ | ⟨rfl, hX, rfl, rfl⟩ | ⟨rfl, hX, rfl, rfl⟩ |
          ⟨rfl, hX, rfl, rfl⟩ | ⟨rfl, hX, rfl, rfl⟩ | ⟨rfl, hX, rfl, rfl⟩ |
          ⟨rfl, hX, rfl, rfl⟩ | ⟨rfl, hX, rfl, rfl⟩ | ⟨rfl, hX, rfl, rfl⟩ |
          ⟨rfl, hX, rfl, rfl⟩ | ⟨rfl, hX, rfl, rfl⟩ | ⟨_, rfl, hX, rfl, rfl⟩ |
          ⟨_, rfl, hX, rfl, rfl⟩ <;> (simp [x4LadStart, x4L, x4R] at hact hX; omega)
      subst hr0
      rcases hL with ⟨rfl, hX, rfl, rfl⟩ | ⟨rfl, hX, rfl, rfl⟩ | ⟨rfl, hX, rfl, rfl⟩ |
        ⟨rfl, hX, rfl, rfl⟩ | ⟨rfl, hX, rfl, rfl⟩ | ⟨rfl, hX, rfl, rfl⟩ |
        ⟨rfl, hX, rfl, rfl⟩ | ⟨rfl, hX, rfl, rfl⟩ | ⟨rfl, hX, rfl, rfl⟩ |
        ⟨rfl, hX, rfl, rfl⟩ | ⟨rfl, hX, rfl, rfl⟩ | ⟨rfl, hX, rfl, rfl⟩ |
        ⟨rfl, hX, rfl, rfl⟩ | ⟨rfl, hX, rfl, rfl⟩ | ⟨hpos, _⟩ | ⟨hpos, _⟩
      all_goals try omega
      all_goals (rw [hX]; decide)
    all_goals (try (rcases hS with ⟨rfl, hX, rfl, rfl⟩ | ⟨rfl, hX, rfl, rfl⟩ | ⟨rfl, hX, rfl, rfl⟩))
    all_goals (exfalso; simp [x4LastStart, x4SgPos, x4SgStart, x4FinStart, x4LadStart,
      x4L, x4R, x4FinLen, x4SgR] at hact hX; omega)

private theorem lad_popEdge_mem {cid b : CoreId} {r X Y : Nat} {s : Vec4 Nat}
    (ho0 : x4LadStart 0 r = s.e0 + 74) (ho1 : x4LadStart 1 r = s.e1 + 61)
    (ho2 : x4LadStart 2 r = s.e2 + 73) (ho3 : x4LadStart 3 r = s.e3 + 89)
    (hL : (cid = 0 ∧ X = x4LadStart 0 r + 17 ∧ b = 2 ∧ Y = x4LadStart 2 r + 16) ∨
      (cid = 1 ∧ X = x4LadStart 1 r + 17 ∧ b = 3 ∧ Y = x4LadStart 3 r + 16) ∨
      (cid = 3 ∧ X = x4LadStart 3 r + 17 ∧ b = 1 ∧ Y = x4LadStart 1 r + 16) ∨
      (cid = 0 ∧ X = x4LadStart 0 r + 19 ∧ b = 1 ∧ Y = x4LadStart 1 r + 19) ∨
      (cid = 2 ∧ X = x4LadStart 2 r + 18 ∧ b = 3 ∧ Y = x4LadStart 3 r + 19) ∨
      (cid = 3 ∧ X = x4LadStart 3 r + 34 ∧ b = 2 ∧ Y = x4LadStart 2 r + 32) ∨
      (cid = 2 ∧ X = x4LadStart 2 r + 41 ∧ b = 0 ∧ Y = x4LadStart 0 r + 43) ∨
      (cid = 1 ∧ X = x4LadStart 1 r + 59 ∧ b = 0 ∧ Y = x4LadStart 0 r + 51) ∨
      (cid = 3 ∧ X = x4LadStart 3 r + 44 ∧ b = 2 ∧ Y = x4LadStart 2 r + 43) ∨
      (cid = 3 ∧ X = x4LadStart 3 r + 59 ∧ b = 2 ∧ Y = x4LadStart 2 r + 57) ∨
      (cid = 0 ∧ X = x4LadStart 0 r + 60 ∧ b = 3 ∧ Y = x4LadStart 3 r + 63) ∨
      (cid = 3 ∧ X = x4LadStart 3 r + 70 ∧ b = 0 ∧ Y = x4LadStart 0 r + 63) ∨
      (cid = 3 ∧ X = x4LadStart 3 r + 83 ∧ b = 2 ∧ Y = x4LadStart 2 r + 72) ∨
      (cid = 3 ∧ X = x4LadStart 3 r + 87 ∧ b = 0 ∧ Y = x4LadStart 0 r + 73) ∨
      (0 < r ∧ cid = 2 ∧ X = x4LadStart 2 r + 1 ∧ b = 0 ∧ Y = x4LadStart 0 r + 1) ∨
      (0 < r ∧ cid = 3 ∧ X = x4LadStart 3 r + 1 ∧ b = 1 ∧ Y = x4LadStart 1 r + 1)) :
    s.get b ≤ Y ∧ (cid, X - s.get cid, b, Y - s.get b) ∈ ladEdges 74 61 73 89 true := by
  rcases hL with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ |
    ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ |
    ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ |
    ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ |
    ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨_, rfl, rfl, rfl, rfl⟩ |
    ⟨_, rfl, rfl, rfl, rfl⟩ <;>
    (simp only [Vec4.get, fid0_val, fid1_val, fid2_val, fid3_val, ho0, ho1, ho2, ho3];
     refine ⟨by omega, ?_⟩
     have h1 : ∀ a b : Nat, a + b - a = b := fun _ _ => Nat.add_sub_cancel_left _ _
     simp only [Nat.add_assoc, h1]; decide)

private theorem sg_popEdge_mem {cid b : CoreId} {r X Y o0 o1 o2 p1 : Nat} {s : Vec4 Nat}
    (ho0 : x4SgPos 0 r = s.e0 + o0) (ho1 : x4SgPos 1 r = s.e1 + o1)
    (ho2 : x4SgPos 2 r = s.e2 + o2)
    (hS : (cid = 1 ∧ X = x4SgPos 1 r + 1 ∧ b = 0 ∧ Y = x4SgPos 0 r + 1) ∨
      (cid = 2 ∧ X = x4SgPos 2 r + 7 ∧ b = 0 ∧ Y = x4SgPos 0 r + 3) ∨
      (cid = 0 ∧ X = x4SgPos 0 r + 9 ∧ b = 1 ∧ Y = x4SgPos 1 r + 3)) :
    s.get b ≤ Y ∧ (cid, X - s.get cid, b, Y - s.get b) ∈ sgEdges o0 o1 o2 p1 := by
  rcases hS with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ <;>
    (simp only [Vec4.get, fid0_val, fid1_val, fid2_val, ho0, ho1, ho2];
     refine ⟨by omega, ?_⟩
     simp only [Nat.add_assoc, Nat.add_sub_cancel_left, sgEdges, List.mem_cons]; simp)

private theorem w2_step {q : Vec4 Nat} (hc : X4Causal q) {cid : CoreId} {r : Nat}
    (hr1 : 1 ≤ r) (hr2 : r ≤ 253) (hk : q.get cid < (x4Toks cid).length)
    (hlo : x4LadStart cid r ≤ q.get cid) (hhi : q.get cid < x4LadStart cid (r + 1)) :
    X4WinStepGoal q cid hk := by
  let s : Vec4 Nat := ⟨x4LadStart 0 (r - 1), x4LadStart 1 (r - 1),
    x4LadStart 2 (r - 1), x4LadStart 3 (r - 1)⟩
  have hsGet : ∀ c : CoreId, s.get c = x4LadStart c (r - 1) := fun c => by
    rcases fin4_cases c with rfl | rfl | rfl | rfl <;> rfl
  have hge : ∀ c, s.get c ≤ q.get c := fun c => by
    rw [hsGet]; exact causal_lad_all_ge hc (r := r - 1) (by omega)
      (by rwa [show r - 1 + 1 = r by omega]) c
  have hle : ∀ c, q.get c ≤ x4LadStart c (r + 2) := fun c => Classical.byContradiction fun hgt => by
    have hgt' : x4LadStart c (r + 1 + 1) ≤ q.get c := by
      rw [show r + 1 + 1 = r + 2 by omega]; exact Nat.le_of_lt (Nat.lt_of_not_ge hgt)
    have := causal_lad_all_ge hc (r := r + 1) (by omega) hgt' cid; omega
  have hleW : ∀ c, q.get c - s.get c ≤ (w2Toks c).length := fun c => by
    rw [w2_len, hsGet]; have h1 := hle c
    have h2 : x4LadStart c (r + 2) = x4LadStart c (r - 1) + 3 * x4R c := by
      rw [show r + 2 = (r - 1) + 3 by omega, x4LadStart_add]
    omega
  have hcert : checkWinToks w2Toks ⟨0, 0, 0, 0⟩ ⟨0, 0, 0, 0⟩ w2Edges 6 cid (x4R cid) (2 * x4R cid) =
      true := by
    rcases fin4_cases cid with rfl | rfl | rfl | rfl
    · exact w2_toks_cert.1
    · exact w2_toks_cert.2.1
    · exact w2_toks_cert.2.2.1
    · exact w2_toks_cert.2.2.2
  have hE : ∀ e ∈ w2Edges, e.2.1 ≤ (vec4Sub q s).get e.1 → e.2.2.2 ≤ (vec4Sub q s).get e.2.2.1 := by
    intro e hm; simp only [w2Edges, List.mem_append] at hm
    rcases hm with (hm1 | hm2) | hm3
    · exact ladEdges_of_causal hc hge (r := r - 1) (by omega) false (fun h => by cases h)
        rfl rfl rfl rfl e hm1
    · exact ladEdges_of_causal hc hge (r := r) (by omega) true (fun _ => by omega)
        (by dsimp [s]; simp [x4LadStart, x4R]; omega)
        (by dsimp [s]; simp [x4LadStart, x4R]; omega)
        (by dsimp [s]; simp [x4LadStart, x4R]; omega)
        (by dsimp [s]; simp [x4LadStart, x4R]; omega) e hm2
    · exact ladEdges_of_causal hc hge (r := r + 1) (by omega) true (fun _ => by omega)
        (by dsimp [s]; simp [x4LadStart, x4R]; omega)
        (by dsimp [s]; simp [x4LadStart, x4R]; omega)
        (by dsimp [s]; simp [x4LadStart, x4R]; omega)
        (by dsimp [s]; simp [x4LadStart, x4R]; omega) e hm3
  have hs1 : x4LadStart cid r = x4LadStart cid (r - 1) + x4R cid := by
    have h := x4LadStart_add cid (r - 1) 1
    rw [show r - 1 + 1 = r by omega] at h; omega
  have hs2 : x4LadStart cid (r + 1) = x4LadStart cid (r - 1) + 2 * x4R cid := by
    rw [show r + 1 = (r - 1) + 2 by omega, x4LadStart_add]
  have hloc : q.get cid - x4LadStart cid r < x4R cid := by omega
  have hkW : q.get cid - s.get cid < (w2Toks cid).length := by
    rw [w2_len, hsGet]; omega
  refine win_both_lift (s := s) (B := x4BaseLad (r - 1)) hcert w2_edges_cert hge hleW hE
    (by rw [hsGet]; omega)
    (by rw [hsGet]; omega) hkW hk ?_ ?_ ?_ ?_
  · have hkeq : q.get cid = x4LadStart cid r + (q.get cid - x4LadStart cid r) := by omega
    have hG : (x4Toks cid)[q.get cid]'hk =
        shiftTok (x4BaseLad r)
          ((ladTpl (254 - r) cid)[q.get cid -
            x4LadStart cid r]'(by rw [ladTpl_len]; exact hloc)) := by
      have h1 : (x4Toks cid)[q.get cid]'hk =
          (x4Toks cid)[x4LadStart cid r + (q.get cid - x4LadStart cid r)]'(hkeq ▸ hk) := by
        simp only [← hkeq]
      rw [h1, x4Toks_getElem_lad cid (by omega) hloc _]
    have hsub : q.get cid - s.get cid - x4R cid = q.get cid - x4LadStart cid r := by
      rw [hsGet]; omega
    have hW : (w2Toks cid)[q.get cid - s.get cid]'hkW =
        shiftTok ⟨27, 35, 36, 44⟩
          ((ladTpl 1 cid)[q.get cid - x4LadStart cid r]'(by rw [ladTpl_len]; exact hloc)) := by
      change (ladTpl 0 cid ++ (ladTpl 1 cid).map (shiftTok ⟨27, 35, 36, 44⟩) ++
        (ladTpl 0 cid).map (shiftTok ⟨54, 70, 72, 88⟩))[q.get cid -
          s.get cid]'(by simpa only [w2Toks] using hkW) = _
      refine (getElem_mid (by rw [ladTpl_len, hsGet]; omega)
        (by rw [ladTpl_len, List.length_map, ladTpl_len, hsGet]; omega) _
        (by rw [ladTpl_len, hsub, List.length_map, ladTpl_len]; exact hloc)).trans ?_
      simp only [ladTpl_len, hsub, List.getElem_map]
    have hBadd : x4BaseLad r =
        ⟨(x4BaseLad (r - 1)).e0 + 27, (x4BaseLad (r - 1)).e1 + 35,
         (x4BaseLad (r - 1)).e2 + 36, (x4BaseLad (r - 1)).e3 + 44⟩ := by
      simp only [x4BaseLad]; congr 1 <;> omega
    rw [hG, hW, hBadd]
    exact shiftTok_rel (B := x4BaseLad (r - 1)) (D := ⟨27, 35, 36, 44⟩)
      (ladTpl_pushPop_eq (254 - r) 1 cid _ _ _)
  · intro f
    have h0 := (w2_counts 0 f hr1 hr2 (hge 0) (hle 0)).1
    have h1 := (w2_counts 1 f hr1 hr2 (hge 1) (hle 1)).1
    have h2 := (w2_counts 2 f hr1 hr2 (hge 2) (hle 2)).1
    have h3 := (w2_counts 3 f hr1 hr2 (hge 3) (hle 3)).1
    have hIP := init_sum_push f; have hLP := lad_sum_push f
    have hZ0 := vec4Zero_get f
    have hB : (x4BaseLad (r - 1)).get f =
        (x4BaseLad 0).get f + (⟨27, 35, 36, 44⟩ : Vec4 Nat).get f * (r - 1) := by
      rcases fin4_cases f with rfl | rfl | rfl | rfl <;> (simp [x4BaseLad, Vec4.get]; try omega)
    unfold totPush; dsimp only [s] at h0 h1 h2 h3 ⊢
    change x4InitFifoLens.get f + countTokPush f ((x4Toks 0).take (q.get 0)) +
      countTokPush f ((x4Toks 1).take (q.get 1)) + countTokPush f ((x4Toks 2).take (q.get 2)) +
      countTokPush f ((x4Toks 3).take (q.get 3)) = _
    rw [h0, h1, h2, h3, hZ0, hB, ← hIP, ← hLP]
    have hdist : ∀ a b c d n : Nat, (a + b + c + d) * n = a * n + b * n + c * n + d * n := by
      intro a b c d n; simp [Nat.add_mul]
    rw [hdist]; simp only [Vec4.get, fid0_val, fid1_val, fid2_val, fid3_val]; omega
  · intro f
    have h0 := (w2_counts 0 f hr1 hr2 (hge 0) (hle 0)).2
    have h1 := (w2_counts 1 f hr1 hr2 (hge 1) (hle 1)).2
    have h2 := (w2_counts 2 f hr1 hr2 (hge 2) (hle 2)).2
    have h3 := (w2_counts 3 f hr1 hr2 (hge 3) (hle 3)).2
    have hIG := init_sum_pop f; have hLG := lad_sum_pop f
    have hZ0 := vec4Zero_get f
    have hB : (x4BaseLad (r - 1)).get f =
        (x4BaseLad 0).get f + (⟨27, 35, 36, 44⟩ : Vec4 Nat).get f * (r - 1) := by
      rcases fin4_cases f with rfl | rfl | rfl | rfl <;> (simp [x4BaseLad, Vec4.get]; try omega)
    unfold totPop; dsimp only [s] at h0 h1 h2 h3 ⊢
    change countTokPop f ((x4Toks 0).take (q.get 0)) + countTokPop f ((x4Toks 1).take (q.get 1)) +
      countTokPop f ((x4Toks 2).take (q.get 2)) + countTokPop f ((x4Toks 3).take (q.get 3)) = _
    rw [h0, h1, h2, h3, hZ0, hB, ← hIG, ← hLG]
    have hdist : ∀ a b c d n : Nat, (a + b + c + d) * n = a * n + b * n + c * n + d * n := by
      intro a b c d n; simp [Nat.add_mul]
    rw [hdist]; simp only [Vec4.get, fid0_val, fid1_val, fid2_val, fid3_val]; omega
  · intro b Y he
    rcases he with ⟨rfl, hX, rfl, rfl⟩ | ⟨rfl, hX, rfl, rfl⟩ | ⟨rfl, hX, rfl, rfl⟩ |
      ⟨r', hr', hL⟩ | ⟨rfl, hX, rfl, rfl⟩ | ⟨rfl, hX, rfl, rfl⟩ | ⟨rfl, hX, rfl, rfl⟩ |
      ⟨rfl, hX, rfl, rfl⟩ | ⟨r', hr', hS⟩ | ⟨rfl, hX, rfl, rfl⟩ | ⟨rfl, hX, rfl, rfl⟩ |
      ⟨rfl, hX, rfl, rfl⟩ | ⟨rfl, hX, rfl, rfl⟩
    · exfalso; simp [x4LadStart, x4L, x4R] at hlo hX; omega
    · exfalso; simp [x4LadStart, x4L, x4R] at hlo hX; omega
    · exfalso; simp [x4LadStart, x4L, x4R] at hlo hX; omega
    · have hreq : r' = r := by
        rcases hL with ⟨rfl, hX, rfl, rfl⟩ | ⟨rfl, hX, rfl, rfl⟩ | ⟨rfl, hX, rfl, rfl⟩ |
          ⟨rfl, hX, rfl, rfl⟩ | ⟨rfl, hX, rfl, rfl⟩ | ⟨rfl, hX, rfl, rfl⟩ |
          ⟨rfl, hX, rfl, rfl⟩ | ⟨rfl, hX, rfl, rfl⟩ | ⟨rfl, hX, rfl, rfl⟩ |
          ⟨rfl, hX, rfl, rfl⟩ | ⟨rfl, hX, rfl, rfl⟩ | ⟨rfl, hX, rfl, rfl⟩ |
          ⟨rfl, hX, rfl, rfl⟩ | ⟨rfl, hX, rfl, rfl⟩ | ⟨_, rfl, hX, rfl, rfl⟩ |
          ⟨_, rfl, hX, rfl, rfl⟩ <;> (simp [x4LadStart, x4L, x4R] at hlo hhi hX; omega)
      subst hreq
      exact lad_popEdge_mem
        (by dsimp [s]; simp [x4LadStart, x4R]; omega)
        (by dsimp [s]; simp [x4LadStart, x4R]; omega)
        (by dsimp [s]; simp [x4LadStart, x4R]; omega)
        (by dsimp [s]; simp [x4LadStart, x4R]; omega) hL
    all_goals (try (rcases hS with ⟨rfl, hX, rfl, rfl⟩ | ⟨rfl, hX, rfl, rfl⟩ | ⟨rfl, hX, rfl, rfl⟩))
    all_goals (exfalso; simp [x4LastStart, x4SgPos, x4SgStart, x4FinStart, x4LadStart,
      x4L, x4R, x4FinLen, x4SgR] at hhi hX; omega)

private theorem w3_step {q : Vec4 Nat} (hb : X4Bounds q) (hc : X4Causal q) {cid : CoreId}
    (hk : q.get cid < (x4Toks cid).length)
    (hlo : x4LadStart cid 254 ≤ q.get cid) (hhi : q.get cid < x4SgStart cid) :
    X4WinStepGoal q cid hk := by
  let s : Vec4 Nat := ⟨x4LadStart 0 253, x4LadStart 1 253, x4LadStart 2 253, x4LadStart 3 253⟩
  have hsGet : ∀ c : CoreId, s.get c = x4LadStart c 253 := fun c => by
    rcases fin4_cases c with rfl | rfl | rfl | rfl <;> rfl
  have hge : ∀ c, s.get c ≤ q.get c := fun c => by
    rw [hsGet]; exact causal_lad_all_ge hc (r := 253) (by decide) hlo c
  have hle : ∀ c, q.get c ≤ x4SgPos c 1 := fun c => Classical.byContradiction fun hgt => by
    rcases fin4_cases c with rfl | rfl | rfl | rfl
    · have hgt' : x4SgPos 0 (0 + 1) ≤ q.e0 := Nat.le_of_lt (Nat.lt_of_not_ge hgt)
      have ⟨h0, h1, h2, h3⟩ := causal_sg_all_ge hc (r := 0) (by decide) (cid :=
        0) (.inl ⟨rfl, hgt'⟩)
      rcases fin4_cases cid with rfl | rfl | rfl | rfl <;>
        (simp [Vec4.get, x4SgPos, x4TotLen, x4LastStart, x4LastLen] at h0 h1 h2 h3 hhi; omega)
    · have hgt' : x4SgPos 1 (0 + 1) ≤ q.e1 := Nat.le_of_lt (Nat.lt_of_not_ge hgt)
      have ⟨h0, h1, h2, h3⟩ := causal_sg_all_ge hc (r := 0) (by decide) (cid :=
        1) (.inr (.inl ⟨rfl, hgt'⟩))
      rcases fin4_cases cid with rfl | rfl | rfl | rfl <;>
        (simp [Vec4.get, x4SgPos, x4TotLen, x4LastStart, x4LastLen] at h0 h1 h2 h3 hhi; omega)
    · have hgt' : x4SgPos 2 (0 + 1) ≤ q.e2 := Nat.le_of_lt (Nat.lt_of_not_ge hgt)
      have ⟨h0, h1, h2, h3⟩ := causal_sg_all_ge hc (r := 0) (by decide) (cid :=
        2) (.inr (.inr ⟨rfl, hgt'⟩))
      rcases fin4_cases cid with rfl | rfl | rfl | rfl <;>
        (simp [Vec4.get, x4SgPos, x4TotLen, x4LastStart, x4LastLen] at h0 h1 h2 h3 hhi; omega)
    · have h3 := hb.2.2.2
      simp [Vec4.get, x4SgPos, x4SgR, x4TotLen, x4LastStart, x4LastLen] at hgt h3; omega
  have hleW : ∀ c, q.get c - s.get c ≤ (w3Toks c).length := fun c => by
    rw [w3_len, hsGet]; have h1 := hle c
    unfold x4SgPos x4SgStart x4FinStart x4LadStart at h1; unfold x4LadStart; omega
  have hcert : checkWinToks w3Toks ⟨0, 0, 0, 0⟩ ⟨0, 0, 0, 0⟩ w3Edges 6 cid
      (x4R cid) (2 * x4R cid + x4FinLen cid) = true := by
    rcases fin4_cases cid with rfl | rfl | rfl | rfl
    · exact w3_toks_cert.1
    · exact w3_toks_cert.2.1
    · exact w3_toks_cert.2.2.1
    · exact w3_toks_cert.2.2.2
  have hE : ∀ e ∈ w3Edges, e.2.1 ≤ (vec4Sub q s).get e.1 → e.2.2.2 ≤ (vec4Sub q s).get e.2.2.1 := by
    intro e hm; simp only [w3Edges, List.mem_append] at hm
    rcases hm with ((hm1 | hm2) | hm3) | hm4
    · exact ladEdges_of_causal hc hge (r := 253) (by decide) false (fun h => by cases h)
        rfl rfl rfl rfl e hm1
    · exact ladEdges_of_causal hc hge (r := 254) (by decide) true (fun _ => by decide)
        rfl rfl rfl rfl e hm2
    · exact finEdges_of_causal hc hge rfl rfl rfl rfl e hm3
    · exact sgEdges_of_causal hc hge (r := 0) (by decide) rfl rfl rfl
        ⟨fun _ => rfl, fun h => by omega⟩ e hm4
  have hgeC : x4LadStart cid 253 ≤ q.get cid := by have := hge cid; rwa [hsGet] at this
  have hkW : q.get cid - s.get cid < (w3Toks cid).length := by
    rw [w3_len, hsGet]; unfold x4SgStart x4FinStart x4LadStart at hhi; unfold x4LadStart at hgeC ⊢
    omega
  refine win_both_lift (s := s) (B := x4BaseLad 253) hcert w3_edges_cert hge hleW hE
    (by rw [hsGet]; unfold x4LadStart at hlo ⊢; omega)
    (by
      rw [hsGet]
      unfold x4SgStart x4FinStart x4LadStart at hhi
      unfold x4LadStart at hgeC ⊢
      omega) hkW hk ?_ ?_ ?_ ?_
  · by_cases hF : q.get cid < x4FinStart cid
    · have hloc : q.get cid - x4LadStart cid 254 < x4R cid := by
        unfold x4FinStart x4LadStart at hF; unfold x4LadStart at hlo ⊢; omega
      have hkeq : q.get cid = x4LadStart cid 254 + (q.get cid - x4LadStart cid 254) := by omega
      have hG : (x4Toks cid)[q.get cid]'hk =
          shiftTok (x4BaseLad 254)
            ((ladTpl 0 cid)[q.get cid - x4LadStart cid 254]'(by rw [ladTpl_len]; exact hloc)) := by
        have h1 : (x4Toks cid)[q.get cid]'hk =
            (x4Toks cid)[x4LadStart cid 254 + (q.get cid - x4LadStart cid 254)]'(hkeq ▸ hk) := by
          simp only [← hkeq]
        rw [h1, x4Toks_getElem_lad cid (r := 254) (by decide) hloc _]
      have hsub : q.get cid - s.get cid - x4R cid = q.get cid - x4LadStart cid 254 := by
        rw [hsGet]; unfold x4LadStart; omega
      have hW : (w3Toks cid)[q.get cid - s.get cid]'hkW =
          shiftTok ⟨27, 35, 36, 44⟩
            ((ladTpl 0 cid)[q.get cid - x4LadStart cid 254]'(by rw [ladTpl_len]; exact hloc)) := by
        change (ladTpl 1 cid ++ (ladTpl 0 cid).map (shiftTok ⟨27, 35, 36, 44⟩) ++
          (finTpl cid).map (shiftTok ⟨54, 70, 72, 88⟩) ++
          (sgTpl true cid).map (shiftTok ⟨70, 86, 80, 96⟩))[q.get cid -
            s.get cid]'(by simpa only [w3Toks] using hkW) = _
        have hlt2 : q.get cid - s.get cid < (ladTpl 1 cid ++ (ladTpl 0 cid).map (shiftTok ⟨27, 35,
          36, 44⟩) ++
            (finTpl cid).map (shiftTok ⟨54, 70, 72, 88⟩)).length := by
          simp only [List.length_append, List.length_map, ladTpl_len, finTpl_len, hsGet]
          unfold x4FinStart x4LadStart at hF; unfold x4LadStart at hgeC ⊢; omega
        refine (List.getElem_append_left hlt2).trans ((getElem_mid
          (by rw [ladTpl_len, hsGet]; unfold x4LadStart at hlo ⊢; omega)
          (by
            rw [ladTpl_len, List.length_map, ladTpl_len, hsGet]
            unfold x4FinStart x4LadStart at hF; unfold x4LadStart at hgeC ⊢; omega)
          _ (by rw [ladTpl_len, hsub, List.length_map, ladTpl_len]; exact hloc)).trans ?_)
        simp only [ladTpl_len, hsub, List.getElem_map]
      rw [hG, hW]
      exact shiftTok_rel (B := x4BaseLad 253) (D := ⟨27, 35, 36, 44⟩)
        (ladTpl_pushPop_eq 0 0 cid _ _ _)
    · have hloc : q.get cid - x4FinStart cid < x4FinLen cid := by unfold x4SgStart at hhi; omega
      have hkeq : q.get cid = x4FinStart cid + (q.get cid - x4FinStart cid) := by omega
      have hG : (x4Toks cid)[q.get cid]'hk =
          shiftTok x4BaseFin ((finTpl cid)[q.get cid -
            x4FinStart cid]'(by rw [finTpl_len]; exact hloc)) := by
        have h1 : (x4Toks cid)[q.get cid]'hk =
            (x4Toks cid)[x4FinStart cid + (q.get cid - x4FinStart cid)]'(hkeq ▸ hk) := by
          simp only [← hkeq]
        rw [h1, x4Toks_getElem_fin cid hloc _]
      have hlen2 : (ladTpl 1 cid ++ (ladTpl 0 cid).map (shiftTok ⟨27, 35, 36, 44⟩)).length =
          2 * x4R cid := by simp only [List.length_append, List.length_map, ladTpl_len]; omega
      have hsub : q.get cid - s.get cid - 2 * x4R cid = q.get cid - x4FinStart cid := by
        rw [hsGet]; unfold x4FinStart x4LadStart; omega
      have hW : (w3Toks cid)[q.get cid - s.get cid]'hkW =
          shiftTok ⟨54, 70, 72, 88⟩
            ((finTpl cid)[q.get cid - x4FinStart cid]'(by rw [finTpl_len]; exact hloc)) := by
        change ((ladTpl 1 cid ++ (ladTpl 0 cid).map (shiftTok ⟨27, 35, 36, 44⟩)) ++
          (finTpl cid).map (shiftTok ⟨54, 70, 72, 88⟩) ++
          (sgTpl true cid).map (shiftTok ⟨70, 86, 80, 96⟩))[q.get cid -
            s.get cid]'(by simpa only [w3Toks] using hkW) = _
        refine (getElem_mid
          (by rw [hlen2, hsGet]; unfold x4FinStart x4LadStart at hF; unfold x4LadStart; omega)
          (by
            rw [hlen2, List.length_map, finTpl_len, hsGet]
            unfold x4SgStart x4FinStart x4LadStart at hhi; unfold x4LadStart at hgeC ⊢; omega)
          _ (by rw [hlen2, hsub, List.length_map, finTpl_len]; exact hloc)).trans ?_
        simp only [hlen2, hsub, List.getElem_map]
      rw [hG, hW]
      exact shiftTok_rel (B := x4BaseLad 253) (D := ⟨54, 70, 72, 88⟩) ⟨fun _ _ h => h, fun _ _ h =>
        h, fun _ _ h => h⟩
  · intro f
    have h0 := (w3_counts 0 f (hge 0) (hle 0)).1; have h1 := (w3_counts 1 f (hge 1) (hle 1)).1
    have h2 := (w3_counts 2 f (hge 2) (hle 2)).1; have h3 := (w3_counts 3 f (hge 3) (hle 3)).1
    have hIP := init_sum_push f; have hLP := lad_sum_push f
    have hZ0 := vec4Zero_get f
    have hB : (x4BaseLad 253).get f = (x4BaseLad 0).get f + (⟨27, 35, 36, 44⟩ : Vec4 Nat).get f *
      253 := by
      rcases fin4_cases f with rfl | rfl | rfl | rfl <;> decide
    unfold totPush; dsimp only [s] at h0 h1 h2 h3 ⊢
    change x4InitFifoLens.get f + countTokPush f ((x4Toks 0).take (q.get 0)) +
      countTokPush f ((x4Toks 1).take (q.get 1)) + countTokPush f ((x4Toks 2).take (q.get 2)) +
      countTokPush f ((x4Toks 3).take (q.get 3)) = _
    rw [h0, h1, h2, h3, hZ0, hB, ← hIP, ← hLP]
    have hdist : ∀ a b c d : Nat, (a + b + c + d) * 253 = a * 253 + b * 253 + c * 253 + d *
      253 := by
      intro a b c d; omega
    rw [hdist]; simp only [Vec4.get, fid0_val, fid1_val, fid2_val, fid3_val]; omega
  · intro f
    have h0 := (w3_counts 0 f (hge 0) (hle 0)).2; have h1 := (w3_counts 1 f (hge 1) (hle 1)).2
    have h2 := (w3_counts 2 f (hge 2) (hle 2)).2; have h3 := (w3_counts 3 f (hge 3) (hle 3)).2
    have hIG := init_sum_pop f; have hLG := lad_sum_pop f
    have hZ0 := vec4Zero_get f
    have hB : (x4BaseLad 253).get f = (x4BaseLad 0).get f + (⟨27, 35, 36, 44⟩ : Vec4 Nat).get f *
      253 := by
      rcases fin4_cases f with rfl | rfl | rfl | rfl <;> decide
    unfold totPop; dsimp only [s] at h0 h1 h2 h3 ⊢
    change countTokPop f ((x4Toks 0).take (q.get 0)) + countTokPop f ((x4Toks 1).take (q.get 1)) +
      countTokPop f ((x4Toks 2).take (q.get 2)) + countTokPop f ((x4Toks 3).take (q.get 3)) = _
    rw [h0, h1, h2, h3, hZ0, hB, ← hIG, ← hLG]
    have hdist : ∀ a b c d : Nat, (a + b + c + d) * 253 = a * 253 + b * 253 + c * 253 + d *
      253 := by
      intro a b c d; omega
    rw [hdist]; simp only [Vec4.get, fid0_val, fid1_val, fid2_val, fid3_val]; omega
  · intro b Y he
    rcases he with ⟨rfl, hX, rfl, rfl⟩ | ⟨rfl, hX, rfl, rfl⟩ | ⟨rfl, hX, rfl, rfl⟩ |
      ⟨r', hr', hL⟩ | ⟨rfl, hX, rfl, rfl⟩ | ⟨rfl, hX, rfl, rfl⟩ | ⟨rfl, hX, rfl, rfl⟩ |
      ⟨rfl, hX, rfl, rfl⟩ | ⟨r', hr', hS⟩ | ⟨rfl, hX, rfl, rfl⟩ | ⟨rfl, hX, rfl, rfl⟩ |
      ⟨rfl, hX, rfl, rfl⟩ | ⟨rfl, hX, rfl, rfl⟩
    · exfalso; simp [x4LadStart, x4L, x4R] at hlo hX; omega
    · exfalso; simp [x4LadStart, x4L, x4R] at hlo hX; omega
    · exfalso; simp [x4LadStart, x4L, x4R] at hlo hX; omega
    · have hreq : r' = 254 := by
        rcases hL with ⟨rfl, hX, rfl, rfl⟩ | ⟨rfl, hX, rfl, rfl⟩ | ⟨rfl, hX, rfl, rfl⟩ |
          ⟨rfl, hX, rfl, rfl⟩ | ⟨rfl, hX, rfl, rfl⟩ | ⟨rfl, hX, rfl, rfl⟩ |
          ⟨rfl, hX, rfl, rfl⟩ | ⟨rfl, hX, rfl, rfl⟩ | ⟨rfl, hX, rfl, rfl⟩ |
          ⟨rfl, hX, rfl, rfl⟩ | ⟨rfl, hX, rfl, rfl⟩ | ⟨rfl, hX, rfl, rfl⟩ |
          ⟨rfl, hX, rfl, rfl⟩ | ⟨rfl, hX, rfl, rfl⟩ | ⟨_, rfl, hX, rfl, rfl⟩ |
          ⟨_, rfl, hX, rfl, rfl⟩ <;> (simp [x4LadStart, x4L, x4R] at hlo hX; omega)
      subst hreq
      have ⟨hY, hm⟩ := lad_popEdge_mem (s := s) rfl rfl rfl rfl hL
      exact ⟨hY, List.mem_append_left _ hm⟩
    · rw [hX]; exact ⟨by decide, by decide⟩
    · rw [hX]; exact ⟨by decide, by decide⟩
    · rw [hX]; exact ⟨by decide, by decide⟩
    · rw [hX]; exact ⟨by decide, by decide⟩
    all_goals (try (rcases hS with ⟨rfl, hX, rfl, rfl⟩ | ⟨rfl, hX, rfl, rfl⟩ | ⟨rfl, hX, rfl, rfl⟩))
    all_goals (exfalso; simp [x4LastStart, x4SgPos, x4SgStart, x4FinStart, x4LadStart,
      x4L, x4R, x4FinLen, x4SgR] at hhi hX; omega)

private theorem w4_step {q : Vec4 Nat} (hb : X4Bounds q) (hc : X4Causal q) {cid : CoreId}
    (hne3 : cid ≠ 3) (hk : q.get cid < (x4Toks cid).length)
    (hlo : x4SgStart cid ≤ q.get cid) (hhi : q.get cid < x4SgPos cid 1)
    (hNotC2Wait : ¬(cid = 2 ∧ q.get 2 = x4SgStart 2)) :
    X4WinStepGoal q cid hk := by
  let s : Vec4 Nat := ⟨x4FinStart 0, x4FinStart 1, x4FinStart 2, x4FinStart 3⟩
  have hsGet : ∀ c : CoreId, s.get c = x4FinStart c := fun c => by
    rcases fin4_cases c with rfl | rfl | rfl | rfl <;> rfl
  have h0ge : x4SgStart 0 ≤ q.e0 := by
    rcases fin4_cases cid with rfl | rfl | rfl | rfl
    · exact hlo
    · exact x4Causal_sgStart_c1_to_c0 hc hlo
    · have h2gt : x4SgStart 2 + 1 ≤ q.e2 := by
        have : q.e2 ≠ x4SgStart 2 := fun h => hNotC2Wait ⟨rfl, h⟩
        change x4SgStart 2 ≤ q.e2 at hlo; omega
      exact x4Causal_sgStart_c1_to_c0 hc (hc.2.2.2.2.2.2.2.2.2.2.1 h2gt)
    · exact absurd rfl hne3
  have ⟨h1f, h2f, h3t⟩ := x4Causal_sgStart_c0_to_all hc h0ge
  have hge : ∀ c, s.get c ≤ q.get c := fun c => by
    rw [hsGet]; rcases fin4_cases c with rfl | rfl | rfl | rfl
    · change x4FinStart 0 ≤ q.e0; simp [x4SgStart, x4FinLen] at h0ge; omega
    · change x4FinStart 1 ≤ q.e1; omega
    · change x4FinStart 2 ≤ q.e2; omega
    · change x4FinStart 3 ≤ q.e3
      simp [x4TotLen, x4LastStart, x4LastLen, x4SgStart, x4FinLen] at h3t; omega
  have hle : ∀ c, q.get c ≤ x4SgPos c 2 := fun c => Classical.byContradiction fun hgt => by
    rcases fin4_cases c with rfl | rfl | rfl | rfl
    · have hgt' : x4SgPos 0 (1 + 1) ≤ q.e0 := Nat.le_of_lt (Nat.lt_of_not_ge hgt)
      have ⟨h0, h1, h2, _⟩ := causal_sg_all_ge hc (r := 1) (by decide) (cid := 0) (.inl ⟨rfl, hgt'⟩)
      rcases fin4_cases cid with rfl | rfl | rfl | rfl
      · change q.e0 < x4SgPos 0 1 at hhi; omega
      · change q.e1 < x4SgPos 1 1 at hhi; omega
      · change q.e2 < x4SgPos 2 1 at hhi; omega
      · exact absurd rfl hne3
    · have hgt' : x4SgPos 1 (1 + 1) ≤ q.e1 := Nat.le_of_lt (Nat.lt_of_not_ge hgt)
      have ⟨h0, h1, h2, _⟩ := causal_sg_all_ge hc (r := 1) (by decide) (cid :=
        1) (.inr (.inl ⟨rfl, hgt'⟩))
      rcases fin4_cases cid with rfl | rfl | rfl | rfl
      · change q.e0 < x4SgPos 0 1 at hhi; omega
      · change q.e1 < x4SgPos 1 1 at hhi; omega
      · change q.e2 < x4SgPos 2 1 at hhi; omega
      · exact absurd rfl hne3
    · have hgt' : x4SgPos 2 (1 + 1) ≤ q.e2 := Nat.le_of_lt (Nat.lt_of_not_ge hgt)
      have ⟨h0, h1, h2, _⟩ := causal_sg_all_ge hc (r := 1) (by decide) (cid :=
        2) (.inr (.inr ⟨rfl, hgt'⟩))
      rcases fin4_cases cid with rfl | rfl | rfl | rfl
      · change q.e0 < x4SgPos 0 1 at hhi; omega
      · change q.e1 < x4SgPos 1 1 at hhi; omega
      · change q.e2 < x4SgPos 2 1 at hhi; omega
      · exact absurd rfl hne3
    · have h3 := hb.2.2.2
      simp [Vec4.get, x4SgPos, x4SgR, x4TotLen, x4LastStart, x4LastLen] at hgt h3; omega
  have hleW : ∀ c, q.get c - s.get c ≤ (w4Toks c).length := fun c => by
    rw [w4_len, hsGet]; have := hle c; unfold x4SgPos x4SgStart at this; omega
  have hcert : checkWinToks w4Toks ⟨0, 0, 0, 0⟩ ⟨0, 0, 0, 0⟩ w4Edges 6 cid
      (x4FinLen cid) (x4FinLen cid + x4SgR cid) = true := by
    rcases fin4_cases cid with rfl | rfl | rfl | rfl
    · exact w4_toks_cert.1
    · exact w4_toks_cert.2.1
    · exact w4_toks_cert.2.2
    · exact absurd rfl hne3
  have hE : ∀ e ∈ w4Edges, e.2.1 ≤ (vec4Sub q s).get e.1 → e.2.2.2 ≤ (vec4Sub q s).get e.2.2.1 := by
    intro e hm; simp only [w4Edges, List.mem_append] at hm
    rcases hm with (hm1 | hm2) | hm3
    · exact finEdges_of_causal hc hge rfl rfl rfl rfl e hm1
    · exact sgEdges_of_causal hc hge (r := 0) (by decide) rfl rfl rfl
        ⟨fun _ => rfl, fun h => by omega⟩ e hm2
    · exact sgEdges_of_causal hc hge (r := 1) (by decide) rfl rfl rfl
        ⟨fun h => (by cases h), fun _ => rfl⟩ e hm3
  have hgeC : x4FinStart cid ≤ q.get cid := by have := hge cid; rwa [hsGet] at this
  have hloc : q.get cid - x4SgStart cid < (sgRoundToks 0 cid).length := by
    rw [sgRoundToks_len]; simp only [show (0 : Nat) < 18 by decide, ↓reduceIte]
    unfold x4SgPos at hhi; omega
  have hkW : q.get cid - s.get cid < (w4Toks cid).length := by
    rw [w4_len, hsGet]; unfold x4SgPos x4SgStart at hhi; omega
  refine win_both_lift (s := s) (B := x4BaseFin) hcert w4_edges_cert hge hleW hE
    (by rw [hsGet]; unfold x4SgStart at hlo; omega)
    (by rw [hsGet]; unfold x4SgPos x4SgStart at hhi; omega) hkW hk ?_ ?_ ?_ ?_
  · have hkeq : q.get cid = x4SgPos cid 0 + (q.get cid - x4SgStart cid) := by unfold x4SgPos; omega
    have hG : (x4Toks cid)[q.get cid]'hk =
        shiftTok ⟨(x4BaseSg 0).e0, (x4BaseSg 0).e1, (x4BaseSg 0).e2, (x4BaseSg 0).e3 - 4⟩
          ((sgTpl true cid)[q.get cid - x4SgStart cid]'(by
            have := sgRoundToks_eq_shift 0 cid; rw [this, List.length_map] at hloc
            exact hloc)) := by
      have h1 : (x4Toks cid)[q.get cid]'hk =
          (x4Toks cid)[x4SgPos cid 0 + (q.get cid - x4SgStart cid)]'(hkeq ▸ hk) := by
            simp only [← hkeq]
      rw [h1, x4Toks_getElem_sg cid (r := 0) (by decide) hloc _]; rfl
    have hsub : q.get cid - s.get cid - x4FinLen cid = q.get cid - x4SgStart cid := by
      rw [hsGet]; unfold x4SgStart; omega
    have hW : (w4Toks cid)[q.get cid - s.get cid]'hkW =
        shiftTok ⟨16, 16, 8, 8⟩
          ((sgTpl true cid)[q.get cid - x4SgStart cid]'(by
            have := sgRoundToks_eq_shift 0 cid; rw [this, List.length_map] at hloc
            exact hloc)) := by
      change (finTpl cid ++ (sgTpl true cid).map (shiftTok ⟨16, 16, 8, 8⟩) ++
        (sgTpl true cid).map (shiftTok ⟨17, 20, 12, 13⟩))[q.get cid -
          s.get cid]'(by simpa only [w4Toks] using hkW) = _
      refine (getElem_mid (by rw [finTpl_len, hsGet]; unfold x4SgStart at hlo; omega)
        (by rw [finTpl_len, List.length_map, sgTpl_true_len, hsGet]
            unfold x4SgPos x4SgStart at hhi; omega)
        _ (by rw [finTpl_len, hsub, List.length_map]
              have := sgRoundToks_eq_shift 0 cid; rw [this, List.length_map] at hloc
              exact hloc)).trans ?_
      simp only [finTpl_len, hsub, List.getElem_map]
    rw [hG, hW]
    exact shiftTok_rel (B := x4BaseFin) (D := ⟨16, 16, 8, 8⟩) ⟨fun _ _ h => h, fun _ _ h =>
      h, fun _ _ h => h⟩
  · intro f
    have h0 := (w4_counts 0 f (hge 0) (hle 0)).1; have h1 := (w4_counts 1 f (hge 1) (hle 1)).1
    have h2 := (w4_counts 2 f (hge 2) (hle 2)).1; have h3 := (w4_counts 3 f (hge 3) (hle 3)).1
    have hIP := init_sum_push f; have hLP := lad_sum_push f
    have hZ0 := vec4Zero_get f
    have hB : x4BaseFin.get f = (x4BaseLad 0).get f + (⟨27, 35, 36, 44⟩ : Vec4 Nat).get f *
      255 := by
      rcases fin4_cases f with rfl | rfl | rfl | rfl <;> decide
    unfold totPush; dsimp only [s] at h0 h1 h2 h3 ⊢
    change x4InitFifoLens.get f + countTokPush f ((x4Toks 0).take (q.get 0)) +
      countTokPush f ((x4Toks 1).take (q.get 1)) + countTokPush f ((x4Toks 2).take (q.get 2)) +
      countTokPush f ((x4Toks 3).take (q.get 3)) = _
    rw [h0, h1, h2, h3, hZ0, hB, ← hIP, ← hLP]
    have hdist : ∀ a b c d : Nat, (a + b + c + d) * 255 = a * 255 + b * 255 + c * 255 + d *
      255 := by
      intro a b c d; omega
    rw [hdist]; simp only [Vec4.get, fid0_val, fid1_val, fid2_val, fid3_val]; omega
  · intro f
    have h0 := (w4_counts 0 f (hge 0) (hle 0)).2; have h1 := (w4_counts 1 f (hge 1) (hle 1)).2
    have h2 := (w4_counts 2 f (hge 2) (hle 2)).2; have h3 := (w4_counts 3 f (hge 3) (hle 3)).2
    have hIG := init_sum_pop f; have hLG := lad_sum_pop f
    have hZ0 := vec4Zero_get f
    have hB : x4BaseFin.get f = (x4BaseLad 0).get f + (⟨27, 35, 36, 44⟩ : Vec4 Nat).get f *
      255 := by
      rcases fin4_cases f with rfl | rfl | rfl | rfl <;> decide
    unfold totPop; dsimp only [s] at h0 h1 h2 h3 ⊢
    change countTokPop f ((x4Toks 0).take (q.get 0)) + countTokPop f ((x4Toks 1).take (q.get 1)) +
      countTokPop f ((x4Toks 2).take (q.get 2)) + countTokPop f ((x4Toks 3).take (q.get 3)) = _
    rw [h0, h1, h2, h3, hZ0, hB, ← hIG, ← hLG]
    have hdist : ∀ a b c d : Nat, (a + b + c + d) * 255 = a * 255 + b * 255 + c * 255 + d *
      255 := by
      intro a b c d; omega
    rw [hdist]; simp only [Vec4.get, fid0_val, fid1_val, fid2_val, fid3_val]; omega
  · intro b Y he
    rcases he with ⟨rfl, hX, rfl, rfl⟩ | ⟨rfl, hX, rfl, rfl⟩ | ⟨rfl, hX, rfl, rfl⟩ |
      ⟨r', hr', hL⟩ | ⟨rfl, hX, rfl, rfl⟩ | ⟨rfl, hX, rfl, rfl⟩ | ⟨rfl, hX, rfl, rfl⟩ |
      ⟨rfl, hX, rfl, rfl⟩ | ⟨r', hr', hS⟩ | ⟨rfl, hX, rfl, rfl⟩ | ⟨rfl, hX, rfl, rfl⟩ |
      ⟨rfl, hX, rfl, rfl⟩ | ⟨rfl, hX, rfl, rfl⟩
    · exfalso; simp [x4SgStart, x4FinStart, x4LadStart, x4L, x4R, x4FinLen] at hlo hX; omega
    · exfalso; simp [x4SgStart, x4FinStart, x4LadStart, x4L, x4R, x4FinLen] at hlo hX; omega
    · exfalso; simp [x4SgStart, x4FinStart, x4LadStart, x4L, x4R, x4FinLen] at hlo hX; omega
    · exfalso
      rcases hL with ⟨rfl, hX, rfl, rfl⟩ | ⟨rfl, hX, rfl, rfl⟩ | ⟨rfl, hX, rfl, rfl⟩ |
        ⟨rfl, hX, rfl, rfl⟩ | ⟨rfl, hX, rfl, rfl⟩ | ⟨rfl, hX, rfl, rfl⟩ |
        ⟨rfl, hX, rfl, rfl⟩ | ⟨rfl, hX, rfl, rfl⟩ | ⟨rfl, hX, rfl, rfl⟩ |
        ⟨rfl, hX, rfl, rfl⟩ | ⟨rfl, hX, rfl, rfl⟩ | ⟨rfl, hX, rfl, rfl⟩ |
        ⟨rfl, hX, rfl, rfl⟩ | ⟨rfl, hX, rfl, rfl⟩ | ⟨_, rfl, hX, rfl, rfl⟩ |
        ⟨_, rfl, hX, rfl, rfl⟩ <;>
        (simp [x4SgStart, x4FinStart, x4LadStart, x4L, x4R, x4FinLen] at hlo hX; omega)
    · exfalso; simp [x4SgStart, x4FinLen] at hlo hX; omega
    · exfalso; simp [x4SgStart, x4FinLen] at hlo hX; omega
    · exfalso; simp [x4SgStart, x4FinLen] at hlo hX; omega
    · exfalso; simp [x4SgStart, x4FinLen] at hlo hX; omega
    · have hr0 : r' = 0 := by
        rcases hS with ⟨rfl, hX, rfl, rfl⟩ | ⟨rfl, hX, rfl, rfl⟩ | ⟨rfl, hX, rfl, rfl⟩ <;>
          (simp [x4SgPos, x4SgR] at hlo hhi hX; omega)
      subst hr0
      exact sg_popEdge_mem rfl rfl rfl hS
    all_goals (exfalso; simp [x4LastStart, x4SgPos, x4SgR] at hhi hX; omega)

private theorem w5_step {q : Vec4 Nat} (hb : X4Bounds q) (hc : X4Causal q) {cid : CoreId} {r : Nat}
    (hne3 : cid ≠ 3) (hr1 : 1 ≤ r) (hr2 : r ≤ 17) (hk : q.get cid < (x4Toks cid).length)
    (hlo : x4SgPos cid r ≤ q.get cid) (hhi : q.get cid < x4SgPos cid (r + 1)) :
    X4WinStepGoal q cid hk := by
  let s : Vec4 Nat := ⟨x4SgPos 0 (r - 1), x4SgPos 1 (r - 1), x4SgPos 2 (r - 1), x4SgPos 3 (r - 1)⟩
  have hsGet : ∀ c : CoreId, s.get c = x4SgPos c (r - 1) := fun c => by
    rcases fin4_cases c with rfl | rfl | rfl | rfl <;> rfl
  have hAllLo : x4SgPos 0 (r - 1) ≤ q.e0 ∧ x4SgPos 1 (r - 1) ≤ q.e1 ∧
      x4SgPos 2 (r - 1) ≤ q.e2 ∧ x4TotLen 3 ≤ q.e3 := by
    have hdisj : (cid = 0 ∧ x4SgPos 0 ((r - 1) + 1) ≤ q.e0) ∨
        (cid = 1 ∧ x4SgPos 1 ((r - 1) + 1) ≤ q.e1) ∨
        (cid = 2 ∧ x4SgPos 2 ((r - 1) + 1) ≤ q.e2) := by
      rw [show r - 1 + 1 = r by omega]
      rcases fin4_cases cid with rfl | rfl | rfl | rfl
      · exact .inl ⟨rfl, hlo⟩
      · exact .inr (.inl ⟨rfl, hlo⟩)
      · exact .inr (.inr ⟨rfl, hlo⟩)
      · exact absurd rfl hne3
    exact causal_sg_all_ge hc (r := r - 1) (by omega) hdisj
  have hge : ∀ c, s.get c ≤ q.get c := fun c => by
    rw [hsGet]; rcases fin4_cases c with rfl | rfl | rfl | rfl
    · exact hAllLo.1
    · exact hAllLo.2.1
    · exact hAllLo.2.2.1
    · change x4SgPos 3 (r - 1) ≤ q.e3
      have h3 := hAllLo.2.2.2
      simp [x4SgPos, x4SgR, x4TotLen, x4LastStart, x4LastLen] at h3 ⊢; omega
  have hle : ∀ c, q.get c ≤ min (x4SgPos c (r + 2)) (x4LastStart c) := fun c =>
    Classical.byContradiction fun hgt => by
      have hmin : ¬(q.get c ≤ x4SgPos c (r + 2)) ∨ ¬(q.get c ≤ x4LastStart c) := by omega
      have hge18 : x4SgPos c (r + 2) + 1 ≤ q.get c ∨ (r = 17 ∧ x4LastStart c + 1 ≤ q.get c) := by
        rcases hmin with h1 | h2
        · exact .inl (by omega)
        · by_cases hr17 : r = 17
          · exact .inr ⟨hr17, by omega⟩
          · have : x4SgPos c (r + 2) ≤ x4LastStart c := by
              have hle18 : x4SgPos c (r + 2) ≤ x4SgPos c 18 := by
                unfold x4SgPos; have := Nat.mul_le_mul_left (x4SgR c) (show r + 2 ≤ 18 by omega)
                omega
              have := x4LastStart_eq c; omega
            exact .inl (by omega)
      rcases hge18 with h1 | ⟨rfl, h2⟩
      · have hgt' : ∀ c', x4SgPos c' (r + 2) + 1 ≤ q.get c' →
            x4SgPos c' (r + 1 + 1) ≤ q.get c' := by
          intro c' hc'; rw [show r + 1 + 1 = r + 2 by omega]; omega
        have hbad : x4SgPos 0 (r + 1) ≤ q.e0 → x4SgPos 1 (r + 1) ≤ q.e1 →
            x4SgPos 2 (r + 1) ≤ q.e2 → False := fun h0 h1 h2 => by
          rcases fin4_cases cid with rfl | rfl | rfl | rfl
          · change q.e0 < x4SgPos 0 (r + 1) at hhi; omega
          · change q.e1 < x4SgPos 1 (r + 1) at hhi; omega
          · change q.e2 < x4SgPos 2 (r + 1) at hhi; omega
          · exact absurd rfl hne3
        rcases fin4_cases c with rfl | rfl | rfl | rfl
        · have ⟨h0, h1, h2, _⟩ :=
            causal_sg_all_ge hc (r := r + 1) (by omega) (cid := 0) (.inl ⟨rfl, hgt' 0 h1⟩)
          exact hbad h0 h1 h2
        · have ⟨h0, h1, h2, _⟩ :=
            causal_sg_all_ge hc (r := r + 1) (by omega) (cid := 1) (.inr (.inl ⟨rfl, hgt' 1 h1⟩))
          exact hbad h0 h1 h2
        · have ⟨h0, h1, h2, _⟩ :=
            causal_sg_all_ge hc (r := r + 1) (by omega) (cid := 2) (.inr (.inr ⟨rfl, hgt' 2 h1⟩))
          exact hbad h0 h1 h2
        · have h3 := hb.2.2.2
          have h3eq : x4SgPos 3 (r + 2) = x4TotLen 3 := by
            simp [x4SgPos, x4SgR, x4TotLen, x4LastStart, x4LastLen]
          change x4SgPos 3 (r + 2) + 1 ≤ q.e3 at h1; omega
      · have h0ge19 : x4SgPos 0 19 ≤ q.e0 := by
          have hl := hc.2.2.2.2.2.2.2.2.2.2.2.2
          have hl0 : x4LastStart 0 = x4SgPos 0 19 := by decide
          rcases fin4_cases c with rfl | rfl | rfl | rfl
          · change x4LastStart 0 + 1 ≤ q.e0 at h2; omega
          · have := hl.1 h2; omega
          · have := hl.2.1 h2; omega
          · have h3 := hb.2.2.2
            have h3eq : x4LastStart 3 = x4TotLen 3 := by decide
            change x4LastStart 3 + 1 ≤ q.e3 at h2; omega
        have ⟨h0, h1, h2', _⟩ := causal_sg_all_ge hc (r := 18) (by decide) (cid :=
          0) (.inl ⟨rfl, h0ge19⟩)
        rcases fin4_cases cid with rfl | rfl | rfl | rfl
        · change q.e0 < x4SgPos 0 18 at hhi; omega
        · change q.e1 < x4SgPos 1 18 at hhi; omega
        · change q.e2 < x4SgPos 2 18 at hhi; omega
        · exact absurd rfl hne3
  have hleW : ∀ c, q.get c - s.get c ≤ (w5Toks c).length := fun c => by
    rw [w5_len, hsGet]; have h1 := Nat.le_trans (hle c) (Nat.min_le_left _ _)
    have h2 : x4SgPos c (r + 2) = x4SgPos c (r - 1) + 3 * x4SgR c := by
      rw [show r + 2 = (r - 1) + 3 by omega, x4SgPos_add]
    omega
  have hcert : checkWinToks w5Toks ⟨0, 0, 0, 4⟩ ⟨0, 0, 0, 0⟩ w5Edges 6 cid
      (x4SgR cid) (2 * x4SgR cid) = true := by
    rcases fin4_cases cid with rfl | rfl | rfl | rfl
    · exact w5_toks_cert.1
    · exact w5_toks_cert.2.1
    · exact w5_toks_cert.2.2
    · exact absurd rfl hne3
  have hE : ∀ e ∈ w5Edges, e.2.1 ≤ (vec4Sub q s).get e.1 → e.2.2.2 ≤ (vec4Sub q s).get e.2.2.1 := by
    intro e hm; simp only [w5Edges, List.mem_append] at hm
    rcases hm with (hm1 | hm2) | hm3
    · have hS' := hc.2.2.2.2.2.2.2.2.2.2.2.1 (r - 1) (by omega)
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hm1
      rcases hm1 with rfl | rfl | rfl | rfl | rfl
      · exact lift_edge hge rfl rfl hS'.2.1
      · exact lift_edge hge rfl rfl hS'.2.2.1
      · exact lift_edge hge rfl rfl hS'.2.2.2.1
      · exact lift_edge hge rfl rfl hS'.2.2.2.2.1
      · exact lift_edge hge rfl rfl hS'.2.2.2.2.2
    · exact sgEdges_of_causal hc hge (r := r) (by omega)
        (by dsimp [s]; simp [x4SgPos, x4SgR]; omega)
        (by dsimp [s]; simp [x4SgPos, x4SgR]; omega)
        (by dsimp [s]; simp [x4SgPos, x4SgR]; omega)
        ⟨fun h => by omega, fun _ => rfl⟩ e hm2
    · exact sgEdges_of_causal hc hge (r := r + 1) (by omega)
        (by dsimp [s]; simp [x4SgPos, x4SgR]; omega)
        (by dsimp [s]; simp [x4SgPos, x4SgR]; omega)
        (by dsimp [s]; simp [x4SgPos, x4SgR]; omega)
        ⟨fun h => by omega, fun _ => by dsimp [s]; simp [x4SgPos, x4SgR]; omega⟩ e hm3
  let B : Vec4 Nat := ⟨(x4BaseSg (r - 1)).e0, (x4BaseSg (r - 1)).e1,
    (x4BaseSg (r - 1)).e2, (x4BaseSg (r - 1)).e3 - 4⟩
  have hs1 : x4SgPos cid r = x4SgPos cid (r - 1) + x4SgR cid := by
    have h := x4SgPos_add cid (r - 1) 1
    rw [show r - 1 + 1 = r by omega] at h; omega
  have hs2 : x4SgPos cid (r + 1) = x4SgPos cid (r - 1) + 2 * x4SgR cid := by
    rw [show r + 1 = (r - 1) + 2 by omega, x4SgPos_add]
  have hloc : q.get cid - x4SgPos cid r < (sgRoundToks r cid).length := by
    rw [sgRoundToks_len]; simp only [show r < 18 by omega, ↓reduceIte]; omega
  have hkW : q.get cid - s.get cid < (w5Toks cid).length := by
    rw [w5_len, hsGet]; omega
  refine win_both_lift (s := s) (B := B) hcert w5_edges_cert hge hleW hE
    (by rw [hsGet]; omega)
    (by rw [hsGet]; omega) hkW hk ?_ ?_ ?_ ?_
  · have hkeq : q.get cid = x4SgPos cid r + (q.get cid - x4SgPos cid r) := by omega
    have hBadd : (⟨(x4BaseSg r).e0, (x4BaseSg r).e1, (x4BaseSg r).e2, (x4BaseSg r).e3 -
      4⟩ : Vec4 Nat) =
        ⟨B.e0 + 1, B.e1 + 4, B.e2 + 4, B.e3 + 5⟩ := by
      dsimp only [B]; simp only [x4BaseSg, x4BaseSg0, x4BaseFin, x4BaseLad]; congr 1 <;> omega
    have hG : (x4Toks cid)[q.get cid]'hk =
        shiftTok ⟨B.e0 + 1, B.e1 + 4, B.e2 + 4, B.e3 + 5⟩
          ((sgTpl true cid)[q.get cid - x4SgPos cid r]'(by
            have := sgRoundToks_eq_shift r cid; rw [this, List.length_map] at hloc
            simpa [show r < 18 by omega] using hloc)) := by
      have h1 : (x4Toks cid)[q.get cid]'hk =
          (x4Toks cid)[x4SgPos cid r + (q.get cid - x4SgPos cid r)]'(hkeq ▸ hk) := by
            simp only [← hkeq]
      rw [h1, x4Toks_getElem_sg cid (by omega) hloc _, ← hBadd]
      simp only [show decide (r < 18) = true by simp [show r < 18 by omega]]
    have hsub : q.get cid - s.get cid - x4SgR cid = q.get cid - x4SgPos cid r := by
      rw [hsGet]; omega
    have hW : (w5Toks cid)[q.get cid - s.get cid]'hkW =
        shiftTok ⟨1, 4, 4, 5⟩
          ((sgTpl true cid)[q.get cid - x4SgPos cid r]'(by
            have := sgRoundToks_eq_shift r cid; rw [this, List.length_map] at hloc
            simpa [show r < 18 by omega] using hloc)) := by
      change (sgTpl true cid ++ (sgTpl true cid).map (shiftTok ⟨1, 4, 4, 5⟩) ++
        (sgTpl true cid).map (shiftTok ⟨2, 8, 8, 10⟩))[q.get cid -
          s.get cid]'(by simpa only [w5Toks] using hkW) = _
      refine (getElem_mid (by rw [sgTpl_true_len, hsGet]; omega)
        (by rw [sgTpl_true_len, List.length_map, sgTpl_true_len, hsGet]; omega)
        _ (by rw [sgTpl_true_len, hsub, List.length_map, sgTpl_true_len]; omega)).trans ?_
      simp only [sgTpl_true_len, hsub, List.getElem_map]
    rw [hG, hW]
    exact shiftTok_rel (B := B) (D := ⟨1, 4, 4, 5⟩) ⟨fun _ _ h => h, fun _ _ h => h, fun _ _ h => h⟩
  · intro f
    have h0 := (w5_counts 0 f hr1 hr2 (hge 0) (hle 0)).1
    have h1 := (w5_counts 1 f hr1 hr2 (hge 1) (hle 1)).1
    have h2 := (w5_counts 2 f hr1 hr2 (hge 2) (hle 2)).1
    have h3 := (w5_counts 3 f hr1 hr2 (hge 3) (hle 3)).1
    have hIP := init_sum_push f; have hLP := lad_sum_push f
    have hFP := fin_sum_push f; have hSP := sg_sum_push f
    have hB : B.get f + (⟨0, 0, 0, 4⟩ : Vec4 Nat).get f =
        (x4BaseLad 0).get f + (⟨27, 35, 36, 44⟩ : Vec4 Nat).get f * 255 +
        (⟨16, 16, 8, 12⟩ : Vec4 Nat).get f + (⟨1, 4, 4, 5⟩ : Vec4 Nat).get f * (r - 1) := by
      rcases fin4_cases f with rfl | rfl | rfl | rfl <;>
        (simp only [B, x4BaseSg, x4BaseSg0, x4BaseFin, x4BaseLad, Vec4.get, fid0_val, fid1_val,
          fid2_val, fid3_val]; omega)
    have hdist : ∀ a b c d n : Nat, (a + b + c + d) * n = a * n + b * n + c * n + d * n := by
      intro a b c d n; simp [Nat.add_mul]
    rw [← hIP, ← hLP, ← hFP, ← hSP, hdist, hdist] at hB
    unfold totPush; dsimp only [s] at h0 h1 h2 h3 ⊢
    change x4InitFifoLens.get f + countTokPush f ((x4Toks 0).take (q.get 0)) +
      countTokPush f ((x4Toks 1).take (q.get 1)) + countTokPush f ((x4Toks 2).take (q.get 2)) +
      countTokPush f ((x4Toks 3).take (q.get 3)) = _
    rw [h0, h1, h2, h3]
    simp only [Vec4.get, fid0_val, fid1_val, fid2_val, fid3_val] at hB ⊢; omega
  · intro f
    have h0 := (w5_counts 0 f hr1 hr2 (hge 0) (hle 0)).2
    have h1 := (w5_counts 1 f hr1 hr2 (hge 1) (hle 1)).2
    have h2 := (w5_counts 2 f hr1 hr2 (hge 2) (hle 2)).2
    have h3 := (w5_counts 3 f hr1 hr2 (hge 3) (hle 3)).2
    have hIG := init_sum_pop f; have hLG := lad_sum_pop f
    have hFG := fin_sum_pop f; have hSG := sg_sum_pop f
    have hB : B.get f + (⟨0, 0, 0, 0⟩ : Vec4 Nat).get f =
        (x4BaseLad 0).get f + (⟨27, 35, 36, 44⟩ : Vec4 Nat).get f * 255 +
        (⟨16, 16, 8, 8⟩ : Vec4 Nat).get f + (⟨1, 4, 4, 5⟩ : Vec4 Nat).get f * (r - 1) := by
      rcases fin4_cases f with rfl | rfl | rfl | rfl <;>
        (simp only [B, x4BaseSg, x4BaseSg0, x4BaseFin, x4BaseLad, Vec4.get, fid0_val, fid1_val,
          fid2_val, fid3_val]; omega)
    have hdist : ∀ a b c d n : Nat, (a + b + c + d) * n = a * n + b * n + c * n + d * n := by
      intro a b c d n; simp [Nat.add_mul]
    rw [← hIG, ← hLG, ← hFG, ← hSG, hdist, hdist] at hB
    unfold totPop; dsimp only [s] at h0 h1 h2 h3 ⊢
    change countTokPop f ((x4Toks 0).take (q.get 0)) + countTokPop f ((x4Toks 1).take (q.get 1)) +
      countTokPop f ((x4Toks 2).take (q.get 2)) + countTokPop f ((x4Toks 3).take (q.get 3)) = _
    rw [h0, h1, h2, h3]
    simp only [Vec4.get, fid0_val, fid1_val, fid2_val, fid3_val] at hB ⊢; omega
  · intro b Y he
    rcases he with ⟨rfl, hX, rfl, rfl⟩ | ⟨rfl, hX, rfl, rfl⟩ | ⟨rfl, hX, rfl, rfl⟩ |
      ⟨r', hr', hL⟩ | ⟨rfl, hX, rfl, rfl⟩ | ⟨rfl, hX, rfl, rfl⟩ | ⟨rfl, hX, rfl, rfl⟩ |
      ⟨rfl, hX, rfl, rfl⟩ | ⟨r', hr', hS⟩ | ⟨rfl, hX, rfl, rfl⟩ | ⟨rfl, hX, rfl, rfl⟩ |
      ⟨rfl, hX, rfl, rfl⟩ | ⟨rfl, hX, rfl, rfl⟩
    · exfalso
      simp [x4SgPos, x4SgStart, x4FinStart, x4LadStart, x4L, x4R, x4FinLen, x4SgR] at hlo hX; omega
    · exfalso
      simp [x4SgPos, x4SgStart, x4FinStart, x4LadStart, x4L, x4R, x4FinLen, x4SgR] at hlo hX; omega
    · exfalso
      simp [x4SgPos, x4SgStart, x4FinStart, x4LadStart, x4L, x4R, x4FinLen, x4SgR] at hlo hX; omega
    · exfalso
      rcases hL with ⟨rfl, hX, rfl, rfl⟩ | ⟨rfl, hX, rfl, rfl⟩ | ⟨rfl, hX, rfl, rfl⟩ |
        ⟨rfl, hX, rfl, rfl⟩ | ⟨rfl, hX, rfl, rfl⟩ | ⟨rfl, hX, rfl, rfl⟩ |
        ⟨rfl, hX, rfl, rfl⟩ | ⟨rfl, hX, rfl, rfl⟩ | ⟨rfl, hX, rfl, rfl⟩ |
        ⟨rfl, hX, rfl, rfl⟩ | ⟨rfl, hX, rfl, rfl⟩ | ⟨rfl, hX, rfl, rfl⟩ |
        ⟨rfl, hX, rfl, rfl⟩ | ⟨rfl, hX, rfl, rfl⟩ | ⟨_, rfl, hX, rfl, rfl⟩ |
        ⟨_, rfl, hX, rfl, rfl⟩ <;>
        (simp [x4SgPos, x4SgStart, x4FinStart, x4LadStart, x4L, x4R, x4FinLen,
          x4SgR] at hlo hX; omega)
    · exfalso; simp [x4SgPos, x4SgStart, x4FinLen, x4SgR] at hlo hX; omega
    · exfalso; simp [x4SgPos, x4SgStart, x4FinLen, x4SgR] at hlo hX; omega
    · exfalso; simp [x4SgPos, x4SgStart, x4FinLen, x4SgR] at hlo hX; omega
    · exfalso; simp [x4SgPos, x4SgStart, x4FinLen, x4SgR] at hlo hX; omega
    · have hreq : r' = r := by
        rcases hS with ⟨rfl, hX, rfl, rfl⟩ | ⟨rfl, hX, rfl, rfl⟩ | ⟨rfl, hX, rfl, rfl⟩ <;>
          (simp [x4SgPos, x4SgR] at hlo hhi hX; omega)
      subst hreq
      exact sg_popEdge_mem
        (by dsimp [s]; simp [x4SgPos, x4SgR]; omega)
        (by dsimp [s]; simp [x4SgPos, x4SgR]; omega)
        (by dsimp [s]; simp [x4SgPos, x4SgR]; omega) hS
    all_goals (exfalso; simp [x4LastStart, x4SgPos, x4SgR] at hhi hX; omega)

private theorem w6_step {q : Vec4 Nat} (hb : X4Bounds q) (hc : X4Causal q) {cid : CoreId}
    (hne3 : cid ≠ 3) (hk : q.get cid < (x4Toks cid).length)
    (hlo : x4SgPos cid 18 ≤ q.get cid) :
    X4WinStepGoal q cid hk := by
  let s : Vec4 Nat := ⟨x4SgPos 0 17, x4SgPos 1 17, x4SgPos 2 17, x4SgPos 3 17⟩
  have hsGet : ∀ c : CoreId, s.get c = x4SgPos c 17 := fun c => by
    rcases fin4_cases c with rfl | rfl | rfl | rfl <;> rfl
  have hAllLo : x4SgPos 0 17 ≤ q.e0 ∧ x4SgPos 1 17 ≤ q.e1 ∧
      x4SgPos 2 17 ≤ q.e2 ∧ x4TotLen 3 ≤ q.e3 := by
    have hdisj : (cid = 0 ∧ x4SgPos 0 18 ≤ q.e0) ∨
        (cid = 1 ∧ x4SgPos 1 18 ≤ q.e1) ∨ (cid = 2 ∧ x4SgPos 2 18 ≤ q.e2) := by
      rcases fin4_cases cid with rfl | rfl | rfl | rfl
      · exact .inl ⟨rfl, hlo⟩
      · exact .inr (.inl ⟨rfl, hlo⟩)
      · exact .inr (.inr ⟨rfl, hlo⟩)
      · exact absurd rfl hne3
    exact causal_sg_all_ge hc (r := 17) (by decide) hdisj
  have hge : ∀ c, s.get c ≤ q.get c := fun c => by
    rw [hsGet]; rcases fin4_cases c with rfl | rfl | rfl | rfl
    · exact hAllLo.1
    · exact hAllLo.2.1
    · exact hAllLo.2.2.1
    · change x4SgPos 3 17 ≤ q.e3
      have h3 := hAllLo.2.2.2
      simp [x4SgPos, x4SgR, x4TotLen, x4LastStart, x4LastLen] at h3 ⊢; omega
  have hle : ∀ c, q.get c ≤ x4TotLen c := fun c => by
    rcases fin4_cases c with rfl | rfl | rfl | rfl
    · exact hb.1
    · exact hb.2.1
    · exact hb.2.2.1
    · exact hb.2.2.2
  have hw6Len : ∀ c : CoreId, (w6Toks c).length = x4TotLen c - x4SgPos c 17 := fun c => by
    rcases fin4_cases c with rfl | rfl | rfl | rfl <;> decide
  have hleW : ∀ c, q.get c - s.get c ≤ (w6Toks c).length := fun c => by
    rw [hw6Len, hsGet]; have := hle c; omega
  have hcert : checkWinToks w6Toks ⟨0, 0, 0, 4⟩ ⟨0, 0, 0, 0⟩ w6Edges 6 cid
      (x4SgR cid) (x4TotLen cid - x4SgPos cid 17) = true := by
    rcases fin4_cases cid with rfl | rfl | rfl | rfl
    · exact w6_toks_cert.1
    · exact w6_toks_cert.2.1
    · exact w6_toks_cert.2.2
    · exact absurd rfl hne3
  have hE : ∀ e ∈ w6Edges, e.2.1 ≤ (vec4Sub q s).get e.1 → e.2.2.2 ≤ (vec4Sub q s).get e.2.2.1 := by
    intro e hm; simp only [w6Edges, List.mem_append] at hm
    rcases hm with (hm1 | hm2) | hm3
    · have hS' := hc.2.2.2.2.2.2.2.2.2.2.2.1 17 (by decide)
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hm1
      rcases hm1 with rfl | rfl | rfl | rfl | rfl
      · exact lift_edge hge rfl rfl hS'.2.1
      · exact lift_edge hge rfl rfl hS'.2.2.1
      · exact lift_edge hge rfl rfl hS'.2.2.2.1
      · exact lift_edge hge rfl rfl hS'.2.2.2.2.1
      · exact lift_edge hge rfl rfl hS'.2.2.2.2.2
    · exact sgEdges_of_causal hc hge (r := 18) (by decide) rfl rfl rfl
        ⟨fun h => (by cases h), fun _ => rfl⟩ e hm2
    · exact lastEdges_of_causal hc hge rfl rfl rfl e hm3
  let B : Vec4 Nat := ⟨(x4BaseSg 17).e0, (x4BaseSg 17).e1, (x4BaseSg 17).e2, (x4BaseSg 17).e3 - 4⟩
  have hkTot : q.get cid < x4TotLen cid := by rwa [x4Toks_length] at hk
  have hkW : q.get cid - s.get cid < (w6Toks cid).length := by
    rw [hw6Len, hsGet]; have := hge cid; rw [hsGet] at this; omega
  refine win_both_lift (s := s) (B := B) hcert w6_edges_cert hge hleW hE
    (by rw [hsGet]; unfold x4SgPos at hlo ⊢; omega)
    (by rw [hsGet]; have := hge cid; rw [hsGet] at this; omega) hkW hk ?_ ?_ ?_ ?_
  · by_cases hL : q.get cid < x4LastStart cid
    · have hloc : q.get cid - x4SgPos cid 18 < (sgRoundToks 18 cid).length := by
        have := x4LastStart_eq cid; omega
      have hkeq : q.get cid = x4SgPos cid 18 + (q.get cid - x4SgPos cid 18) := by omega
      have hlen18 : (sgTpl false cid).length = (sgRoundToks 18 cid).length := by
        rw [sgRoundToks_eq_shift, List.length_map]; rfl
      have hG : (x4Toks cid)[q.get cid]'hk =
          shiftTok ⟨(x4BaseSg 18).e0, (x4BaseSg 18).e1, (x4BaseSg 18).e2, (x4BaseSg 18).e3 - 4⟩
            ((sgTpl false cid)[q.get cid - x4SgPos cid 18]'(by rw [hlen18]; exact hloc)) := by
        have h1 : (x4Toks cid)[q.get cid]'hk =
            (x4Toks cid)[x4SgPos cid 18 + (q.get cid - x4SgPos cid 18)]'(hkeq ▸ hk) := by
          simp only [← hkeq]
        rw [h1, x4Toks_getElem_sg cid (r := 18) (by decide) hloc _]; rfl
      have hsub : q.get cid - s.get cid - x4SgR cid = q.get cid - x4SgPos cid 18 := by
        rw [hsGet]; unfold x4SgPos; omega
      have hW : (w6Toks cid)[q.get cid - s.get cid]'hkW =
          shiftTok ⟨1, 4, 4, 5⟩
            ((sgTpl false cid)[q.get cid - x4SgPos cid 18]'(by rw [hlen18]; exact hloc)) := by
        change (sgTpl true cid ++ (sgTpl false cid).map (shiftTok ⟨1, 4, 4, 5⟩) ++
          (lastTpl cid).map (shiftTok ⟨2, 8, 8, 10⟩))[q.get cid -
            s.get cid]'(by simpa only [w6Toks] using hkW) = _
        refine (getElem_mid (by rw [sgTpl_true_len, hsGet]; unfold x4SgPos at hlo ⊢; omega)
          (by rw [sgTpl_true_len, List.length_map, hlen18, hsGet]; have :=
            x4LastStart_eq cid; unfold x4SgPos at this ⊢; omega)
          _ (by rw [sgTpl_true_len, hsub, List.length_map, hlen18]; exact hloc)).trans ?_
        simp only [sgTpl_true_len, hsub, List.getElem_map]
      rw [hG, hW]
      exact shiftTok_rel (B := B) (D := ⟨1, 4, 4, 5⟩) ⟨fun _ _ h => h, fun _ _ h => h, fun _ _ h =>
        h⟩
    · have hloc : q.get cid - x4LastStart cid < x4LastLen cid := by unfold x4TotLen at hkTot; omega
      have hkeq : q.get cid = x4LastStart cid + (q.get cid - x4LastStart cid) := by omega
      have hG : (x4Toks cid)[q.get cid]'hk =
          shiftTok x4BaseLast
            ((lastTpl cid)[q.get cid - x4LastStart cid]'(by rw [lastTpl_len]; exact hloc)) := by
        have h1 : (x4Toks cid)[q.get cid]'hk =
            (x4Toks cid)[x4LastStart cid + (q.get cid - x4LastStart cid)]'(hkeq ▸ hk) := by
          simp only [← hkeq]
        rw [h1, x4Toks_getElem_last cid hloc _]
      have hlen2 : (sgTpl true cid ++ (sgTpl false cid).map (shiftTok ⟨1, 4, 4, 5⟩)).length =
          x4LastStart cid - x4SgPos cid 17 := by
        rcases fin4_cases cid with rfl | rfl | rfl | rfl
        · decide
        · decide
        · decide
        · exact absurd rfl hne3
      have hsub : q.get cid - s.get cid - (x4LastStart cid - x4SgPos cid 17) =
          q.get cid - x4LastStart cid := by
        have : x4SgPos cid 17 ≤ x4LastStart cid := by
          have := x4LastStart_eq cid; unfold x4SgPos at this ⊢; omega
        rw [hsGet]; omega
      have hW : (w6Toks cid)[q.get cid - s.get cid]'hkW =
          shiftTok ⟨2, 8, 8, 10⟩
            ((lastTpl cid)[q.get cid - x4LastStart cid]'(by rw [lastTpl_len]; exact hloc)) := by
        change ((sgTpl true cid ++ (sgTpl false cid).map (shiftTok ⟨1, 4, 4, 5⟩)) ++
          (lastTpl cid).map (shiftTok ⟨2, 8, 8, 10⟩))[q.get cid -
            s.get cid]'(by simpa only [w6Toks] using hkW) = _
        refine (List.getElem_append_right (by rw [hlen2, hsGet]; omega)).trans ?_
        simp only [hlen2, hsub, List.getElem_map]
      rw [hG, hW]
      exact shiftTok_rel (B := B) (D := ⟨2, 8, 8, 10⟩) ⟨fun _ _ h => h, fun _ _ h => h, fun _ _ h =>
        h⟩
  · intro f
    have h0 := (w6_counts 0 f (hge 0) (hle 0)).1; have h1 := (w6_counts 1 f (hge 1) (hle 1)).1
    have h2 := (w6_counts 2 f (hge 2) (hle 2)).1; have h3 := (w6_counts 3 f (hge 3) (hle 3)).1
    have hIP := init_sum_push f; have hLP := lad_sum_push f
    have hFP := fin_sum_push f; have hSP := sg_sum_push f
    have hB : B.get f + (⟨0, 0, 0, 4⟩ : Vec4 Nat).get f =
        (x4BaseLad 0).get f + (⟨27, 35, 36, 44⟩ : Vec4 Nat).get f * 255 +
        (⟨16, 16, 8, 12⟩ : Vec4 Nat).get f + (⟨1, 4, 4, 5⟩ : Vec4 Nat).get f * 17 := by
      rcases fin4_cases f with rfl | rfl | rfl | rfl <;> decide
    have hdist : ∀ a b c d n : Nat, (a + b + c + d) * n = a * n + b * n + c * n + d * n := by
      intro a b c d n; simp [Nat.add_mul]
    rw [← hIP, ← hLP, ← hFP, ← hSP, hdist, hdist] at hB
    unfold totPush; dsimp only [s] at h0 h1 h2 h3 ⊢
    change x4InitFifoLens.get f + countTokPush f ((x4Toks 0).take (q.get 0)) +
      countTokPush f ((x4Toks 1).take (q.get 1)) + countTokPush f ((x4Toks 2).take (q.get 2)) +
      countTokPush f ((x4Toks 3).take (q.get 3)) = _
    rw [h0, h1, h2, h3]
    simp only [Vec4.get, fid0_val, fid1_val, fid2_val, fid3_val] at hB ⊢; omega
  · intro f
    have h0 := (w6_counts 0 f (hge 0) (hle 0)).2; have h1 := (w6_counts 1 f (hge 1) (hle 1)).2
    have h2 := (w6_counts 2 f (hge 2) (hle 2)).2; have h3 := (w6_counts 3 f (hge 3) (hle 3)).2
    have hIG := init_sum_pop f; have hLG := lad_sum_pop f
    have hFG := fin_sum_pop f; have hSG := sg_sum_pop f
    have hB : B.get f + (⟨0, 0, 0, 0⟩ : Vec4 Nat).get f =
        (x4BaseLad 0).get f + (⟨27, 35, 36, 44⟩ : Vec4 Nat).get f * 255 +
        (⟨16, 16, 8, 8⟩ : Vec4 Nat).get f + (⟨1, 4, 4, 5⟩ : Vec4 Nat).get f * 17 := by
      rcases fin4_cases f with rfl | rfl | rfl | rfl <;> decide
    have hdist : ∀ a b c d n : Nat, (a + b + c + d) * n = a * n + b * n + c * n + d * n := by
      intro a b c d n; simp [Nat.add_mul]
    rw [← hIG, ← hLG, ← hFG, ← hSG, hdist, hdist] at hB
    unfold totPop; dsimp only [s] at h0 h1 h2 h3 ⊢
    change countTokPop f ((x4Toks 0).take (q.get 0)) + countTokPop f ((x4Toks 1).take (q.get 1)) +
      countTokPop f ((x4Toks 2).take (q.get 2)) + countTokPop f ((x4Toks 3).take (q.get 3)) = _
    rw [h0, h1, h2, h3]
    simp only [Vec4.get, fid0_val, fid1_val, fid2_val, fid3_val] at hB ⊢; omega
  · intro b Y he
    rcases he with ⟨rfl, hX, rfl, rfl⟩ | ⟨rfl, hX, rfl, rfl⟩ | ⟨rfl, hX, rfl, rfl⟩ |
      ⟨r', hr', hL⟩ | ⟨rfl, hX, rfl, rfl⟩ | ⟨rfl, hX, rfl, rfl⟩ | ⟨rfl, hX, rfl, rfl⟩ |
      ⟨rfl, hX, rfl, rfl⟩ | ⟨r', hr', hS⟩ | ⟨rfl, hX, rfl, rfl⟩ | ⟨rfl, hX, rfl, rfl⟩ |
      ⟨rfl, hX, rfl, rfl⟩ | ⟨rfl, hX, rfl, rfl⟩
    · exfalso
      simp [x4SgPos, x4SgStart, x4FinStart, x4LadStart, x4L, x4R, x4FinLen, x4SgR] at hlo hX; omega
    · exfalso
      simp [x4SgPos, x4SgStart, x4FinStart, x4LadStart, x4L, x4R, x4FinLen, x4SgR] at hlo hX; omega
    · exfalso
      simp [x4SgPos, x4SgStart, x4FinStart, x4LadStart, x4L, x4R, x4FinLen, x4SgR] at hlo hX; omega
    · exfalso
      rcases hL with ⟨rfl, hX, rfl, rfl⟩ | ⟨rfl, hX, rfl, rfl⟩ | ⟨rfl, hX, rfl, rfl⟩ |
        ⟨rfl, hX, rfl, rfl⟩ | ⟨rfl, hX, rfl, rfl⟩ | ⟨rfl, hX, rfl, rfl⟩ |
        ⟨rfl, hX, rfl, rfl⟩ | ⟨rfl, hX, rfl, rfl⟩ | ⟨rfl, hX, rfl, rfl⟩ |
        ⟨rfl, hX, rfl, rfl⟩ | ⟨rfl, hX, rfl, rfl⟩ | ⟨rfl, hX, rfl, rfl⟩ |
        ⟨rfl, hX, rfl, rfl⟩ | ⟨rfl, hX, rfl, rfl⟩ | ⟨_, rfl, hX, rfl, rfl⟩ |
        ⟨_, rfl, hX, rfl, rfl⟩ <;>
        (simp [x4SgPos, x4SgStart, x4FinStart, x4LadStart, x4L, x4R, x4FinLen,
          x4SgR] at hlo hX; omega)
    · exfalso; simp [x4SgPos, x4SgStart, x4FinLen, x4SgR] at hlo hX; omega
    · exfalso; simp [x4SgPos, x4SgStart, x4FinLen, x4SgR] at hlo hX; omega
    · exfalso; simp [x4SgPos, x4SgStart, x4FinLen, x4SgR] at hlo hX; omega
    · exfalso; simp [x4SgPos, x4SgStart, x4FinLen, x4SgR] at hlo hX; omega
    · have hr18 : r' = 18 := by
        rcases hS with ⟨rfl, hX, rfl, rfl⟩ | ⟨rfl, hX, rfl, rfl⟩ | ⟨rfl, hX, rfl, rfl⟩ <;>
          (simp [x4SgPos, x4SgR] at hlo hX; omega)
      subst hr18
      have ⟨hY, hm⟩ := sg_popEdge_mem (s := s) (o0 := 13) (o1 := 12) (o2 := 12) (p1 :=
        12) rfl rfl rfl hS
      exact ⟨hY, List.mem_append_left _ hm⟩
    · rw [hX]; exact ⟨by decide, by decide⟩
    · rw [hX]; exact ⟨by decide, by decide⟩
    · rw [hX]; exact ⟨by decide, by decide⟩
    · rw [hX]; exact ⟨by decide, by decide⟩

/-! ## 4. `x4TokOrder : TokOrderSpec` & Final FIFO2/3 Output Extraction -/

private theorem x4Tok_win_step {q : Vec4 Nat} (hb : X4Bounds q) (hc : X4Causal q)
    {cid : CoreId} (hk : q.get cid < (x4Toks cid).length) :
    X4WinStepGoal q cid hk := by
  have hkTot : q.get cid < x4TotLen cid := by rwa [x4Toks_length] at hk
  by_cases h1 : q.get cid < x4LadStart cid 1
  · exact w1_step hc hk h1
  · by_cases h2 : q.get cid < x4LadStart cid 254
    · have hRpos : 0 < x4R cid := by rcases fin4_cases cid with rfl | rfl | rfl | rfl <;> decide
      let r := (q.get cid - x4L cid) / x4R cid
      have hr1 : 1 ≤ r := by
        dsimp only [r]; unfold x4LadStart at h1
        have : x4R cid * 1 ≤ q.get cid - x4L cid := by omega
        have := Nat.div_le_div_right (c := x4R cid) this
        rwa [Nat.mul_div_cancel_left 1 hRpos] at this
      have hr2 : r ≤ 253 := by
        dsimp only [r]; unfold x4LadStart at h2
        have hlt : q.get cid - x4L cid < x4R cid * 254 := by omega
        have := Nat.div_lt_of_lt_mul hlt; omega
      have hlo : x4LadStart cid r ≤ q.get cid := by
        dsimp only [r]; unfold x4LadStart
        have := Nat.mul_div_le (q.get cid - x4L cid) (x4R cid)
        have hgeL : x4L cid ≤ q.get cid := by unfold x4LadStart at h1; omega
        omega
      have hhi : q.get cid < x4LadStart cid (r + 1) := by
        dsimp only [r]; unfold x4LadStart
        have hdm := Nat.div_add_mod (q.get cid - x4L cid) (x4R cid)
        have hmlt := Nat.mod_lt (q.get cid - x4L cid) hRpos
        rw [Nat.mul_succ]; omega
      exact w2_step hc hr1 hr2 hk hlo hhi
    · by_cases h3 : q.get cid < x4SgStart cid
      · exact w3_step hb hc hk (by omega) h3
      · have hne3 : cid ≠ 3 := by
          intro h3'; subst h3'
          have : x4TotLen 3 = x4SgStart 3 := rfl
          omega
        by_cases h4 : q.get cid < x4SgPos cid 1
        · by_cases hc2w : cid = 2 ∧ q.get 2 = x4SgStart 2
          · rcases hc2w with ⟨rfl, hq2⟩
            have hW : (x4Toks 2)[q.get 2]'hk = .evWait 256#32 := by
              have h1' : (x4Toks 2)[q.get 2]'hk =
                  (x4Toks 2)[x4SgPos 2 0 + 0]'(by simpa [x4SgPos, hq2] using hk) := by
                simp only [x4SgPos, Nat.mul_zero, Nat.add_zero, hq2]
              rw [h1', x4Toks_getElem_sg 2 (r := 0) (by decide) (by rw [sgRoundToks_len]; decide)]
              rfl
            dsimp only [X4WinStepGoal]
            rw [hW]
            exact ⟨trivial, fun _ _ h => by cases h⟩
          · exact w4_step hb hc hne3 hk (by omega) h4 hc2w
        · by_cases h5 : q.get cid < x4SgPos cid 18
          · have hSpos : 0 < x4SgR cid := by
              rcases fin4_cases cid with rfl | rfl | rfl | rfl
              · decide
              · decide
              · decide
              · exact absurd rfl hne3
            let r := (q.get cid - x4SgStart cid) / x4SgR cid
            have hr1 : 1 ≤ r := by
              dsimp only [r]; unfold x4SgPos at h4
              have : x4SgR cid * 1 ≤ q.get cid - x4SgStart cid := by omega
              have := Nat.div_le_div_right (c := x4SgR cid) this
              rwa [Nat.mul_div_cancel_left 1 hSpos] at this
            have hr2 : r ≤ 17 := by
              dsimp only [r]; unfold x4SgPos at h5
              have := Nat.div_lt_of_lt_mul (show q.get cid - x4SgStart cid < x4SgR cid *
                18 by omega)
              omega
            have hlo : x4SgPos cid r ≤ q.get cid := by
              dsimp only [r]; unfold x4SgPos
              have := Nat.mul_div_le (q.get cid - x4SgStart cid) (x4SgR cid)
              omega
            have hhi : q.get cid < x4SgPos cid (r + 1) := by
              dsimp only [r]; unfold x4SgPos
              have hdm := Nat.div_add_mod (q.get cid - x4SgStart cid) (x4SgR cid)
              have hmlt := Nat.mod_lt (q.get cid - x4SgStart cid) hSpos
              rw [Nat.mul_succ]; omega
            exact w5_step hb hc hne3 hr1 hr2 hk hlo hhi
          · exact w6_step hb hc hne3 hk (by omega)

private theorem isHalt_shiftTok (b : Vec4 Nat) (t : IoTok) :
    (shiftTok b t = .halt) ↔ (t = .halt) := by
  cases t <;> simp [shiftTok]

private theorem x4Tok_halt_only {cid : CoreId} {k : Nat} (hk : k < (x4Toks cid).length)
    (hh : (x4Toks cid)[k]'hk = .halt) :
    cid = 0 ∧ k + 1 = (x4Toks 0).length := by
  have hnotHalt : ∀ (ts : List IoTok), (ts.all fun t => t != .halt) = true →
      ∀ (i : Nat) (hi : i < ts.length), ts[i]'hi ≠ .halt := by
    intro ts hall i hi heq
    have h1 := List.all_eq_true.mp hall (ts[i]'hi) (List.getElem_mem hi)
    rw [heq] at h1; cases h1
  have hInit : ∀ c : CoreId, ((initToks c).all fun t => t != .halt) = true := fun c => by
    rcases fin4_cases c with rfl | rfl | rfl | rfl <;> decide
  have hFin : ∀ c : CoreId, ((finTpl c).all fun t => t != .halt) = true := fun c => by
    rcases fin4_cases c with rfl | rfl | rfl | rfl <;> decide
  have hSg : ∀ b c, ((sgTpl b c).all fun t => t != .halt) = true := fun b c => by
    cases b <;> rcases fin4_cases c with rfl | rfl | rfl | rfl <;> decide
  have hLad : ∀ iter c (i : Nat) (hi : i < (ladTpl iter c).length),
      (ladTpl iter c)[i]'hi ≠ .halt := by
    intro iter c i hi heq
    let isH : IoTok → Bool := fun t => match t with | .halt => true | _ => false
    have htag : (ladTpl iter c).map isH = (ladTpl 0 c).map isH := by
      rcases fin4_cases c with rfl | rfl | rfl | rfl <;>
        simp [isH, ladTpl, ladRoundToks, altPushPop, pushRange, popRange]
    have h0 : ((ladTpl 0 c).all fun t => t != .halt) = true := by
      rcases fin4_cases c with rfl | rfl | rfl | rfl <;> decide
    have hget : ((ladTpl iter c).map isH)[i]'(by simp; exact hi) =
        ((ladTpl 0 c).map isH)[i]'(by
          simp; rw [ladTpl_len]; rw [ladTpl_len] at hi; exact hi) := by simp only [htag]
    simp only [List.getElem_map, heq, isH] at hget
    have hne0 := hnotHalt (ladTpl 0 c) h0 i (by rw [ladTpl_len]; rw [ladTpl_len] at hi; exact hi)
    cases hti : (ladTpl 0 c)[i]'(by rw [ladTpl_len]; rw [ladTpl_len] at hi; exact hi) <;>
      rw [hti] at hget hne0
    all_goals first | (cases hget; done) | exact absurd rfl hne0
  have hgetIdx : ∀ {k' : Nat} (heq : k = k'), (x4Toks cid)[k']'(heq ▸ hk) = .halt := by
    intro k' heq; subst heq; exact hh
  have hkTot : k < x4TotLen cid := by rwa [x4Toks_length] at hk
  by_cases h1 : k < x4L cid
  · rw [x4Toks_getElem_init cid h1 hk] at hh
    exact absurd hh (hnotHalt _ (hInit cid) k _)
  · by_cases h2 : k < x4FinStart cid
    · have hRpos : 0 < x4R cid := by rcases fin4_cases cid with rfl | rfl | rfl | rfl <;> decide
      let r := (k - x4L cid) / x4R cid; let loc := (k - x4L cid) % x4R cid
      have hr : r < 255 := by
        dsimp only [r]; unfold x4FinStart x4LadStart at h2; exact Nat.div_lt_of_lt_mul (by omega)
      have hloc : loc < x4R cid := Nat.mod_lt _ hRpos
      have hkeq : k = x4LadStart cid r + loc := by
        dsimp only [r, loc]; unfold x4LadStart; have := Nat.div_add_mod (k - x4L cid) (x4R cid)
        omega
      have h := hgetIdx hkeq
      rw [x4Toks_getElem_lad cid hr hloc _, isHalt_shiftTok] at h
      exact absurd h (hLad (254 - r) cid loc _)
    · by_cases h3 : k < x4SgStart cid
      · have hloc : k - x4FinStart cid < x4FinLen cid := by unfold x4SgStart at h3; omega
        have h := hgetIdx (show k = x4FinStart cid + (k - x4FinStart cid) by omega)
        rw [x4Toks_getElem_fin cid hloc _, isHalt_shiftTok] at h
        exact absurd h (hnotHalt _ (hFin cid) _ _)
      · by_cases h4 : k < x4LastStart cid
        · have hne3 : cid ≠ 3 := by intro h3'; subst h3'; exact h3 h4
          have hSpos : 0 < x4SgR cid := by
            rcases fin4_cases cid with rfl | rfl | rfl | rfl
            · decide
            · decide
            · decide
            · exact absurd rfl hne3
          let r := (k - x4SgStart cid) / x4SgR cid; let loc := (k - x4SgStart cid) % x4SgR cid
          have hr : r < 19 := by
            dsimp only [r]; rcases fin4_cases cid with rfl | rfl | rfl | rfl
            · simp [x4LastStart, x4SgR] at h4 ⊢; omega
            · simp [x4LastStart, x4SgR] at h4 ⊢; omega
            · simp [x4LastStart, x4SgR] at h4 ⊢; omega
            · exact absurd rfl hne3
          have hloc : loc < (sgRoundToks r cid).length := by
            dsimp only [r, loc]; rw [sgRoundToks_len]
            rcases fin4_cases cid with rfl | rfl | rfl | rfl
            · simp only [x4LastStart, x4SgR, fid0_val] at h4 ⊢; split <;> omega
            · simp only [x4LastStart, x4SgR, fid1_val] at h4 ⊢; split <;> omega
            · simp only [x4LastStart, x4SgR, fid2_val] at h4 ⊢; split <;> omega
            · exact absurd rfl hne3
          have hkeq : k = x4SgPos cid r + loc := by
            dsimp only [r, loc]; unfold x4SgPos
            have := Nat.div_add_mod (k - x4SgStart cid) (x4SgR cid); omega
          have h := hgetIdx hkeq
          rw [x4Toks_getElem_sg cid hr hloc _, isHalt_shiftTok] at h
          exact absurd h (hnotHalt _ (hSg (decide (r < 18)) cid) loc _)
        · have hloc : k - x4LastStart cid < x4LastLen cid := by unfold x4TotLen at hkTot; omega
          have h := hgetIdx (show k = x4LastStart cid + (k - x4LastStart cid) by omega)
          rw [x4Toks_getElem_last cid hloc _, isHalt_shiftTok] at h
          rcases fin4_cases cid with rfl | rfl | rfl | rfl
          · have hlast0 : ∀ i (hi : i < (lastTpl 0).length), (lastTpl 0)[i]'hi = .halt → i =
              38 := by
              intro i hi heq
              have hall : ((List.range 38).all fun j => (lastTpl 0).getD j .halt != .halt) = true :=
                by decide
              by_cases h38 : i = 38
              · exact h38
              · have hlt38 : i < 38 := by
                  have : (lastTpl 0).length = 39 := rfl; omega
                have hc1 := List.all_eq_true.mp hall i (List.mem_range.mpr hlt38)
                have hg : (lastTpl 0).getD i .halt = (lastTpl 0)[i]'hi := by
                  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]; rfl
                rw [hg, heq] at hc1; cases hc1
            have h38 := hlast0 (k - x4LastStart 0) _ h
            have htot0 : x4TotLen 0 = x4LastStart 0 + 39 := rfl
            exact ⟨rfl, by rw [x4Toks_length]; omega⟩
          · exact absurd h (hnotHalt _ (by decide : ((lastTpl 1).all fun t =>
              t != .halt) = true) _ _)
          · exact absurd h (hnotHalt _ (by decide : ((lastTpl 2).all fun t =>
              t != .halt) = true) _ _)
          · simp [x4LastLen] at hloc

public section

/-- **Complete 4-Core X25519 Shape-Level Ordering Specification (`x4TokOrder`):**
Proves arbitrary-interleaving FIFO mutual exclusion, exact stream-index matching, 11-bit event
coherence, and unique Core-0 final halt across all 76,655 IO tokens. -/
noncomputable def x4TokOrder : TokOrderSpec x4InitFifoLens x4Toks where
  ordInv := X4OrdInv
  ord_init := by
    have hLpos : ∀ c r, 0 < x4LadStart c r := fun c r => by
      have : 0 < x4L c := by rcases fin4_cases c with rfl | rfl | rfl | rfl <;> decide
      unfold x4LadStart; omega
    have hFpos : ∀ c, 0 < x4FinStart c := fun c => by
      rcases fin4_cases c with rfl | rfl | rfl | rfl <;> decide
    have hSpos : ∀ c, 0 < x4SgStart c := fun c => by
      rcases fin4_cases c with rfl | rfl | rfl | rfl <;> decide
    have hSgpos : ∀ c r, 0 < x4SgPos c r := fun c r => by
      have := hSpos c; unfold x4SgPos; omega
    have hLastpos : ∀ c, 0 < x4LastStart c := fun c => by
      rcases fin4_cases c with rfl | rfl | rfl | rfl <;> decide
    have h0 : ∀ {a : Nat} {P : Prop}, 0 < a → a ≤ 0 → P := fun h1 h2 => absurd h2 (by omega)
    have h0p : ∀ {a b : Nat} {P : Prop}, 0 < a → a + b ≤ 0 → P := fun h1 h2 => absurd h2 (by omega)
    have h01 : ∀ {a b : Nat} {P : Prop}, 0 < b → a + b ≤ 0 → P := fun h1 h2 => absurd h2 (by omega)
    refine ⟨⟨Nat.zero_le _, Nat.zero_le _, Nat.zero_le _, Nat.zero_le _⟩, ?_, ?_⟩
    · refine ⟨h0 (by decide), h0 (by decide), h0 (by decide), h0 (by decide),
        fun r _ => ⟨h01 (by decide), h01 (by decide), h01 (by decide), h01 (by decide),
          h01 (by decide), h01 (by decide), h01 (by decide), h01 (by decide),
          h01 (by decide), h01 (by decide), h01 (by decide), h01 (by decide),
          h01 (by decide), h01 (by decide), h01 (by decide), h01 (by decide),
          h01 (by decide), h01 (by decide), h01 (by decide),
          h0 (hLpos 0 (r + 1)), h0 (hLpos 1 (r + 1)), h0 (hLpos 2 (r + 1)),
          fun _ => h01 (by decide), fun _ => h01 (by decide)⟩,
        h0p (hFpos 0), h0p (hFpos 1), h0p (hFpos 1), h0p (hFpos 0), h0p (hFpos 1),
        h0p (hSpos 2),
        fun r _ => ⟨fun _ => h0p (hSgpos 2 r), h0p (hSgpos 1 r), h0p (hSgpos 2 r),
          h0p (hSgpos 0 r), h0p (hSgpos 0 r), h0p (hSgpos 1 r)⟩,
        h0p (hLastpos 1), h0p (hLastpos 2), h0p (hLastpos 0), h0p (hLastpos 0)⟩
    · intro b hb
      match b, hb with
      | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ | 8, _ | 9, _ | 10, _ => decide
  ord_step := fun q ev cid hk hinv _ => by
    dsimp only
    have hb' : X4Bounds (q.set cid (q.get cid + 1)) := by
      have hkTot : q.get cid < x4TotLen cid := by rwa [x4Toks_length] at hk
      rcases hinv.1 with ⟨b0, b1, b2, b3⟩
      rcases fin4_cases cid with rfl | rfl | rfl | rfl
      · change q.e0 < x4TotLen 0 at hkTot
        exact ⟨by change q.e0 + 1 ≤ _; omega, b1, b2, b3⟩
      · change q.e1 < x4TotLen 1 at hkTot
        exact ⟨b0, by change q.e1 + 1 ≤ _; omega, b2, b3⟩
      · change q.e2 < x4TotLen 2 at hkTot
        exact ⟨b0, b1, by change q.e2 + 1 ≤ _; omega, b3⟩
      · change q.e3 < x4TotLen 3 at hkTot
        exact ⟨b0, b1, b2, by change q.e3 + 1 ≤ _; omega⟩
    have ⟨hIdx, hPop⟩ := x4Tok_win_step hinv.1 hinv.2.1 hk
    have hEv := x4EvBit_step hinv hk
    have hNoPop : (∀ f idx, (x4Toks cid)[q.get cid]'hk ≠ .pop f idx) →
        ∀ b Y, X4PopEdge cid (q.get cid + 1) b Y → Y ≤ q.get b := fun hnp _ _ he => by
      obtain ⟨f, idx, hp⟩ := x4PopEdge_isPop hk he
      exact absurd hp (hnp f idx)
    have hNoWait : (∀ m, (x4Toks cid)[q.get cid]'hk ≠ .evWait m) →
        ∀ b Y, X4WaitEdge cid (q.get cid + 1) b Y → Y ≤ q.get b := fun hnw _ _ he => by
      obtain ⟨m, hw⟩ := x4WaitEdge_isWait hk he
      exact absurd hw (hnw m)
    cases htk : (x4Toks cid)[q.get cid]'hk with
    | push f idx =>
      rw [htk] at hIdx hEv
      intro _
      exact ⟨hIdx, hb', x4Causal_step hinv.2.1 (hNoPop (by simp [htk])) (hNoWait (by simp [htk])),
        hEv⟩
    | pushAny f idx =>
      rw [htk] at hIdx hEv
      intro _
      exact ⟨hIdx, hb', x4Causal_step hinv.2.1 (hNoPop (by simp [htk])) (hNoWait (by simp [htk])),
        hEv⟩
    | pop f idx =>
      rw [htk] at hIdx hEv
      intro hlt
      exact ⟨hIdx, hb', x4Causal_step hinv.2.1 (hPop f idx htk hlt) (hNoWait (by simp [htk])), hEv⟩
    | evSet mask =>
      rw [htk] at hEv
      exact ⟨hb', x4Causal_step hinv.2.1 (hNoPop (by simp [htk])) (hNoWait (by simp [htk])), hEv⟩
    | evClr mask =>
      rw [htk] at hEv
      exact ⟨hb', x4Causal_step hinv.2.1 (hNoPop (by simp [htk])) (hNoWait (by simp [htk])), hEv⟩
    | evWait mask =>
      rw [htk] at hEv
      intro hwait
      exact ⟨hb', x4Causal_step hinv.2.1 (hNoPop (by simp [htk]))
        (fun _ _ he => x4Causal_evWait hinv hk htk hwait he), hEv⟩
    | halt =>
      rw [htk] at hEv
      obtain ⟨rfl, hlen0⟩ := x4Tok_halt_only hk htk
      exact ⟨rfl, hlen0, hb',
        x4Causal_step hinv.2.1 (hNoPop (by simp [htk])) (hNoWait (by simp [htk])), hEv⟩

/-- Expose `x4TokOrder.ordInv` definitionally as `X4OrdInv`. -/
theorem x4TokOrder_ordInv : x4TokOrder.ordInv = X4OrdInv := by rfl

/-- Exact FIFO push/pop stream-index matching under `X4Bounds ∧ X4Causal` (unconditional). -/
theorem x4Tok_idx_match {q : Vec4 Nat} (hb : X4Bounds q) (hc : X4Causal q)
    {cid : CoreId} (hk : q.get cid < (x4Toks cid).length) :
    match (x4Toks cid)[q.get cid]'hk with
    | .push f idx | .pushAny f idx => totPush x4InitFifoLens x4Toks q f = idx
    | .pop f idx => totPop x4Toks q f = idx
    | _ => True :=
  (x4Tok_win_step hb hc hk).1

/-- Whenever Core 0 reaches the end of its IO stream under `X4OrdInv`, all 4 cores are at
    `x4TotLen`, yielding exact `FIFO2 = protocol4Out k u` and `FIFO3.length = 1`. -/
theorem x4_done_fifo2_fifo3 {k u : List (BitVec 32)} (hk : k.length = 8) (hu : u.length = 8)
    {p : Vec4 Nat} {sh : BioSharedState}
    (hcomm : TokCommInv (x4Stream k u) x4InitFifoLens x4Toks x4TokOrder (x4FullTr k u) p sh)
    (hp0 : p.get 0 = (x4FullTr k u 0).length) :
    (sh.fifos.get ⟨2, by decide⟩).entries = protocol4Out k u ∧
    (protocol4Out k u).length = 8 ∧
    (sh.fifos.get ⟨3, by decide⟩).entries.length = 1 := by
  have hmatch0 := x4TokListMatch k u hk hu 0
  have hq0 : (ioPosVec (x4FullTr k u) p).e0 = x4TotLen 0 := by
    change ioPos (x4FullTr k u 0) (p.get 0) = x4TotLen 0
    rw [hp0, ioPos_length, ← hmatch0.1, x4Toks_length]
  rcases hcomm with ⟨hSl, ⟨hB, hC, _⟩, _⟩
  let q := ioPosVec (x4FullTr k u) p
  change X4Bounds q at hB
  change X4Causal q at hC
  have hq1 : q.e1 = x4TotLen 1 := by
    have hge := hC.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      (by change x4LastStart 0 + 5 ≤ q.e0; rw [hq0]; decide)
    have hle := hB.2.1
    change x4LastStart 1 + 3 ≤ q.e1 at hge
    have : x4TotLen 1 = x4LastStart 1 + 3 := rfl; omega
  have hq2 : q.e2 = x4TotLen 2 := by
    have hge := hC.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
      (by change x4LastStart 0 + 13 ≤ q.e0; rw [hq0]; decide)
    have hle := hB.2.2.1
    change x4LastStart 2 + 10 ≤ q.e2 at hge
    have : x4TotLen 2 = x4LastStart 2 + 10 := rfl; omega
  have hq3 : q.e3 = x4TotLen 3 := by
    have hge := (x4Causal_sgStart_c0_to_all hC (by change x4SgStart 0 ≤ q.e0; rw [hq0]; decide)).2.2
    have hle := hB.2.2.2; omega
  have hdist : ∀ a b c d n : Nat, (a + b + c + d) * n = a * n + b * n + c * n + d * n := by
    intro a b c d n; simp [Nat.add_mul]
  have hTotP : ∀ f : FifoId, totPush x4InitFifoLens x4Toks q f =
      x4BaseLast.get f + (⟨9, 2, 10, 9⟩ : Vec4 Nat).get f := fun f => by
    have hEq (c : CoreId) : countTokPush f ((x4Toks c).take (x4TotLen c)) =
        initPushTot c f + ladPushTot c f * 255 + finPushTot c f +
        sgPushTot c f * 18 + sg18PushTot c f + countTokPush f (lastTpl c) := by
      have h := x4Toks_take_push_last c f (loc := x4LastLen c) (Nat.le_refl _)
      rw [show (lastTpl c).take (x4LastLen c) = lastTpl c by rw [← lastTpl_len c, List.take_length]]
        at h
      exact h
    change x4InitFifoLens.get f + countTokPush f ((x4Toks 0).take q.e0) +
      countTokPush f ((x4Toks 1).take q.e1) + countTokPush f ((x4Toks 2).take q.e2) +
      countTokPush f ((x4Toks 3).take q.e3) = _
    rw [hq0, hq1, hq2, hq3, hEq 0, hEq 1, hEq 2, hEq 3]
    have hB : x4BaseLast.get f = (x4BaseLad 0).get f +
        (⟨27, 35, 36, 44⟩ : Vec4 Nat).get f * 255 + (⟨16, 16, 8, 12⟩ : Vec4 Nat).get f +
        (⟨1, 4, 4, 5⟩ : Vec4 Nat).get f * 18 + (⟨1, 4, 4, 1⟩ : Vec4 Nat).get f := by
      rcases fin4_cases f with rfl | rfl | rfl | rfl <;> decide
    rw [hB, ← init_sum_push f, ← lad_sum_push f, ← fin_sum_push f, ← sg_sum_push f,
      ← sg18_sum_push f, ← last_sum_push f, hdist, hdist]
    omega
  have hTotG : ∀ f : FifoId, totPop x4Toks q f =
      x4BaseLast.get f + (⟨9, 2, 2, 8⟩ : Vec4 Nat).get f := fun f => by
    have hEq (c : CoreId) : countTokPop f ((x4Toks c).take (x4TotLen c)) =
        initPopTot c f + ladPopTot c f * 255 + finPopTot c f +
        sgPopTot c f * 18 + sg18PopTot c f + countTokPop f (lastTpl c) := by
      have h := x4Toks_take_pop_last c f (loc := x4LastLen c) (Nat.le_refl _)
      rw [show (lastTpl c).take (x4LastLen c) = lastTpl c by rw [← lastTpl_len c, List.take_length]]
        at h
      exact h
    change countTokPop f ((x4Toks 0).take q.e0) + countTokPop f ((x4Toks 1).take q.e1) +
      countTokPop f ((x4Toks 2).take q.e2) + countTokPop f ((x4Toks 3).take q.e3) = _
    rw [hq0, hq1, hq2, hq3, hEq 0, hEq 1, hEq 2, hEq 3]
    have hB : x4BaseLast.get f = (x4BaseLad 0).get f +
        (⟨27, 35, 36, 44⟩ : Vec4 Nat).get f * 255 + (⟨16, 16, 8, 8⟩ : Vec4 Nat).get f +
        (⟨1, 4, 4, 5⟩ : Vec4 Nat).get f * 18 + (⟨1, 4, 4, 5⟩ : Vec4 Nat).get f := by
      rcases fin4_cases f with rfl | rfl | rfl | rfl <;> decide
    have hEq18 : sg18PopTot 0 f + sg18PopTot 1 f + sg18PopTot 2 f + sg18PopTot 3 f =
        sgPopTot 0 f + sgPopTot 1 f + sgPopTot 2 f + sgPopTot 3 f := by
      rw [sg18_sum_pop f, sg_sum_pop f]
    rw [hB, ← init_sum_pop f, ← lad_sum_pop f, ← fin_sum_pop f, ← sg_sum_pop f,
      ← last_sum_pop f, hdist, hdist]
    omega
  obtain ⟨_, hlen2, _, hent2⟩ := hSl ⟨2, by decide⟩
  obtain ⟨_, hlen3, _, _⟩ := hSl ⟨3, by decide⟩
  have hP2 := hTotP ⟨2, by decide⟩; have hG2 := hTotG ⟨2, by decide⟩
  have hP3 := hTotP ⟨3, by decide⟩; have hG3 := hTotG ⟨3, by decide⟩
  have hf2Len : (sh.fifos.get ⟨2, by decide⟩).entries.length = 8 := by
    rw [hlen2, hP2, hG2]; simp [Vec4.get]
  have hf3Len : (sh.fifos.get ⟨3, by decide⟩).entries.length = 1 := by
    rw [hlen3, hP3, hG3]; simp [Vec4.get]
  have houtLen : (protocol4Out k u).length = 8 := by
    rw [← VexPerspective.bytesToWords32_words32ToBytes k,
      ← VexPerspective.bytesToWords32_words32ToBytes u,
      protocol4Out_eq_x25519Spec _ _
        (by rw [VexPerspective.words32ToBytes_length, hk])
        (by rw [VexPerspective.words32ToBytes_length, hu]),
      VexPerspective.bytesToWords32_length, VexPerspective.x25519Spec_length]
  refine ⟨?_, houtLen, hf3Len⟩
  apply List.ext_getElem (hf2Len.trans houtLen.symm)
  intro i hi1 hi2
  have h2eq : (⟨2, by decide⟩ : FifoId) = 2 := rfl
  rw [h2eq] at hent2 hG2
  have hget := hent2 i hi1
  have hS2 : (x4Stream k u 2).getD (totPop x4Toks q 2 + i) none =
      some ((protocol4Out k u).get ⟨i, hi2⟩) := by
    have hu' := drv_clearU4_len hu
    have hLadLen2 : ∀ n st, st.x2.length = 8 → st.z2.length = 8 → st.x3.length = 8 →
        st.z3.length = 8 → (ladLoopStream (clampK4 k) (clearU4 u) n st 2).length = 36 * n := by
      intro n; induction n with
      | zero => intros; rfl
      | succ m ih =>
        intro st hx2 hz2 hx3 hz3
        have hl := drv_ladder4Round_lens hu' (kt := scalarBitMask (clampK4 k) m) hx2 hz2 hx3 hz3
        rw [ladLoopStream, List.length_append, ih _
          hl.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hl.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
          hl.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hl.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2]
        have hch : (ladStreamChunk st (ladder4Round (clearU4 u) (scalarBitMask (clampK4 k) m) st)
          2).length = 36 := by
          simp only [ladStreamChunk, fid2_val, List.length_map, List.length_append,
            List.length_cons,
            List.length_nil, rot7, hx2, hl.2.2.2.2.1]
        rw [hch]; omega
    have hSgLen2 : ∀ n z, (sgLoopStream z n 2).length = 4 * n := by
      intro n; induction n with
      | zero => intros; rfl
      | succ m ih =>
        intro z
        rw [sgLoopStream, List.length_append, ih z]
        have : (sgRoundStreamChunk m (sg4Step m (sg4Run z m)) 2).length = 4 := rfl
        rw [this]; omega
    have hl255 := drv_ladder4Loop_lens 255 (k' := clampK4 k) hu' (st := ladder4Init (clearU4 u))
      rfl rfl hu' rfl
    let pref := (clearU4 u).map some ++
      ladLoopStream (clampK4 k) (clearU4 u) 255 (ladder4Init (clearU4 u)) 2 ++
      finStreamChunk (ladder4After255 (clampK4 k) (clearU4 u))
        (ladder4FinalZ2 (clampK4 k) (clearU4 u))
        (feFreeze8 (ladder4FinalZ2 (clampK4 k) (clearU4 u))) 2 ++
      sgLoopStream (feFreeze8 (ladder4FinalZ2 (clampK4 k) (clearU4 u))) 19 2
    have hprefLen : pref.length = x4BaseLast.e2 := by
      dsimp only [pref]
      rw [List.length_append, List.length_append, List.length_append, List.length_map, hu',
        hLadLen2 255 _ rfl rfl hu' rfl, hSgLen2]
      have hfin2 : (finStreamChunk (ladder4After255 (clampK4 k) (clearU4 u))
          (ladder4FinalZ2 (clampK4 k) (clearU4 u))
          (feFreeze8 (ladder4FinalZ2 (clampK4 k) (clearU4 u))) 2).length = 8 := by
        simp [finStreamChunk, ladder4After255, hl255.1]
      rw [hfin2]; decide
    have hEq2 : x4Stream k u 2 = pref ++ lastStreamChunk k u 2 := by
      unfold x4Stream; simp only [pref, fid2_val, List.append_assoc]
    have hidx : totPop x4Toks q 2 + i = pref.length + (2 + i) := by
      rw [hG2, hprefLen]; simp [Vec4.get]; omega
    rw [hEq2, hidx]
    have hge : pref.length ≤ pref.length + (2 + i) := Nat.le_add_right _ _
    have hlt2 : pref.length + (2 + i) < (pref ++ lastStreamChunk k u 2).length := by
      have hlc : (lastStreamChunk k u 2).length = 2 + (protocol4Out k u).length := by
        simp [lastStreamChunk]; omega
      rw [@List.length_append _ pref (lastStreamChunk k u 2), hlc]; omega
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt2, Option.getD_some,
      List.getElem_append_right hge]
    have hsub : pref.length + (2 + i) - pref.length = 2 + i := Nat.add_sub_cancel_left _ _
    simp only [hsub, lastStreamChunk, fid2_val]
    have hgetCons2 : ∀ {α : Type} (a b : α) (xs : List α) (j : Nat) (hj : j < xs.length),
        (a :: b :: xs)[2 + j]'(by simp; omega) = xs[j]'hj := by
      intro α a b xs j hj
      simp [Nat.add_comm]
    have hmapGet : ∀ {α β : Type} (f : α → β) (xs : List α) (j : Nat) (hj : j < xs.length),
        (xs.map f)[j]'(by simp; exact hj) = f (xs.get ⟨j, hj⟩) := by
      intro α β f xs j hj
      rw [List.getElem_map, List.get_eq_getElem]
    rw [hgetCons2 _ _ _ i (by simp; exact hi2), hmapGet]
  rw [hS2] at hget
  simpa [List.get_eq_getElem] using hget

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.X25519_4Bio
