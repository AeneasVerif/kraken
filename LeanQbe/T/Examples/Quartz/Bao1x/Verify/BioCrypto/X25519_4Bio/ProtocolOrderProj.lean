/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.X25519_4Bio.ProtocolOrderWin

/-!
# Global-to-Local Window Projections for `x4Toks` (`ProtocolOrderProj`)

Connects global `x4Toks` token lookups and prefix push/pop counts to the 6 kernel-verified
local windows (`w1Toks`..`w6Toks`) in `ProtocolOrderWin`, yielding zero-sorry push/pop index
matching and pop-edge inductive closure across all 76,655 tokens.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.X25519_4Bio

open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa

/-! ## 1. Base-Sum Identities & Helper Lemmas -/

private theorem init_sum_push (f : FifoId) :
    x4InitFifoLens.get f + initPushTot 0 f + initPushTot 1 f + initPushTot 2 f + initPushTot 3 f =
      (x4BaseLad 0).get f := by
  rcases fin4_cases f with rfl | rfl | rfl | rfl <;> decide

private theorem init_sum_pop (f : FifoId) :
    initPopTot 0 f + initPopTot 1 f + initPopTot 2 f + initPopTot 3 f = (x4BaseLad 0).get f := by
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

private theorem list_getElem_append_mid {α : Type} (a b c : List α) (i : Nat)
    (ha : a.length ≤ i) (hb : i < a.length + b.length)
    (h1 : i < (a ++ b ++ c).length) (h2 : i - a.length < b.length) :
    (a ++ b ++ c)[i]'h1 = b[i - a.length]'h2 := by
  have hlt : i < (a ++ b).length := by rw [List.length_append]; exact hb
  rw [List.getElem_append_left hlt, List.getElem_append_right ha]

private theorem countTokPush_take_app {f : FifoId} (a b : List IoTok) (k : Nat) :
    countTokPush f ((a ++ b).take k) =
      if k ≤ a.length then countTokPush f (a.take k)
      else countTokPush f a + countTokPush f (b.take (k - a.length)) := by
  by_cases h : k ≤ a.length
  · simp only [h, ↓reduceIte, List.take_append_of_le_length h]
  · simp only [h, ↓reduceIte, List.take_append, countTokPush_append,
      List.take_of_length_le (Nat.le_of_not_le h)]

private theorem countTokPop_take_app {f : FifoId} (a b : List IoTok) (k : Nat) :
    countTokPop f ((a ++ b).take k) =
      if k ≤ a.length then countTokPop f (a.take k)
      else countTokPop f a + countTokPop f (b.take (k - a.length)) := by
  by_cases h : k ≤ a.length
  · simp only [h, ↓reduceIte, List.take_append_of_le_length h]
  · simp only [h, ↓reduceIte, List.take_append, countTokPop_append,
      List.take_of_length_le (Nat.le_of_not_le h)]

private theorem countTokPush_sgLoop_take (n : Nat) (hn : n ≤ 19) (cid : CoreId) (fid : FifoId)
    (r loc : Nat) (hr : r < n) (hloc : loc ≤ (sgRoundToks r cid).length) :
    countTokPush fid ((sgLoopToks n cid).take (x4SgR cid * r + loc)) =
      sgPushTot cid fid * r + countTokPush fid ((sgTpl (decide (r < 18)) cid).take loc) := by
  induction n with
  | zero => omega
  | succ m ih =>
    rw [sgLoopToks]
    have hlenM : (sgLoopToks m cid).length = x4SgR cid * m := by
      rw [sgLoopToks_len m (by omega)]
      simp only [show m ≤ 18 by omega, ↓reduceIte]
    by_cases heq : r = m
    · subst heq
      have hge : (sgLoopToks r cid).length ≤ x4SgR cid * r + loc := by rw [hlenM]; omega
      rw [List.take_append, List.take_of_length_le hge, countTokPush_append,
        countTokPush_sgLoop_all r (by omega)]
      simp only [show r ≤ 18 by omega, ↓reduceIte, hlenM, Nat.add_sub_cancel_left,
        sgRoundToks_eq_shift, countTokPush_take_map_shiftTok]
    · have hlt : r < m := by omega
      have hle : x4SgR cid * r + loc ≤ (sgLoopToks m cid).length := by
        rw [hlenM]
        have hlenR : (sgRoundToks r cid).length = x4SgR cid := by
          rw [sgRoundToks_len]; simp only [show r < 18 by omega, ↓reduceIte]
        have hmul : x4SgR cid * (r + 1) ≤ x4SgR cid * m := Nat.mul_le_mul_left _ (by omega)
        rw [Nat.mul_succ] at hmul; omega
      rw [List.take_append_of_le_length hle]
      exact ih (by omega) hlt

private theorem countTokPop_sgLoop_take (n : Nat) (hn : n ≤ 19) (cid : CoreId) (fid : FifoId)
    (r loc : Nat) (hr : r < n) (hloc : loc ≤ (sgRoundToks r cid).length) :
    countTokPop fid ((sgLoopToks n cid).take (x4SgR cid * r + loc)) =
      sgPopTot cid fid * r + countTokPop fid ((sgTpl (decide (r < 18)) cid).take loc) := by
  induction n with
  | zero => omega
  | succ m ih =>
    rw [sgLoopToks]
    have hlenM : (sgLoopToks m cid).length = x4SgR cid * m := by
      rw [sgLoopToks_len m (by omega)]
      simp only [show m ≤ 18 by omega, ↓reduceIte]
    by_cases heq : r = m
    · subst heq
      have hge : (sgLoopToks r cid).length ≤ x4SgR cid * r + loc := by rw [hlenM]; omega
      rw [List.take_append, List.take_of_length_le hge, countTokPop_append,
        countTokPop_sgLoop_all r (by omega)]
      simp only [show r ≤ 18 by omega, ↓reduceIte, hlenM, Nat.add_sub_cancel_left,
        sgRoundToks_eq_shift, countTokPop_take_map_shiftTok]
    · have hlt : r < m := by omega
      have hle : x4SgR cid * r + loc ≤ (sgLoopToks m cid).length := by
        rw [hlenM]
        have hlenR : (sgRoundToks r cid).length = x4SgR cid := by
          rw [sgRoundToks_len]; simp only [show r < 18 by omega, ↓reduceIte]
        have hmul : x4SgR cid * (r + 1) ≤ x4SgR cid * m := Nat.mul_le_mul_left _ (by omega)
        rw [Nat.mul_succ] at hmul; omega
      rw [List.take_append_of_le_length hle]
      exact ih (by omega) hlt

/-! ## 2. Exact `x4Toks` Indexing & Prefix Push/Pop Closed Forms -/

public section

theorem x4Toks_take_push_init (cid : CoreId) (fid : FifoId) {k : Nat} (hk : k ≤ x4L cid) :
    countTokPush fid ((x4Toks cid).take k) = countTokPush fid ((initToks cid).take k) := by
  unfold x4Toks
  simp only [List.append_assoc]
  rw [List.take_append_of_le_length (by rw [initToks_len]; exact hk)]

theorem x4Toks_take_pop_init (cid : CoreId) (fid : FifoId) {k : Nat} (hk : k ≤ x4L cid) :
    countTokPop fid ((x4Toks cid).take k) = countTokPop fid ((initToks cid).take k) := by
  unfold x4Toks
  simp only [List.append_assoc]
  rw [List.take_append_of_le_length (by rw [initToks_len]; exact hk)]

theorem x4Toks_take_push_lad (cid : CoreId) (fid : FifoId) {r loc : Nat}
    (hr : r < 255) (hloc : loc ≤ x4R cid) :
    countTokPush fid ((x4Toks cid).take (x4LadStart cid r + loc)) =
      initPushTot cid fid + ladPushTot cid fid * r +
        countTokPush fid ((ladTpl 0 cid).take loc) := by
  unfold x4Toks
  simp only [List.append_assoc]
  rw [countTokPush_take_app, initToks_len]
  have hge : x4L cid ≤ x4LadStart cid r + loc := by unfold x4LadStart; omega
  have hsub : x4LadStart cid r + loc - x4L cid = x4R cid * r + loc := by unfold x4LadStart; omega
  have hle : x4R cid * r + loc ≤ (ladLoopToks 255 0 cid).length := by
    rw [ladLoopToks_len]
    have hmul : x4R cid * (r + 1) ≤ x4R cid * 255 := Nat.mul_le_mul_left _ (by omega)
    rw [Nat.mul_succ] at hmul; omega
  by_cases hlt : x4LadStart cid r + loc ≤ x4L cid
  · have hr0 : r = 0 := by
      unfold x4LadStart at hlt
      have hpos : 0 < x4R cid := by rcases fin4_cases cid with rfl | rfl | rfl | rfl <;> decide
      cases r with | zero => rfl | succ r' => rw [Nat.mul_succ] at hlt; omega
    have hloc0 : loc = 0 := by subst hr0; unfold x4LadStart at hlt; omega
    subst hr0 hloc0
    simp only [x4LadStart, Nat.mul_zero, Nat.add_zero, List.take_zero, countTokPush]
    rw [List.take_of_length_le (by rw [initToks_len]; exact Nat.le_refl _)]
    simp [initPushTot]
  · simp only [hlt, ↓reduceIte, hsub, List.take_append_of_le_length hle,
      countTokPush_ladLoop_take 255 0 cid fid r loc hr hloc, initPushTot, Nat.add_assoc]

theorem x4Toks_take_pop_lad (cid : CoreId) (fid : FifoId) {r loc : Nat}
    (hr : r < 255) (hloc : loc ≤ x4R cid) :
    countTokPop fid ((x4Toks cid).take (x4LadStart cid r + loc)) =
      initPopTot cid fid + ladPopTot cid fid * r + countTokPop fid ((ladTpl 0 cid).take loc) := by
  unfold x4Toks
  simp only [List.append_assoc]
  rw [countTokPop_take_app, initToks_len]
  have hsub : x4LadStart cid r + loc - x4L cid = x4R cid * r + loc := by unfold x4LadStart; omega
  have hle : x4R cid * r + loc ≤ (ladLoopToks 255 0 cid).length := by
    rw [ladLoopToks_len]
    have hmul : x4R cid * (r + 1) ≤ x4R cid * 255 := Nat.mul_le_mul_left _ (by omega)
    rw [Nat.mul_succ] at hmul; omega
  by_cases hlt : x4LadStart cid r + loc ≤ x4L cid
  · have hr0 : r = 0 := by
      unfold x4LadStart at hlt
      have hpos : 0 < x4R cid := by rcases fin4_cases cid with rfl | rfl | rfl | rfl <;> decide
      cases r with | zero => rfl | succ r' => rw [Nat.mul_succ] at hlt; omega
    have hloc0 : loc = 0 := by subst hr0; unfold x4LadStart at hlt; omega
    subst hr0 hloc0
    simp only [x4LadStart, Nat.mul_zero, Nat.add_zero, List.take_zero, countTokPop]
    rw [List.take_of_length_le (by rw [initToks_len]; exact Nat.le_refl _)]
    simp [initPopTot]
  · simp only [hlt, ↓reduceIte, hsub, List.take_append_of_le_length hle,
      countTokPop_ladLoop_take 255 0 cid fid r loc hr hloc, initPopTot, Nat.add_assoc]

theorem x4Toks_take_push_fin (cid : CoreId) (fid : FifoId) {loc : Nat} (hloc : loc ≤ x4FinLen cid) :
    countTokPush fid ((x4Toks cid).take (x4FinStart cid + loc)) =
      initPushTot cid fid + ladPushTot cid fid * 255 +
        countTokPush fid ((finTpl cid).take loc) := by
  unfold x4Toks
  simp only [List.append_assoc]
  have hgt1 : ¬(x4FinStart cid + loc ≤ (initToks cid).length) := by
    rw [initToks_len]; rcases fin4_cases cid with rfl | rfl | rfl | rfl <;>
      (simp [x4FinStart, x4LadStart, x4L, x4R]; omega)
  have hsub1 : x4FinStart cid + loc - (initToks cid).length = x4R cid * 255 + loc := by
    rw [initToks_len]; unfold x4FinStart x4LadStart; omega
  rw [countTokPush_take_app]; simp only [hgt1, ↓reduceIte, hsub1]
  rw [countTokPush_take_app, ladLoopToks_len]
  by_cases hloc0 : loc = 0
  · subst hloc0
    simp only [Nat.add_zero, Nat.le_refl, ↓reduceIte, List.take_zero, countTokPush]
    rw [show x4R cid * 255 = (ladLoopToks 255 0 cid).length from (ladLoopToks_len 255 0 cid).symm,
      List.take_length, countTokPush_ladLoop_all]
    rfl
  · have hgt2 : ¬(x4R cid * 255 + loc ≤ x4R cid * 255) := by omega
    simp only [hgt2, ↓reduceIte, Nat.add_sub_cancel_left, countTokPush_ladLoop_all]
    rw [List.take_append_of_le_length (by rw [finInitToks_len]; exact hloc),
      finInitToks_eq_shift, countTokPush_take_map_shiftTok]
    simp only [initPushTot, Nat.add_assoc]

theorem x4Toks_take_pop_fin (cid : CoreId) (fid : FifoId) {loc : Nat} (hloc : loc ≤ x4FinLen cid) :
    countTokPop fid ((x4Toks cid).take (x4FinStart cid + loc)) =
      initPopTot cid fid + ladPopTot cid fid * 255 + countTokPop fid ((finTpl cid).take loc) := by
  unfold x4Toks
  simp only [List.append_assoc]
  have hgt1 : ¬(x4FinStart cid + loc ≤ (initToks cid).length) := by
    rw [initToks_len]; rcases fin4_cases cid with rfl | rfl | rfl | rfl <;>
      (simp [x4FinStart, x4LadStart, x4L, x4R]; omega)
  have hsub1 : x4FinStart cid + loc - (initToks cid).length = x4R cid * 255 + loc := by
    rw [initToks_len]; unfold x4FinStart x4LadStart; omega
  rw [countTokPop_take_app]; simp only [hgt1, ↓reduceIte, hsub1]
  rw [countTokPop_take_app, ladLoopToks_len]
  by_cases hloc0 : loc = 0
  · subst hloc0
    simp only [Nat.add_zero, Nat.le_refl, ↓reduceIte, List.take_zero, countTokPop]
    rw [show x4R cid * 255 = (ladLoopToks 255 0 cid).length from (ladLoopToks_len 255 0 cid).symm,
      List.take_length, countTokPop_ladLoop_all]
    rfl
  · have hgt2 : ¬(x4R cid * 255 + loc ≤ x4R cid * 255) := by omega
    simp only [hgt2, ↓reduceIte, Nat.add_sub_cancel_left, countTokPop_ladLoop_all]
    rw [List.take_append_of_le_length (by rw [finInitToks_len]; exact hloc),
      finInitToks_eq_shift, countTokPop_take_map_shiftTok]
    simp only [initPopTot, Nat.add_assoc]

theorem x4Toks_take_push_sg (cid : CoreId) (fid : FifoId) {r loc : Nat}
    (hr : r < 19) (hloc : loc ≤ (sgRoundToks r cid).length) :
    countTokPush fid ((x4Toks cid).take (x4SgPos cid r + loc)) =
      initPushTot cid fid + ladPushTot cid fid * 255 + finPushTot cid fid +
        sgPushTot cid fid * r + countTokPush fid ((sgTpl (decide (r < 18)) cid).take loc) := by
  have hprefLen : (initToks cid ++ ladLoopToks 255 0 cid ++ finInitToks cid).length =
    x4SgStart cid := by
    simp only [List.length_append, initToks_len, ladLoopToks_len, finInitToks_len,
      x4SgStart, x4FinStart, x4LadStart]
  have hprefPush : countTokPush fid (initToks cid ++ ladLoopToks 255 0 cid ++ finInitToks cid) =
      initPushTot cid fid + ladPushTot cid fid * 255 + finPushTot cid fid := by
    simp only [countTokPush_append, countTokPush_ladLoop_all, finInitToks_eq_shift,
      countTokPush_map_shiftTok, initPushTot, finPushTot]
  have hEq : x4Toks cid = (initToks cid ++ ladLoopToks 255 0 cid ++ finInitToks cid) ++
      (sgLoopToks 19 cid ++ sgLastToks cid) := by
    unfold x4Toks; simp only [List.append_assoc]
  rw [hEq, countTokPush_take_app, hprefLen]
  have hleSg : x4SgR cid * r + loc ≤ (sgLoopToks 19 cid).length := by
    rw [sgLoopToks_len 19 (Nat.le_refl 19)]
    simp only [show ¬(19 ≤ 18) by decide, ↓reduceIte]
    rw [sgRoundToks_len] at hloc
    by_cases h18 : r < 18
    · simp only [h18, ↓reduceIte] at hloc
      rcases fin4_cases cid with rfl | rfl | rfl | rfl <;>
        (simp [x4LastStart, x4SgStart, x4SgR] at hloc ⊢; omega)
    · have hr18 : r = 18 := by omega
      subst hr18
      simp only [show ¬(18 < 18) by decide, ↓reduceIte] at hloc
      rcases fin4_cases cid with rfl | rfl | rfl | rfl <;>
        (simp [x4LastStart, x4SgStart, x4SgR] at hloc ⊢; omega)
  by_cases hle0 : x4SgPos cid r + loc ≤ x4SgStart cid
  · have hzr : x4SgR cid * r = 0 ∧ loc = 0 := by unfold x4SgPos at hle0; omega
    have hsg0 : sgPushTot cid fid * r = 0 := by
      rcases fin4_cases cid with rfl | rfl | rfl | rfl
      · simp [x4SgR] at hzr
        have hr0 : r = 0 := by omega
        rw [hr0, Nat.mul_zero]
      · simp [x4SgR] at hzr
        have hr0 : r = 0 := by omega
        rw [hr0, Nat.mul_zero]
      · simp [x4SgR] at hzr
        have hr0 : r = 0 := by omega
        rw [hr0, Nat.mul_zero]
      · have h0 : sgPushTot 3 fid = 0 := by
          rcases fin4_cases fid with rfl | rfl | rfl | rfl <;> decide
        rw [h0, Nat.zero_mul]
    simp only [hle0, ↓reduceIte]
    rw [show x4SgPos cid r + loc = (initToks cid ++ ladLoopToks 255 0 cid ++
      finInitToks cid).length by
      rw [hprefLen]; unfold x4SgPos; omega, List.take_length, hprefPush, hsg0, hzr.2]
    simp [countTokPush]
  · simp only [hle0, ↓reduceIte]
    rw [hprefPush, show x4SgPos cid r + loc - x4SgStart cid = x4SgR cid * r + loc by
      unfold x4SgPos; omega, List.take_append_of_le_length hleSg,
      countTokPush_sgLoop_take 19 (Nat.le_refl 19) cid fid r loc hr hloc]
    omega

theorem x4Toks_take_pop_sg (cid : CoreId) (fid : FifoId) {r loc : Nat}
    (hr : r < 19) (hloc : loc ≤ (sgRoundToks r cid).length) :
    countTokPop fid ((x4Toks cid).take (x4SgPos cid r + loc)) =
      initPopTot cid fid + ladPopTot cid fid * 255 + finPopTot cid fid +
        sgPopTot cid fid * r + countTokPop fid ((sgTpl (decide (r < 18)) cid).take loc) := by
  have hprefLen : (initToks cid ++ ladLoopToks 255 0 cid ++ finInitToks cid).length =
    x4SgStart cid := by
    simp only [List.length_append, initToks_len, ladLoopToks_len, finInitToks_len,
      x4SgStart, x4FinStart, x4LadStart]
  have hprefPop : countTokPop fid (initToks cid ++ ladLoopToks 255 0 cid ++ finInitToks cid) =
      initPopTot cid fid + ladPopTot cid fid * 255 + finPopTot cid fid := by
    simp only [countTokPop_append, countTokPop_ladLoop_all, finInitToks_eq_shift,
      countTokPop_map_shiftTok, initPopTot, finPopTot]
  have hEq : x4Toks cid = (initToks cid ++ ladLoopToks 255 0 cid ++ finInitToks cid) ++
      (sgLoopToks 19 cid ++ sgLastToks cid) := by
    unfold x4Toks; simp only [List.append_assoc]
  rw [hEq, countTokPop_take_app, hprefLen]
  have hleSg : x4SgR cid * r + loc ≤ (sgLoopToks 19 cid).length := by
    rw [sgLoopToks_len 19 (Nat.le_refl 19)]
    simp only [show ¬(19 ≤ 18) by decide, ↓reduceIte]
    rw [sgRoundToks_len] at hloc
    by_cases h18 : r < 18
    · simp only [h18, ↓reduceIte] at hloc
      rcases fin4_cases cid with rfl | rfl | rfl | rfl <;>
        (simp [x4LastStart, x4SgStart, x4SgR] at hloc ⊢; omega)
    · have hr18 : r = 18 := by omega
      subst hr18
      simp only [show ¬(18 < 18) by decide, ↓reduceIte] at hloc
      rcases fin4_cases cid with rfl | rfl | rfl | rfl <;>
        (simp [x4LastStart, x4SgStart, x4SgR] at hloc ⊢; omega)
  by_cases hle0 : x4SgPos cid r + loc ≤ x4SgStart cid
  · have hzr : x4SgR cid * r = 0 ∧ loc = 0 := by unfold x4SgPos at hle0; omega
    have hsg0 : sgPopTot cid fid * r = 0 := by
      rcases fin4_cases cid with rfl | rfl | rfl | rfl
      · simp [x4SgR] at hzr
        have hr0 : r = 0 := by omega
        rw [hr0, Nat.mul_zero]
      · simp [x4SgR] at hzr
        have hr0 : r = 0 := by omega
        rw [hr0, Nat.mul_zero]
      · simp [x4SgR] at hzr
        have hr0 : r = 0 := by omega
        rw [hr0, Nat.mul_zero]
      · have h0 : sgPopTot 3 fid = 0 := by
          rcases fin4_cases fid with rfl | rfl | rfl | rfl <;> decide
        rw [h0, Nat.zero_mul]
    simp only [hle0, ↓reduceIte]
    rw [show x4SgPos cid r + loc = (initToks cid ++ ladLoopToks 255 0 cid ++
      finInitToks cid).length by
      rw [hprefLen]; unfold x4SgPos; omega, List.take_length, hprefPop, hsg0, hzr.2]
    simp [countTokPop]
  · simp only [hle0, ↓reduceIte]
    rw [hprefPop, show x4SgPos cid r + loc - x4SgStart cid = x4SgR cid * r + loc by
      unfold x4SgPos; omega, List.take_append_of_le_length hleSg,
      countTokPop_sgLoop_take 19 (Nat.le_refl 19) cid fid r loc hr hloc]
    omega

theorem x4Toks_take_push_last (cid : CoreId) (fid : FifoId) {loc : Nat} (_ : loc ≤ x4LastLen cid) :
    countTokPush fid ((x4Toks cid).take (x4LastStart cid + loc)) =
      initPushTot cid fid + ladPushTot cid fid * 255 + finPushTot cid fid +
        sgPushTot cid fid * 18 + sg18PushTot cid fid +
          countTokPush fid ((lastTpl cid).take loc) := by
  have hprefLen : (initToks cid ++ ladLoopToks 255 0 cid ++ finInitToks cid ++
    sgLoopToks 19 cid).length =
      x4LastStart cid := by
    simp only [List.length_append, initToks_len, ladLoopToks_len, finInitToks_len,
      sgLoopToks_len 19 (Nat.le_refl 19), show ¬(19 ≤ 18) by decide, ↓reduceIte]
    rcases fin4_cases cid with rfl | rfl | rfl | rfl <;> decide
  have hprefPush : countTokPush fid
      (initToks cid ++ ladLoopToks 255 0 cid ++ finInitToks cid ++ sgLoopToks 19 cid) =
      initPushTot cid fid + ladPushTot cid fid * 255 + finPushTot cid fid +
        sgPushTot cid fid * 18 + sg18PushTot cid fid := by
    simp only [countTokPush_append, countTokPush_ladLoop_all, finInitToks_eq_shift,
      countTokPush_map_shiftTok, countTokPush_sgLoop_all 19 (Nat.le_refl 19),
      show ¬(19 ≤ 18) by decide, ↓reduceIte, initPushTot, finPushTot, Nat.add_assoc]
  unfold x4Toks
  rw [countTokPush_take_app, hprefLen]
  by_cases hloc0 : loc = 0
  · subst hloc0
    simp only [Nat.add_zero, Nat.le_refl, ↓reduceIte]
    rw [show x4LastStart cid =
      (initToks cid ++ ladLoopToks 255 0 cid ++ finInitToks cid ++ sgLoopToks 19 cid).length from
      hprefLen.symm, List.take_length, hprefPush]
    simp [countTokPush]
  · simp only [show ¬(x4LastStart cid + loc ≤ x4LastStart cid) by omega, ↓reduceIte,
      Nat.add_sub_cancel_left, hprefPush, sgLastToks_eq_shift, countTokPush_take_map_shiftTok]

theorem x4Toks_take_pop_last (cid : CoreId) (fid : FifoId) {loc : Nat} (_ : loc ≤ x4LastLen cid) :
    countTokPop fid ((x4Toks cid).take (x4LastStart cid + loc)) =
      initPopTot cid fid + ladPopTot cid fid * 255 + finPopTot cid fid +
        sgPopTot cid fid * 18 + sg18PopTot cid fid + countTokPop fid ((lastTpl cid).take loc) := by
  have hprefLen : (initToks cid ++ ladLoopToks 255 0 cid ++ finInitToks cid ++
    sgLoopToks 19 cid).length =
      x4LastStart cid := by
    simp only [List.length_append, initToks_len, ladLoopToks_len, finInitToks_len,
      sgLoopToks_len 19 (Nat.le_refl 19), show ¬(19 ≤ 18) by decide, ↓reduceIte]
    rcases fin4_cases cid with rfl | rfl | rfl | rfl <;> decide
  have hprefPop : countTokPop fid
      (initToks cid ++ ladLoopToks 255 0 cid ++ finInitToks cid ++ sgLoopToks 19 cid) =
      initPopTot cid fid + ladPopTot cid fid * 255 + finPopTot cid fid +
        sgPopTot cid fid * 18 + sg18PopTot cid fid := by
    simp only [countTokPop_append, countTokPop_ladLoop_all, finInitToks_eq_shift,
      countTokPop_map_shiftTok, countTokPop_sgLoop_all 19 (Nat.le_refl 19),
      show ¬(19 ≤ 18) by decide, ↓reduceIte, initPopTot, finPopTot, Nat.add_assoc]
  unfold x4Toks
  rw [countTokPop_take_app, hprefLen]
  by_cases hloc0 : loc = 0
  · subst hloc0
    simp only [Nat.add_zero, Nat.le_refl, ↓reduceIte]
    rw [show x4LastStart cid =
      (initToks cid ++ ladLoopToks 255 0 cid ++ finInitToks cid ++ sgLoopToks 19 cid).length from
      hprefLen.symm, List.take_length, hprefPop]
    simp [countTokPop]
  · simp only [show ¬(x4LastStart cid + loc ≤ x4LastStart cid) by omega, ↓reduceIte,
      Nat.add_sub_cancel_left, hprefPop, sgLastToks_eq_shift, countTokPop_take_map_shiftTok]

theorem x4Toks_getElem_init (cid : CoreId) {k : Nat} (hk : k < x4L cid)
    (hk' : k < (x4Toks cid).length) :
    (x4Toks cid)[k]'hk' = (initToks cid)[k]'(by rw [initToks_len]; exact hk) := by
  have hEq : x4Toks cid = initToks cid ++ (ladLoopToks 255 0 cid ++ finInitToks cid ++
      sgLoopToks 19 cid ++ sgLastToks cid) := by unfold x4Toks; simp only [List.append_assoc]
  have h1 : k < (initToks cid).length := by rw [initToks_len]; exact hk
  have h2 : (x4Toks cid)[k]'hk' = (initToks cid ++ (ladLoopToks 255 0 cid ++ finInitToks cid ++
      sgLoopToks 19 cid ++ sgLastToks cid))[k]'(hEq ▸ hk') := by congr 1
  rw [h2, List.getElem_append_left h1]

theorem x4Toks_getElem_lad (cid : CoreId) {r loc : Nat} (hr : r < 255) (hloc : loc < x4R cid)
    (hk : x4LadStart cid r + loc < (x4Toks cid).length) :
    (x4Toks cid)[x4LadStart cid r + loc]'hk =
      shiftTok (x4BaseLad r) ((ladTpl (254 - r) cid)[loc]'(by rw [ladTpl_len]; exact hloc)) := by
  have hEq : x4Toks cid = initToks cid ++ ladLoopToks 255 0 cid ++
      (finInitToks cid ++ sgLoopToks 19 cid ++ sgLastToks cid) := by
    unfold x4Toks; simp only [List.append_assoc]
  have h2 : (x4Toks cid)[x4LadStart cid r + loc]'hk =
      (initToks cid ++ ladLoopToks 255 0 cid ++
        (finInitToks cid ++ sgLoopToks 19 cid ++ sgLastToks cid))[x4LadStart cid r + loc]'(hEq ▸
          hk) := by
    congr 1
  have ha : (initToks cid).length ≤ x4LadStart cid r + loc := by
    rw [initToks_len]; unfold x4LadStart; omega
  have hsub : x4LadStart cid r + loc - (initToks cid).length = x4R cid * r + loc := by
    rw [initToks_len]; unfold x4LadStart; omega
  have hltL : x4R cid * r + loc < (ladLoopToks 255 0 cid).length := by
    rw [ladLoopToks_len]
    have hmul : x4R cid * (r + 1) ≤ x4R cid * 255 := Nat.mul_le_mul_left _ (by omega)
    rw [Nat.mul_succ] at hmul; omega
  rw [h2, list_getElem_append_mid _ _ _ _ ha (by omega) _ (by rw [hsub]; exact hltL)]
  have h3 : (ladLoopToks 255 0 cid)[x4LadStart cid r + loc -
    (initToks cid).length]'(by rw [hsub]; exact hltL) =
      (ladLoopToks 255 0 cid)[x4R cid * r + loc]'hltL := by congr 1
  rw [h3, ladLoopToks_getElem 255 0 cid r loc hr hloc hltL]
  simp only [Nat.zero_add]

theorem x4Toks_getElem_fin (cid : CoreId) {loc : Nat} (hloc : loc < x4FinLen cid)
    (hk : x4FinStart cid + loc < (x4Toks cid).length) :
    (x4Toks cid)[x4FinStart cid + loc]'hk =
      shiftTok x4BaseFin ((finTpl cid)[loc]'(by
        have := finInitToks_len cid; rw [finInitToks_eq_shift, List.length_map] at this
        omega)) := by
  have hEq : x4Toks cid = (initToks cid ++ ladLoopToks 255 0 cid) ++ finInitToks cid ++
      (sgLoopToks 19 cid ++ sgLastToks cid) := by unfold x4Toks; simp only [List.append_assoc]
  have hplen : (initToks cid ++ ladLoopToks 255 0 cid).length = x4FinStart cid := by
    simp only [List.length_append, initToks_len, ladLoopToks_len, x4FinStart, x4LadStart]
  have h2 : (x4Toks cid)[x4FinStart cid + loc]'hk =
      ((initToks cid ++ ladLoopToks 255 0 cid) ++ finInitToks cid ++
        (sgLoopToks 19 cid ++ sgLastToks cid))[x4FinStart cid + loc]'(hEq ▸ hk) := by congr 1
  have hltF : loc < (finInitToks cid).length := by rw [finInitToks_len]; exact hloc
  rw [h2, list_getElem_append_mid _ _ _ _ (by rw [hplen]; omega)
    (by rw [hplen, finInitToks_len]; omega) _
    (by rw [hplen, Nat.add_sub_cancel_left]; exact hltF)]
  have h3 : (finInitToks cid)[x4FinStart cid + loc - (initToks cid ++
    ladLoopToks 255 0 cid).length]'(by
      rw [hplen, Nat.add_sub_cancel_left]; exact hltF) = (finInitToks cid)[loc]'hltF := by
    congr 1; rw [hplen, Nat.add_sub_cancel_left]
  rw [h3]
  have h4 : (finInitToks cid)[loc]'hltF =
      ((finTpl cid).map (shiftTok x4BaseFin))[loc]'(by
        rw [← finInitToks_eq_shift]; exact hltF) := by
    congr 1; exact finInitToks_eq_shift cid
  rw [h4, List.getElem_map]

theorem x4Toks_getElem_sg (cid : CoreId) {r loc : Nat} (hr : r < 19)
    (hloc : loc < (sgRoundToks r cid).length) (hk : x4SgPos cid r + loc < (x4Toks cid).length) :
    (x4Toks cid)[x4SgPos cid r + loc]'hk =
      shiftTok ⟨(x4BaseSg r).e0, (x4BaseSg r).e1, (x4BaseSg r).e2, (x4BaseSg r).e3 - 4⟩
        ((sgTpl (decide (r < 18)) cid)[loc]'(by
          have := sgRoundToks_eq_shift r cid; rw [this, List.length_map] at hloc; exact hloc)) := by
  obtain ⟨suf, hsuf⟩ := sgLoopToks_split r hr cid
  have hEq : x4Toks cid = (initToks cid ++ ladLoopToks 255 0 cid ++ finInitToks cid ++
    sgLoopToks r cid) ++
      sgRoundToks r cid ++ (suf ++ sgLastToks cid) := by
    unfold x4Toks; rw [hsuf]; simp only [List.append_assoc]
  have hplen : (initToks cid ++ ladLoopToks 255 0 cid ++ finInitToks cid ++
    sgLoopToks r cid).length =
      x4SgPos cid r := by
    simp only [List.length_append, initToks_len, ladLoopToks_len, finInitToks_len,
      sgLoopToks_len r (by omega), show r ≤ 18 by omega, ↓reduceIte,
      x4SgPos, x4SgStart, x4FinStart, x4LadStart]
  have h2 : (x4Toks cid)[x4SgPos cid r + loc]'hk =
      ((initToks cid ++ ladLoopToks 255 0 cid ++ finInitToks cid ++ sgLoopToks r cid) ++
        sgRoundToks r cid ++ (suf ++ sgLastToks cid))[x4SgPos cid r + loc]'(hEq ▸ hk) := by congr 1
  rw [h2, list_getElem_append_mid _ _ _ _ (by rw [hplen]; omega) (by rw [hplen]; omega) _
    (by rw [hplen, Nat.add_sub_cancel_left]; exact hloc)]
  have h3 : (sgRoundToks r cid)[x4SgPos cid r + loc -
      (initToks cid ++ ladLoopToks 255 0 cid ++ finInitToks cid ++ sgLoopToks r cid).length]'(by
      rw [hplen, Nat.add_sub_cancel_left]; exact hloc) = (sgRoundToks r cid)[loc]'hloc := by
    have hidx : x4SgPos cid r + loc -
        (initToks cid ++ ladLoopToks 255 0 cid ++ finInitToks cid ++ sgLoopToks r cid).length =
          loc := by
      rw [hplen, Nat.add_sub_cancel_left]
    simp only [hidx]
  rw [h3]
  simp only [sgRoundToks_eq_shift, List.getElem_map]

theorem x4Toks_getElem_last (cid : CoreId) {loc : Nat} (hloc : loc < x4LastLen cid)
    (hk : x4LastStart cid + loc < (x4Toks cid).length) :
    (x4Toks cid)[x4LastStart cid + loc]'hk =
      shiftTok x4BaseLast ((lastTpl cid)[loc]'(by
        have := sgLastToks_len cid; rw [sgLastToks_eq_shift, List.length_map] at this; omega)) := by
  have hplen : (initToks cid ++ ladLoopToks 255 0 cid ++ finInitToks cid ++
    sgLoopToks 19 cid).length =
      x4LastStart cid := by
    simp only [List.length_append, initToks_len, ladLoopToks_len, finInitToks_len,
      sgLoopToks_len 19 (Nat.le_refl 19), show ¬(19 ≤ 18) by decide, ↓reduceIte]
    rcases fin4_cases cid with rfl | rfl | rfl | rfl <;> decide
  have hltL : loc < (sgLastToks cid).length := by rw [sgLastToks_len]; exact hloc
  have hEq : x4Toks cid = (initToks cid ++ ladLoopToks 255 0 cid ++ finInitToks cid ++
      sgLoopToks 19 cid) ++ sgLastToks cid := rfl
  have h2 : (x4Toks cid)[x4LastStart cid + loc]'hk =
      ((initToks cid ++ ladLoopToks 255 0 cid ++ finInitToks cid ++ sgLoopToks 19 cid) ++
        sgLastToks cid)[x4LastStart cid + loc]'(hEq ▸ hk) := by congr 1
  rw [h2, List.getElem_append_right (by rw [hplen]; omega)]
  have h3 : (sgLastToks cid)[x4LastStart cid + loc -
      (initToks cid ++ ladLoopToks 255 0 cid ++ finInitToks cid ++ sgLoopToks 19 cid).length]'(by
      rw [hplen, Nat.add_sub_cancel_left]; exact hltL) = (sgLastToks cid)[loc]'hltL := by
    congr 1; rw [hplen, Nat.add_sub_cancel_left]
  rw [h3]
  simp only [sgLastToks_eq_shift, List.getElem_map]

/-- Two ladder templates agree on every `.push`, `.pushAny`, `.pop` token (exact FIFO id & offset).
    -/
theorem ladTpl_pushPop_eq (iter p : Nat) (cid : CoreId) (loc : Nat)
    (h1 : loc < (ladTpl iter cid).length) (h2 : loc < (ladTpl p cid).length) :
    (∀ f i, (ladTpl iter cid)[loc]'h1 = .push f i → (ladTpl p cid)[loc]'h2 = .push f i) ∧
    (∀ f i, (ladTpl iter cid)[loc]'h1 = .pushAny f i → (ladTpl p cid)[loc]'h2 = .pushAny f i) ∧
    (∀ f i, (ladTpl iter cid)[loc]'h1 = .pop f i → (ladTpl p cid)[loc]'h2 = .pop f i) := by
  let tag : IoTok → Option (Nat × FifoId × Nat) := fun t =>
    match t with
    | .push f i => some (0, f, i)
    | .pushAny f i => some (1, f, i)
    | .pop f i => some (2, f, i)
    | _ => none
  have hAux : ∀ (l1 l2 : List IoTok), l1.map tag = l2.map tag →
      ∀ (k : Nat) (hk1 : k < l1.length) (hk2 : k < l2.length),
        (∀ f i, l1[k]'hk1 = .push f i → l2[k]'hk2 = .push f i) ∧
        (∀ f i, l1[k]'hk1 = .pushAny f i → l2[k]'hk2 = .pushAny f i) ∧
        (∀ f i, l1[k]'hk1 = .pop f i → l2[k]'hk2 = .pop f i) := by
    intro l1 l2 hmap k hk1 hk2
    have hget : (l1.map tag)[k]'(by simp; exact hk1) = (l2.map tag)[k]'(by simp; exact hk2) := by
      simp only [hmap]
    simp only [List.getElem_map] at hget
    cases hl1 : l1[k]'hk1 <;> cases hl2 : l2[k]'hk2 <;> rw [hl1, hl2] at hget <;>
      simp [tag] at hget ⊢
    all_goals try (rcases hget with ⟨rfl, rfl⟩; simp)
  refine hAux (ladTpl iter cid) (ladTpl p cid) ?_ loc h1 h2
  rcases fin4_cases cid with rfl | rfl | rfl | rfl <;>
    simp [tag, ladTpl, ladRoundToks, altPushPop, pushRange, popRange]

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.X25519_4Bio
