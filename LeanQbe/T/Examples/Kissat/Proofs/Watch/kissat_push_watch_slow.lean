/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Watch.kissat_defrag_vectors_impl
public import LeanQbe.T.Examples.Kissat.Spec.Watch.kissat_push_watch_slow
public import LeanQbe.T.Examples.Kissat.Src.Watch
public import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Examples.Kissat.Proofs.Watch.Basic
import LeanQbe.T.Examples.Kissat.Proofs.Watch.PushDefragHelpers
import LeanQbe.T.Examples.Kissat.Proofs.Lib.ProofPrelude
import LeanQbe.T.Logic.ControlComb

/-!
# FrameCalc WP Soundness Proof for `kissat_push_watch_slow`
(`Proofs.Watch.kissat_push_watch_slow`)

Verifies `Src.Watch.kissat_push_watch_slow_body` against
`Spec.Watch.pushWatchSlowSpec`.
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.canonAddr true
set_option framecalc.normIdx true

namespace LeanQbe.T.Examples.Kissat.Proofs.Watch

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.FC
open scoped LeanQbe.T.FC LeanQbe.T.FC.Wnf LeanQbe.T.Examples.Kissat.Proofs.Lib.ArrSetAuto
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Dense
open LeanQbe.T.Examples.Kissat.Spec.Watch
open LeanQbe.T.Examples.Kissat.Src.Watch

private abbrev PushFullMem (hp : BitVec 64) (h : FullHdr)
    (wvec wstk wsort : List (BitVec 32)) (R : Mem 64 → Prop) : Mem 64 → Prop :=
  Eq (h.At hp) ⋆ (array (t := i32) h.watch_vec wvec ⋆
    (array (t := i32) h.watch_stk wstk ⋆ (array (t := i32) h.wsort wsort ⋆ R)))

private abbrev PushStateMem (hp : BitVec 64) (h0 : FullHdr) (vs0 : ArrVals)
    (R : Mem 64 → Prop) (m : Mem 64) : Prop :=
  ∃ (h1 : FullHdr) (vs1 : ArrVals),
    h1 = pushWatchHdr h0 h1.wlen h1.wusable ∧
    WatchPushState h0 h1 vs0 vs1 ∧
    PushFullMem hp h1 vs1.watch_vec vs1.watch_stk vs1.wsort R m

private theorem fullHdr_defrag_arrs (h : FullHdr) (wlen' : BitVec 64) :
    (defragHdr h wlen').watch_vec = h.watch_vec ∧
    (defragHdr h wlen').watch_stk = h.watch_stk ∧
    (defragHdr h wlen').wsort = h.wsort := by
  rcases h with ⟨⟨⟩⟩; exact ⟨rfl, rfl, rfl⟩

private theorem fullHdr_setWlen_arrs (h : FullHdr) (wlen' : BitVec 64) :
    (h.set_wlen wlen').watch_vec = h.watch_vec ∧
    (h.set_wlen wlen').watch_stk = h.watch_stk ∧
    (h.set_wlen wlen').wsort = h.wsort := by
  rcases h with ⟨⟨⟩⟩; exact ⟨rfl, rfl, rfl⟩

private theorem fullHdr_setWusable_arrs (h : FullHdr) (wu' : BitVec 64) :
    (h.set_wusable wu').watch_vec = h.watch_vec ∧
    (h.set_wusable wu').watch_stk = h.watch_stk ∧
    (h.set_wusable wu').wsort = h.wsort := by
  rcases h with ⟨⟨⟩⟩; exact ⟨rfl, rfl, rfl⟩

private theorem pushWatchHdr_defrag {h0 h2 : FullHdr} (wlen' : BitVec 64)
    (heq : h2 = pushWatchHdr h0 h2.wlen h2.wusable) :
    defragHdr h2 wlen' =
      pushWatchHdr h0 (defragHdr h2 wlen').wlen (defragHdr h2 wlen').wusable := by
  have hwu : (defragHdr h2 wlen').wusable = 0#64 := by
    rw [defragHdr_eq_pushWatchHdr]; exact (pushWatchHdr_fields h2 wlen' 0#64).2.1
  have hwl : (defragHdr h2 wlen').wlen = wlen' := by
    rw [defragHdr_eq_pushWatchHdr]; exact (pushWatchHdr_fields h2 wlen' 0#64).1
  rw [hwl, hwu, heq, defragHdr_pushWatchHdr]

private theorem pushWatchHdr_setWlen {h0 h2 : FullHdr} (wlen' : BitVec 64)
    (heq : h2 = pushWatchHdr h0 h2.wlen h2.wusable) :
    h2.set_wlen wlen' = pushWatchHdr h0 wlen' h2.wusable := by
  rw [heq]; rcases h0 with ⟨⟨⟩⟩; rfl

private theorem pushWatchHdr_setWu {h0 h2 : FullHdr} (wu' : BitVec 64)
    (heq : h2 = pushWatchHdr h0 h2.wlen h2.wusable) :
    h2.set_wusable wu' = pushWatchHdr h0 h2.wlen wu' := by
  rw [heq]; rcases h0 with ⟨⟨⟩⟩; rfl

private theorem pushWatchHdr_setWu_setWlen {h0 h2 : FullHdr} (wu' wlen' : BitVec 64)
    (heq : h2 = pushWatchHdr h0 h2.wlen h2.wusable) :
    (h2.set_wusable wu').set_wlen wlen' = pushWatchHdr h0 wlen' wu' := by
  rw [heq, set_wusable_set_wlen_eq]
  rcases h0 with ⟨⟨⟩⟩; exact pushWatchHdr_comp _ _ _ _ _

private theorem push_slow_defrag_call {hp : BitVec 64} {h0 h2 : FullHdr} {vs0 vs2 : ArrVals}
    {R : Mem 64 → Prop} {m2 : Mem 64} {Q' : Post []} {X : XPost}
    (heq : h2 = pushWatchHdr h0 h2.wlen h2.wusable)
    (hst : WatchPushState h0 h2 vs0 vs2)
    (hm2 : PushFullMem hp h2 vs2.watch_vec vs2.watch_stk vs2.wsort R m2)
    (hk : ∀ (h3 : FullHdr) (vs3 : ArrVals) (m3 : Mem 64),
      h3 = pushWatchHdr h0 h3.wlen h3.wusable →
      WatchPushState h0 h3 vs0 vs3 → h3.wusable = 0#64 →
      PushFullMem hp h3 vs3.watch_vec vs3.watch_stk vs3.wsort R m3 → Q' () m3) :
    defragVectorsImplSpec (hp, ()) m2 Q' X := by
  refine ⟨h2, vs2, R, hst.2.2.1, hst.2.2.2.1, hst.2.2.2.2.1, ?_, ?_⟩
  · rw [arrSet_watchPushArrs_unfold]; dsimp only [FullHdr.At]; simp only [sep_assoc]
    exact hm2
  · intro wvec' wstk' wsort' wlen' m' _ _ hb' hl' hlay' hw1' hpres' hm'
    rw [arrSet_watchPushArrs_unfold] at hm'
    dsimp only [FullHdr.At] at hm'
    simp only [sep_assoc] at hm'
    have hst3 := wpush_state_defrag hst hb' hl' hlay' hw1' hpres'
    have hwu3 : (defragHdr h2 wlen').wusable = 0#64 := by
      rw [defragHdr_eq_pushWatchHdr]; exact (pushWatchHdr_fields h2 wlen' 0#64).2.1
    exact hk (defragHdr h2 wlen') (wpSet vs2 wvec' wstk' wsort') m'
      (pushWatchHdr_defrag wlen' heq) hst3 hwu3 hm'

private theorem push_slow_bounds_fail {hp : BitVec 64} {h0 : FullHdr} {vs0 : ArrVals}
    {R : Mem 64 → Prop} {lit w0 w1 cnt : BitVec 32} {Q : Post [.bool]} {m : Mem 64}
    (hQ : WPushPost hp h0 vs0 R lit w0 w1 cnt Q)
    (hb0 : WatchHdrBounds h0) (hl0 : ArrLensOk h0 watchPushArrs vs0)
    (hlay0 : WatchStackLayout h0.cur_vars.toNat h0.wlen.toNat vs0.watch_vec vs0.watch_stk)
    (hwhy : 2 * h0.cur_vars.toNat ≤ lit.toNat ∨ (cnt.toNat ≠ 1 ∧ cnt.toNat ≠ 2) ∨
      h0.wusable = 0#64 ∨ True)
    (hm : PushFullMem hp h0 vs0.watch_vec vs0.watch_stk vs0.wsort R m) :
    Q (false, ()) m := by
  have hm' : (Eq ((pushWatchHdr h0 h0.wlen h0.wusable).At hp) ⋆
      ArrSet (pushWatchHdr h0 h0.wlen h0.wusable) watchPushArrs
        (wpSet vs0 vs0.watch_vec vs0.watch_stk vs0.wsort) ⋆ R) m := by
    rw [pushWatchHdr_self, arrSet_watchPushArrs_unfold]
    dsimp only [FullHdr.At]; simp only [sep_assoc]; exact hm
  have hwhy' : 2 * h0.cur_vars.toNat ≤ lit.toNat ∨ (cnt.toNat ≠ 1 ∧ cnt.toNat ≠ 2) ∨
      (vs0.watch_vec = vs0.watch_vec ∧ vs0.watch_stk = vs0.watch_stk ∧
        h0.wlen = h0.wlen ∧ h0.wusable = h0.wusable ∧ vs0.wsort = vs0.wsort) ∨
      h0.wusable = 0#64 := by
    rcases hwhy with h | h | h | _
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inr h))
    · exact Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl, rfl, rfl⟩))
  exact wpush_fail_post hQ vs0.watch_vec vs0.watch_stk vs0.wsort h0.wlen h0.wusable
    (by rw [pushWatchHdr_self]; exact hb0)
    (by rw [pushWatchHdr_self]; exact hl0)
    (by rw [pushWatchHdr_self]; exact hlay0)
    (watchPresAll_refl _ _ _) hwhy' hm'

private theorem push_slow_state_fail {hp : BitVec 64} {h0 h2 : FullHdr} {vs0 vs2 : ArrVals}
    {R : Mem 64 → Prop} {lit w0 w1 cnt : BitVec 32} {Q : Post [.bool]} {m : Mem 64}
    (hQ : WPushPost hp h0 vs0 R lit w0 w1 cnt Q)
    (heq : h2 = pushWatchHdr h0 h2.wlen h2.wusable)
    (hst : WatchPushState h0 h2 vs0 vs2) (hwu : h2.wusable = 0#64)
    (hm : PushFullMem hp h2 vs2.watch_vec vs2.watch_stk vs2.wsort R m) :
    Q (false, ()) m := by
  have hm' : (Eq ((pushWatchHdr h0 h2.wlen h2.wusable).At hp) ⋆
      ArrSet (pushWatchHdr h0 h2.wlen h2.wusable) watchPushArrs
        (wpSet vs0 vs2.watch_vec vs2.watch_stk vs2.wsort) ⋆ R) m := by
    rw [← heq, arrSet_watchPushArrs_unfold]; dsimp only [FullHdr.At]; simp only [sep_assoc]
    exact hm
  exact wpush_fail_post hQ vs2.watch_vec vs2.watch_stk vs2.wsort h2.wlen h2.wusable
    (by rw [← heq]; exact hst.2.2.1)
    (by rw [← heq]
        exact wpArrLensOk vs0 (wt_arrLensOk_watch_vec hst.2.2.2.1)
          (wt_arrLensOk_watch_stk hst.2.2.2.1) (wt_arrLensOk_wsort hst.2.2.2.1))
    (by rw [← heq]; exact hst.2.2.2.2.1)
    hst.2.2.2.2.2.1 (Or.inr (Or.inr (Or.inr hwu))) hm'

private theorem push_slow_caseA_done {hp : BitVec 64} {h0 h3 : FullHdr} {vs0 vs3 : ArrVals}
    {R : Mem 64 → Prop} {lit w0 w1 cnt : BitVec 32} {Q : Post [.bool]}
    {wstk' : List (BitVec 32)} {wvec' : List (BitVec 32)} {m' : Mem 64}
    (hQ : WPushPost hp h0 vs0 R lit w0 w1 cnt Q)
    (heq : h3 = pushWatchHdr h0 h3.wlen h3.wusable)
    (hst : WatchPushState h0 h3 vs0 vs3)
    (hlit : lit.toNat < 2 * h0.cur_vars.toNat) (hc12 : cnt.toNat = 1 ∨ cnt.toNat = 2)
    (hw0 : cnt.toNat = 1 → w0 ≠ 0xFFFFFFFF#32)
    (hw1 : cnt.toNat = 2 → w0 ≠ 0xFFFFFFFF#32 ∧ w1 ≠ 0xFFFFFFFF#32)
    (hsz0 : watchSize vs3.watch_vec lit.toNat = 0)
    (hfit : h3.wlen.toNat + cnt.toNat ≤ h0.wcap.toNat)
    (hws_len : wstk'.length = h0.wcap.toNat)
    (hws_lt : ∀ i < h3.wlen.toNat, wstk'[i]? = vs3.watch_stk[i]?)
    (hat0 : wstk'[h3.wlen.toNat]? = some w0)
    (hat1 : cnt.toNat = 2 → wstk'[h3.wlen.toNat + 1]? = some w1)
    (hwvec'_eq : wvec' = (vs3.watch_vec.set (2 * lit.toNat) (BitVec.ofNat 32 h3.wlen.toNat)).set
      (2 * lit.toNat + 1) cnt)
    (hm' : PushFullMem hp (h3.set_wlen (h3.wlen + cnt.setWidth 64))
      wvec' wstk' vs3.wsort R m') :
    Q (true, ()) m' := by
  have hwc_eq := cfgEq_wcap hst.1
  have hwc_lt32 := wt_watchHdrBounds_wcap_lt32 hst.2.2.1
  have hso_len := wt_arrLensOk_wsort hst.2.2.2.1
  have hmv_eq := cfgEq_max_vars hst.1
  have hwl' : (h3.wlen + cnt.setWidth 64).toNat = h3.wlen.toNat + cnt.toNat := by
    rw [BitVec.toNat_add, wt_bv32_setWidth64]
    rw [Nat.mod_eq_of_lt (by have : cnt.toNat ≤ 2 := by rcases hc12 with h | h <;> omega
                             rw [hwc_eq] at hwc_lt32; omega)]
  have hfa := fullHdr_setWlen_arrs h3 (h3.wlen + cnt.setWidth 64)
  have hheq' := pushWatchHdr_setWlen (h3.wlen + cnt.setWidth 64) heq
  have hm'' : (Eq ((pushWatchHdr h0 (h3.wlen + cnt.setWidth 64) h3.wusable).At hp) ⋆
      ArrSet (pushWatchHdr h0 (h3.wlen + cnt.setWidth 64) h3.wusable) watchPushArrs
        (wpSet vs0 wvec' wstk' vs3.wsort) ⋆ R) m' := by
    rw [arrSet_watchPushArrs_unfold]; dsimp only [FullHdr.At]; simp only [sep_assoc]
    rw [← hheq', hfa.1, hfa.2.1, hfa.2.2]
    simp only [wpSet_watch_vec, wpSet_watch_stk, wpSet_wsort]
    exact hm'
  exact wpush_caseA_fin hQ hst hlit hc12 hw0 hw1 (Or.inr hsz0) hfit hwl' hws_len
    (by rw [hso_len, hmv_eq]) hws_lt hat0 hat1 wvec' hwvec'_eq hm''

private theorem push_slow_caseB_done {hp : BitVec 64} {h0 h2 : FullHdr} {vs0 vs2 : ArrVals}
    {R : Mem 64 → Prop} {lit w0 w1 cnt : BitVec 32} {Q : Post [.bool]}
    {wstk' wvec' : List (BitVec 32)} {m' : Mem 64}
    (hQ : WPushPost hp h0 vs0 R lit w0 w1 cnt Q)
    (heq : h2 = pushWatchHdr h0 h2.wlen h2.wusable)
    (hst : WatchPushState h0 h2 vs0 vs2)
    (hlit : lit.toNat < 2 * h0.cur_vars.toNat) (hc12 : cnt.toNat = 1 ∨ cnt.toNat = 2)
    (hw0 : cnt.toNat = 1 → w0 ≠ 0xFFFFFFFF#32)
    (hw1 : cnt.toNat = 2 → w0 ≠ 0xFFFFFFFF#32 ∧ w1 ≠ 0xFFFFFFFF#32)
    (hoff1 : 1 ≤ watchOff vs2.watch_vec lit.toNat)
    (hend_eq : watchOff vs2.watch_vec lit.toNat + watchSize vs2.watch_vec lit.toNat =
      h2.wlen.toNat)
    (hfit : h2.wlen.toNat + cnt.toNat ≤ h0.wcap.toNat)
    (hws_len : wstk'.length = h0.wcap.toNat)
    (hws_lt : ∀ i < h2.wlen.toNat, wstk'[i]? = vs2.watch_stk[i]?)
    (hat0 : wstk'[h2.wlen.toNat]? = some w0)
    (hat1 : cnt.toNat = 2 → wstk'[h2.wlen.toNat + 1]? = some w1)
    (hwvec'_eq : wvec' = vs2.watch_vec.set (2 * lit.toNat + 1)
      (BitVec.ofNat 32 (watchSize vs2.watch_vec lit.toNat + cnt.toNat)))
    (hm' : PushFullMem hp (h2.set_wlen (h2.wlen + cnt.setWidth 64))
      wvec' wstk' vs2.wsort R m') :
    Q (true, ()) m' := by
  have hwc_eq := cfgEq_wcap hst.1
  have hwc_lt32 := wt_watchHdrBounds_wcap_lt32 hst.2.2.1
  have hso_len := wt_arrLensOk_wsort hst.2.2.2.1
  have hmv_eq := cfgEq_max_vars hst.1
  have hwl' : (h2.wlen + cnt.setWidth 64).toNat = h2.wlen.toNat + cnt.toNat := by
    rw [BitVec.toNat_add, wt_bv32_setWidth64]
    rw [Nat.mod_eq_of_lt (by have : cnt.toNat ≤ 2 := by rcases hc12 with h | h <;> omega
                             rw [hwc_eq] at hwc_lt32; omega)]
  have hfa := fullHdr_setWlen_arrs h2 (h2.wlen + cnt.setWidth 64)
  have hheq' := pushWatchHdr_setWlen (h2.wlen + cnt.setWidth 64) heq
  have hm'' : (Eq ((pushWatchHdr h0 (h2.wlen + cnt.setWidth 64) h2.wusable).At hp) ⋆
      ArrSet (pushWatchHdr h0 (h2.wlen + cnt.setWidth 64) h2.wusable) watchPushArrs
        (wpSet vs0 wvec' wstk' vs2.wsort) ⋆ R) m' := by
    rw [arrSet_watchPushArrs_unfold]; dsimp only [FullHdr.At]; simp only [sep_assoc]
    rw [← hheq', hfa.1, hfa.2.1, hfa.2.2]
    simp only [wpSet_watch_vec, wpSet_watch_stk, wpSet_wsort]
    exact hm'
  exact wpush_caseB_fin hQ hst hlit hc12 hw0 hw1 hoff1 hend_eq hfit hwl' hws_len
    (by rw [hso_len, hmv_eq]) hws_lt hat0 hat1 wvec' hwvec'_eq hm''

private theorem push_slow_caseC_done {hp : BitVec 64} {h0 h2 : FullHdr} {vs0 vs2 : ArrVals}
    {R : Mem 64 → Prop} {lit w0 w1 cnt : BitVec 32} {Q : Post [.bool]}
    {wu' : BitVec 64} {wstk' wvec' : List (BitVec 32)} {m' : Mem 64}
    (hQ : WPushPost hp h0 vs0 R lit w0 w1 cnt Q)
    (heq : h2 = pushWatchHdr h0 h2.wlen h2.wusable)
    (hst : WatchPushState h0 h2 vs0 vs2)
    (hlit : lit.toNat < 2 * h0.cur_vars.toNat) (hc12 : cnt.toNat = 1 ∨ cnt.toNat = 2)
    (hw0 : cnt.toNat = 1 → w0 ≠ 0xFFFFFFFF#32)
    (hw1 : cnt.toNat = 2 → w0 ≠ 0xFFFFFFFF#32 ∧ w1 ≠ 0xFFFFFFFF#32)
    (hoff1 : 1 ≤ watchOff vs2.watch_vec lit.toNat)
    (hend_le : watchOff vs2.watch_vec lit.toNat + watchSize vs2.watch_vec lit.toNat + cnt.toNat ≤
      h2.wlen.toNat)
    (hsent : ∀ k < cnt.toNat,
      vs2.watch_stk[watchOff vs2.watch_vec lit.toNat + watchSize vs2.watch_vec lit.toNat + k]? =
        some 0xFFFFFFFF#32)
    (hws_len : wstk'.length = h0.wcap.toNat)
    (hws_out : ∀ i, i < watchOff vs2.watch_vec lit.toNat + watchSize vs2.watch_vec lit.toNat ∨
      watchOff vs2.watch_vec lit.toNat + watchSize vs2.watch_vec lit.toNat + cnt.toNat ≤ i →
      wstk'[i]? = vs2.watch_stk[i]?)
    (hat0 : wstk'[watchOff vs2.watch_vec lit.toNat + watchSize vs2.watch_vec lit.toNat]? = some w0)
    (hat1 : cnt.toNat = 2 →
      wstk'[watchOff vs2.watch_vec lit.toNat + watchSize vs2.watch_vec lit.toNat + 1]? = some w1)
    (hwvec'_eq : wvec' = vs2.watch_vec.set (2 * lit.toNat + 1)
      (BitVec.ofNat 32 (watchSize vs2.watch_vec lit.toNat + cnt.toNat)))
    (hm' : PushFullMem hp (h2.set_wusable wu') wvec' wstk' vs2.wsort R m') :
    Q (true, ()) m' := by
  have hso_len := wt_arrLensOk_wsort hst.2.2.2.1
  have hmv_eq := cfgEq_max_vars hst.1
  have hfa := fullHdr_setWusable_arrs h2 wu'
  have hheq' := pushWatchHdr_setWu wu' heq
  have hm'' : (Eq ((pushWatchHdr h0 h2.wlen wu').At hp) ⋆
      ArrSet (pushWatchHdr h0 h2.wlen wu') watchPushArrs
        (wpSet vs0 wvec' wstk' vs2.wsort) ⋆ R) m' := by
    rw [arrSet_watchPushArrs_unfold]; dsimp only [FullHdr.At]; simp only [sep_assoc]
    rw [← hheq', hfa.1, hfa.2.1, hfa.2.2]
    simp only [wpSet_watch_vec, wpSet_watch_stk, wpSet_wsort]
    exact hm'
  exact wpush_caseC_fin hQ hst hlit hc12 hw0 hw1 hoff1 hend_le hsent hws_len
    (by rw [hso_len, hmv_eq]) hws_out hat0 hat1 wvec' hwvec'_eq hm''

private def PushStkTail (hp : BitVec 64) (h3 : FullHdr) (vs3 : ArrVals)
    (R : Mem 64 → Prop) : Mem 64 → Prop :=
  Eq (h3.At hp) ⋆ array (t := i32) h3.watch_vec vs3.watch_vec ⋆
    array (t := i32) h3.wsort vs3.wsort ⋆ R

private abbrev RelocInvFull (hp : BitVec 64) (h0 h3 : FullHdr) (vs3 : ArrVals)
    (R : Mem 64 → Prop) (lit : Nat) : Tup Val [i64] → Mem 64 → Prop
  | (k, ()), mK => k.toNat ≤ watchSize vs3.watch_vec lit ∧
    ∃ wstk' : List (BitVec 32), wstk'.length = h0.wcap.toNat ∧
      RelocCopyInv h3.cur_vars.toNat h3.wlen.toNat vs3.watch_vec vs3.watch_stk lit k.toNat wstk' ∧
      (array (t := i32) h3.watch_stk wstk' ⋆ PushStkTail hp h3 vs3 R) mK

private abbrev FillInvFull (hp : BitVec 64) (h0 h3 : FullHdr) (vs3 : ArrVals)
    (R : Mem 64 → Prop) (lit cnt ncap : Nat) (w0 w1 : BitVec 32)
    (wstk_cp : List (BitVec 32)) : Tup Val [i64] → Mem 64 → Prop
  | (k, ()), mF =>
    watchSize vs3.watch_vec lit + cnt ≤ k.toNat ∧ k.toNat ≤ ncap ∧
    ∃ wstk' : List (BitVec 32), wstk'.length = h0.wcap.toNat ∧
      (∀ i < h3.wlen.toNat + watchSize vs3.watch_vec lit, wstk'[i]? = wstk_cp[i]?) ∧
      wstk'[h3.wlen.toNat + watchSize vs3.watch_vec lit]? = some w0 ∧
      (cnt = 2 → wstk'[h3.wlen.toNat + watchSize vs3.watch_vec lit + 1]? = some w1) ∧
      (array (t := i32) h3.watch_stk wstk' ⋆ PushStkTail hp h3 vs3 R) mF

private theorem push_slow_reloc_step_mem {hp : BitVec 64} {h0 h3 : FullHdr} {vs0 vs3 : ArrVals}
    {R : Mem 64 → Prop} {lit : BitVec 32} {ncap k : BitVec 64}
    {wstk' : List (BitVec 32)} {m' : Mem 64}
    (hst : WatchPushState h0 h3 vs0 vs3)
    (hlit : lit.toNat < 2 * h0.cur_vars.toNat)
    (hfit : h3.wlen.toNat + ncap.toNat ≤ h0.wcap.toNat)
    (hsz_cnt : watchSize vs3.watch_vec lit.toNat < ncap.toNat)
    (hk_lt : k.toNat < watchSize vs3.watch_vec lit.toNat)
    (hws_len : wstk'.length = h0.wcap.toNat)
    (hinv : RelocCopyInv h3.cur_vars.toNat h3.wlen.toNat vs3.watch_vec vs3.watch_stk
      lit.toNat k.toNat wstk')
    {hoff_bd : watchOff vs3.watch_vec lit.toNat + k.toNat < wstk'.length}
    (hm' : (array (t := i32) h3.watch_stk
      ((wstk'.set (h3.wlen.toNat + k.toNat)
        (wstk'[watchOff vs3.watch_vec lit.toNat + k.toNat]'hoff_bd)).set
        (watchOff vs3.watch_vec lit.toNat + k.toNat) 0xFFFFFFFF#32) ⋆
      PushStkTail hp h3 vs3 R) m') :
    RelocInvFull hp h0 h3 vs3 R lit.toNat (k + 1#64, ()) m' := by
  have hwc_eq := cfgEq_wcap hst.1
  have hwc_lt32 := wt_watchHdrBounds_wcap_lt32 hst.2.2.1
  have hkp1 : (k + 1#64).toNat = k.toNat + 1 := by
    rw [hwc_eq] at hwc_lt32; bv_omega
  have hst_len := wt_arrLensOk_watch_stk hst.2.2.2.1
  have hstep := wpush_reloc_step hst.2.2.2.2.1 (by rw [hst_len]; exact hst.2.2.1.wlen_le)
    (hst.2.1 ▸ hlit) hk_lt hinv (by omega)
  dsimp only at hstep
  rw [List.getElem?_eq_getElem hoff_bd, Option.getD_some] at hstep
  refine ⟨by rw [hkp1]; omega, _, by simp [hws_len], hkp1 ▸ hstep, hm'⟩

private theorem push_slow_fill_step_mem {hp : BitVec 64} {h0 h3 : FullHdr} {vs0 vs3 : ArrVals}
    {R : Mem 64 → Prop} {lit w0 w1 : BitVec 32} {cnt ncap : Nat}
    {k : BitVec 64} {wstk_cp wstk' : List (BitVec 32)} {m' : Mem 64}
    (hst : WatchPushState h0 h3 vs0 vs3)
    (hcnt_pos : 1 ≤ cnt)
    (hfit : h3.wlen.toNat + ncap ≤ h0.wcap.toNat)
    (hlo : watchSize vs3.watch_vec lit.toNat + cnt ≤ k.toNat)
    (hk_lt : k.toNat < ncap)
    (hws_len : wstk'.length = h0.wcap.toNat)
    (hcp_lt : ∀ i < h3.wlen.toNat + watchSize vs3.watch_vec lit.toNat, wstk'[i]? = wstk_cp[i]?)
    (hat0 : wstk'[h3.wlen.toNat + watchSize vs3.watch_vec lit.toNat]? = some w0)
    (hat1 : cnt = 2 → wstk'[h3.wlen.toNat + watchSize vs3.watch_vec lit.toNat + 1]? = some w1)
    (hm' : (array (t := i32) h3.watch_stk
      (wstk'.set (h3.wlen.toNat + k.toNat) 0xFFFFFFFF#32) ⋆
      PushStkTail hp h3 vs3 R) m') :
    FillInvFull hp h0 h3 vs3 R lit.toNat cnt ncap w0 w1 wstk_cp (k + 1#64, ()) m' := by
  have hwc_eq := cfgEq_wcap hst.1
  have hwc_lt32 := wt_watchHdrBounds_wcap_lt32 hst.2.2.1
  have hkp1 : (k + 1#64).toNat = k.toNat + 1 := by
    rw [hwc_eq] at hwc_lt32; bv_omega
  refine ⟨by rw [hkp1]; omega, by rw [hkp1]; omega, _, by rw [List.length_set, hws_len],
    fun i hi => by rw [List.getElem?_set_ne (by omega)]; exact hcp_lt i hi,
    by rw [List.getElem?_set_ne (by omega)]; exact hat0,
    fun hc2 => by rw [List.getElem?_set_ne (by omega)]; exact hat1 hc2, hm'⟩

private theorem push_slow_reloc_done {hp : BitVec 64} {h0 h3 : FullHdr} {vs0 vs3 : ArrVals}
    {R : Mem 64 → Prop} {lit w0 w1 cnt : BitVec 32} {Q : Post [.bool]}
    {ncap : Nat} {wu' wlen' : BitVec 64}
    {wstk_cp wstk' wvec' : List (BitVec 32)} {m' : Mem 64}
    (hQ : WPushPost hp h0 vs0 R lit w0 w1 cnt Q)
    (heq : h3 = pushWatchHdr h0 h3.wlen h3.wusable)
    (hst : WatchPushState h0 h3 vs0 vs3)
    (hlit : lit.toNat < 2 * h0.cur_vars.toNat) (hc12 : cnt.toNat = 1 ∨ cnt.toNat = 2)
    (hw0 : cnt.toNat = 1 → w0 ≠ 0xFFFFFFFF#32)
    (hw1 : cnt.toNat = 2 → w0 ≠ 0xFFFFFFFF#32 ∧ w1 ≠ 0xFFFFFFFF#32)
    (hsz_cnt : watchSize vs3.watch_vec lit.toNat + cnt.toNat ≤ ncap)
    (hfit : h3.wlen.toNat + ncap ≤ h0.wcap.toNat)
    (hwlen'_eq : wlen'.toNat = h3.wlen.toNat + ncap)
    (hinv : RelocCopyInv h3.cur_vars.toNat h3.wlen.toNat vs3.watch_vec vs3.watch_stk
      lit.toNat (watchSize vs3.watch_vec lit.toNat) wstk_cp)
    (hws_len : wstk'.length = h0.wcap.toNat)
    (hws_lt : ∀ i < h3.wlen.toNat + watchSize vs3.watch_vec lit.toNat, wstk'[i]? = wstk_cp[i]?)
    (hat0 : wstk'[h3.wlen.toNat + watchSize vs3.watch_vec lit.toNat]? = some w0)
    (hat1 : cnt.toNat = 2 →
      wstk'[h3.wlen.toNat + watchSize vs3.watch_vec lit.toNat + 1]? = some w1)
    (hwvec'_eq : wvec' = (vs3.watch_vec.set (2 * lit.toNat) (BitVec.ofNat 32 h3.wlen.toNat)).set
      (2 * lit.toNat + 1) (BitVec.ofNat 32 (watchSize vs3.watch_vec lit.toNat + cnt.toNat)))
    (hm' : PushFullMem hp ((h3.set_wusable wu').set_wlen wlen')
      wvec' wstk' vs3.wsort R m') :
    Q (true, ()) m' := by
  have hmv_eq := cfgEq_max_vars hst.1
  have hso_len := wt_arrLensOk_wsort hst.2.2.2.1
  have hfa1 := fullHdr_setWusable_arrs h3 wu'
  have hfa2 := fullHdr_setWlen_arrs (h3.set_wusable wu') wlen'
  have hheq' := pushWatchHdr_setWu_setWlen wu' wlen' heq
  have hm'' : (Eq ((pushWatchHdr h0 wlen' wu').At hp) ⋆
      ArrSet (pushWatchHdr h0 wlen' wu') watchPushArrs
        (wpSet vs0 wvec' wstk' vs3.wsort) ⋆ R) m' := by
    rw [arrSet_watchPushArrs_unfold]; dsimp only [FullHdr.At]; simp only [sep_assoc]
    rw [← hheq', hfa2.1, hfa2.2.1, hfa2.2.2, hfa1.1, hfa1.2.1, hfa1.2.2]
    simp only [wpSet_watch_vec, wpSet_watch_stk, wpSet_wsort]
    exact hm'
  exact wpush_reloc_fin hQ hst hlit hc12 hw0 hw1 hsz_cnt hfit hwlen'_eq hinv hws_len
    (by rw [hso_len, hmv_eq]) hws_lt hat0 hat1 wvec' hwvec'_eq hm''

private theorem push_slow_write2_witness {hp : BitVec 64} {h : FullHdr} {vh sh soh : BitVec 64}
    {wvec wstk0 wsort : List (BitVec 32)} {R : Mem 64 → Prop} {m : Mem 64}
    {wcap : Nat} {w0 w1 cnt : BitVec 32} {idx p0 p1 : Nat}
    (hlen : wstk0.length = wcap) (hfit : idx + 2 ≤ wcap)
    (hp0 : p0 = idx) (hp1 : p1 = idx + 1) (_hc2 : cnt.toNat = 2)
    (hm : (Eq (h.At hp) ⋆ (array (t := i32) vh wvec ⋆
      (array (t := i32) sh ((wstk0.set p0 w0).set p1 w1) ⋆
      (array (t := i32) soh wsort ⋆ R)))) m) :
    ∃ wstk' : List (BitVec 32), wstk'.length = wcap ∧
      (∀ i < idx, wstk'[i]? = wstk0[i]?) ∧
      wstk'[idx]? = some w0 ∧ (cnt.toNat = 2 → wstk'[idx + 1]? = some w1) ∧
      (Eq (h.At hp) ⋆ (array (t := i32) vh wvec ⋆
        (array (t := i32) sh wstk' ⋆ (array (t := i32) soh wsort ⋆ R)))) m := by
  rcases hp0, hp1 with ⟨rfl, rfl⟩
  refine ⟨(wstk0.set p0 w0).set (p0 + 1) w1, by simp [hlen],
    fun i hi => by rw [List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega)],
    by rw [List.getElem?_set_ne (by omega), List.getElem?_set_self (by omega)],
    fun _ => List.getElem?_set_self (by simp [hlen]; omega), hm⟩

private theorem push_slow_write1_witness {hp : BitVec 64} {h : FullHdr} {vh sh soh : BitVec 64}
    {wvec wstk0 wsort : List (BitVec 32)} {R : Mem 64 → Prop} {m : Mem 64}
    {wcap : Nat} {w0 cnt : BitVec 32} (w1 : BitVec 32) {idx p0 : Nat}
    (hlen : wstk0.length = wcap) (hfit : idx + 1 ≤ wcap)
    (hp0 : p0 = idx) (hc2 : cnt.toNat ≠ 2)
    (hm : (Eq (h.At hp) ⋆ (array (t := i32) vh wvec ⋆
      (array (t := i32) sh (wstk0.set p0 w0) ⋆
      (array (t := i32) soh wsort ⋆ R)))) m) :
    ∃ wstk' : List (BitVec 32), wstk'.length = wcap ∧
      (∀ i < idx, wstk'[i]? = wstk0[i]?) ∧
      wstk'[idx]? = some w0 ∧ (cnt.toNat = 2 → wstk'[idx + 1]? = some w1) ∧
      (Eq (h.At hp) ⋆ (array (t := i32) vh wvec ⋆
        (array (t := i32) sh wstk' ⋆ (array (t := i32) soh wsort ⋆ R)))) m := by
  rcases hp0 with rfl
  refine ⟨wstk0.set p0 w0, by simp [hlen],
    fun i hi => List.getElem?_set_ne (by omega),
    List.getElem?_set_self (by omega), fun h => absurd h hc2, hm⟩

private theorem push_slow_caseA_fin_bv {hp : BitVec 64} {h0 h2 h3 : FullHdr}
    {vs0 vs3 : ArrVals} {R : Mem 64 → Prop} {lit w0 w1 cnt : BitVec 32} {Q : Post [.bool]}
    {wstk' : List (BitVec 32)} {m' : Mem 64}
    (hQ : WPushPost hp h0 vs0 R lit w0 w1 cnt Q)
    (heq : h3 = pushWatchHdr h0 h3.wlen h3.wusable)
    (hst : WatchPushState h0 h3 vs0 vs3)
    (ha3 : h3.watch_vec = h2.watch_vec ∧ h3.watch_stk = h2.watch_stk ∧ h3.wsort = h2.wsort)
    (hlit : lit.toNat < 2 * h0.cur_vars.toNat) (hc12 : cnt.toNat = 1 ∨ cnt.toNat = 2)
    (hw0 : cnt.toNat = 1 → w0 ≠ 0xFFFFFFFF#32)
    (hw1 : cnt.toNat = 2 → w0 ≠ 0xFFFFFFFF#32 ∧ w1 ≠ 0xFFFFFFFF#32)
    (hsz0 : watchSize vs3.watch_vec lit.toNat = 0)
    (hfit : h3.wlen.toNat + cnt.toNat ≤ h0.wcap.toNat)
    (hws_len : wstk'.length = h0.wcap.toNat)
    (hws_lt : ∀ i < h3.wlen.toNat, wstk'[i]? = vs3.watch_stk[i]?)
    (hat0 : wstk'[h3.wlen.toNat]? = some w0)
    (hat1 : cnt.toNat = 2 → wstk'[h3.wlen.toNat + 1]? = some w1)
    (hm' : (Eq ((h3.set_wlen (h3.wlen + cnt.setWidth 64)).toBytes.At hp) ⋆
      (array (t := i32) h2.watch_vec ((vs3.watch_vec.set (2 * lit.toNat)
        (BitVec.setWidth 32 h3.wlen)).set (2 * lit.toNat + 1) cnt) ⋆
      (array (t := i32) h2.watch_stk wstk' ⋆ (array (t := i32) h2.wsort vs3.wsort ⋆ R)))) m') :
    Q (true, ()) m' := by
  have hwc_eq := cfgEq_wcap hst.1
  have hwc_lt32 := wt_watchHdrBounds_wcap_lt32 hst.2.2.1
  have hwc_nat : h3.wcap.toNat = h0.wcap.toNat := congrArg BitVec.toNat hwc_eq
  have hsz32 : (BitVec.setWidth 32 h3.wlen).toNat = h3.wlen.toNat := by bv_omega
  have hw32 : BitVec.setWidth 32 h3.wlen = BitVec.ofNat 32 h3.wlen.toNat :=
    BitVec.eq_of_toNat_eq (by rw [hsz32, wt_bv32_ofNat (by omega)])
  have hfa := fullHdr_setWlen_arrs h3 (h3.wlen + cnt.setWidth 64)
  refine push_slow_caseA_done hQ heq hst hlit hc12 hw0 hw1 hsz0 hfit hws_len hws_lt hat0 hat1 rfl ?_
  dsimp only [PushFullMem, FullHdr.At]
  rw [hfa.1, hfa.2.1, hfa.2.2, ha3.1, ha3.2.1, ha3.2.2, ← hw32]
  exact hm'

private theorem push_slow_caseB_fin_bv {hp : BitVec 64} {h0 h2 : FullHdr} {vs0 vs2 : ArrVals}
    {R : Mem 64 → Prop} {lit w0 w1 cnt : BitVec 32} {Q : Post [.bool]}
    {wstk' : List (BitVec 32)} {m' : Mem 64}
    (hQ : WPushPost hp h0 vs0 R lit w0 w1 cnt Q)
    (heq : h2 = pushWatchHdr h0 h2.wlen h2.wusable) (hst : WatchPushState h0 h2 vs0 vs2)
    (hlit : lit.toNat < 2 * h0.cur_vars.toNat) (hc12 : cnt.toNat = 1 ∨ cnt.toNat = 2)
    (hw0 : cnt.toNat = 1 → w0 ≠ 0xFFFFFFFF#32)
    (hw1 : cnt.toNat = 2 → w0 ≠ 0xFFFFFFFF#32 ∧ w1 ≠ 0xFFFFFFFF#32)
    (hoff1 : 1 ≤ watchOff vs2.watch_vec lit.toNat)
    {hbd0 : 2 * lit.toNat < vs2.watch_vec.length}
    {hbd1 : 2 * lit.toNat + 1 < vs2.watch_vec.length}
    (hend_bv : (vs2.watch_vec[2 * lit.toNat]'hbd0).setWidth 64 +
      (vs2.watch_vec[2 * lit.toNat + 1]'hbd1).setWidth 64 = h2.wlen)
    (hfit : h2.wlen.toNat + cnt.toNat ≤ h0.wcap.toNat)
    (hws_len : wstk'.length = h0.wcap.toNat)
    (hws_lt : ∀ i < h2.wlen.toNat, wstk'[i]? = vs2.watch_stk[i]?)
    (hat0 : wstk'[h2.wlen.toNat]? = some w0)
    (hat1 : cnt.toNat = 2 → wstk'[h2.wlen.toNat + 1]? = some w1)
    (hm' : (Eq ((h2.set_wlen ((vs2.watch_vec[2 * lit.toNat]'hbd0).setWidth 64 +
        (vs2.watch_vec[2 * lit.toNat + 1]'hbd1).setWidth 64 + cnt.setWidth 64)).toBytes.At hp) ⋆
      (array (t := i32) h2.watch_vec (vs2.watch_vec.set (2 * lit.toNat + 1)
        (BitVec.setWidth 32 ((vs2.watch_vec[2 * lit.toNat + 1]'hbd1).setWidth 64 +
          cnt.setWidth 64))) ⋆
      (array (t := i32) h2.watch_stk wstk' ⋆ (array (t := i32) h2.wsort vs2.wsort ⋆ R)))) m') :
    Q (true, ()) m' := by
  have hwc_eq := cfgEq_wcap hst.1
  have hwc_lt32 := wt_watchHdrBounds_wcap_lt32 hst.2.2.1
  have hwc_nat : h2.wcap.toNat = h0.wcap.toNat := congrArg BitVec.toNat hwc_eq
  have hoff : (vs2.watch_vec[2 * lit.toNat]'hbd0).toNat = watchOff vs2.watch_vec lit.toNat := by
    unfold watchOff; rw [List.getElem?_eq_getElem hbd0, Option.getD_some]
  have hsz : (vs2.watch_vec[2 * lit.toNat + 1]'hbd1).toNat = watchSize vs2.watch_vec lit.toNat := by
    unfold watchSize; rw [List.getElem?_eq_getElem hbd1, Option.getD_some]
  have hend_eq : watchOff vs2.watch_vec lit.toNat + watchSize vs2.watch_vec lit.toNat =
      h2.wlen.toNat := by
    have := congrArg BitVec.toNat hend_bv
    rw [BitVec.toNat_add, wt_bv32_setWidth64, wt_bv32_setWidth64, hoff, hsz,
      Nat.mod_eq_of_lt (by omega)] at this
    exact this
  have hsz32 : BitVec.setWidth 32 ((vs2.watch_vec[2 * lit.toNat + 1]'hbd1).setWidth 64 +
      cnt.setWidth 64) =
      BitVec.ofNat 32 (watchSize vs2.watch_vec lit.toNat + cnt.toNat) :=
    BitVec.eq_of_toNat_eq (by
      have : cnt.toNat ≤ 2 := by rcases hc12 with h | h <;> omega
      bv_omega)
  have hfa := fullHdr_setWlen_arrs h2 (h2.wlen + cnt.setWidth 64)
  refine push_slow_caseB_done hQ heq hst hlit hc12 hw0 hw1 hoff1 hend_eq hfit
    hws_len hws_lt hat0 hat1 rfl ?_
  dsimp only [PushFullMem, FullHdr.At]
  rw [hfa.1, hfa.2.1, hfa.2.2, ← hsz32, ← hend_bv]
  exact hm'

private theorem push_slow_caseC_write2_witness {hp : BitVec 64} {h : FullHdr}
    {vh sh soh : BitVec 64} {wvec wstk0 wsort : List (BitVec 32)} {R : Mem 64 → Prop}
    {m : Mem 64} {wcap : Nat} {w0 w1 cnt : BitVec 32} {idx p0 p1 : Nat}
    (hlen : wstk0.length = wcap) (hfit : idx + 2 ≤ wcap)
    (hp0 : p0 = idx) (hp1 : p1 = idx + 1) (hc2 : cnt.toNat = 2)
    (hm : (Eq (h.toBytes.At hp) ⋆ (array (t := i32) vh wvec ⋆
      (array (t := i32) sh ((wstk0.set p0 w0).set p1 w1) ⋆
      (array (t := i32) soh wsort ⋆ R)))) m) :
    ∃ wstk' : List (BitVec 32), wstk'.length = wcap ∧
      (∀ i, i < idx ∨ idx + cnt.toNat ≤ i → wstk'[i]? = wstk0[i]?) ∧
      wstk'[idx]? = some w0 ∧ (cnt.toNat = 2 → wstk'[idx + 1]? = some w1) ∧
      (Eq (h.toBytes.At hp) ⋆ (array (t := i32) vh wvec ⋆
        (array (t := i32) sh wstk' ⋆ (array (t := i32) soh wsort ⋆ R)))) m := by
  rcases hp0, hp1 with ⟨rfl, rfl⟩
  refine ⟨(wstk0.set p0 w0).set (p0 + 1) w1, by simp [hlen],
    fun i hi => by
      rw [hc2] at hi
      rw [List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega)],
    by rw [List.getElem?_set_ne (by omega), List.getElem?_set_self (by omega)],
    fun _ => List.getElem?_set_self (by simp [hlen]; omega), hm⟩

private theorem push_slow_caseC_write1_witness {hp : BitVec 64} {h : FullHdr}
    {vh sh soh : BitVec 64} {wvec wstk0 wsort : List (BitVec 32)} {R : Mem 64 → Prop}
    {m : Mem 64} {wcap : Nat} {w0 cnt : BitVec 32} (w1 : BitVec 32) {idx p0 : Nat}
    (hlen : wstk0.length = wcap) (hfit : idx + 1 ≤ wcap)
    (hp0 : p0 = idx) (hc1 : cnt.toNat = 1)
    (hm : (Eq (h.toBytes.At hp) ⋆ (array (t := i32) vh wvec ⋆
      (array (t := i32) sh (wstk0.set p0 w0) ⋆
      (array (t := i32) soh wsort ⋆ R)))) m) :
    ∃ wstk' : List (BitVec 32), wstk'.length = wcap ∧
      (∀ i, i < idx ∨ idx + cnt.toNat ≤ i → wstk'[i]? = wstk0[i]?) ∧
      wstk'[idx]? = some w0 ∧ (cnt.toNat = 2 → wstk'[idx + 1]? = some w1) ∧
      (Eq (h.toBytes.At hp) ⋆ (array (t := i32) vh wvec ⋆
        (array (t := i32) sh wstk' ⋆ (array (t := i32) soh wsort ⋆ R)))) m := by
  rcases hp0 with rfl
  refine ⟨wstk0.set p0 w0, by simp [hlen],
    fun i hi => by rw [hc1] at hi; exact List.getElem?_set_ne (by omega),
    List.getElem?_set_self (by omega), fun h => absurd h (by omega), hm⟩

private theorem push_slow_caseC_fin_bv {hp : BitVec 64} {h0 h2 h_fin : FullHdr}
    {vs0 vs2 : ArrVals} {R : Mem 64 → Prop} {lit w0 w1 cnt : BitVec 32} {Q : Post [.bool]}
    {wu' : BitVec 64} {wstk' : List (BitVec 32)} {m' : Mem 64}
    (hQ : WPushPost hp h0 vs0 R lit w0 w1 cnt Q)
    (heq : h2 = pushWatchHdr h0 h2.wlen h2.wusable) (hst : WatchPushState h0 h2 vs0 vs2)
    (hfin_eq : h_fin = h2.set_wusable wu')
    (hlit : lit.toNat < 2 * h0.cur_vars.toNat) (hc12 : cnt.toNat = 1 ∨ cnt.toNat = 2)
    (hw0 : cnt.toNat = 1 → w0 ≠ 0xFFFFFFFF#32)
    (hw1 : cnt.toNat = 2 → w0 ≠ 0xFFFFFFFF#32 ∧ w1 ≠ 0xFFFFFFFF#32)
    (hoff1 : 1 ≤ watchOff vs2.watch_vec lit.toNat)
    (hend_le : watchOff vs2.watch_vec lit.toNat + watchSize vs2.watch_vec lit.toNat + cnt.toNat ≤
      h2.wlen.toNat)
    (hsent : ∀ k < cnt.toNat,
      vs2.watch_stk[watchOff vs2.watch_vec lit.toNat + watchSize vs2.watch_vec lit.toNat + k]? =
        some 0xFFFFFFFF#32)
    (hws_len : wstk'.length = h0.wcap.toNat)
    (hws_out : ∀ i, i < watchOff vs2.watch_vec lit.toNat + watchSize vs2.watch_vec lit.toNat ∨
      watchOff vs2.watch_vec lit.toNat + watchSize vs2.watch_vec lit.toNat + cnt.toNat ≤ i →
      wstk'[i]? = vs2.watch_stk[i]?)
    (hat0 : wstk'[watchOff vs2.watch_vec lit.toNat + watchSize vs2.watch_vec lit.toNat]? = some w0)
    (hat1 : cnt.toNat = 2 →
      wstk'[watchOff vs2.watch_vec lit.toNat + watchSize vs2.watch_vec lit.toNat + 1]? = some w1)
    {hbd1 : 2 * lit.toNat + 1 < vs2.watch_vec.length}
    (hm' : (Eq (h_fin.toBytes.At hp) ⋆
      (array (t := i32) h2.watch_vec (vs2.watch_vec.set (2 * lit.toNat + 1)
        (BitVec.setWidth 32 ((vs2.watch_vec[2 * lit.toNat + 1]'hbd1).setWidth 64 +
          cnt.setWidth 64))) ⋆
      (array (t := i32) h2.watch_stk wstk' ⋆ (array (t := i32) h2.wsort vs2.wsort ⋆ R)))) m') :
    Q (true, ()) m' := by
  have hwc_eq := cfgEq_wcap hst.1
  have hwc_lt32 := wt_watchHdrBounds_wcap_lt32 hst.2.2.1
  have hwc_nat : h2.wcap.toNat = h0.wcap.toNat := congrArg BitVec.toNat hwc_eq
  have hwl_le := hst.2.2.1.wlen_le
  have hsz : (vs2.watch_vec[2 * lit.toNat + 1]'hbd1).toNat = watchSize vs2.watch_vec lit.toNat := by
    unfold watchSize; rw [List.getElem?_eq_getElem hbd1, Option.getD_some]
  have hsz32 : BitVec.setWidth 32 ((vs2.watch_vec[2 * lit.toNat + 1]'hbd1).setWidth 64 +
      cnt.setWidth 64) =
      BitVec.ofNat 32 (watchSize vs2.watch_vec lit.toNat + cnt.toNat) :=
    BitVec.eq_of_toNat_eq (by
      have : cnt.toNat ≤ 2 := by rcases hc12 with h | h <;> omega
      bv_omega)
  have hfa := fullHdr_setWusable_arrs h2 wu'
  refine push_slow_caseC_done (wu' := wu') hQ heq hst hlit hc12 hw0 hw1 hoff1 hend_le hsent
    hws_len hws_out hat0 hat1 rfl ?_
  dsimp only [PushFullMem, FullHdr.At]
  rw [hfa.1, hfa.2.1, hfa.2.2, ← hsz32, ← hfin_eq]
  exact hm'

private structure SlowCtx (Γ : Env) (hp : BitVec 64) (h0 : FullHdr) (vs0 : ArrVals)
    (R : Mem 64 → Prop) (lit w0 w1 cnt : BitVec 32) (Q : Post [.bool]) : Prop where
  defrag : Γ.Has "kissat_defrag_vectors_impl" defragVectorsImplSpec
  bounds0 : WatchHdrBounds h0
  lens0 : ArrLensOk h0 watchPushArrs vs0
  layout0 : WatchStackLayout h0.cur_vars.toNat h0.wlen.toNat vs0.watch_vec vs0.watch_stk
  w0_ok : cnt.toNat = 1 → w0 ≠ 0xFFFFFFFF#32
  w1_ok : cnt.toNat = 2 → w0 ≠ 0xFFFFFFFF#32 ∧ w1 ≠ 0xFFFFFFFF#32
  post : WPushPost hp h0 vs0 R lit w0 w1 cnt Q

private structure PushSt (h0 : FullHdr) (vs0 : ArrVals) (h2 : FullHdr) (vs2 : ArrVals) :
    Prop where
  eq : h2 = pushWatchHdr h0 h2.wlen h2.wusable
  st : WatchPushState h0 h2 vs0 vs2

private theorem getElem?_eq_some_of_nat_eq {α : Type} {xs : List α} (i : Nat) {j : Nat} {v : α}
    {hlt : i < xs.length} (hv : xs[i]'hlt = v) (heq : i = j) : xs[j]? = some v := by
  subst heq; rw [List.getElem?_eq_getElem hlt, hv]

private theorem bv32_set64_sum_toNat {a b : BitVec 32} (h : a.toNat + b.toNat < 2 ^ 64) :
    (a.setWidth 64 + b.setWidth 64).toNat = a.toNat + b.toNat := by bv_omega

private theorem bv32_set64_sum1_toNat {a b : BitVec 32} (h : a.toNat + b.toNat + 1 < 2 ^ 64) :
    (a.setWidth 64 + b.setWidth 64 + 1#64).toNat = a.toNat + b.toNat + 1 := by bv_omega

private theorem bv32_sum64_eq_wlen {a b : BitVec 32} {w : BitVec 64}
    (heq : a.setWidth 64 + b.setWidth 64 = w) : b.toNat + a.toNat = w.toNat := by
  have := congrArg BitVec.toNat heq; bv_omega

private theorem bv32_sum64_lt_stk {a b : BitVec 32} {w : BitVec 64} {n : Nat}
    (heq : a.setWidth 64 + b.setWidth 64 = w) (hw : w.toNat < n) :
    (a.setWidth 64 + b.setWidth 64).toNat < n := by rw [heq]; exact hw

private theorem bv32_toNat_zero_of_set64 (x : BitVec 32) (h : x.setWidth 64 = 0#64) :
    x.toNat = 0 := by bv_omega

private theorem bv32_toNat_ne_zero_of_set64 (x : BitVec 32) (h : x.setWidth 64 ≠ 0#64) :
    x.toNat ≠ 0 := by bv_omega

private theorem bv64_zero_of_not_pos (x : BitVec 64) (h : ¬ 0#64 < x) : x = 0#64 := by bv_omega

private abbrev CaseCWriteInv (hp : BitVec 64) (h0 h2 : FullHdr) (vs2 : ArrVals)
    (R : Mem 64 → Prop) (lit : Nat) (w0 w1 cnt : BitVec 32) : Tup Val [] → Mem 64 → Prop
  | (), m6 => ∃ wstk' : List (BitVec 32), wstk'.length = h0.wcap.toNat ∧
    (∀ i, i < watchOff vs2.watch_vec lit + watchSize vs2.watch_vec lit ∨
      watchOff vs2.watch_vec lit + watchSize vs2.watch_vec lit + cnt.toNat ≤ i →
      wstk'[i]? = vs2.watch_stk[i]?) ∧
    wstk'[watchOff vs2.watch_vec lit + watchSize vs2.watch_vec lit]? = some w0 ∧
    (cnt.toNat = 2 →
      wstk'[watchOff vs2.watch_vec lit + watchSize vs2.watch_vec lit + 1]? = some w1) ∧
    (Eq (h2.toBytes.At hp) ⋆ (array (t := i32) h2.watch_vec vs2.watch_vec ⋆
      (array (t := i32) h2.watch_stk wstk' ⋆ (array (t := i32) h2.wsort vs2.wsort ⋆ R)))) m6

private abbrev CaseCWuInv (hp : BitVec 64) (h2 : FullHdr) (vs2 : ArrVals)
    (wstk' : List (BitVec 32)) (R : Mem 64 → Prop) (lit : Nat) (cnt : BitVec 32)
    (hbd1 : 2 * lit + 1 < vs2.watch_vec.length) : Tup Val [] → Mem 64 → Prop
  | (), m7 => ∃ wu' : BitVec 64,
    (Eq ((h2.set_wusable wu').toBytes.At hp) ⋆
      (array (t := i32) h2.watch_vec (vs2.watch_vec.set (2 * lit + 1)
        (BitVec.setWidth 32 ((vs2.watch_vec[2 * lit + 1]'hbd1).setWidth 64 + cnt.setWidth 64))) ⋆
      (array (t := i32) h2.watch_stk wstk' ⋆ (array (t := i32) h2.wsort vs2.wsort ⋆ R)))) m7

private abbrev CaseBWriteInv (hp : BitVec 64) (h0 h2 : FullHdr) (vs2 : ArrVals)
    (R : Mem 64 → Prop) (w0 w1 cnt : BitVec 32) : Tup Val [] → Mem 64 → Prop
  | (), m4 => ∃ wstk' : List (BitVec 32), wstk'.length = h0.wcap.toNat ∧
    (∀ i < h2.wlen.toNat, wstk'[i]? = vs2.watch_stk[i]?) ∧
    wstk'[h2.wlen.toNat]? = some w0 ∧ (cnt.toNat = 2 → wstk'[h2.wlen.toNat + 1]? = some w1) ∧
    PushFullMem hp h2 vs2.watch_vec wstk' vs2.wsort R m4

private abbrev CaseDOptDefragInv (hp : BitVec 64) (h0 h2 : FullHdr) (vs0 : ArrVals)
    (R : Mem 64 → Prop) (lit : Nat) (cnt : BitVec 32) : Tup Val [] → Mem 64 → Prop
  | (), m3 => ∃ h3 vs3, PushSt h0 vs0 h3 vs3 ∧
    (h3.watch_vec = h2.watch_vec ∧ h3.watch_stk = h2.watch_stk ∧ h3.wsort = h2.wsort) ∧
    watchSize vs3.watch_vec lit = 0 ∧
    (h0.wcap.toNat - h3.wlen.toNat < cnt.toNat → h3.wusable = 0#64) ∧
    (Eq (h3.At hp) ⋆ (array (t := i32) h2.watch_vec vs3.watch_vec ⋆
      (array (t := i32) h2.watch_stk vs3.watch_stk ⋆
      (array (t := i32) h2.wsort vs3.wsort ⋆ R)))) m3

private abbrev CaseAWriteInv (hp : BitVec 64) (h0 h2 h3 : FullHdr) (vs3 : ArrVals)
    (R : Mem 64 → Prop) (w0 w1 cnt : BitVec 32) : Tup Val [] → Mem 64 → Prop
  | (), m4 => ∃ wstk' : List (BitVec 32), wstk'.length = h0.wcap.toNat ∧
    (∀ i < h3.wlen.toNat, wstk'[i]? = vs3.watch_stk[i]?) ∧
    wstk'[h3.wlen.toNat]? = some w0 ∧ (cnt.toNat = 2 → wstk'[h3.wlen.toNat + 1]? = some w1) ∧
    (Eq (h3.At hp) ⋆ (array (t := i32) h2.watch_vec vs3.watch_vec ⋆
      (array (t := i32) h2.watch_stk wstk' ⋆ (array (t := i32) h2.wsort vs3.wsort ⋆ R)))) m4

private abbrev CaseDOpt2Inv (hp : BitVec 64) (h0 h2 : FullHdr) (vs0 vs2 : ArrVals)
    (R : Mem 64 → Prop) (lit : Nat) : Tup Val [i64, i64] → Mem 64 → Prop
  | (off3, (sz3, ())), m5 => ∃ h3 vs3, PushSt h0 vs0 h3 vs3 ∧
    (h3.watch_vec = h2.watch_vec ∧ h3.watch_stk = h2.watch_stk ∧ h3.wsort = h2.wsort) ∧
    off3.toNat = watchOff vs3.watch_vec lit ∧ sz3.toNat = watchSize vs3.watch_vec lit ∧
    watchSize vs3.watch_vec lit = watchSize vs2.watch_vec lit ∧ h3.wusable = 0#64 ∧
    (Eq (h3.At hp) ⋆ (array (t := i32) h2.watch_vec vs3.watch_vec ⋆
      (array (t := i32) h2.watch_stk vs3.watch_stk ⋆
      (array (t := i32) h2.wsort vs3.wsort ⋆ R)))) m5

private abbrev CaseDFitInv (hp : BitVec 64) (h0 h2 : FullHdr) (vs0 : ArrVals)
    (R : Mem 64 → Prop) (lit : Nat) (cnt : BitVec 32) :
    Tup Val [i64, i64, i64] → Mem 64 → Prop
  | (off3, (sz3, (ncap2, ()))), m6 => ∃ h3 vs3, PushSt h0 vs0 h3 vs3 ∧
    (h3.watch_vec = h2.watch_vec ∧ h3.watch_stk = h2.watch_stk ∧ h3.wsort = h2.wsort) ∧
    off3.toNat = watchOff vs3.watch_vec lit ∧ sz3.toNat = watchSize vs3.watch_vec lit ∧
    watchSize vs3.watch_vec lit + cnt.toNat ≤ ncap2.toNat ∧
    h3.wlen.toNat + ncap2.toNat ≤ h0.wcap.toNat ∧
    (Eq (h3.At hp) ⋆ (array (t := i32) h2.watch_vec vs3.watch_vec ⋆
      (array (t := i32) h2.watch_stk vs3.watch_stk ⋆
      (array (t := i32) h2.wsort vs3.wsort ⋆ R)))) m6

private abbrev CaseDWriteInv (hp : BitVec 64) (h0 h3 : FullHdr) (vs3 : ArrVals)
    (R : Mem 64 → Prop) (lit : Nat) (w0 w1 cnt : BitVec 32) (wstk_cp : List (BitVec 32)) :
    Tup Val [] → Mem 64 → Prop
  | (), m6 => ∃ wstk' : List (BitVec 32), wstk'.length = h0.wcap.toNat ∧
    (∀ i < h3.wlen.toNat + watchSize vs3.watch_vec lit, wstk'[i]? = wstk_cp[i]?) ∧
    wstk'[h3.wlen.toNat + watchSize vs3.watch_vec lit]? = some w0 ∧
    (cnt.toNat = 2 → wstk'[h3.wlen.toNat + watchSize vs3.watch_vec lit + 1]? = some w1) ∧
    (Eq (h3.At hp) ⋆ (array (t := i32) h3.watch_vec vs3.watch_vec ⋆
      (array (t := i32) h3.watch_stk wstk' ⋆ (array (t := i32) h3.wsort vs3.wsort ⋆ R)))) m6

private theorem bv32_shl1_toNat (x : BitVec 32) :
    (x.setWidth 64 <<< (1 : Nat)).toNat = 2 * x.toNat := by
  have hx := x.isLt
  rw [BitVec.toNat_shiftLeft, wt_bv32_setWidth64, Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by omega)]
  omega

private theorem bv32_set64_sum_lt_pow33 (x cnt : BitVec 32) (hc : cnt.toNat ≤ 2) :
    (x.setWidth 64 + cnt.setWidth 64).toNat < 2 ^ 33 := by bv_omega

private theorem bv64_add1_lt_of_lt {k sz : BitVec 64} (hlt : k.toNat < sz.toNat) :
    sz.toNat - (k + 1#64).toNat < sz.toNat - k.toNat := by bv_omega

private theorem push_slow_reloc_step_bv {hp : BitVec 64} {h0 h3 : FullHdr} {vs0 vs3 : ArrVals}
    {R : Mem 64 → Prop} {lit : BitVec 32} {ncap k : BitVec 64}
    {wstk' : List (BitVec 32)} {m' : Mem 64} {p_dst p_off : Nat}
    (hst : WatchPushState h0 h3 vs0 vs3)
    (hlit : lit.toNat < 2 * h0.cur_vars.toNat)
    (hfit : h3.wlen.toNat + ncap.toNat ≤ h0.wcap.toNat)
    (hsz_cnt : watchSize vs3.watch_vec lit.toNat < ncap.toNat)
    (hk_lt : k.toNat < watchSize vs3.watch_vec lit.toNat)
    (hws_len : wstk'.length = h0.wcap.toNat)
    (hinv : RelocCopyInv h3.cur_vars.toNat h3.wlen.toNat vs3.watch_vec vs3.watch_stk
      lit.toNat k.toNat wstk')
    (hdst : p_dst = h3.wlen.toNat + k.toNat)
    (hoff_eq : p_off = watchOff vs3.watch_vec lit.toNat + k.toNat)
    {hoff_bd : p_off < wstk'.length}
    (hm' : (array (t := i32) h3.watch_stk ((wstk'.set p_dst (wstk'[p_off]'hoff_bd)).set p_off
        0xFFFFFFFF#32) ⋆ PushStkTail hp h3 vs3 R) m') :
    RelocInvFull hp h0 h3 vs3 R lit.toNat (k + 1#64, ()) m' := by
  rcases hdst, hoff_eq with ⟨rfl, rfl⟩
  refine push_slow_reloc_step_mem hst hlit hfit hsz_cnt hk_lt hws_len hinv (hoff_bd := hoff_bd) ?_
  exact hm'

private theorem push_slow_fill_step_bv {hp : BitVec 64} {h0 h3 : FullHdr} {vs0 vs3 : ArrVals}
    {R : Mem 64 → Prop} {lit w0 w1 : BitVec 32} {cnt ncap : Nat}
    {k : BitVec 64} {wstk_cp wstk' : List (BitVec 32)} {m' : Mem 64} {p_dst : Nat}
    (hst : WatchPushState h0 h3 vs0 vs3)
    (hcnt_pos : 1 ≤ cnt) (hfit : h3.wlen.toNat + ncap ≤ h0.wcap.toNat)
    (hlo : watchSize vs3.watch_vec lit.toNat + cnt ≤ k.toNat) (hk_lt : k.toNat < ncap)
    (hws_len : wstk'.length = h0.wcap.toNat)
    (hcp_lt : ∀ i < h3.wlen.toNat + watchSize vs3.watch_vec lit.toNat, wstk'[i]? = wstk_cp[i]?)
    (hat0 : wstk'[h3.wlen.toNat + watchSize vs3.watch_vec lit.toNat]? = some w0)
    (hat1 : cnt = 2 → wstk'[h3.wlen.toNat + watchSize vs3.watch_vec lit.toNat + 1]? = some w1)
    (hdst : p_dst = h3.wlen.toNat + k.toNat)
    (hm' : (array (t := i32) h3.watch_stk (wstk'.set p_dst 0xFFFFFFFF#32) ⋆
      PushStkTail hp h3 vs3 R) m') :
    FillInvFull hp h0 h3 vs3 R lit.toNat cnt ncap w0 w1 wstk_cp (k + 1#64, ()) m' := by
  rcases hdst with rfl
  refine push_slow_fill_step_mem hst hcnt_pos hfit hlo hk_lt hws_len hcp_lt hat0 hat1 ?_
  exact hm'

private theorem push_slow_caseD_fin_bv {hp : BitVec 64} {h0 h3 : FullHdr} {vs0 vs3 : ArrVals}
    {R : Mem 64 → Prop} {lit w0 w1 cnt : BitVec 32} {Q : Post [.bool]}
    {sz3 ncap2 wu' : BitVec 64} {wstk_cp wstk' : List (BitVec 32)} {m' : Mem 64}
    (hQ : WPushPost hp h0 vs0 R lit w0 w1 cnt Q)
    (heq : h3 = pushWatchHdr h0 h3.wlen h3.wusable) (hst : WatchPushState h0 h3 vs0 vs3)
    (hlit : lit.toNat < 2 * h0.cur_vars.toNat) (hc12 : cnt.toNat = 1 ∨ cnt.toNat = 2)
    (hw0 : cnt.toNat = 1 → w0 ≠ 0xFFFFFFFF#32)
    (hw1 : cnt.toNat = 2 → w0 ≠ 0xFFFFFFFF#32 ∧ w1 ≠ 0xFFFFFFFF#32)
    (hsz3 : sz3.toNat = watchSize vs3.watch_vec lit.toNat)
    (hsz_cnt : watchSize vs3.watch_vec lit.toNat + cnt.toNat ≤ ncap2.toNat)
    (hfit : h3.wlen.toNat + ncap2.toNat ≤ h0.wcap.toNat)
    (hinv : RelocCopyInv h3.cur_vars.toNat h3.wlen.toNat vs3.watch_vec vs3.watch_stk
      lit.toNat (watchSize vs3.watch_vec lit.toNat) wstk_cp)
    (hws_len : wstk'.length = h0.wcap.toNat)
    (hws_lt : ∀ i < h3.wlen.toNat + watchSize vs3.watch_vec lit.toNat, wstk'[i]? = wstk_cp[i]?)
    (hat0 : wstk'[h3.wlen.toNat + watchSize vs3.watch_vec lit.toNat]? = some w0)
    (hat1 : cnt.toNat = 2 →
      wstk'[h3.wlen.toNat + watchSize vs3.watch_vec lit.toNat + 1]? = some w1)
    (hm' : (Eq (((h3.set_wusable wu').set_wlen (h3.wlen + ncap2)).toBytes.At hp) ⋆
      (array (t := i32) h3.watch_vec ((vs3.watch_vec.set (2 * lit.toNat)
        (BitVec.setWidth 32 h3.wlen)).set (2 * lit.toNat + 1)
        (BitVec.setWidth 32 (sz3 + cnt.setWidth 64))) ⋆
      (array (t := i32) h3.watch_stk wstk' ⋆ (array (t := i32) h3.wsort vs3.wsort ⋆ R)))) m') :
    Q (true, ()) m' := by
  have hwc_eq := cfgEq_wcap hst.1
  have hwc_lt32 := wt_watchHdrBounds_wcap_lt32 hst.2.2.1
  have hwc_nat : h3.wcap.toNat = h0.wcap.toNat := congrArg BitVec.toNat hwc_eq
  have hwl_le := hst.2.2.1.wlen_le
  have hw32 : BitVec.setWidth 32 h3.wlen = BitVec.ofNat 32 h3.wlen.toNat :=
    BitVec.eq_of_toNat_eq (by bv_omega)
  have hsz32 : BitVec.setWidth 32 (sz3 + cnt.setWidth 64) =
      BitVec.ofNat 32 (watchSize vs3.watch_vec lit.toNat + cnt.toNat) :=
    BitVec.eq_of_toNat_eq (by
      have : cnt.toNat ≤ 2 := by rcases hc12 with h | h <;> omega
      bv_omega)
  have hwlen'_eq : (h3.wlen + ncap2).toNat = h3.wlen.toNat + ncap2.toNat := by bv_omega
  have hfa1 := fullHdr_setWusable_arrs h3 wu'
  have hfa2 := fullHdr_setWlen_arrs (h3.set_wusable wu') (h3.wlen + ncap2)
  refine push_slow_reloc_done (wu' := wu') hQ heq hst hlit hc12 hw0 hw1 hsz_cnt hfit hwlen'_eq hinv
    hws_len hws_lt hat0 hat1 rfl ?_
  dsimp only [PushFullMem, FullHdr.At]
  rw [hfa2.1, hfa2.2.1, hfa2.2.2, hfa1.1, hfa1.2.1, hfa1.2.2, ← hw32, ← hsz32]
  exact hm'

private theorem push_slow_defrag_arrs {h0 h2 h3 : FullHdr} {vs0 vs2 vs3 : ArrVals}
    (hst2 : WatchPushState h0 h2 vs0 vs2) (hst3 : WatchPushState h0 h3 vs0 vs3) :
    h3.watch_vec = h2.watch_vec ∧ h3.watch_stk = h2.watch_stk ∧ h3.wsort = h2.wsort := by
  have h := (hst3.1.symm.trans hst2.1).symm
  exact ⟨congrArg FullHdrCfg.watch_vec h, congrArg FullHdrCfg.watch_stk h,
    congrArg FullHdrCfg.wsort h⟩

private theorem watchOff_elem_toNat {wv : List (BitVec 32)} {i : Nat} (hi : 2 * i < wv.length) :
    (wv[2 * i]'hi).toNat = watchOff wv i := by
  unfold watchOff; rw [List.getElem?_eq_getElem hi, Option.getD_some]

private theorem watchSize_elem_toNat {wv : List (BitVec 32)} {i : Nat}
    (hi : 2 * i + 1 < wv.length) : (wv[2 * i + 1]'hi).toNat = watchSize wv i := by
  unfold watchSize; rw [List.getElem?_eq_getElem hi, Option.getD_some]

private theorem push_slow_sent2 {stk : List (BitVec 32)} {off sz cnt : Nat}
    (hcnt2 : cnt = 2) (h0 : stk[off + sz]? = some 0xFFFFFFFF#32)
    (h1 : stk[off + sz + 1]? = some 0xFFFFFFFF#32) :
    ∀ k < cnt, stk[off + sz + k]? = some 0xFFFFFFFF#32 := by
  intro k hk
  rcases Nat.lt_or_eq_of_le (by omega : k ≤ 1) with hk0 | rfl
  · have : k = 0 := (by omega)
    subst this; exact h0
  · exact h1

private theorem push_slow_caseC_sums {wv : List (BitVec 32)} {lit : Nat}
    (h0 : 2 * lit < wv.length) (h1 : 2 * lit + 1 < wv.length)
    (hoff : (wv[2 * lit]'h0).toNat = watchOff wv lit)
    (hsz : (wv[2 * lit + 1]'h1).toNat = watchSize wv lit) :
    (wv[2 * lit + 1]'h1).toNat + (wv[2 * lit]'h0).toNat = watchOff wv lit + watchSize wv lit ∧
    (wv[2 * lit + 1]'h1).toNat + (wv[2 * lit]'h0).toNat + 1 =
      watchOff wv lit + watchSize wv lit + 1 := by omega

private theorem push_slow_post_ar {h0 h3 : FullHdr} {vs0 vs3 : ArrVals}
    (hst3 : WatchPushState h0 h3 vs0 vs3) :
    h3.wcap.toNat = h0.wcap.toNat ∧ h3.wcap.toNat < 2 ^ 32 ∧ 2 * h3.max_vars.toNat < 2 ^ 31 ∧
    vs3.watch_vec.length = 4 * h3.max_vars.toNat ∧ vs3.watch_stk.length = h3.wcap.toNat ∧
    h3.wlen.toNat ≤ h3.wcap.toNat ∧ h3.cur_vars.toNat ≤ h3.max_vars.toNat ∧
    h3.cur_vars.toNat = h0.cur_vars.toNat :=
  let hb3 := hst3.2.2.1; let hl3 := hst3.2.2.2.1
  ⟨congrArg BitVec.toNat (cfgEq_wcap hst3.1), wt_watchHdrBounds_wcap_lt32 hb3,
    wt_watchHdrBounds_max_vars_lt32 hb3, wt_arrLensOk_watch_vec hl3,
    wt_arrLensOk_watch_stk hl3, hb3.wlen_le, hb3.cur_vars_le, congrArg BitVec.toNat hst3.2.1⟩

private abbrev PushFullMemH (hp : BitVec 64) (h hA : FullHdr) (vs : ArrVals)
    (R : Mem 64 → Prop) (m : Mem 64) : Prop :=
  (Eq (h.At hp) ⋆ (array (t := i32) hA.watch_vec vs.watch_vec ⋆
    (array (t := i32) hA.watch_stk vs.watch_stk ⋆ (array (t := i32) hA.wsort vs.wsort ⋆ R)))) m

private theorem push_slow_jopt_post {hp : BitVec 64} {h0 h2 h3 : FullHdr}
    {vs0 vs2 vs3 : ArrVals} {R : Mem 64 → Prop} {m7 : Mem 64} {lit : Nat}
    (hp2 : PushSt h0 vs0 h2 vs2) (hst3 : WatchPushState h0 h3 vs0 vs3)
    (hlit : lit < 2 * h0.cur_vars.toNat)
    (hm7 : PushFullMem hp h3 vs3.watch_vec vs3.watch_stk vs3.wsort R m7) :
    (h3.watch_vec = h2.watch_vec ∧ h3.watch_stk = h2.watch_stk ∧ h3.wsort = h2.wsort) ∧
    watchSize vs3.watch_vec lit = watchSize vs2.watch_vec lit ∧
    PushFullMemH hp h3 h2 vs3 R m7 ∧
    2 * h3.max_vars.toNat < 2 ^ 31 ∧ vs3.watch_vec.length = 4 * h3.max_vars.toNat ∧
    h3.cur_vars.toNat ≤ h3.max_vars.toNat ∧ h3.cur_vars.toNat = h0.cur_vars.toNat := by
  have ha3' := push_slow_defrag_arrs hp2.st hst3
  have ⟨_, _, hmv3, hwv3, _, _, hcv_le3, hcv3⟩ := push_slow_post_ar hst3
  have hsz : watchSize vs3.watch_vec lit = watchSize vs2.watch_vec lit :=
    (hst3.2.2.2.2.2.1 lit hlit).1.trans ((hp2.st.2.2.2.2.2.1 lit hlit).1.symm)
  dsimp only [PushFullMem, FullHdr.At] at hm7; rw [ha3'.1, ha3'.2.1, ha3'.2.2] at hm7
  exact ⟨ha3', hsz, hm7, hmv3, hwv3, hcv_le3, hcv3⟩

private theorem push_slow_rewr_mem {hp : BitVec 64} {h2 h3 : FullHdr}
    {vs3 : ArrVals} {R : Mem 64 → Prop} {m : Mem 64}
    (ha3 : h3.watch_vec = h2.watch_vec ∧ h3.watch_stk = h2.watch_stk ∧ h3.wsort = h2.wsort)
    (hm : PushFullMemH hp h3 h2 vs3 R m) :
    PushFullMem hp h3 vs3.watch_vec vs3.watch_stk vs3.wsort R m := by
  dsimp only [PushFullMem, FullHdr.At]; rw [ha3.1, ha3.2.1, ha3.2.2]; exact hm

private theorem push_slow_init_ar {h0 : FullHdr} {vs0 : ArrVals}
    (hb0 : WatchHdrBounds h0) (hl0 : ArrLensOk h0 watchPushArrs vs0) :
    2 * h0.max_vars.toNat < 2 ^ 31 ∧ h0.wcap.toNat < 2 ^ 32 ∧
    vs0.watch_vec.length = 4 * h0.max_vars.toNat ∧ vs0.watch_stk.length = h0.wcap.toNat ∧
    vs0.wsort.length = 2 * h0.max_vars.toNat ∧ h0.cur_vars.toNat ≤ h0.max_vars.toNat ∧
    h0.wlen.toNat ≤ h0.wcap.toNat ∧ (h0.cur_vars <<< 1#64).toNat = 2 * h0.cur_vars.toNat :=
  ⟨wt_watchHdrBounds_max_vars_lt32 hb0, wt_watchHdrBounds_wcap_lt32 hb0,
    wt_arrLensOk_watch_vec hl0, wt_arrLensOk_watch_stk hl0, wt_arrLensOk_wsort hl0,
    hb0.cur_vars_le, hb0.wlen_le, wt_bv64_shl1_bv (by
      have := wt_watchHdrBounds_max_vars_lt32 hb0; have := hb0.cur_vars_le; omega)⟩

private noncomputable def pushSlowCaseDFillExpr (hp pWvec pWstk dst sz3 ncap2 cnt64 kStart
    : BitVec 64)
    (lit : BitVec 32) : Expr Val Cont [.bool] :=
  Expr.group
    (fun Js =>
      Blocks.cons
        (fun p : Tup Val [i64] =>
          Expr.let_ (Op.mk (.cmp .ult i64 .bool rfl) (Arg.var p.fst, Arg.var ncap2, ())) fun p_1 =>
          Expr.jnz (Arg.var p_1.fst)
            (Expr.let_ (Op.mk (.add i64) (Arg.var dst, Arg.var p.fst, ())) fun p_2 =>
             Expr.let_ (Op.mk (.mul i64) (Arg.var p_2.fst, Arg.imm 4, ())) fun p_3 =>
             Expr.let_ (Op.mk (.add i64) (Arg.var pWstk, Arg.var p_3.fst, ())) fun p_4 =>
             Expr.store (t := i32) (Arg.imm 4294967295) (Arg.var p_4.fst)
               (Expr.let_ (Op.mk (.add i64) (Arg.var p.fst, Arg.imm 1, ())) fun p =>
                Expr.jump Js.fst (Arg.var p.fst, ())))
            (Expr.let_ (Op.mk (.zext 32 64) (Arg.var lit, ())) fun p =>
             Expr.let_ (Op.mk (.sext 32 64) (Arg.imm 1, ())) fun p_2 =>
             Expr.let_ (Op.mk (.shl i64) (Arg.var p.fst, Arg.var p_2.fst, ())) fun p =>
             Expr.let_ (Op.mk (.mul i64) (Arg.var p.fst, Arg.imm 4, ())) fun p =>
             Expr.let_ (Op.mk (.add i64) (Arg.var pWvec, Arg.var p.fst, ())) fun p =>
             Expr.let_ (Op.mk (.trunc 64 32) (Arg.var dst, ())) fun p_3 =>
             Expr.store (t := i32) (Arg.var p_3.fst) (Arg.var p.fst)
               (Expr.let_ (Op.mk (.zext 32 64) (Arg.var lit, ())) fun p =>
                Expr.let_ (Op.mk (.sext 32 64) (Arg.imm 1, ())) fun p_4 =>
                Expr.let_ (Op.mk (.shl i64) (Arg.var p.fst, Arg.var p_4.fst, ())) fun p =>
                Expr.let_ (Op.mk (.add i64) (Arg.var p.fst, Arg.imm 1, ())) fun p =>
                Expr.let_ (Op.mk (.mul i64) (Arg.var p.fst, Arg.imm 4, ())) fun p =>
                Expr.let_ (Op.mk (.add i64) (Arg.var pWvec, Arg.var p.fst, ())) fun p =>
                Expr.let_ (Op.mk (.add i64) (Arg.var sz3, Arg.var cnt64, ())) fun p_5 =>
                Expr.let_ (Op.mk (.trunc 64 32) (Arg.var p_5.fst, ())) fun p_6 =>
                Expr.store (t := i32) (Arg.var p_6.fst) (Arg.var p.fst)
                  (Expr.let_ (Op.mk (.add i64) (Arg.var hp, Arg.imm 464, ())) fun p =>
                   Expr.load i64 (Arg.var p.fst) fun ld =>
                   Expr.let_ (Op.mk (.add i64) (Arg.var ld, Arg.var sz3, ())) fun p =>
                   Expr.let_ (Op.mk (.add i64) (Arg.var sz3, Arg.var cnt64, ())) fun p_7 =>
                   Expr.let_ (Op.mk (.sub i64) (Arg.var ncap2, Arg.var p_7.fst, ())) fun p_8 =>
                   Expr.let_ (Op.mk (.add i64) (Arg.var p.fst, Arg.var p_8.fst, ())) fun p =>
                   Expr.let_ (Op.mk (.add i64) (Arg.var hp, Arg.imm 464, ())) fun p_9 =>
                   Expr.store (t := i64) (Arg.var p.fst) (Arg.var p_9.fst)
                     (Expr.let_ (Op.mk (.add i64) (Arg.var dst, Arg.var ncap2, ())) fun p =>
                      Expr.let_ (Op.mk (.add i64) (Arg.var hp, Arg.imm 56, ())) fun p_10 =>
                      Expr.store (t := i64) (Arg.var p.fst) (Arg.var p_10.fst)
                        (Expr.ret (Arg.imm true, ())))))))
        Blocks.nil)
    (fun Js => Expr.jump Js.fst (Arg.var kStart, ()))

private noncomputable def pushSlowCaseDExpr (hp pWvec pWstk wcap off0 sz0 cnt64 : BitVec 64)
    (lit w0 w1 cnt : BitVec 32) : Expr Val Cont [.bool] :=
  Expr.group
    (fun _ =>
      Blocks.cons
        (fun p0 : Tup Val [i64] =>
          Expr.group
            (fun _ =>
              Blocks.cons
                (fun p1 : Tup Val [i64] =>
                  Expr.group
                    (fun _ =>
                      Blocks.cons
                        (fun p : Tup Val [i64, i64, i64] =>
                          Expr.let_ (Op.mk (.add i64) (Arg.var hp, Arg.imm 56, ())) fun p_1 =>
                          Expr.load i64 (Arg.var p_1.fst) fun ld =>
                          Expr.group
                            (fun Js =>
                              Blocks.cons
                                (fun p_2 : Tup Val [i64] =>
                                  Expr.let_ (Op.mk (.cmp .ult i64 .bool rfl)
                                    (Arg.var p_2.fst, Arg.var p.snd.fst, ())) fun p_3 =>
                                  Expr.jnz (Arg.var p_3.fst)
                                    (Expr.let_ (Op.mk (.add i64)
                                      (Arg.var ld, Arg.var p_2.fst, ())) fun p_4 =>
                                     Expr.let_ (Op.mk (.mul i64)
                                      (Arg.var p_4.fst, Arg.imm 4, ())) fun p_5 =>
                                     Expr.let_ (Op.mk (.add i64)
                                      (Arg.var pWstk, Arg.var p_5.fst, ())) fun p_6 =>
                                     Expr.let_ (Op.mk (.add i64)
                                      (Arg.var p.fst, Arg.var p_2.fst, ())) fun p_7 =>
                                     Expr.let_ (Op.mk (.mul i64)
                                      (Arg.var p_7.fst, Arg.imm 4, ())) fun p_8 =>
                                     Expr.let_ (Op.mk (.add i64)
                                      (Arg.var pWstk, Arg.var p_8.fst, ())) fun p_9 =>
                                     Expr.load i32 (Arg.var p_9.fst) fun ld_w =>
                                     Expr.store (t := i32) (Arg.var ld_w) (Arg.var p_6.fst)
                                       (Expr.let_ (Op.mk (.add i64)
                                         (Arg.var p.fst, Arg.var p_2.fst, ())) fun pa =>
                                        Expr.let_ (Op.mk (.mul i64)
                                         (Arg.var pa.fst, Arg.imm 4, ())) fun pb =>
                                        Expr.let_ (Op.mk (.add i64)
                                         (Arg.var pWstk, Arg.var pb.fst, ())) fun pc =>
                                        Expr.store (t := i32) (Arg.imm 4294967295) (Arg.var pc.fst)
                                          (Expr.let_ (Op.mk (.add i64)
                                            (Arg.var p_2.fst, Arg.imm 1, ())) fun pd =>
                                           Expr.jump Js.fst (Arg.var pd.fst, ()))))
                                    (Expr.let_ (Op.mk (.add i64)
                                      (Arg.var ld, Arg.var p.snd.fst, ())) fun p_4 =>
                                     Expr.let_ (Op.mk (.mul i64)
                                      (Arg.var p_4.fst, Arg.imm 4, ())) fun p_5 =>
                                     Expr.let_ (Op.mk (.add i64)
                                      (Arg.var pWstk, Arg.var p_5.fst, ())) fun p_6 =>
                                     Expr.store (t := i32) (Arg.var w0) (Arg.var p_6.fst)
                                       (Expr.group
                                         (fun _ =>
                                           Blocks.cons
                                             (fun _ : Tup Val [] =>
                                               Expr.let_ (Op.mk (.add i64)
                                                 (Arg.var p.snd.fst, Arg.var cnt64, ())) fun p_8 =>
                                               pushSlowCaseDFillExpr hp pWvec pWstk ld p.snd.fst
                                                 p.snd.snd.fst cnt64 p_8.fst lit)
                                             Blocks.nil)
                                         fun Js_w =>
                                         Expr.let_ (Op.mk (.cmp .eq i32 .bool rfl)
                                           (Arg.var cnt, Arg.imm 2, ())) fun p_7 =>
                                         Expr.jnz (Arg.var p_7.fst)
                                           (Expr.let_ (Op.mk (.add i64)
                                             (Arg.var ld, Arg.var p.snd.fst, ())) fun pa =>
                                            Expr.let_ (Op.mk (.add i64)
                                             (Arg.var pa.fst, Arg.imm 1, ())) fun pb =>
                                            Expr.let_ (Op.mk (.mul i64)
                                             (Arg.var pb.fst, Arg.imm 4, ())) fun pc =>
                                            Expr.let_ (Op.mk (.add i64)
                                             (Arg.var pWstk, Arg.var pc.fst, ())) fun pd =>
                                            Expr.store (t := i32) (Arg.var w1) (Arg.var pd.fst)
                                              (Expr.jump Js_w.fst ()))
                                           (Expr.jump Js_w.fst ()))))
                                Blocks.nil)
                            (fun Js => Expr.jump Js.fst (Arg.imm 0, ())))
                        Blocks.nil)
                    fun Js =>
                    Expr.let_ (Op.mk (.add i64) (Arg.var hp, Arg.imm 56, ())) fun p_1 =>
                    Expr.load i64 (Arg.var p_1.fst) fun ld =>
                    Expr.let_ (Op.mk (.sub i64) (Arg.var wcap, Arg.var ld, ())) fun p_2 =>
                    Expr.let_ (Op.mk (.cmp .ugt i64 .bool rfl)
                      (Arg.var p1.fst, Arg.var p_2.fst, ())) fun p_3 =>
                    Expr.jnz (Arg.var p_3.fst)
                      (Expr.group
                        (fun _ =>
                          Blocks.cons
                            (fun p_4 : Tup Val [i64, i64] =>
                              Expr.group
                                (fun _ =>
                                  Blocks.cons
                                    (fun p2 : Tup Val [i64] =>
                                      Expr.let_ (Op.mk (.add i64)
                                        (Arg.var hp, Arg.imm 56, ())) fun p_5 =>
                                      Expr.load i64 (Arg.var p_5.fst) fun ld =>
                                      Expr.let_ (Op.mk (.sub i64)
                                        (Arg.var wcap, Arg.var ld, ())) fun p_6 =>
                                      Expr.let_ (Op.mk (.cmp .ugt i64 .bool rfl)
                                        (Arg.var p2.fst, Arg.var p_6.fst, ())) fun p_7 =>
                                      Expr.jnz (Arg.var p_7.fst) (Expr.ret (Arg.imm false, ()))
                                        (Expr.jump Js.fst
                                          (Arg.var p_4.fst, Arg.var p_4.snd.fst,
                                           Arg.var p2.fst, ())))
                                    Blocks.nil)
                                fun Js2 =>
                                Expr.let_ (Op.mk (.add i64) (Arg.var hp, Arg.imm 56, ())) fun p_5 =>
                                Expr.load i64 (Arg.var p_5.fst) fun ld =>
                                Expr.let_ (Op.mk (.sub i64)
                                  (Arg.var wcap, Arg.var ld, ())) fun p_6 =>
                                Expr.let_ (Op.mk (.cmp .ugt i64 .bool rfl)
                                  (Arg.var p1.fst, Arg.var p_6.fst, ())) fun p_7 =>
                                Expr.jnz (Arg.var p_7.fst)
                                  (Expr.let_ (Op.mk (.add i64)
                                    (Arg.var p_4.snd.fst, Arg.var cnt64, ())) fun p2 =>
                                   Expr.jump Js2.fst (Arg.var p2.fst, ()))
                                  (Expr.jump Js2.fst (Arg.var p1.fst, ())))
                            Blocks.nil)
                        fun Js1 =>
                        Expr.let_ (Op.mk (.add i64) (Arg.var hp, Arg.imm 464, ())) fun p =>
                        Expr.load i64 (Arg.var p.fst) fun ld =>
                        Expr.let_ (Op.mk (.cmp .ugt i64 .bool rfl)
                          (Arg.var ld, Arg.imm 0, ())) fun p =>
                        Expr.jnz (Arg.var p.fst)
                          (Expr.call (as := [i64]) (bs := []) "kissat_defrag_vectors_impl"
                            (Arg.var hp, ()) fun _ =>
                           Expr.let_ (Op.mk (.zext 32 64) (Arg.var lit, ())) fun p =>
                           Expr.let_ (Op.mk (.sext 32 64) (Arg.imm 1, ())) fun p_4 =>
                           Expr.let_ (Op.mk (.shl i64)
                             (Arg.var p.fst, Arg.var p_4.fst, ())) fun p =>
                           Expr.let_ (Op.mk (.mul i64) (Arg.var p.fst, Arg.imm 4, ())) fun p =>
                           Expr.let_ (Op.mk (.add i64) (Arg.var pWvec, Arg.var p.fst, ())) fun p =>
                           Expr.load i32 (Arg.var p.fst) fun ld_o =>
                           Expr.let_ (Op.mk (.zext 32 64) (Arg.var ld_o, ())) fun po =>
                           Expr.let_ (Op.mk (.zext 32 64) (Arg.var lit, ())) fun p_5 =>
                           Expr.let_ (Op.mk (.sext 32 64) (Arg.imm 1, ())) fun p_6 =>
                           Expr.let_ (Op.mk (.shl i64)
                             (Arg.var p_5.fst, Arg.var p_6.fst, ())) fun p_7 =>
                           Expr.let_ (Op.mk (.add i64)
                             (Arg.var p_7.fst, Arg.imm 1, ())) fun p_8 =>
                           Expr.let_ (Op.mk (.mul i64)
                             (Arg.var p_8.fst, Arg.imm 4, ())) fun p_9 =>
                           Expr.let_ (Op.mk (.add i64)
                             (Arg.var pWvec, Arg.var p_9.fst, ())) fun p_10 =>
                           Expr.load i32 (Arg.var p_10.fst) fun ld_s =>
                           Expr.let_ (Op.mk (.zext 32 64) (Arg.var ld_s, ())) fun ps =>
                           Expr.jump Js1.fst (Arg.var po.fst, Arg.var ps.fst, ()))
                          (Expr.jump Js1.fst (Arg.var off0, Arg.var sz0, ())))
                      (Expr.jump Js.fst (Arg.var off0, Arg.var sz0, Arg.var p1.fst, ())))
                Blocks.nil)
            fun Js =>
            Expr.let_ (Op.mk (.add i64) (Arg.var sz0, Arg.var cnt64, ())) fun p_1 =>
            Expr.let_ (Op.mk (.cmp .ult i64 .bool rfl)
              (Arg.var p0.fst, Arg.var p_1.fst, ())) fun p_2 =>
            Expr.jnz (Arg.var p_2.fst)
              (Expr.let_ (Op.mk (.add i64) (Arg.var sz0, Arg.var cnt64, ())) fun p =>
               Expr.jump Js.fst (Arg.var p.fst, ()))
              (Expr.jump Js.fst (Arg.var p0.fst, ())))
        Blocks.nil)
    (fun Js =>
      Expr.let_ (Op.mk (.cmp .eq i64 .bool rfl) (Arg.var sz0, Arg.imm 0, ())) fun p =>
      Expr.jnz (Arg.var p.fst) (Expr.jump Js.fst (Arg.imm 2, ()))
        (Expr.let_ (Op.mk (.sext 32 64) (Arg.imm 1, ())) fun p =>
         Expr.let_ (Op.mk (.shl i64) (Arg.var sz0, Arg.var p.fst, ())) fun p =>
         Expr.jump Js.fst (Arg.var p.fst, ())))

private theorem push_slow_caseD_fill_wp {Γ : Env} {Q : Post [.bool]} {X : XPost}
    {hp sz3 ncap2 : BitVec 64} {lit w0 w1 cnt : BitVec 32}
    {h0 h2 h3 : FullHdr} {vs0 vs3 : ArrVals} {R : Mem 64 → Prop}
    {wstk_k wstk_d : List (BitVec 32)} {m8 : Mem 64}
    (hctx : SlowCtx Γ hp h0 vs0 R lit w0 w1 cnt Q)
    (hlit : lit.toNat < 2 * h0.cur_vars.toNat) (hc12 : cnt.toNat = 1 ∨ cnt.toNat = 2)
    (hp3 : PushSt h0 vs0 h3 vs3)
    (ha3 : h3.watch_vec = h2.watch_vec ∧ h3.watch_stk = h2.watch_stk ∧ h3.wsort = h2.wsort)
    (hsz3 : sz3.toNat = watchSize vs3.watch_vec lit.toNat)
    (hsz_cnt : watchSize vs3.watch_vec lit.toNat + cnt.toNat ≤ ncap2.toNat)
    (hfit3 : h3.wlen.toNat + ncap2.toNat ≤ h0.wcap.toNat)
    (hinv_fin : RelocCopyInv h3.cur_vars.toNat h3.wlen.toNat vs3.watch_vec vs3.watch_stk
      lit.toNat (watchSize vs3.watch_vec lit.toNat) wstk_k)
    (hlen_d : wstk_d.length = h0.wcap.toNat)
    (hlt_d : ∀ i < h3.wlen.toNat + watchSize vs3.watch_vec lit.toNat, wstk_d[i]? = wstk_k[i]?)
    (ha0_d : wstk_d[h3.wlen.toNat + watchSize vs3.watch_vec lit.toNat]? = some w0)
    (ha1_d : cnt.toNat = 2 →
      wstk_d[h3.wlen.toNat + watchSize vs3.watch_vec lit.toNat + 1]? = some w1)
    (hm8 : (Eq (h3.At hp) ⋆ (array (t := i32) h3.watch_vec vs3.watch_vec ⋆
      (array (t := i32) h3.watch_stk wstk_d ⋆ (array (t := i32) h3.wsort vs3.wsort ⋆ R)))) m8) :
    wp Γ Q X
      (pushSlowCaseDFillExpr hp h2.watch_vec h2.watch_stk h3.wlen sz3 ncap2
        (BitVec.setWidth 64 cnt) (sz3 + BitVec.setWidth 64 cnt) lit) m8 := by
  have ⟨hwc3_nat, hwc3_lt, hmv3_lt, hwv3_len, _, hwl3_le, hcv3_le, hcv3_nat⟩ :=
    push_slow_post_ar hp3.st
  have hlit3 : lit.toNat < 2 * h3.cur_vars.toNat := by omega
  have hlay_b3 := hp3.st.2.2.2.2.1.bounds lit.toNat hlit3
  have hsh2_lit := wt_bv64_shl1_lit lit
  rw [← ha3.1, ← ha3.2.1]
  unfold pushSlowCaseDFillExpr
  refine wp_while_state1 (id : BitVec 64 → BitVec 64) (fun k2 => ncap2.toNat - k2.toNat)
    (fun k2 mF => FillInvFull hp h0 h3 vs3 R lit.toNat cnt.toNat ncap2.toNat w0 w1 wstk_k
      (k2, ()) mF) ?_ ?_
  · intro _ _
    sym => fsteps_nogrp; ftactic =>
      have hk2_eq : (sz3 + cnt.setWidth 64).toNat = watchSize vs3.watch_vec lit.toNat + cnt.toNat :=
        by clear hctx hp3 hm8; bv_omega
      exact ⟨by omega, by omega, wstk_d, hlen_d, hlt_d, ha0_d, ha1_d,
        by unfold PushStkTail; exact by framecalc using hm8⟩
  · intro _ k2 mF ⟨hlo, hk2_le, wstk_f, hlen_f, hcp_f, ha0_f, ha1_f, hmF⟩ _
    clear hm8
    rw [Blocks.get_here]
    sym =>
      fsteps_nogrp
      · ftactic => dsimp only [id]; exact bv64_add1_lt_of_lt (by assumption)
      · ftactic =>
          dsimp only [id]; have hk2_lt : k2.toNat < ncap2.toNat := by assumption
          (try subst_vars); exact push_slow_fill_step_bv hp3.st
            (by rcases hc12 with h | h <;> omega) hfit3 hlo hk2_lt hlen_f hcp_f ha0_f ha1_f
            (p_dst := h3.wlen.toNat + (id k2).toNat) rfl (by framecalc)
      · ftactic =>
          unfold PushStkTail at hmF
          dsimp only [FullHdr.At] at hmF
          sym =>
            fsteps_nogrp
            ftactic =>
              clear hmF
              (try subst_vars); exact push_slow_caseD_fin_bv hctx.post hp3.eq hp3.st hlit hc12
                hctx.w0_ok hctx.w1_ok hsz3 hsz_cnt hfit3 hinv_fin hlen_f hcp_f ha0_f ha1_f
                (wu' := h3.wusable + sz3 + (ncap2 - (sz3 + BitVec.setWidth 64 cnt)))
                (by framecalc)

private theorem push_slow_caseD_wp {Γ : Env} {Q : Post [.bool]} {X : XPost}
    {hp : BitVec 64} {lit w0 w1 cnt : BitVec 32}
    {h0 h2 : FullHdr} {vs0 vs2 : ArrVals} {R : Mem 64 → Prop} {m4 : Mem 64}
    (hctx : SlowCtx Γ hp h0 vs0 R lit w0 w1 cnt Q)
    (hlit : lit.toNat < 2 * h0.cur_vars.toNat) (hc12 : cnt.toNat = 1 ∨ cnt.toNat = 2)
    (hp2 : PushSt h0 vs0 h2 vs2)
    (hlit_wv0 : 2 * lit.toNat < vs2.watch_vec.length)
    (hlit_wv1 : 2 * lit.toNat + 1 < vs2.watch_vec.length)
    (hm2 : PushFullMem hp h2 vs2.watch_vec vs2.watch_stk vs2.wsort R m4) :
    wp Γ Q X
      (pushSlowCaseDExpr hp h2.watch_vec h2.watch_stk h2.wcap
        (BitVec.setWidth 64 (vs2.watch_vec[2 * lit.toNat]'hlit_wv0))
        (BitVec.setWidth 64 (vs2.watch_vec[2 * lit.toNat + 1]'hlit_wv1))
        (BitVec.setWidth 64 cnt) lit w0 w1 cnt) m4 := by
  have ⟨hwc2_nat, _, _, hwv_len2, hst_len2, hwl_le2, hcv_le2, hcv2_nat⟩ := push_slow_post_ar hp2.st
  have hsh2_lit := wt_bv64_shl1_lit lit
  have hlit2 : lit.toNat < 2 * h2.cur_vars.toNat := by omega
  have hlay_b2 := hp2.st.2.2.2.2.1.bounds lit.toNat hlit2
  have hoff_d : (vs2.watch_vec[2 * lit.toNat]'hlit_wv0).toNat =
      watchOff vs2.watch_vec lit.toNat := watchOff_elem_toNat hlit_wv0
  have hsz_d : (vs2.watch_vec[2 * lit.toNat + 1]'hlit_wv1).toNat =
      watchSize vs2.watch_vec lit.toNat := watchSize_elem_toNat hlit_wv1
  unfold pushSlowCaseDExpr
  refine wp_join_group (ts := [i64]) (fun (nc0, _) m5 => m5 = m4 ∧
    nc0.toNat = (if watchSize vs2.watch_vec lit.toNat = 0 then 2 else
      2 * watchSize vs2.watch_vec lit.toNat) ∧ nc0.toNat < 2 ^ 33) ?_ ?_; rotate_left
  · intro _ _
    sym =>
      fsteps_nogrp
      · ftactic =>
          have hsz0 := bv32_toNat_zero_of_set64 (vs2.watch_vec[2 * lit.toNat + 1]'(by omega))
            (by assumption)
          exact ⟨rfl, by have : watchSize vs2.watch_vec lit.toNat = 0 := (by omega); simp [this],
            by decide⟩
      · ftactic =>
          have hsz_ne := bv32_toNat_ne_zero_of_set64
            (vs2.watch_vec[2 * lit.toNat + 1]'(by omega)) (by assumption)
          exact ⟨rfl, by
            have hne0 : watchSize vs2.watch_vec lit.toNat ≠ 0 := by omega
            rw [bv32_shl1_toNat, hsz_d]; simp [hne0], by rw [bv32_shl1_toNat]; omega⟩
  rintro _ ⟨nc0, ⟨⟩⟩ m5 ⟨rfl, hnc0, hnc0_lt⟩; rw [Blocks.get_here]
  sym => fsteps_nogrp; ftactic => {
  refine wp_join_group (ts := [i64]) (fun (nc1, _) m6 => m6 = m5 ∧
    watchSize vs2.watch_vec lit.toNat + cnt.toNat ≤ nc1.toNat ∧ nc1.toNat < 2 ^ 33)
    ?_ ?_; rotate_left
  · intro _ _
    sym =>
      fsteps_nogrp
      · ftactic =>
          have hsum : ((vs2.watch_vec[2 * lit.toNat + 1]'(by omega)).setWidth 64 +
              cnt.setWidth 64).toNat = watchSize vs2.watch_vec lit.toNat + cnt.toNat := by
            rw [bv32_set64_sum_toNat (by omega), hsz_d]
          exact ⟨rfl, by omega, by
            have := BitVec.isLt (vs2.watch_vec[2 * lit.toNat + 1]'(by omega))
            have : cnt.toNat ≤ 2 := (by rcases hc12 with h | h <;> omega); omega⟩
      · ftactic =>
          have hle : watchSize vs2.watch_vec lit.toNat + cnt.toNat ≤ nc0.toNat :=
            by clear hctx hp2 hm2; bv_omega
          exact ⟨rfl, hle, hnc0_lt⟩
  rintro _ ⟨nc1, ⟨⟩⟩ m6 ⟨rfl, hnc1, hnc1_lt⟩; rw [Blocks.get_here]
  sym => fsteps_nogrp; ftactic => {
  refine wp_join_group (ts := [i64, i64, i64])
    (CaseDFitInv hp h0 h2 vs0 R lit.toNat cnt) ?_ ?_; rotate_left
  · intro _ _
    sym =>
      fsteps_nogrp
      · ftactic => {
          refine wp_join_group (ts := [i64, i64])
            (CaseDOpt2Inv hp h0 h2 vs0 vs2 R lit.toNat) ?_ ?_; rotate_left
          · intro _ _
            sym =>
              fsteps_nogrp
              · ftactic =>
                  refine wp_call_of_spec _ _ ?_; dsimp only [vals, Arg.val]; apply hctx.defrag
                  refine push_slow_defrag_call hp2.eq hp2.st hm2
                    fun h3 vs3 m7 heq3 hst3 hwu3 hm7 => ?_
                  have ⟨ha3', hsz_eq3, hm7', hmv3_lt, hwv3_len, hcv3_le, hcv3_nat⟩ :=
                    push_slow_jopt_post hp2 hst3 hlit hm7
                  dsimp only [PushFullMemH] at hm7'; clear hm7
                  sym => fsteps_nogrp; ftactic => {
                  refine ⟨h3, vs3, ⟨heq3, hst3⟩, ha3', ?_, ?_, hsz_eq3, hwu3, hm7'⟩
                  · rw [wt_bv32_setWidth64, watchOff_elem_toNat (by omega)]
                  · rw [wt_bv32_setWidth64, watchSize_elem_toNat (by omega)] }
              · ftactic =>
                  exact ⟨h2, vs2, hp2, ⟨rfl, rfl, rfl⟩, by rw [wt_bv32_setWidth64, hoff_d],
                    by rw [wt_bv32_setWidth64, hsz_d], rfl,
                    bv64_zero_of_not_pos h2.wusable (by assumption), hm2⟩
          rintro _ ⟨off3, sz3, ⟨⟩⟩ m7 ⟨h3, vs3, hp3, ha3, hoff3, hsz3, hsz_eq3, hwu3, hm7⟩
          have hwc3_nat : h3.wcap.toNat = h0.wcap.toNat :=
            congrArg BitVec.toNat (cfgEq_wcap hp3.st.1)
          have hwl3_le := hp3.st.2.2.1.wlen_le; rw [Blocks.get_here]
          sym => fsteps_nogrp; ftactic => {
          refine wp_join_group (ts := [i64]) (fun (nc2, _) m8 => m8 = m7 ∧
            watchSize vs3.watch_vec lit.toNat + cnt.toNat ≤ nc2.toNat ∧ nc2.toNat < 2 ^ 33)
            ?_ ?_; rotate_left
          · intro _ _
            sym =>
              fsteps_nogrp
              · ftactic =>
                  have hsum_le : (sz3 + cnt.setWidth 64).toNat =
                      watchSize vs3.watch_vec lit.toNat + cnt.toNat :=
                    by clear hctx hp2 hp3 hm2 hm7; bv_omega
                  exact ⟨rfl, by omega,
                    by have : cnt.toNat ≤ 2 := (by rcases hc12 with h | h <;> omega); omega⟩
              · ftactic => exact ⟨rfl, by omega, hnc1_lt⟩
          rintro _ ⟨nc2, ⟨⟩⟩ m8 ⟨rfl, hnc2_sz, hnc2_lt⟩; rw [Blocks.get_here]
          sym =>
            fsteps_nogrp
            · ftactic =>
                exact push_slow_state_fail hctx.post hp3.eq hp3.st hwu3 (push_slow_rewr_mem ha3 hm7)
            · ftactic =>
                have hfit3 : h3.wlen.toNat + nc2.toNat ≤ h0.wcap.toNat :=
                  by clear hctx hp2 hp3 hm2 hm7; bv_omega
                exact ⟨h3, vs3, hp3, ha3, hoff3, hsz3, hnc2_sz, hfit3, hm7⟩ } }
      · ftactic =>
          have hfit2 : h2.wlen.toNat + nc1.toNat ≤ h0.wcap.toNat := by clear hctx hp2 hm2; bv_omega
          exact ⟨h2, vs2, hp2, ⟨rfl, rfl, rfl⟩, by rw [wt_bv32_setWidth64, hoff_d],
            by rw [wt_bv32_setWidth64, hsz_d], hnc1, hfit2, hm2⟩
  rintro _ ⟨off3, sz3, ncap2, ⟨⟩⟩ m7 ⟨h3, vs3, hp3, ha3, hoff3, hsz3, hsz_cnt, hfit3, hm7⟩
  have ⟨hwc3_nat, hwc3_lt, hmv3_lt, hwv3_len, hst3_len, hwl3_le, hcv3_le, hcv3_nat⟩ :=
    push_slow_post_ar hp3.st
  have hlit3 : lit.toNat < 2 * h3.cur_vars.toNat := by omega
  have hlay_b3 := hp3.st.2.2.2.2.1.bounds lit.toNat hlit3
  clear hoff_d hsz_d hnc0 hnc0_lt hnc1 hnc1_lt
  clear hm2 hp2 hcv2_nat hwc2_nat hwv_len2 hst_len2 hcv_le2 hwl_le2 hsh2_lit hlit2 hlay_b2
  rw [Blocks.get_here]
  sym => fsteps_nogrp; ftactic => {
  refine wp_while_state1 (id : BitVec 64 → BitVec 64)
    (fun k => watchSize vs3.watch_vec lit.toNat - k.toNat)
    (fun k mK => RelocInvFull hp h0 h3 vs3 R lit.toNat (k, ()) mK) ?_ ?_
  · intro _ _
    sym => fsteps_nogrp; ftactic =>
      refine ⟨Nat.zero_le _, vs3.watch_stk, by omega, wpush_reloc_init _ _ _ _ _,
        by rw [← ha3.1, ← ha3.2.1, ← ha3.2.2] at hm7
           unfold PushStkTail; exact by framecalc using hm7⟩
  · intro _ k mK ⟨hk_le, wstk_k, hlen_k, hinv_k, hmK⟩ _; clear hm7; rw [Blocks.get_here]
    sym =>
      fsteps_nogrp
      · ftactic =>
          dsimp only [id]; rw [← hsz3]
          have hlt : k.toNat < sz3.toNat := (by assumption); exact bv64_add1_lt_of_lt hlt
      · ftactic =>
          dsimp only [id]; have hlt_bv : k.toNat < sz3.toNat := (by assumption)
          have hk_lt : k.toNat < watchSize vs3.watch_vec lit.toNat := by omega
          (try subst_vars); exact push_slow_reloc_step_bv hp3.st hlit (ncap := ncap2)
            (p_dst := h3.wlen.toNat + (id k).toNat) (p_off := off3.toNat + (id k).toNat)
            (hoff_bd := by dsimp only [id]; omega) hfit3 (by omega) hk_lt hlen_k hinv_k rfl
            (by dsimp only [id]; omega) (by framecalc)
      · ftactic =>
          clear hmK
          unfold PushStkTail at *
          dsimp only [FullHdr.At] at *
          have hnlt : ¬ k.toNat < sz3.toNat := by assumption
          have hk_eq : k.toNat = watchSize vs3.watch_vec lit.toNat := by omega
          have hinv_fin := hk_eq ▸ hinv_k
          refine wp_join_group (ts := []) (CaseDWriteInv hp h0 h3 vs3 R lit.toNat w0 w1 cnt wstk_k)
            ?_ ?_; rotate_left
          · intro _ _
            sym =>
              fsteps_nogrp
              · ftactic =>
                  have hcnt2 : cnt.toNat = 2 := by clear hctx hp3; bv_omega
                  have hp0 : sz3.toNat + h3.wlen.toNat =
                      h3.wlen.toNat + watchSize vs3.watch_vec lit.toNat := by omega
                  have hp1 := congrArg (· + 1) hp0
                  (try subst_vars); exact push_slow_write2_witness hlen_k (by omega) hp0 hp1 hcnt2
                    (by framecalc)
              · ftactic =>
                  have hne2 : cnt.toNat ≠ 2 := by clear hctx hp3; bv_omega
                  have hp0 : sz3.toNat + h3.wlen.toNat =
                      h3.wlen.toNat + watchSize vs3.watch_vec lit.toNat := by omega
                  (try subst_vars); exact push_slow_write1_witness w1 hlen_k (by omega) hp0 hne2
                    (by framecalc)
          rintro _ ⟨⟩ m8 ⟨wstk_d, hlen_d, hlt_d, ha0_d, ha1_d, hm8⟩; rw [Blocks.get_here]
          sym => fsteps_nogrp; ftactic =>
            exact push_slow_caseD_fill_wp hctx hlit hc12 hp3 ha3 hsz3 hsz_cnt hfit3
              hinv_fin hlen_d hlt_d ha0_d ha1_d hm8 } } }

/-- FrameCalc WP soundness proof for `kissat_push_watch_slow`. -/
public theorem kissat_push_watch_slow_wp (Γ : Env)
    (hDefrag : Γ.Has "kissat_defrag_vectors_impl" defragVectorsImplSpec) :
    ∀ a m Q X, pushWatchSlowSpec a m Q X → Func.wp Γ kissat_push_watch_slow_body a m Q X := by
  rintro ⟨hp, lit, w0, w1, cnt, ⟨⟩⟩ m Q X ⟨h0, vs0, R, hb0, hl0, hlay0, hw0, hw1, hm0, hQ⟩
  have hctx : SlowCtx Γ hp h0 vs0 R lit w0 w1 cnt Q := ⟨hDefrag, hb0, hl0, hlay0, hw0, hw1, hQ⟩
  clear hDefrag hw0 hw1 hQ
  rw [arrSet_watchPushArrs_unfold] at hm0; dsimp only [FullHdr.At] at hm0
  simp only [sep_assoc] at hm0
  have ⟨hmv_lt32, hwc_lt32, hwv_len0, hst_len0, hso_len0, hcv_le, hwl_le, hsh_cv⟩ :=
    push_slow_init_ar hb0 hl0
  unfold Func.wp kissat_push_watch_slow_body
  sym =>
    fsteps_nogrp
    · ftactic =>
        exact push_slow_bounds_fail hctx.post hctx.bounds0 hctx.lens0 hctx.layout0
          (Or.inl (by omega)) (by assumption)
    · ftactic =>
        {
  have hlit : lit.toNat < 2 * h0.cur_vars.toNat := by omega
  refine wp_join_group (ts := []) (fun _ m' => m' = m ∧ (cnt.toNat = 1 ∨ cnt.toNat = 2)) ?_ ?_
  rotate_left
  · intro J0 hJ0
    sym =>
      fsteps_nogrp
      · ftactic =>
          exact push_slow_bounds_fail hctx.post hctx.bounds0 hctx.lens0 hctx.layout0
            (Or.inr (Or.inl ⟨by clear hctx hm0; bv_omega, by clear hctx hm0; bv_omega⟩))
            (by assumption)
      · ftactic => exact ⟨rfl, Or.inr (by clear hctx hm0; bv_omega)⟩
      · ftactic => exact ⟨rfl, Or.inl (by clear hctx hm0; bv_omega)⟩
  rintro _ ⟨⟩ m' ⟨rfl, hc12⟩
  sym =>
    fsteps_nogrp
    · ftactic =>
        refine wp_join_group (ts := [.bool]) (fun _ m1 => PushStateMem hp h0 vs0 R m1) ?_ ?_
        rotate_left
        · intro J1 hJ1
          sym =>
            fsteps_nogrp
            · ftactic =>
                exact push_slow_bounds_fail hctx.post hctx.bounds0 hctx.lens0 hctx.layout0
                  (Or.inr (Or.inr (Or.inr trivial))) ‹_›
            · ftactic =>
                have hw0_eq : h0.wlen.toNat = 0 := (by bv_omega)
                have hcap1 : 1 ≤ h0.wcap.toNat := (by bv_omega)
                have hinit := wpush_init_wlen0 hctx.bounds0 hctx.lens0 hctx.layout0 hw0_eq hcap1
                have hfa := fullHdr_setWlen_arrs h0 1#64
                refine ⟨h0.set_wlen 1#64, wpSet vs0 vs0.watch_vec (vs0.watch_stk.set 0 0#32)
                  vs0.wsort, pushWatchHdr_setWlen 1#64 (pushWatchHdr_self h0).symm, hinit, ?_⟩
                (try subst_vars); rw [hfa.1, hfa.2.1, hfa.2.2]
                simp only [wpSet_watch_vec, wpSet_watch_stk, wpSet_wsort]; exact ‹_›
            · ftactic =>
                exact ⟨h0, vs0, (pushWatchHdr_self h0).symm, ⟨rfl, rfl, hctx.bounds0, hctx.lens0,
                  hctx.layout0, watchPresAll_refl _ _ _,
                  by have : h0.wlen ≠ 0#64 := ‹_›; bv_omega⟩, ‹_›⟩
        rintro _ ⟨rf, ⟨⟩⟩ m1 ⟨h1, vs1, heq1, hst1, hm1⟩
        sym => fsteps_nogrp; ftactic => {
  refine wp_join_group (ts := [.bool]) (fun _ m2 => PushStateMem hp h0 vs0 R m2) ?_ ?_; rotate_left
  · intro J2 hJ2
    sym =>
      fsteps_nogrp
      · ftactic =>
          refine wp_join_group (ts := []) (fun _ m2 => PushStateMem hp h0 vs0 R m2) ?_ ?_
          rotate_left
          · intro J2a hJ2a
            sym => fsteps_nogrp <;> ftactic => exact ⟨h1, vs1, heq1, hst1, hm1⟩
          rintro _ ⟨⟩ m2 ⟨h2, vs2, heq2, hst2, hm2⟩
          sym =>
            fsteps_nogrp
            · ftactic =>
                refine wp_call_of_spec _ _ ?_; dsimp only [vals, Arg.val]; apply hctx.defrag
                exact push_slow_defrag_call heq2 hst2 hm2 fun h3 vs3 m3 heq3 hst3 _ hm3 =>
                  hJ2 (true, ()) m3 ⟨h3, vs3, heq3, hst3, hm3⟩
            · ftactic => exact ⟨h2, vs2, heq2, hst2, hm2⟩
  rintro _ ⟨rf2, ⟨⟩⟩ m2 ⟨h2, vs2, heq2, hst2, hm2⟩
  have hp2 : PushSt h0 vs0 h2 vs2 := ⟨heq2, hst2⟩
  have ⟨hwc2_nat, _, _, hwv_len2, hst_len2, hwl_le2, hcv_le2, hcv2_nat⟩ := push_slow_post_ar hst2
  have hsh2_lit := wt_bv64_shl1_lit lit
  have hlit2 : lit.toNat < 2 * h2.cur_vars.toNat := by omega
  have hlay_b2 := hst2.2.2.2.2.1.bounds lit.toNat hlit2
  have hpos_off2 := hst2.2.2.2.2.1.pos_off lit.toNat hlit2
  clear hwv_len0 hst_len0 hso_len0 hcv_le hwl_le hsh_cv hmv_lt32 hwc_lt32
  clear hb0 hl0 hlay0 hm0 h1 vs1 heq1 hst1 hm1 heq2 hst2
  rw [Blocks.get_here]
  sym => fsteps_nogrp; ftactic => {
  refine wp_join_group (ts := []) (fun _ m3 => m3 = m2 ∧ (watchOff vs2.watch_vec lit.toNat ≠ 0 ∨
    watchSize vs2.watch_vec lit.toNat ≠ 0)) ?_ ?_; rotate_left
  · intro JD hJD
    sym =>
      fsteps_nogrp
      · ftactic =>
          {
  have hsz0 : watchSize vs2.watch_vec lit.toNat = 0 := by
    have h2 := bv32_toNat_zero_of_set64 (vs2.watch_vec[2 * lit.toNat + 1]'(by omega))
      (by assumption)
    rwa [← watchSize_elem_toNat (by omega)]
  refine wp_join_group (ts := []) (CaseDOptDefragInv hp h0 h2 vs0 R lit.toNat cnt) ?_ ?_
  rotate_left
  · intro JA hJA
    sym =>
      fsteps_nogrp
      · ftactic =>
          refine wp_call_of_spec _ _ ?_; dsimp only [vals, Arg.val]; apply hctx.defrag
          refine push_slow_defrag_call hp2.eq hp2.st hm2 fun h3 vs3 m3 heq3 hst3 hwu3 hm3 => ?_
          have ⟨ha3', hsz_eq, hm3', _⟩ := push_slow_jopt_post hp2 hst3 hlit hm3
          exact hJA () m3 ⟨h3, vs3, ⟨heq3, hst3⟩, ha3', hsz_eq.trans hsz0, fun _ => hwu3, hm3'⟩
      · ftactic =>
          exact ⟨h2, vs2, hp2, ⟨rfl, rfl, rfl⟩, hsz0,
            fun _ => bv64_zero_of_not_pos h2.wusable (by assumption), hm2⟩
      · ftactic =>
          have hle : cnt.toNat ≤ h0.wcap.toNat - h2.wlen.toNat := by clear hctx hp2 hm2; bv_omega
          exact ⟨h2, vs2, hp2, ⟨rfl, rfl, rfl⟩, hsz0, fun hgt => absurd hgt (by omega), hm2⟩
  rintro _ ⟨⟩ m3 ⟨h3, vs3, hp3, ha3, hsz3, hwu_i, hm3⟩; clear hm2
  have ⟨hwc3_nat, hwc3_lt, hmv3_lt, hwv3_len, hst3_len, hwl3_le, hcv3_le, hcv3_nat⟩ :=
    push_slow_post_ar hp3.st
  sym =>
    fsteps_nogrp
    · ftactic =>
        exact push_slow_state_fail hctx.post hp3.eq hp3.st
          (hwu_i (by clear hctx hp2 hp3 hm3; bv_omega)) (push_slow_rewr_mem ha3 hm3)
    · ftactic =>
        have hfit3 : h3.wlen.toNat + cnt.toNat ≤ h0.wcap.toNat :=
          (by clear hctx hp2 hp3 hm3; bv_omega)
        have hwl3_lt : h3.wlen.toNat < vs3.watch_stk.length := (by omega)
        sym => fsteps_nogrp; ftactic => {
  refine wp_join_group (ts := []) (CaseAWriteInv hp h0 h2 h3 vs3 R w0 w1 cnt) ?_ ?_; rotate_left
  · intro JW1 hJW1
    sym =>
      fsteps_nogrp
      · ftactic =>
          have hcnt2 : cnt.toNat = 2 := (by clear hctx hp2 hp3 hm3; bv_omega)
          (try subst_vars); exact push_slow_write2_witness (by omega) (by omega) rfl rfl hcnt2
            (by dsimp only [FullHdr.At]; assumption)
      · ftactic =>
          have hne2 : cnt.toNat ≠ 2 := (by clear hctx hp2 hp3 hm3; bv_omega)
          (try subst_vars); exact push_slow_write1_witness w1 (by omega) (by omega) rfl hne2
            (by dsimp only [FullHdr.At]; assumption)
  rintro _ ⟨⟩ m4 ⟨wstk', hlen', hpre', ha0, ha1, hm4⟩
  sym => fsteps_nogrp; ftactic => {
  (try subst_vars); exact push_slow_caseA_fin_bv hctx.post hp3.eq hp3.st ha3 hlit hc12
    hctx.w0_ok hctx.w1_ok hsz3 hfit3 hlen' hpre' ha0 ha1 (by assumption) } } }
      · ftactic =>
          exact ⟨rfl, Or.inl (by
            have h2 := bv32_toNat_ne_zero_of_set64 (vs2.watch_vec[2 * lit.toNat]'(by omega))
              (by assumption)
            rwa [← watchOff_elem_toNat (by omega)])⟩
      · ftactic =>
          exact ⟨rfl, Or.inr (by
            have h2 := bv32_toNat_ne_zero_of_set64 (vs2.watch_vec[2 * lit.toNat + 1]'(by omega))
              (by assumption)
            rwa [← watchSize_elem_toNat (by omega)])⟩
  rintro _ ⟨⟩ m3 ⟨rfl, hnz2⟩
  have hoff1_2 : 1 ≤ watchOff vs2.watch_vec lit.toNat := by
    rcases hnz2 with h | h
    · omega
    · exact hpos_off2 (Nat.pos_of_ne_zero h)
  sym => fsteps_nogrp; ftactic => {
  refine wp_join_group (ts := []) (fun _ m4 => m4 = m3) ?_ ?_; rotate_left
  · intro JBc hJBc
    sym =>
      fsteps_nogrp
      · ftactic =>
          refine wp_join_group (ts := []) (fun _ m4 => m4 = m3) ?_ ?_; rotate_left
          · intro JB hJB
            sym =>
              fsteps_nogrp
              · ftactic =>
                  {
  have hend_bv : (vs2.watch_vec[2 * lit.toNat]'(by omega)).setWidth 64 +
      (vs2.watch_vec[2 * lit.toNat + 1]'(by omega)).setWidth 64 = h2.wlen := by assumption
  have hfit2 : h2.wlen.toNat + cnt.toNat ≤ h0.wcap.toNat := by clear hctx hp2 hm2; bv_omega
  have hwlen_lt := bv32_sum64_lt_stk hend_bv (by omega : h2.wlen.toNat < vs2.watch_stk.length)
  sym => fsteps_nogrp; ftactic => {
  refine wp_join_group (ts := []) (CaseBWriteInv hp h0 h2 vs2 R w0 w1 cnt) ?_ ?_; rotate_left
  · intro JBw hJBw
    sym =>
      fsteps_nogrp
      · ftactic =>
          have hcnt2 : cnt.toNat = 2 := (by clear hctx hp2 hm2; bv_omega)
          have hend_idx := bv32_sum64_eq_wlen hend_bv; have hadd1 := congrArg (· + 1) hend_idx
          (try subst_vars); exact push_slow_write2_witness (by omega) (by omega) hend_idx hadd1
            hcnt2 (by dsimp only [FullHdr.At]; assumption)
      · ftactic =>
          have hne2 : cnt.toNat ≠ 2 := (by clear hctx hp2 hm2; bv_omega)
          have hend_idx := bv32_sum64_eq_wlen hend_bv
          (try subst_vars); exact push_slow_write1_witness w1 (by omega) (by omega) hend_idx hne2
            (by dsimp only [FullHdr.At]; assumption)
  rintro _ ⟨⟩ m4 ⟨wstk', hlen', hpre', ha0, ha1, hm4⟩
  sym => fsteps_nogrp; ftactic => {
  (try subst_vars); exact push_slow_caseB_fin_bv hctx.post hp2.eq hp2.st hlit hc12 hctx.w0_ok
    hctx.w1_ok hoff1_2 hend_bv hfit2 hlen' hpre' ha0 ha1 (by assumption) } } }
              · ftactic => exact rfl
              · ftactic => exact rfl
          rintro _ ⟨⟩ m4 rfl
          {
  have hoff_c : (vs2.watch_vec[2 * lit.toNat]'(by omega)).toNat =
      watchOff vs2.watch_vec lit.toNat := watchOff_elem_toNat (by omega)
  have hsz_c : (vs2.watch_vec[2 * lit.toNat + 1]'(by omega)).toNat =
      watchSize vs2.watch_vec lit.toNat := watchSize_elem_toNat (by omega)
  rw [Blocks.get_here]
  sym =>
    fsteps_nogrp
    · ftactic =>
        have hend_le : watchOff vs2.watch_vec lit.toNat + watchSize vs2.watch_vec lit.toNat +
            cnt.toNat ≤ h2.wlen.toNat := by omega
        have hend_lt : (BitVec.setWidth 64 (vs2.watch_vec[2 * lit.toNat]'(by omega)) +
            BitVec.setWidth 64 (vs2.watch_vec[2 * lit.toNat + 1]'(by omega))).toNat <
            vs2.watch_stk.length := by rw [bv32_set64_sum_toNat (by omega)]; omega
        sym =>
          fsteps_nogrp
          · ftactic =>
              have hsent0 : vs2.watch_stk[watchOff vs2.watch_vec lit.toNat +
                  watchSize vs2.watch_vec lit.toNat]? = some 0xFFFFFFFF#32 :=
                getElem?_eq_some_of_nat_eq ((vs2.watch_vec[2 * lit.toNat + 1]'(by omega)).toNat +
                  (vs2.watch_vec[2 * lit.toNat]'(by omega)).toNat) (by assumption) (by omega)
              refine wp_join_group (ts := []) (fun _ m5 => m5 = m4 ∧ ∀ k < cnt.toNat,
                vs2.watch_stk[watchOff vs2.watch_vec lit.toNat + watchSize vs2.watch_vec lit.toNat
                  + k]? = some 0xFFFFFFFF#32) ?_ ?_; rotate_left
              · intro JC_ok hJC_ok
                sym =>
                  fsteps_nogrp
                  · ftactic =>
                      have hcnt1 : cnt.toNat = 1 := (by clear hctx hp2 hm2; bv_omega)
                      exact ⟨rfl, fun k hk => by obtain rfl : k = 0 := (by omega); exact hsent0⟩
                  · ftactic =>
                      have hcnt2 : cnt.toNat = 2 := by
                        rcases hc12 with h | h
                        · exact absurd (BitVec.eq_of_toNat_eq h) (by assumption)
                        · exact h
                      exact ⟨rfl, push_slow_sent2 hcnt2 hsent0
                        (getElem?_eq_some_of_nat_eq _ (by assumption) (by omega))⟩
                  · ftactic => exact rfl
              rintro _ ⟨⟩ m5 ⟨rfl, hsent⟩
              sym => fsteps_nogrp; ftactic => {
  refine wp_join_group (ts := []) (CaseCWriteInv hp h0 h2 vs2 R lit.toNat w0 w1 cnt)
    ?_ ?_; rotate_left
  · intro JCw hJCw
    sym =>
      fsteps_nogrp
      · ftactic =>
          have hcnt2 : cnt.toNat = 2 := (by clear hctx hp2 hm2; bv_omega)
          have ⟨hi0, hi1⟩ := push_slow_caseC_sums (by omega) (by omega) hoff_c hsz_c
          (try subst_vars); exact push_slow_caseC_write2_witness (by omega) (by omega) hi0 hi1 hcnt2
            (by assumption)
      · ftactic =>
          have hc1 : cnt.toNat = 1 := (by clear hctx hp2 hm2; bv_omega)
          have hi0 := (push_slow_caseC_sums (by omega) (by omega) hoff_c hsz_c).1
          (try subst_vars); exact push_slow_caseC_write1_witness w1 (by omega) (by omega) hi0 hc1
            (by assumption)
  rintro _ ⟨⟩ m6 ⟨wstk', hlen', hout, ha0, ha1, hm6⟩; rw [Blocks.get_here]
  sym => fsteps_nogrp; ftactic => {
  refine wp_join_group (ts := []) (CaseCWuInv hp h2 vs2 wstk' R lit.toNat cnt (by omega))
    ?_ ?_; rotate_left
  · intro JWu hJWu
    sym =>
      fsteps_nogrp
      · ftactic => (try subst_vars); exact ⟨h2.wusable - cnt.setWidth 64, by assumption⟩
      · ftactic =>
          (try subst_vars); refine ⟨h2.wusable, ?_⟩
          rw [show h2.set_wusable h2.wusable = h2 by cases h2; rfl]; assumption
  rintro _ ⟨⟩ m7 ⟨wu', hm7⟩
  sym => fsteps_nogrp; ftactic => {
  exact push_slow_caseC_fin_bv hctx.post hp2.eq hp2.st rfl hlit hc12 hctx.w0_ok hctx.w1_ok
    hoff1_2 hend_le hsent hlen' hout ha0 ha1 hm7 } } }
    · ftactic => exact rfl
    · ftactic => exact rfl
  }
      · ftactic => exact rfl
  rintro _ ⟨⟩ m4 rfl
  rw [Blocks.get_here]
  sym => fsteps_nogrp; ftactic =>
    exact push_slow_caseD_wp hctx hlit hc12 hp2 (by omega) (by omega) hm2 } } } }
end LeanQbe.T.Examples.Kissat.Proofs.Watch
