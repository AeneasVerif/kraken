/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Watch.kissat_remove_binary_watch
public import LeanQbe.T.Examples.Kissat.Src.Watch
public import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Examples.Kissat.Proofs.Watch.Basic
import LeanQbe.T.Examples.Kissat.Proofs.Watch.BinUnwatchHelpers
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.ControlComb
import LeanQbe.T.Examples.Kissat.Proofs.Lib.KissatBvKit

/-!
# Soundness Proof for `kissat_remove_binary_watch` (`Proofs.Watch.kissat_remove_binary_watch`)
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.canonAddr true
set_option framecalc.normIdx true

namespace LeanQbe.T.Examples.Kissat.Proofs.Watch

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.FC
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Dense
open LeanQbe.T.Examples.Kissat.Spec.Watch
open LeanQbe.T.Examples.Kissat.Src.Watch

private theorem removeBinaryWatch_noop {h : FullHdr} {lit : BitVec 32} {vs : ArrVals}
    {hp : BitVec 64} {R : Mem 64 → Prop} {m : Mem 64} {Q : Post []}
    (hlen : ArrLensOk h watchBaseArrs vs)
    (hm : (Eq (h.toBytes.At hp) ⋆
      (array (t := i32) h.watch_vec vs.watch_vec ⋆
        array (t := i32) h.watch_stk vs.watch_stk) ⋆ R) m)
    (hQ : ∀ (wvec' wstk' : List (BitVec 32)) (wu' : BitVec 64) (m' : Mem 64),
      have h' := h.set_wusable wu'
      have vs' := (vs.set .watch_vec wvec').set .watch_stk wstk'
      ArrLensOk h' watchBaseArrs vs' →
      (lit.toNat < 2 * h.cur_vars.toNat →
        watchOff wvec' lit.toNat = watchOff vs.watch_vec lit.toNat ∧
        watchSize wvec' lit.toNat ≤ watchSize vs.watch_vec lit.toNat) →
      (∀ l, l < 2 * h.cur_vars.toNat → l ≠ lit.toNat →
        watchOff wvec' l = watchOff vs.watch_vec l ∧
        watchSize wvec' l = watchSize vs.watch_vec l) →
      (∀ idx, idx < h.wcap.toNat →
        (lit.toNat < 2 * h.cur_vars.toNat →
          idx < watchOff vs.watch_vec lit.toNat ∨
          watchOff vs.watch_vec lit.toNat + watchSize vs.watch_vec lit.toNat ≤ idx) →
        wstk'[idx]? = vs.watch_stk[idx]?) →
      (∀ F_cur alen ar,
        WatchSliceOk F_cur h.cur_vars.toNat alen ar vs.watch_stk lit.toNat
          (watchOff vs.watch_vec lit.toNat) (watchSize vs.watch_vec lit.toNat) →
        WatchSliceOk F_cur h'.cur_vars.toNat alen ar wstk' lit.toNat
          (watchOff wvec' lit.toNat) (watchSize wvec' lit.toNat)) →
      (∀ F_cur alen ar,
        DenseWatchSliceOk F_cur h.cur_vars.toNat alen ar vs.watch_stk lit.toNat
          (watchOff vs.watch_vec lit.toNat) (watchSize vs.watch_vec lit.toNat) →
        DenseWatchSliceOk F_cur h'.cur_vars.toNat alen ar wstk' lit.toNat
          (watchOff wvec' lit.toNat) (watchSize wvec' lit.toNat)) →
      (WatchStackLayout h.cur_vars.toNat h.wlen.toNat vs.watch_vec vs.watch_stk →
        WatchStackLayout h'.cur_vars.toNat h'.wlen.toNat wvec' wstk') →
      (∀ F_cur alen ar,
        ModeWatchesInv F_cur h.cur_vars.toNat alen h.wlen.toNat h.dense_mode ar
          vs.watch_vec vs.watch_stk →
        ModeWatchesInv F_cur h'.cur_vars.toNat alen h'.wlen.toNat h'.dense_mode ar
          wvec' wstk') →
      (∀ F_cur alen ar,
        WatchSliceOk F_cur h.cur_vars.toNat alen ar vs.watch_stk lit.toNat
          (watchOff vs.watch_vec lit.toNat) (watchSize vs.watch_vec lit.toNat) →
        (Spec.Arena.arenaWatchLargePairs wstk' (watchOff wvec' lit.toNat)
          (watchSize wvec' lit.toNat)).Sublist
          (Spec.Arena.arenaWatchLargePairs vs.watch_stk (watchOff vs.watch_vec lit.toNat)
            (watchSize vs.watch_vec lit.toNat))) →
      (Eq (h'.toBytes.At hp) ⋆ ArrSet h' watchBaseArrs vs' ⋆ R) m' →
      Q PUnit.unit m') :
    Q PUnit.unit m := by
  refine hQ vs.watch_vec vs.watch_stk h.wusable m ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · exact wt_arrLensOk_congr_hdr (by rfl)
      (wt_arrLensOk_set (wt_arrLensOk_set hlen
        (wt_arrLensOk_get hlen (a := .watch_vec) (by decide)))
        (wt_arrLensOk_get hlen (a := .watch_stk) (by decide)))
  · intro _; exact ⟨rfl, Nat.le_refl _⟩
  · intro _ _ _; exact ⟨rfl, rfl⟩
  · intro _ _ _; rfl
  · intro _ _ _ hs; exact hs
  · intro _ _ _ hs; exact hs
  · intro hlay; exact hlay
  · intro _ _ _ hmw; exact hmw
  · intro _ _ _ _; exact .refl _
  · have hself : h.set_wusable h.wusable = h := by cases h; rfl
    rw [hself, wt_arrSet_watchBaseArrs]
    have h1 : ((vs.set .watch_vec vs.watch_vec).set .watch_stk vs.watch_stk).watch_vec =
        vs.watch_vec := rfl
    have h2 : ((vs.set .watch_vec vs.watch_vec).set .watch_stk vs.watch_stk).watch_stk =
        vs.watch_stk := rfl
    rw [h1, h2]
    exact hm

private theorem removeBinaryWatch_finish {h : FullHdr} {lit : BitVec 32} {vs : ArrVals}
    {hp : BitVec 64} {R : Mem 64 → Prop} {m' : Mem 64} {Q : Post []}
    {wvec' wstk' : List (BitVec 32)} {wu' : BitVec 64}
    {q0 : Nat} {w0 : BitVec 32}
    (hlen : ArrLensOk h watchBaseArrs vs) (hb : WatchHdrBounds h)
    (hlit : lit.toNat < 2 * h.cur_vars.toNat)
    (h2l1 : 2 * lit.toNat + 1 < vs.watch_vec.length)
    (hbd_lit : watchOff vs.watch_vec lit.toNat + watchSize vs.watch_vec lit.toNat ≤ h.wlen.toNat)
    (hsz_pos : 0 < watchSize vs.watch_vec lit.toNat)
    (hq0_ge : watchOff vs.watch_vec lit.toNat ≤ q0)
    (hq0_lt : q0 < watchOff vs.watch_vec lit.toNat + watchSize vs.watch_vec lit.toNat)
    (hw0 : vs.watch_stk[q0]? = some w0)
    (hw0_bin : (w0 &&& 0x80000000#32) ≠ 0#32)
    (hwvec' : wvec' = vs.watch_vec.set (2 * lit.toNat + 1)
      (BitVec.ofNat 32 (watchSize vs.watch_vec lit.toNat - 1)))
    (hwstk_len : wstk'.length = h.wcap.toNat)
    (hpre : ∀ i, watchOff vs.watch_vec lit.toNat ≤ i → i < q0 → wstk'[i]? = vs.watch_stk[i]?)
    (hsh : ∀ i, q0 ≤ i →
      i < watchOff vs.watch_vec lit.toNat + watchSize vs.watch_vec lit.toNat - 1 →
      wstk'[i]? = vs.watch_stk[i + 1]?)
    (hout : ∀ idx,
      (idx < watchOff vs.watch_vec lit.toNat ∨
        watchOff vs.watch_vec lit.toNat + watchSize vs.watch_vec lit.toNat ≤ idx) →
      wstk'[idx]? = vs.watch_stk[idx]?)
    (hm' : (Eq ((h.set_wusable wu').toBytes.At hp) ⋆
      (array (t := i32) h.watch_vec wvec' ⋆ array (t := i32) h.watch_stk wstk') ⋆ R) m')
    (hQ : ∀ (wvec' wstk' : List (BitVec 32)) (wu' : BitVec 64) (m' : Mem 64),
      have h' := h.set_wusable wu'
      have vs' := (vs.set .watch_vec wvec').set .watch_stk wstk'
      ArrLensOk h' watchBaseArrs vs' →
      (lit.toNat < 2 * h.cur_vars.toNat →
        watchOff wvec' lit.toNat = watchOff vs.watch_vec lit.toNat ∧
        watchSize wvec' lit.toNat ≤ watchSize vs.watch_vec lit.toNat) →
      (∀ l, l < 2 * h.cur_vars.toNat → l ≠ lit.toNat →
        watchOff wvec' l = watchOff vs.watch_vec l ∧
        watchSize wvec' l = watchSize vs.watch_vec l) →
      (∀ idx, idx < h.wcap.toNat →
        (lit.toNat < 2 * h.cur_vars.toNat →
          idx < watchOff vs.watch_vec lit.toNat ∨
          watchOff vs.watch_vec lit.toNat + watchSize vs.watch_vec lit.toNat ≤ idx) →
        wstk'[idx]? = vs.watch_stk[idx]?) →
      (∀ F_cur alen ar,
        WatchSliceOk F_cur h.cur_vars.toNat alen ar vs.watch_stk lit.toNat
          (watchOff vs.watch_vec lit.toNat) (watchSize vs.watch_vec lit.toNat) →
        WatchSliceOk F_cur h'.cur_vars.toNat alen ar wstk' lit.toNat
          (watchOff wvec' lit.toNat) (watchSize wvec' lit.toNat)) →
      (∀ F_cur alen ar,
        DenseWatchSliceOk F_cur h.cur_vars.toNat alen ar vs.watch_stk lit.toNat
          (watchOff vs.watch_vec lit.toNat) (watchSize vs.watch_vec lit.toNat) →
        DenseWatchSliceOk F_cur h'.cur_vars.toNat alen ar wstk' lit.toNat
          (watchOff wvec' lit.toNat) (watchSize wvec' lit.toNat)) →
      (WatchStackLayout h.cur_vars.toNat h.wlen.toNat vs.watch_vec vs.watch_stk →
        WatchStackLayout h'.cur_vars.toNat h'.wlen.toNat wvec' wstk') →
      (∀ F_cur alen ar,
        ModeWatchesInv F_cur h.cur_vars.toNat alen h.wlen.toNat h.dense_mode ar
          vs.watch_vec vs.watch_stk →
        ModeWatchesInv F_cur h'.cur_vars.toNat alen h'.wlen.toNat h'.dense_mode ar
          wvec' wstk') →
      (∀ F_cur alen ar,
        WatchSliceOk F_cur h.cur_vars.toNat alen ar vs.watch_stk lit.toNat
          (watchOff vs.watch_vec lit.toNat) (watchSize vs.watch_vec lit.toNat) →
        (Spec.Arena.arenaWatchLargePairs wstk' (watchOff wvec' lit.toNat)
          (watchSize wvec' lit.toNat)).Sublist
          (Spec.Arena.arenaWatchLargePairs vs.watch_stk (watchOff vs.watch_vec lit.toNat)
            (watchSize vs.watch_vec lit.toNat))) →
      (Eq (h'.toBytes.At hp) ⋆ ArrSet h' watchBaseArrs vs' ⋆ R) m' →
      Q PUnit.unit m') :
    Q PUnit.unit m' := by
  have hwv_len : vs.watch_vec.length = 4 * h.max_vars.toNat :=
    wt_arrLensOk_get hlen (a := .watch_vec) (by decide)
  have hwv_len0 : vs.watch_vec.length = expectedArrLen h .watch_vec :=
    wt_arrLensOk_get hlen (a := .watch_vec) (by decide)
  have hcv := hb.cur_vars_le
  have hmv := hb.max_vars_lt
  unfold dimacsBound at hmv
  have hsz_eq' : watchSize vs.watch_vec lit.toNat =
      (vs.watch_vec[2 * lit.toNat + 1]'h2l1).toNat := by
    unfold watchSize; rw [List.getElem?_eq_getElem h2l1, Option.getD_some]
  have hoff_self : watchOff wvec' lit.toNat = watchOff vs.watch_vec lit.toNat := by
    rw [hwvec']; exact watchOff_set_size_self _
  have hsz_self : watchSize wvec' lit.toNat = watchSize vs.watch_vec lit.toNat - 1 := by
    rw [hwvec', watchSize_set_size_self h2l1]
    exact wt_bv32_ofNat (by have := (vs.watch_vec[2 * lit.toNat + 1]'h2l1).isLt; omega)
  have hwvec_len' : wvec'.length = expectedArrLen h .watch_vec := by
    rw [hwvec']; simpa only [List.length_set] using hwv_len0
  have hwstk_len' : wstk'.length = expectedArrLen h .watch_stk := hwstk_len
  have hlay_fn : WatchStackLayout h.cur_vars.toNat h.wlen.toNat vs.watch_vec vs.watch_stk →
      WatchStackLayout h.cur_vars.toNat h.wlen.toNat wvec' wstk' := by
    intro hlay
    rw [hwvec']
    refine watchStackLayout_shrink_slice hlay hlit h2l1 (by omega)
      (by have := (vs.watch_vec[2 * lit.toNat + 1]'h2l1).isLt; omega) hout ?_
    intro idx hidx
    by_cases hiq : watchOff vs.watch_vec lit.toNat + idx < q0
    · rw [hpre _ (by omega) hiq]
      exact hlay.no_sentinel lit.toNat hlit idx (by omega)
    · rw [hsh _ (by omega) (by omega)]
      exact hlay.no_sentinel lit.toNat hlit (idx + 1) (by omega)
  refine hQ wvec' wstk' wu' m' ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · exact wt_arrLensOk_congr_hdr (by rfl)
      (wt_arrLensOk_set (wt_arrLensOk_set hlen hwvec_len') hwstk_len')
  · intro _; exact ⟨hoff_self, by rw [hsz_self]; omega⟩
  · intro l hl hne; rw [hwvec']
    exact ⟨watchOff_set_size_other hne _, watchSize_set_size_other hne _⟩
  · intro idx hidx hid; exact hout idx (hid hlit)
  · intro F_cur alen ar hs
    rw [hoff_self, hsz_self]
    exact watchSliceOk_erase1 hq0_ge hq0_lt hw0 hw0_bin hpre hsh hs
  · intro F_cur alen ar hds
    rw [hoff_self, hsz_self]
    exact denseWatchSliceOk_erase1 hq0_ge hq0_lt hw0 hw0_bin hpre hsh hds
  · exact hlay_fn
  · intro F_cur alen ar hmw
    rw [hwvec']
    exact wt_modeWatchesInv_erase_slice hlit h2l1 hbd_lit (by omega) hout
      (fun hlay => by rw [← hwvec']; exact hlay_fn hlay)
      (fun _ _ _ hs => watchSliceOk_erase1 hq0_ge hq0_lt hw0 hw0_bin hpre hsh hs)
      (fun _ _ _ hds => denseWatchSliceOk_erase1 hq0_ge hq0_lt hw0 hw0_bin hpre hsh hds)
      hmw
  · intro F_cur alen ar hs
    rw [hoff_self, hsz_self, arenaWatchLargePairs_erase1 hq0_ge hq0_lt hw0 hw0_bin hpre hsh hs]
    exact .refl _
  · rw [wt_arrSet_watchBaseArrs]
    have h1 : (h.set_wusable wu').watch_vec = h.watch_vec := rfl
    have h2 : (h.set_wusable wu').watch_stk = h.watch_stk := rfl
    have h3 : ((vs.set .watch_vec wvec').set .watch_stk wstk').watch_vec = wvec' := rfl
    have h4 : ((vs.set .watch_vec wvec').set .watch_stk wstk').watch_stk = wstk' := rfl
    rw [h1, h2, h3, h4]
    exact hm'

private def RemInv (off sz wcap : Nat) (wstk0 : List (BitVec 32))
    (p q : Nat) (rem : Bool) (wstkL : List (BitVec 32)) : Prop :=
  wstkL.length = wcap ∧
  off ≤ p ∧ p ≤ off + sz ∧
  (∀ idx, idx < off ∨ off + sz ≤ idx → wstkL[idx]? = wstk0[idx]?) ∧
  (∀ idx, p ≤ idx → idx < off + sz → wstkL[idx]? = wstk0[idx]?) ∧
  (if rem = false then
    q = p ∧ ∀ idx, off ≤ idx → idx < p → wstkL[idx]? = wstk0[idx]?
  else
    ∃ q0, off ≤ q0 ∧ q0 < p ∧ q + 1 = p ∧
      ((wstk0[q0]?.getD 0#32) &&& 0x80000000#32) ≠ 0#32 ∧
      (∀ idx, off ≤ idx → idx < q0 → wstkL[idx]? = wstk0[idx]?) ∧
      (∀ idx, q0 ≤ idx → idx < q → wstkL[idx]? = wstk0[idx + 1]?))

private theorem remInv_q_le_p {off sz wcap p q : Nat} {rem : Bool}
    {wstk0 wstkL : List (BitVec 32)} (h : RemInv off sz wcap wstk0 p q rem wstkL) :
    off ≤ q ∧ q ≤ p := by
  rcases h with ⟨_, hp_ge, _, _, _, hcase⟩
  cases rem
  · simp only [↓reduceIte] at hcase; omega
  · simp only [Bool.true_eq_false, ↓reduceIte] at hcase
    obtain ⟨q0, h1, h2, h3, _⟩ := hcase; omega

private theorem remInv_copy_word {off sz wcap p q : Nat} {rem : Bool}
    {wstk0 wstkL : List (BitVec 32)} (hbd : off + sz ≤ wcap) (hp_lt : p < off + sz)
    (h : RemInv off sz wcap wstk0 p q rem wstkL) :
    RemInv off sz wcap wstk0 (p + 1) (q + 1) rem
      (wstkL.set q (wstkL[p]'(by have := h.1; omega))) := by
  have ⟨hq_ge, hq_le⟩ := remInv_q_le_p h
  rcases h with ⟨hlen, hp_ge, hp_le, hout, htail, hcase⟩
  have hp_w : p < wstkL.length := by omega
  have hq_w : q < wstkL.length := by omega
  have hval : wstk0[p]? = some (wstkL[p]'hp_w) := by
    rw [← htail p (Nat.le_refl _) hp_lt, List.getElem?_eq_getElem hp_w]
  refine ⟨by simp [hlen], by omega, by omega,
    fun idx hi => by rw [List.getElem?_set_ne (by omega)]; exact hout idx hi,
    fun idx h1 h2 => by rw [List.getElem?_set_ne (by omega)]; exact htail idx (by omega) h2, ?_⟩
  cases rem
  · simp only [↓reduceIte] at hcase ⊢
    rcases hcase with ⟨hqp, hpre⟩
    refine ⟨by omega, fun idx h1 h2 => ?_⟩
    by_cases hi : idx = q
    · subst hi
      have hval' : wstk0[idx]? = some (wstkL[p]'hp_w) := hqp ▸ hval
      rw [List.getElem?_set_self hq_w, hval']
    · rw [List.getElem?_set_ne (Ne.symm hi)]; exact hpre idx h1 (by omega)
  · simp only [Bool.true_eq_false, ↓reduceIte] at hcase ⊢
    obtain ⟨q0, hq0_ge, hq0_lt, hqp, hbin, hpre, hsh⟩ := hcase
    refine ⟨q0, hq0_ge, by omega, by omega, hbin,
      fun idx h1 h2 => by rw [List.getElem?_set_ne (by omega)]; exact hpre idx h1 h2,
      fun idx h1 h2 => ?_⟩
    by_cases hi : idx = q
    · subst hi
      have hval' : wstk0[idx + 1]? = some (wstkL[p]'hp_w) := hqp.symm ▸ hval
      rw [List.getElem?_set_self hq_w, hval']
    · rw [List.getElem?_set_ne (Ne.symm hi)]; exact hsh idx h1 (by omega)

private theorem remInv_mark_removed {off sz wcap p q : Nat}
    {wstk0 wstkL : List (BitVec 32)} (hbd : off + sz ≤ wcap) (hp_lt : p < off + sz)
    (h : RemInv off sz wcap wstk0 p q false wstkL)
    (hbin : ((wstkL[p]'(by have := h.1; omega)) &&& 0x80000000#32) ≠ 0#32) :
    RemInv off sz wcap wstk0 (p + 1) q true
      (wstkL.set q (wstkL[p]'(by have := h.1; omega))) := by
  rcases h with ⟨hlen, hp_ge, hp_le, hout, htail, hcase⟩
  simp only [↓reduceIte] at hcase
  rcases hcase with ⟨hqp, hpre⟩
  have hp_w : p < wstkL.length := by omega
  have hval : wstk0[p]? = some (wstkL[p]'hp_w) := by
    rw [← htail p (Nat.le_refl _) hp_lt, List.getElem?_eq_getElem hp_w]
  refine ⟨by simp [hlen], by omega, by omega,
    fun idx hi => by rw [List.getElem?_set_ne (by omega)]; exact hout idx hi,
    fun idx h1 h2 => by rw [List.getElem?_set_ne (by omega)]; exact htail idx (by omega) h2, ?_⟩
  simp only [Bool.true_eq_false, ↓reduceIte]
  refine ⟨p, hp_ge, by omega, by omega, by rw [hval, Option.getD_some]; exact hbin,
    fun idx h1 h2 => by rw [List.getElem?_set_ne (by omega)]; exact hpre idx h1 h2,
    fun idx h1 h2 => by omega⟩

/-- WP soundness proof for `kissat_remove_binary_watch` against
`Spec.Watch.removeBinaryWatchSpec`. -/
public theorem kissat_remove_binary_watch_wp (Γ : Env) :
    ∀ a m Q X, removeBinaryWatchSpec a m Q X →
      Func.wp Γ kissat_remove_binary_watch_body a m Q X := by
  rintro ⟨hp, lit, other, ⟨⟩⟩ m Q X ⟨h, vs, R, hb, hlen, hbd, hm, hQ⟩
  rw [wt_arrSet_watchBaseArrs] at hm
  have hmv := hb.max_vars_lt
  have hwc := hb.wcap_lt
  unfold dimacsBound at hmv hwc
  have hcv := hb.cur_vars_le
  have hwl := hb.wlen_le
  have hwv_len : vs.watch_vec.length = 4 * h.max_vars.toNat :=
    wt_arrLensOk_get hlen (a := .watch_vec) (by decide)
  have hws_len : vs.watch_stk.length = h.wcap.toNat :=
    wt_arrLensOk_get hlen (a := .watch_stk) (by decide)
  unfold Func.wp kissat_remove_binary_watch_body
  sym =>
    fsteps_nogrp
    · ftactic => exact removeBinaryWatch_noop hlen hm hQ
    · ftactic => exact removeBinaryWatch_noop hlen hm hQ
    · ftactic =>
        have hlit_lt : lit.toNat < 2 * h.cur_vars.toNat := by assumption
        have h2l : 2 * lit.toNat < vs.watch_vec.length := by omega
        have h2l1 : 2 * lit.toNat + 1 < vs.watch_vec.length := by omega
        let off := watchOff vs.watch_vec lit.toNat
        let sz := watchSize vs.watch_vec lit.toNat
        have hoff_eq : (vs.watch_vec[2 * lit.toNat]'h2l).toNat = off := by
          unfold off watchOff; rw [List.getElem?_eq_getElem h2l, Option.getD_some]
        have hsz_eq : (vs.watch_vec[2 * lit.toNat + 1]'h2l1).toNat = sz := by
          unfold sz watchSize; rw [List.getElem?_eq_getElem h2l1, Option.getD_some]
        have hsz_pos : 0 < sz := by
          have hc : ¬(BitVec.setWidth 64 (vs.watch_vec[2 * lit.toNat + 1]'h2l1) = 0#64) := by
            assumption
          apply Classical.byContradiction
          intro h0
          apply hc; apply BitVec.eq_of_toNat_eq
          rw [wt_bv32_setWidth64, hsz_eq]; simp [show sz = 0 by omega]
        have hbd_lit : off + sz ≤ h.wlen.toNat := hbd hlit_lt
        have hbd_cap : off + sz ≤ h.wcap.toNat := by omega
        refine wp_while_state (ts := [i64, i64, .bool])
          (α := Nat × Nat × Bool × List (BitVec 32))
          (fun st => (BitVec.ofNat 64 st.1, BitVec.ofNat 64 st.2.1, st.2.2.1, ()))
          (fun st => off + sz - st.1)
          (fun (p, q, rem, wstkL) mL =>
            RemInv off sz h.wcap.toNat vs.watch_stk p q rem wstkL ∧
            (Eq (h.toBytes.At hp) ⋆
              (array (t := i32) h.watch_vec vs.watch_vec ⋆
                array (t := i32) h.watch_stk wstkL) ⋆ R) mL) ?_ ?_
        · intro L hL
          sym =>
            fsteps_nogrp
            ftactic =>
              have hoff_bv : BitVec.setWidth 64 (vs.watch_vec[2 * lit.toNat]'h2l) =
                  BitVec.ofNat 64 off := by
                apply BitVec.eq_of_toNat_eq
                rw [wt_bv32_setWidth64, wt_bv64_ofNat (by omega), hoff_eq]
              rw [hoff_bv]
              exact hL (off, off, false, vs.watch_stk) m
                ⟨⟨hws_len, Nat.le_refl _, by omega, fun _ _ => rfl, fun _ _ _ => rfl,
                  by simp⟩, hm⟩
        · rintro L ⟨p, q, rem, wstkL⟩ mL ⟨hinv, hmL⟩ ih
          rw [Blocks.get_here]; dsimp only
          have ⟨hq_ge, hq_le⟩ := remInv_q_le_p hinv
          have hL_len : wstkL.length = h.wcap.toNat := hinv.1
          have hp_ge : off ≤ p := hinv.2.1
          have hp_le : p ≤ off + sz := hinv.2.2.1
          sym =>
            fsteps_nogrp
            · ftactic =>
                rename_i m1 pk1 hpk1 _l1 hm1
                have hc_p : p < (vs.watch_vec[2 * lit.toNat]'h2l).toNat +
                    (vs.watch_vec[2 * lit.toNat + 1]'h2l1).toNat := by assumption
                rw [hoff_eq, hsz_eq] at hc_p
                have hp_lt : p < off + sz := hc_p
                have hp_w : p < wstkL.length := by omega
                have hq_w : q < wstkL.length := by omega
                let wstk1 := wstkL.set q (wstkL[p]'hp_w)
                have hpk1_eq : pk1 = wstk1 := hpk1
                have hm1' : (Eq (h.toBytes.At hp) ⋆
                    (array (t := i32) h.watch_vec vs.watch_vec ⋆
                      array (t := i32) h.watch_stk wstk1) ⋆ R) m1 := by
                  rw [← hpk1_eq]; simpa only [sep_assoc] using hm1
                have hinv1 := remInv_copy_word hbd_cap hp_lt hinv
                have hp1_bv : BitVec.ofNat 64 p + 1 = BitVec.ofNat 64 (p + 1) :=
                  (BitVec.ofNat_add _ _).symm
                have hq1_bv : BitVec.ofNat 64 q + 1 = BitVec.ofNat 64 (q + 1) :=
                  (BitVec.ofNat_add _ _).symm
                refine wp_join_state (ts := [i64, i64, .bool])
                  (α := Nat × Nat × Bool × List (BitVec 32))
                  (fun st => (BitVec.ofNat 64 st.1, BitVec.ofNat 64 st.2.1, st.2.2.1, ()))
                  (fun (p', q', rem', wstk') m' =>
                    p < p' ∧ RemInv off sz h.wcap.toNat vs.watch_stk p' q' rem' wstk' ∧
                    (Eq (h.toBytes.At hp) ⋆
                      (array (t := i32) h.watch_vec vs.watch_vec ⋆
                        array (t := i32) h.watch_stk wstk') ⋆ R) m') ?_ ?_
                · rintro _ ⟨p', q', rem', wstk'⟩ m' ⟨hgt, hinv', hm'⟩
                  rw [Blocks.get_here]; dsimp only
                  sym =>
                    fsteps_nogrp
                    ftactic => exact ih (p', q', rem', wstk') m' (by omega) ⟨hinv', hm'⟩
                · intro Js hJs
                  sym =>
                    fsteps_nogrp
                    · ftactic =>
                        refine wp_join_state (ts := [i64, i64])
                          (α := Nat × Nat × List (BitVec 32))
                          (fun st => (BitVec.ofNat 64 st.1, BitVec.ofNat 64 st.2.1, ()))
                          (fun (p', q', wstk') m' =>
                            p < p' ∧ RemInv off sz h.wcap.toNat vs.watch_stk p' q' rem wstk' ∧
                            (Eq (h.toBytes.At hp) ⋆
                              (array (t := i32) h.watch_vec vs.watch_vec ⋆
                                array (t := i32) h.watch_stk wstk') ⋆ R) m') ?_ ?_
                        · rintro _ ⟨p', q', wstk'⟩ m' ⟨hgt, hinv', hm'⟩
                          rw [Blocks.get_here]; dsimp only
                          sym =>
                            fsteps_nogrp
                            ftactic => exact hJs (p', q', rem, wstk') m' ⟨hgt, hinv', hm'⟩
                        · intro J2 hJ2
                          sym =>
                            fsteps_nogrp
                            · ftactic =>
                                have hc_p1 : p + 1 < (vs.watch_vec[2 * lit.toNat]'h2l).toNat +
                                    (vs.watch_vec[2 * lit.toNat + 1]'h2l1).toNat := by
                                  assumption
                                rw [hoff_eq, hsz_eq] at hc_p1
                                have hp1_w : p + 1 < pk1.length := by
                                  rw [hpk1_eq]; simp [wstk1]; omega
                                have hq1_w : q + 1 < pk1.length := by
                                  rw [hpk1_eq]; simp [wstk1]; omega
                                clear hm1'; clear_value m1
                                rw [hp1_bv, hq1_bv]; dsimp only
                                sym =>
                                  fsteps_nogrp
                                  ftactic =>
                                    rename_i m2 pk2 hpk2 _l2 hm2
                                    have hp2_bv : BitVec.ofNat 64 (p + 1) + 1 =
                                        BitVec.ofNat 64 (p + 2) := by
                                      apply BitVec.eq_of_toNat_eq; bv_alg
                                    have hq2_bv : BitVec.ofNat 64 (q + 1) + 1 =
                                        BitVec.ofNat 64 (q + 2) := by
                                      apply BitVec.eq_of_toNat_eq; bv_alg
                                    rw [hp2_bv, hq2_bv]
                                    refine hJ2 (p + 2, q + 2, pk2) m2
                                      ⟨by omega, ?_, by simpa only [sep_assoc] using hm2⟩
                                    have hinv1_pk : RemInv off sz h.wcap.toNat vs.watch_stk
                                        (p + 1) (q + 1) rem pk1 := hpk1_eq ▸ hinv1
                                    rw [hpk2]
                                    exact remInv_copy_word hbd_cap hc_p1 hinv1_pk
                            · ftactic =>
                                rw [hp1_bv, hq1_bv]
                                exact hJ2 (p + 1, q + 1, wstk1) m1 ⟨by omega, hinv1, hm1'⟩
                    · ftactic =>
                        have hbin : ((wstkL[p]'hp_w) &&& 0x80000000#32) ≠ 0#32 := by assumption
                        refine wp_join_state (ts := [i64, .bool])
                          (α := Nat × Bool)
                          (fun st => (BitVec.ofNat 64 st.1, st.2, ()))
                          (fun (q', rem') m' =>
                            RemInv off sz h.wcap.toNat vs.watch_stk (p + 1) q' rem' wstk1 ∧
                            (Eq (h.toBytes.At hp) ⋆
                              (array (t := i32) h.watch_vec vs.watch_vec ⋆
                                array (t := i32) h.watch_stk wstk1) ⋆ R) m') ?_ ?_
                        · rintro _ ⟨q', rem'⟩ m' ⟨hinv', hm'⟩
                          rw [Blocks.get_here]; dsimp only
                          sym =>
                            fsteps_nogrp
                            ftactic =>
                              rw [hp1_bv]
                              exact hJs (p + 1, q', rem', wstk1) m' ⟨by omega, hinv', hm'⟩
                        · intro J3 hJ3
                          sym =>
                            fsteps_nogrp
                            · ftactic =>
                                rw [hq1_bv]
                                exact hJ3 (q + 1, rem) m1 ⟨hinv1, hm1'⟩
                            · ftactic =>
                                have hrem_f : rem = false := by assumption
                                subst hrem_f
                                have hqm1 : BitVec.ofNat 64 q + 1 - 1 = BitVec.ofNat 64 q := by
                                  bv_alg
                                rw [hqm1]
                                exact hJ3 (q, true) m1
                                  ⟨remInv_mark_removed hbd_cap hp_lt hinv hbin, hm1'⟩
                            · ftactic =>
                                rw [hq1_bv]
                                exact hJ3 (q + 1, rem) m1 ⟨hinv1, hm1'⟩
            · ftactic =>
                have hc_ge : (vs.watch_vec[2 * lit.toNat]'h2l).toNat +
                    (vs.watch_vec[2 * lit.toNat + 1]'h2l1).toNat ≤ p := by assumption
                rw [hoff_eq, hsz_eq] at hc_ge
                have hp_eq : p = off + sz := by omega
                subst hp_eq
                have hrem_t : rem = true := by assumption
                subst hrem_t
                rcases hinv with ⟨_, _, _, hout, _, hcase⟩
                simp only [Bool.true_eq_false, ↓reduceIte] at hcase
                obtain ⟨q0, hq0_ge, hq0_lt, hqp, hq0_bin, hpre, hsh⟩ := hcase
                have hq_eq : q = off + sz - 1 := by omega
                have hq_w : q < wstkL.length := by omega
                have hq0_w : q0 < vs.watch_stk.length := by omega
                have hw0_bin : ((vs.watch_stk[q0]'hq0_w) &&& 0x80000000#32) ≠ 0#32 := by
                  rwa [List.getElem?_eq_getElem hq0_w, Option.getD_some] at hq0_bin
                sym =>
                  fsteps_nogrp
                  ftactic =>
                    rename_i pk1 hpk1 _l1 _hm1 _m2 pk2 hpk2 _l2 _hm2 _m3 hm3
                    have hsz_m1 : BitVec.setWidth 32
                        (BitVec.setWidth 64 (vs.watch_vec[2 * lit.toNat + 1]'h2l1) - 1#64) =
                        BitVec.ofNat 32 (sz - 1) := by
                      apply BitVec.eq_of_toNat_eq
                      have := (vs.watch_vec[2 * lit.toNat + 1]'h2l1).isLt
                      rw [wt_bv64_setWidth32 (by bv_alg), wt_bv32_ofNat (by omega)]
                      bv_alg
                    let wstk' := wstkL.set (off + sz - 1) 0xFFFFFFFF#32
                    let wvec' := vs.watch_vec.set (2 * lit.toNat + 1)
                      (BitVec.ofNat 32 (sz - 1))
                    have hpk1_eq : pk1 = wstk' := by rw [hpk1, hq_eq]
                    have hpk2_eq : pk2 = wvec' := by rw [hpk2, hsz_m1]
                    refine removeBinaryWatch_finish
                      (wvec' := wvec') (wstk' := wstk') (wu' := h.wusable + 1#64)
                      hlen hb hlit_lt h2l1 hbd_lit hsz_pos
                      hq0_ge hq0_lt (List.getElem?_eq_getElem hq0_w) hw0_bin rfl
                      (by dsimp only [wstk']; rw [List.length_set]; exact hL_len)
                      ?_ ?_ ?_ ?_ hQ
                    · intro i h1 h2
                      dsimp only [wstk']
                      rw [List.getElem?_set_ne (by omega)]
                      exact hpre i h1 h2
                    · intro i h1 h2
                      dsimp only [wstk']
                      rw [List.getElem?_set_ne (by omega)]
                      exact hsh i h1 (by omega)
                    · intro idx hid
                      dsimp only [wstk']
                      rw [List.getElem?_set_ne (by omega)]
                      exact hout idx hid
                    · rw [hpk1_eq, hpk2_eq] at hm3
                      simpa only [sep_assoc] using hm3
            · ftactic =>
                have hc_ge : (vs.watch_vec[2 * lit.toNat]'h2l).toNat +
                    (vs.watch_vec[2 * lit.toNat + 1]'h2l1).toNat ≤ p := by assumption
                rw [hoff_eq, hsz_eq] at hc_ge
                have hp_eq : p = off + sz := by omega
                subst hp_eq
                have hrem_f : rem = false := by assumption
                subst hrem_f
                rcases hinv with ⟨_, _, _, hout, _, hcase⟩
                simp only [↓reduceIte] at hcase
                obtain ⟨_, hpre⟩ := hcase
                have hwstk_eq : wstkL = vs.watch_stk := by
                  apply List.ext_getElem?
                  intro idx
                  by_cases h1 : idx < off ∨ off + sz ≤ idx
                  · exact hout idx h1
                  · exact hpre idx (by omega) (by omega)
                rw [hwstk_eq] at hmL
                exact removeBinaryWatch_noop hlen hmL hQ

end LeanQbe.T.Examples.Kissat.Proofs.Watch
