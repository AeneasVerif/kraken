/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Proofs.Collect.Deps
public import LeanQbe.T.Examples.Kissat.Proofs.Dense.Arena
public import LeanQbe.T.Examples.Kissat.Proofs.Dense.Watch
public import LeanQbe.T.Examples.Kissat.Spec.Arena.kissat_arena_next
public import LeanQbe.T.Examples.Kissat.Spec.Collect.kissat_collect_lit_rank
public import LeanQbe.T.Examples.Kissat.Spec.Watch.kissat_push_watch_impl
public import LeanQbe.T.Examples.Kissat.Spec.Collect.kissat_watch_large_clauses
public import LeanQbe.T.Examples.Kissat.Src.Collect
public import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalcExt.LoopTactic
import LeanQbe.T.Examples.Kissat.Proofs.Common.BitVec
import LeanQbe.T.Examples.Kissat.Proofs.Lib.ArrSetLemmas

/-!
# WP Proof for `kissat_watch_large_clauses` (`Proofs.Collect.kissat_watch_large_clauses`)
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.foldPk true

namespace LeanQbe.T.Examples.Kissat.Proofs.Collect

open Std.Sat Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.FC hiding bv32_setWidth64_toNat
open LeanQbe.T.FC.Ext
open scoped LeanQbe.T.FC
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Arena
open LeanQbe.T.Examples.Kissat.Spec.Watch
open LeanQbe.T.Examples.Kissat.Spec.Dense
open LeanQbe.T.Examples.Kissat.Spec.Collect
open LeanQbe.T.Examples.Kissat.Proofs.Dense
open LeanQbe.T.Examples.Kissat.Src.Collect
open LeanQbe.T.Examples.Kissat.Proofs.Common

private abbrev watchLargeArrs := collectRewatchArrs

private theorem arenaPermEq_pres_nodup {alen : Nat} {ar ar' : List (BitVec 32)}
    (hperm : ArenaPermEq alen ar ar') (hnd : ArenaVarsNodup alen ar) :
    ArenaVarsNodup alen ar' := fun r hr hng => by
  rw [hperm.1] at hr; obtain ⟨_, hgb, hp⟩ := hperm.2 r hr
  exact (hp.symm.map (· / 2)).nodup (hnd r hr (by rw [← hgb]; exact hng))

private def PushWatchPost (h : FullHdr) (wvec wstk : List (BitVec 32))
    (lit w0 w1 cnt : BitVec 32) (ok : Bool) (wlen' : BitVec 64)
    (wvec' wstk' wsort' : List (BitVec 32)) : Prop :=
  wlen'.toNat ≤ h.wcap.toNat ∧ wvec'.length = 4 * h.max_vars.toNat ∧
  wstk'.length = h.wcap.toNat ∧ wsort'.length = 2 * h.max_vars.toNat ∧
  WatchStackLayout h.cur_vars.toNat wlen'.toNat wvec' wstk' ∧
  (∀ l < 2 * h.cur_vars.toNat, l ≠ lit.toNat → watchSize wvec' l = watchSize wvec l ∧
    ∀ k < watchSize wvec l, wstk'[watchOff wvec' l + k]? = wstk[watchOff wvec l + k]?) ∧
  (ok = true → lit.toNat < 2 * h.cur_vars.toNat ∧ (cnt.toNat = 1 ∨ cnt.toNat = 2) ∧
    watchSize wvec' lit.toNat = watchSize wvec lit.toNat + cnt.toNat ∧
    (∀ k < watchSize wvec lit.toNat,
      wstk'[watchOff wvec' lit.toNat + k]? = wstk[watchOff wvec lit.toNat + k]?) ∧
    wstk'[watchOff wvec' lit.toNat + watchSize wvec lit.toNat]? = some w0 ∧ (cnt.toNat = 2 →
      wstk'[watchOff wvec' lit.toNat + watchSize wvec lit.toNat + 1]? = some w1)) ∧ (ok = false →
    lit.toNat < 2 * h.cur_vars.toNat → watchSize wvec' lit.toNat = watchSize wvec lit.toNat ∧
      ∀ k < watchSize wvec lit.toNat,
        wstk'[watchOff wvec' lit.toNat + k]? = wstk[watchOff wvec lit.toNat + k]?)

private theorem wl_set_oom_self (h : FullHdr) (wlen' wusable' : BitVec 64) :
    ((h.set_oom h.oom).set_wlen wlen').set_wusable wusable' =
      (h.set_wlen wlen').set_wusable wusable' := by cases h; rfl

private theorem wl_set_oom_comm (h : FullHdr) (oom' wlen' wusable' : BitVec 64) :
    ((h.set_wlen wlen').set_wusable wusable').set_oom oom' =
      ((h.set_oom oom').set_wlen wlen').set_wusable wusable' := by cases h; rfl

private theorem wl_watchesInv_of_refs {F_cur : List (List Nat)} {cv al wl : Nat}
    {ar ar' wvec wstk : List (BitVec 32)}
    (hw : WatchesInv F_cur cv al wl ar wvec wstk)
    (href : arenaClauseRefs ar' al = arenaClauseRefs ar al) :
    WatchesInv F_cur cv al wl ar' wvec wstk := ⟨hw.layout, fun l hl =>
    watchSliceOk_mono (by rw [CNF.entails_def]; exact fun _ p => p) (Nat.le_refl _)
      (fun r hr => href.symm ▸ hr) (fun _ _ => rfl) (hw.slices l hl)⟩

private def WLWatchInv (h : FullHdr) (ar wvec wstk : List (BitVec 32)) (p : Nat) : Prop :=
  ArenaVarsNodup h.arena_len.toNat ar ∧ arenaLargeSrchOk (arenaClauseRefs ar h.arena_len.toNat) ar ∧
  (h.dense_mode = 0#64 → ∀ l < 2 * h.cur_vars.toNat,
    arenaWatchLargePairsOk (arenaClauseRefs ar h.arena_len.toNat) ar h.oom h.cur_vars.toNat l
      (arenaWatchLargePairs wstk (watchOff wvec l) (watchSize wvec l))) ∧
  ∀ l < 2 * h.cur_vars.toNat,
    ∀ pr ∈ arenaWatchLargePairs wstk (watchOff wvec l) (watchSize wvec l), pr.2.toNat < p

private theorem wl_swap_pres {F_cur : List (List Nat)} {h : FullHdr}
    {vals : List (BitVec 8)} {ar ar0 lvl wvec wstk wsort : List (BitVec 32)} {p a b : Nat}
    (hok : WatchLargeOk h ar vals lvl wvec wstk wsort)
    (ha : ArenaClausesInv F_cur h.cur_vars.toNat h.arena_len.toNat ar)
    (hw : WatchesInv F_cur h.cur_vars.toNat h.arena_len.toNat h.wlen.toNat ar wvec wstk)
    (hwi : WLWatchInv h ar wvec wstk p) (hperm : ArenaPermEq h.arena_len.toNat ar0 ar)
    (hp : p ∈ arenaClauseRefs ar h.arena_len.toNat)
    (ha_lt : a < arenaClauseSize ar p) (hb_lt : b < arenaClauseSize ar p) :
    let pa := p + 3 + a; let pb := p + 3 + b
    let hbd : p + 3 + arenaClauseSize ar p ≤ ar.length := by
      have := (ha.refs_wf p hp).2.2.1; have := (ha.refs_wf p hp).2.2.2.1
      have := hok.arena_len_le; have := hok.ar_len; omega
    let ar' := (ar.set pa (ar[pb]'(by omega))).set pb (ar[pa]'(by omega))
    WatchLargeOk h ar' vals lvl wvec wstk wsort ∧
    ArenaClausesInv F_cur h.cur_vars.toNat h.arena_len.toNat ar' ∧
    WatchesInv F_cur h.cur_vars.toNat h.arena_len.toNat h.wlen.toNat ar' wvec wstk ∧
    WLWatchInv h ar' wvec wstk p ∧ ArenaPermEq h.arena_len.toNat ar0 ar' ∧
    p ∈ arenaClauseRefs ar' h.arena_len.toNat ∧ arenaClauseSize ar' p = arenaClauseSize ar p ∧
    arenaClauseGarb ar' p = arenaClauseGarb ar p := by
  intro pa pb hbd ar'
  obtain ⟨hnd, hsrch, hwat, hlt_p⟩ := hwi
  have hlen' : ar'.length = ar.length := by simp [ar']
  have hout : ∀ i, i < p + 1 ∨ p + 3 + arenaClauseSize ar p ≤ i → ar'[i]? = ar[i]? := by
    intro i hi; dsimp only [ar', pa, pb]
    rw [List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega)]
  have h2 : ar'[p + 2]? = ar[p + 2]? := by
    dsimp only [ar', pa, pb]; rw [List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega)]
  have hsz_eq : arenaClauseSize ar' p = arenaClauseSize ar p := by unfold arenaClauseSize; rw [h2]
  have hp_perm : (arenaClauseLits ar' p).Perm (arenaClauseLits ar p) := by
    unfold arenaClauseLits; rw [hsz_eq]; exact swapClauseLits_perm ha_lt hb_lt hbd
  have hal : h.arena_len.toNat ≤ ar.length := by have := hok.arena_len_le; have := hok.ar_len; omega
  obtain ⟨ha', hpe'⟩ := modifyClauseBody_preserves_arena hal hlen' ha hp hout h2 hp_perm
  have hdisj : ∀ r ∈ arenaClauseRefs ar h.arena_len.toNat, r ≠ p →
      r + 3 + arenaClauseSize ar r ≤ p ∨ p + 3 + arenaClauseSize ar p ≤ r := fun r hr hne => by
    rcases Nat.lt_or_gt_of_ne hne with h1 | h2'
    · have := arenaScanRefs_disjoint hr hp h1; have := (ha.refs_wf r hr).2.2.1; exact Or.inl (by
          omega)
    · have := arenaScanRefs_disjoint hp hr h2'; have := (ha.refs_wf p hp).2.2.1; exact Or.inr (by
          omega)
  have hsrch' : arenaLargeSrchOk (arenaClauseRefs ar' h.arena_len.toNat) ar' := by
    intro r hr hng; rw [hpe'.1] at hr
    have hr_lt : ∀ k ≤ 2, r + k ≠ pa ∧ r + k ≠ pb := fun k hk => by
      by_cases hrp : r = p
      · subst hrp; constructor <;> omega
      · rcases hdisj r hr hrp with h1 | h2'
        · have := (ha.refs_wf r hr).2.1; constructor <;> omega
        · constructor <;> omega
    have h0' : ar'[r]? = ar[r]? := by
      dsimp only [ar']; rw [List.getElem?_set_ne (by simpa using (hr_lt 0 (by omega)).2.symm),
        List.getElem?_set_ne (by simpa using (hr_lt 0 (by omega)).1.symm)]
    have h1' : ar'[r + 1]? = ar[r + 1]? := by
      dsimp only [ar']; rw [List.getElem?_set_ne (hr_lt 1 (by omega)).2.symm,
        List.getElem?_set_ne (hr_lt 1 (by omega)).1.symm]
    have h2' : ar'[r + 2]? = ar[r + 2]? := by
      dsimp only [ar']; rw [List.getElem?_set_ne (hr_lt 2 (by omega)).2.symm,
        List.getElem?_set_ne (hr_lt 2 (by omega)).1.symm]
    rw [h1', h2']; apply hsrch r hr; rwa [← h0']
  have hwat' : h.dense_mode = 0#64 → ∀ l < 2 * h.cur_vars.toNat,
      arenaWatchLargePairsOk (arenaClauseRefs ar' h.arena_len.toNat) ar' h.oom h.cur_vars.toNat l
        (arenaWatchLargePairs wstk (watchOff wvec l) (watchSize wvec l)) := by
    intro hdm l hl
    obtain ⟨hnd_ps, hall⟩ := hwat hdm l hl
    refine ⟨hnd_ps, fun pr hmem => ?_⟩
    obtain ⟨h1, h2r, h3⟩ := hall pr hmem
    have hlt_pr := hlt_p l hl pr hmem; have hdisj_pr := arenaScanRefs_disjoint h2r hp hlt_pr
    have hnxt_pr := (ha.refs_wf _ h2r).2.2.1; have hsz_pr := (ha.refs_wf _ h2r).2.1
    have h0' : ar'[pr.2.toNat]? = ar[pr.2.toNat]? := by
      dsimp only [ar']; rw [List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega)]
    have h3' : ar'[pr.2.toNat + 3]? = ar[pr.2.toNat + 3]? := by
      dsimp only [ar']; rw [List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega)]
    have h4' : ar'[pr.2.toNat + 4]? = ar[pr.2.toNat + 4]? := by
      dsimp only [ar']; rw [List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega)]
    refine ⟨h1, hpe'.1 ▸ h2r, fun hoom hng => ?_⟩
    rw [h3', h4']; exact h3 hoom (by rwa [← h0'])
  exact ⟨{ hok with ar_len := hlen'.trans hok.ar_len }, ha', wl_watchesInv_of_refs hw hpe'.1,
    ⟨arenaPermEq_pres_nodup hpe' hnd, hsrch', hwat', hlt_p⟩,
    arenaPermEq_trans hperm hpe', hpe'.1.symm ▸ hp, hsz_eq, (hpe'.2 p hp).2.1⟩

private theorem wl_set_search_pres {F_cur : List (List Nat)} {h : FullHdr}
    {vals : List (BitVec 8)} {ar ar0 lvl wvec wstk wsort : List (BitVec 32)} {p : Nat}
    (hok : WatchLargeOk h ar vals lvl wvec wstk wsort)
    (ha : ArenaClausesInv F_cur h.cur_vars.toNat h.arena_len.toNat ar)
    (hw : WatchesInv F_cur h.cur_vars.toNat h.arena_len.toNat h.wlen.toNat ar wvec wstk)
    (hwi : WLWatchInv h ar wvec wstk p) (hperm : ArenaPermEq h.arena_len.toNat ar0 ar)
    (hp : p ∈ arenaClauseRefs ar h.arena_len.toNat) :
    let ar' := ar.set (p + 1) 2#32
    WatchLargeOk h ar' vals lvl wvec wstk wsort ∧
    ArenaClausesInv F_cur h.cur_vars.toNat h.arena_len.toNat ar' ∧
    WatchesInv F_cur h.cur_vars.toNat h.arena_len.toNat h.wlen.toNat ar' wvec wstk ∧
    WLWatchInv h ar' wvec wstk p ∧ ArenaPermEq h.arena_len.toNat ar0 ar' ∧
    p ∈ arenaClauseRefs ar' h.arena_len.toNat ∧ arenaClauseSize ar' p = arenaClauseSize ar p ∧
    arenaClauseGarb ar' p = arenaClauseGarb ar p := by
  intro ar'
  obtain ⟨hnd, hsrch, hwat, hlt_p⟩ := hwi
  have hlen' : ar'.length = ar.length := by simp [ar']
  have hbd : p + 3 + arenaClauseSize ar p ≤ ar.length := by
    have := (ha.refs_wf p hp).2.2.1; have := (ha.refs_wf p hp).2.2.2.1
    have := hok.arena_len_le; have := hok.ar_len; omega
  have hout : ∀ i, i < p + 1 ∨ p + 3 + arenaClauseSize ar p ≤ i → ar'[i]? = ar[i]? := by
    intro i hi; exact List.getElem?_set_ne (by omega)
  have h2 : ar'[p + 2]? = ar[p + 2]? := List.getElem?_set_ne (by omega)
  have hsz_eq : arenaClauseSize ar' p = arenaClauseSize ar p := by unfold arenaClauseSize; rw [h2]
  have hbd' : p + 3 + arenaClauseSize ar' p ≤ ar'.length := by rw [hsz_eq, hlen']; exact hbd
  have hlits_eq : arenaClauseLits ar' p = arenaClauseLits ar p :=
    arenaClauseLits_eq_of_hold hbd hbd' hsz_eq fun j _ => List.getElem?_set_ne (by omega)
  have hal : h.arena_len.toNat ≤ ar.length := by have := hok.arena_len_le; have := hok.ar_len; omega
  obtain ⟨ha', hpe'⟩ := modifyClauseBody_preserves_arena hal hlen' ha hp hout h2 (by rw [hlits_eq])
  have hsrch' : arenaLargeSrchOk (arenaClauseRefs ar' h.arena_len.toNat) ar' := by
    intro r hr hng; rw [hpe'.1] at hr
    by_cases hrp : r = p
    · subst hrp
      have h1' : ar'[r + 1]? = some 2#32 := List.getElem?_set_self (by omega)
      have hsz3 : 3 ≤ arenaClauseSize ar r := (ha.refs_wf r hr).2.1
      have h2v : (ar[r + 2]?.getD 0#32).toNat = arenaClauseSize ar r := rfl
      rw [h1', h2]; simp only [Option.getD_some, BitVec.toNat_ofNat]
      refine ⟨by decide, by rw [show 2 % 2 ^ 32 = 2 from rfl]; omega⟩
    · have hr_disj : p + 1 ≠ r ∧ p + 1 ≠ r + 1 ∧ p + 1 ≠ r + 2 := by
        rcases Nat.lt_or_gt_of_ne hrp with h1 | h2'
        · have := arenaScanRefs_disjoint hr hp h1; have := (ha.refs_wf r hr).2.2.1
          have := (ha.refs_wf r hr).2.1; omega
        · have := arenaScanRefs_disjoint hp hr h2'; have := (ha.refs_wf p hp).2.2.1; omega
      have h0' : ar'[r]? = ar[r]? := List.getElem?_set_ne hr_disj.1
      have h1' : ar'[r + 1]? = ar[r + 1]? := List.getElem?_set_ne hr_disj.2.1
      have h2' : ar'[r + 2]? = ar[r + 2]? := List.getElem?_set_ne hr_disj.2.2
      rw [h1', h2']; exact hsrch r hr (by rwa [← h0'])
  have hwat' : h.dense_mode = 0#64 → ∀ l < 2 * h.cur_vars.toNat,
      arenaWatchLargePairsOk (arenaClauseRefs ar' h.arena_len.toNat) ar' h.oom h.cur_vars.toNat l
        (arenaWatchLargePairs wstk (watchOff wvec l) (watchSize wvec l)) := by
    intro hdm l hl
    obtain ⟨hnd_ps, hall⟩ := hwat hdm l hl
    refine ⟨hnd_ps, fun pr hmem => ?_⟩
    obtain ⟨h1, h2r, h3⟩ := hall pr hmem
    have hlt_pr := hlt_p l hl pr hmem; have hdisj_pr := arenaScanRefs_disjoint h2r hp hlt_pr
    have hnxt_pr := (ha.refs_wf _ h2r).2.2.1; have hsz_pr := (ha.refs_wf _ h2r).2.1
    have h0' : ar'[pr.2.toNat]? = ar[pr.2.toNat]? := List.getElem?_set_ne (by omega)
    have h3' : ar'[pr.2.toNat + 3]? = ar[pr.2.toNat + 3]? := List.getElem?_set_ne (by omega)
    have h4' : ar'[pr.2.toNat + 4]? = ar[pr.2.toNat + 4]? := List.getElem?_set_ne (by omega)
    refine ⟨h1, hpe'.1 ▸ h2r, fun hoom hng => ?_⟩
    rw [h3', h4']; exact h3 hoom (by rwa [← h0'])
  exact ⟨{ hok with ar_len := hlen'.trans hok.ar_len }, ha', wl_watchesInv_of_refs hw hpe'.1,
    ⟨arenaPermEq_pres_nodup hpe' hnd, hsrch', hwat', hlt_p⟩,
    arenaPermEq_trans hperm hpe', hpe'.1.symm ▸ hp, hsz_eq, (hpe'.2 p hp).2.1⟩

private theorem wl_watchPairs_of_push {F_cur : List (List Nat)} {h : FullHdr}
    {ar wvec wstk wvec' wstk' wsort' : List (BitVec 32)} {wlen' : BitVec 64}
    {lit w0 cref : BitVec 32} {ok : Bool} {p : Nat} (B : Nat → Nat)
    (hw : WatchesInv F_cur h.cur_vars.toNat h.arena_len.toNat h.wlen.toNat ar wvec wstk)
    (hwat : h.dense_mode = 0#64 → ∀ l < 2 * h.cur_vars.toNat,
      arenaWatchLargePairsOk (arenaClauseRefs ar h.arena_len.toNat) ar h.oom h.cur_vars.toNat l
        (arenaWatchLargePairs wstk (watchOff wvec l) (watchSize wvec l)))
    (hlt_p : ∀ l < 2 * h.cur_vars.toNat,
      ∀ pr ∈ arenaWatchLargePairs wstk (watchOff wvec l) (watchSize wvec l), pr.2.toNat < B l)
    (hBlit : B lit.toNat ≤ p)
    (hpost : PushWatchPost h wvec wstk lit w0 cref 2#32 ok wlen' wvec' wstk' wsort')
    (hw0_flag : (w0 &&& 0x80000000#32) = 0#32) (hw0_lt : w0.toNat < 2 * h.cur_vars.toNat)
    (hcref_eq : cref.toNat = p) (hcref_mem : p ∈ arenaClauseRefs ar h.arena_len.toNat)
    (hlit_slot : (ar[p + 3]?.getD 0#32).toNat = lit.toNat ∨
      (ar[p + 4]?.getD 0#32).toNat = lit.toNat) :
    (h.dense_mode = 0#64 → ∀ l < 2 * h.cur_vars.toNat,
      arenaWatchLargePairsOk (arenaClauseRefs ar h.arena_len.toNat) ar h.oom h.cur_vars.toNat l
        (arenaWatchLargePairs wstk' (watchOff wvec' l) (watchSize wvec' l))) ∧
    (∀ l < 2 * h.cur_vars.toNat,
      ∀ pr ∈ arenaWatchLargePairs wstk' (watchOff wvec' l) (watchSize wvec' l),
        pr.2.toNat < (if ok = true ∧ l = lit.toNat then p + 1 else B l)) := by
  obtain ⟨_, _, _, _, _, hoth, honT, honF⟩ := hpost
  have heq_other : ∀ l < 2 * h.cur_vars.toNat, l ≠ lit.toNat →
      arenaWatchLargePairs wstk' (watchOff wvec' l) (watchSize wvec' l) =
        arenaWatchLargePairs wstk (watchOff wvec l) (watchSize wvec l) := fun l hl hne => by
    obtain ⟨hsz, hpre⟩ := hoth l hl hne
    rw [hsz]; exact arenaWatchLargePairs_congr_slice hpre
  cases ok with
  | false =>
    have heq_all : ∀ l < 2 * h.cur_vars.toNat,
        arenaWatchLargePairs wstk' (watchOff wvec' l) (watchSize wvec' l) =
          arenaWatchLargePairs wstk (watchOff wvec l) (watchSize wvec l) := fun l hl => by
      by_cases hll : l = lit.toNat
      · subst hll; obtain ⟨hsz, hpre⟩ := honF rfl hl
        rw [hsz]; exact arenaWatchLargePairs_congr_slice hpre
      · exact heq_other l hl hll
    refine ⟨fun hdm l hl => by rw [heq_all l hl]; exact hwat hdm l hl, fun l hl pr hmem => ?_⟩
    rw [heq_all l hl] at hmem
    simp only [Bool.false_eq_true, false_and, ↓reduceIte]
    exact hlt_p l hl pr hmem
  | true =>
    obtain ⟨hlit_lt, _, hsz, hpre, hw0', hw1'⟩ := honT rfl
    have heq_lit : arenaWatchLargePairs wstk' (watchOff wvec' lit.toNat)
      (watchSize wvec' lit.toNat) =
        arenaWatchLargePairs wstk (watchOff wvec lit.toNat) (watchSize wvec lit.toNat) ++
          [(w0, cref)] := by
      have hsl' := watchSliceOk_relocate hpre (hw.slices lit.toNat hlit_lt)
      rw [hsz]
      change arenaWatchLargePairs wstk' (watchOff wvec' lit.toNat)
          (watchSize wvec lit.toNat + 2) = _
      rw [arenaWatchLargePairs_append_pair hsl' hw0' (hw1' rfl) hw0_flag,
        arenaWatchLargePairs_congr_slice hpre]
    refine ⟨fun hdm l hl => ?_, fun l hl pr hmem => ?_⟩
    · by_cases hll : l = lit.toNat
      · subst hll; rw [heq_lit]
        obtain ⟨hnd_old, hall_old⟩ := hwat hdm lit.toNat hlit_lt
        refine ⟨?_, fun pr hmem => ?_⟩
        · rw [List.map_append, List.nodup_append]
          refine ⟨hnd_old, by simp, fun x hx y hy => ?_⟩
          simp only [List.map_cons, List.map_nil, List.mem_singleton] at hy; subst hy
          rcases List.mem_map.mp hx with ⟨pr0, hpr0, rfl⟩
          have hlt0 := hlt_p lit.toNat hlit_lt pr0 hpr0
          omega
        · rcases List.mem_append.mp hmem with hmem_o | hmem_n
          · exact hall_old pr hmem_o
          · simp only [List.mem_singleton] at hmem_n; subst hmem_n
            exact ⟨hw0_lt, by simpa [hcref_eq] using hcref_mem,
              fun _ _ => by simpa [hcref_eq] using hlit_slot⟩
      · rw [heq_other l hl hll]; exact hwat hdm l hl
    · by_cases hll : l = lit.toNat
      · subst hll; rw [heq_lit] at hmem
        simp only [and_self, ↓reduceIte]
        rcases List.mem_append.mp hmem with hmem_o | hmem_n
        · have := hlt_p lit.toNat hlit_lt pr hmem_o; have := hBlit; omega
        · simp only [List.mem_singleton] at hmem_n; subst hmem_n; dsimp only; rw [hcref_eq]; omega
      · rw [heq_other l hl hll] at hmem
        simp only [hll, and_false, ↓reduceIte]
        exact hlt_p l hl pr hmem

private theorem wl_watchesInv_of_push {F_cur : List (List Nat)} {h : FullHdr}
    {ar wvec wstk wvec' wstk' wsort' : List (BitVec 32)} {wlen' : BitVec 64}
    {lit w0 cref : BitVec 32} {ok : Bool}
    (hw : WatchesInv F_cur h.cur_vars.toNat h.arena_len.toNat h.wlen.toNat ar wvec wstk)
    (hpost : PushWatchPost h wvec wstk lit w0 cref 2#32 ok wlen' wvec' wstk' wsort')
    (hw0_flag : (w0 &&& 0x80000000#32) = 0#32) (hcref_lt : cref.toNat < 0x80000000)
    (hcref_mem : cref.toNat ∈ arenaClauseRefs ar h.arena_len.toNat) :
    WatchesInv F_cur h.cur_vars.toNat h.arena_len.toNat wlen'.toNat ar wvec' wstk' := by
  obtain ⟨_, _, _, _, hlay', hoth, honT, honF⟩ := hpost
  refine ⟨hlay', fun l hl => ?_⟩
  by_cases hll : l = lit.toNat
  · subst hll
    cases ok with
    | false =>
      obtain ⟨hsz, hpre⟩ := honF rfl hl
      rw [hsz]; exact watchSliceOk_relocate hpre (hw.slices lit.toNat hl)
    | true =>
      obtain ⟨_, _, hsz, hpre, hw0', hw1'⟩ := honT rfl
      rw [hsz]; exact watchSliceOk_append_large hpre (hw.slices lit.toNat hl) hw0' (hw1' rfl)
        hw0_flag hcref_lt hcref_mem
  · obtain ⟨hsz, hpre⟩ := hoth l hl hll
    rw [hsz]; exact watchSliceOk_relocate hpre (hw.slices l hl)

private theorem wl_arrSet_eq {h : FullHdr} {vs : ArrVals} :
    ArrSet h watchLargeArrs vs =
      (array (t := i32) h.arena vs.arena ⋆ array (t := i8) h.values vs.values ⋆
        array (t := i32) h.level vs.level ⋆ array (t := i32) h.watch_vec vs.watch_vec ⋆
        array (t := i32) h.watch_stk vs.watch_stk ⋆ array (t := i32) h.wsort vs.wsort) := by
  simp only [watchLargeArrs, collectRewatchArrs, ArrSet.cons, ArrSet.nil, arrset_simp, sep_emp,
    sep_assoc]

private theorem wl_arrLensOk_of_ok {h : FullHdr} {vs : ArrVals}
    (hok : WatchLargeOk h vs.arena vs.values vs.level vs.watch_vec vs.watch_stk vs.wsort) :
    ArrLensOk h watchLargeArrs vs := fun a ha => by
  cases a <;> first | exact hok.ar_len | exact hok.vals_len | exact hok.lvl_len |
    exact hok.wvec_len | exact hok.wstk_len | exact hok.wsort_len | exact absurd ha (by decide)

private abbrev WLBase (F_cur : List (List Nat))
    (hp : BitVec 64) (h : FullHdr) (vs : ArrVals) (R : Mem 64 → Prop) (q : Nat)
    (mE : Mem 64) : Prop :=
  ∃ (hE : FullHdr) (wlenE wuE : BitVec 64) (arE wvecE wstkE wsortE : List (BitVec 32)),
    hE = (h.set_wlen wlenE).set_wusable wuE ∧
    WatchLargeOk hE arE vs.values vs.level wvecE wstkE wsortE ∧
    ArenaClausesInv F_cur h.cur_vars.toNat h.arena_len.toNat arE ∧
    WatchesInv F_cur h.cur_vars.toNat h.arena_len.toNat wlenE.toNat arE wvecE wstkE ∧
    WLWatchInv hE arE wvecE wstkE q ∧ ArenaPermEq h.arena_len.toNat vs.arena arE ∧
    (Eq (hE.At hp) ⋆ array (t := i32) h.arena arE ⋆ array (t := i8) h.values vs.values ⋆
      array (t := i32) h.level vs.level ⋆ array (t := i32) h.watch_vec wvecE ⋆
      array (t := i32) h.watch_stk wstkE ⋆ array (t := i32) h.wsort wsortE ⋆ R) mE

private def WLRankFrame (h hL : FullHdr) (hp : BitVec 64) (wvec wstk wsort : List (BitVec 32))
    (R : Mem 64 → Prop) : Mem 64 → Prop :=
  Eq (hL.At hp) ⋆ array (t := i32) h.watch_vec wvec ⋆ array (t := i32) h.watch_stk wstk ⋆
    array (t := i32) h.wsort wsort ⋆ R

private def WLHdrBox (h : FullHdr) (hp : BitVec 64) : Mem 64 → Prop := Eq (h.At hp)

private theorem wlHdrBox_eq (h : FullHdr) (hp : BitVec 64) : WLHdrBox h hp = Eq (h.At hp) := rfl

private theorem wlRank_box {h hL : FullHdr} {hp : BitVec 64} {vs : ArrVals}
    {ar wvec wstk wsort : List (BitVec 32)} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (Eq (hL.At hp) ⋆ array (t := i32) h.arena ar ⋆ array (t := i8) h.values vs.values ⋆
      array (t := i32) h.level vs.level ⋆ array (t := i32) h.watch_vec wvec ⋆
      array (t := i32) h.watch_stk wstk ⋆ array (t := i32) h.wsort wsort ⋆ R) m) :
    (array (t := i32) h.arena ar ⋆ array (t := i8) h.values vs.values ⋆
      array (t := i32) h.level vs.level ⋆ WLRankFrame h hL hp wvec wstk wsort R) m := by
  unfold WLRankFrame; framecalc using hm

private theorem wlRank_unbox {h hL : FullHdr} {hp : BitVec 64} {vs : ArrVals}
    {ar wvec wstk wsort : List (BitVec 32)} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (array (t := i32) h.arena ar ⋆ array (t := i8) h.values vs.values ⋆
      array (t := i32) h.level vs.level ⋆ WLRankFrame h hL hp wvec wstk wsort R) m) :
    (Eq (hL.At hp) ⋆ array (t := i32) h.arena ar ⋆ array (t := i8) h.values vs.values ⋆
      array (t := i32) h.level vs.level ⋆ array (t := i32) h.watch_vec wvec ⋆
      array (t := i32) h.watch_stk wstk ⋆ array (t := i32) h.wsort wsort ⋆ R) m := by
  unfold WLRankFrame at hm; framecalc using hm

private abbrev WLRankPost (F_cur : List (List Nat))
    (hp : BitVec 64) (h hL : FullHdr) (vs : ArrVals) (R : Mem 64 → Prop)
    (wlenL : BitVec 64) (wvecL wstkL wsortL : List (BitVec 32)) (p sz0 : Nat)
    (mR : Mem 64) : Prop := ∃ arR : List (BitVec 32),
    WatchLargeOk hL arR vs.values vs.level wvecL wstkL wsortL ∧
    ArenaClausesInv F_cur h.cur_vars.toNat h.arena_len.toNat arR ∧
    WatchesInv F_cur h.cur_vars.toNat h.arena_len.toNat wlenL.toNat arR wvecL wstkL ∧
    WLWatchInv hL arR wvecL wstkL p ∧ ArenaPermEq h.arena_len.toNat vs.arena arR ∧
    p ∈ arenaClauseRefs arR h.arena_len.toNat ∧ arenaClauseSize arR p = sz0 ∧
    arenaClauseGarb arR p = false ∧
    (array (t := i32) h.arena arR ⋆ array (t := i8) h.values vs.values ⋆
      array (t := i32) h.level vs.level ⋆ WLRankFrame h hL hp wvecL wstkL wsortL R) mR

private theorem wl_mem_to_arrSet
    {hp : BitVec 64} {h hL : FullHdr} {vs : ArrVals} {R : Mem 64 → Prop}
    {ar wvec wstk wsort : List (BitVec 32)} {m : Mem 64} (hcfg : h.CfgEq hL)
    (hm : (Eq (hL.At hp) ⋆ array (t := i32) h.arena ar ⋆ array (t := i8) h.values vs.values ⋆
      array (t := i32) h.level vs.level ⋆ array (t := i32) h.watch_vec wvec ⋆
      array (t := i32) h.watch_stk wstk ⋆ array (t := i32) h.wsort wsort ⋆ R) m) :
    (Eq (hL.At hp) ⋆ ArrSet hL watchLargeArrs
      { vs with arena := ar, watch_vec := wvec, watch_stk := wstk, wsort := wsort } ⋆ R) m := by
  rw [← ArrSet.congr_hdr hcfg, wl_arrSet_eq]; simpa only [sep_assoc] using hm

private theorem wl_mem_from_arrSet
    {hp : BitVec 64} {h hL : FullHdr} {vs : ArrVals} {R : Mem 64 → Prop}
    {ar wvec wstk wsort : List (BitVec 32)} {m : Mem 64} (hcfg : h.CfgEq hL)
    (hm : (Eq (hL.At hp) ⋆ ArrSet hL watchLargeArrs
      { vs with arena := ar, watch_vec := wvec, watch_stk := wstk, wsort := wsort } ⋆
      R) m) :
    (Eq (hL.At hp) ⋆ array (t := i32) h.arena ar ⋆ array (t := i8) h.values vs.values ⋆
      array (t := i32) h.level vs.level ⋆ array (t := i32) h.watch_vec wvec ⋆
      array (t := i32) h.watch_stk wstk ⋆ array (t := i32) h.wsort wsort ⋆ R) m := by
  rw [← ArrSet.congr_hdr hcfg, wl_arrSet_eq] at hm; simpa only [sep_assoc] using hm

private theorem idx_add_mul4 (p : BitVec 64) (k : Nat) (hp : p.toNat + k < 2 ^ 61) :
    ((p + BitVec.ofNat 64 k) * 4#64).toNat / 4 = p.toNat + k := by
  rw [BitVec.toNat_mul, BitVec.toNat_add, BitVec.toNat_ofNat,
    show (4#64 : BitVec 64).toNat = 4 from rfl,
    Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  omega

private theorem idx_add3_zext_mul4 (p : BitVec 64) (i : BitVec 32)
    (hp : p.toNat + 3 + i.toNat < 2 ^ 61) :
    ((p + 3#64 + i.setWidth 64) * 4#64).toNat / 4 = p.toNat + 3 + i.toNat := by
  have hi := FC.bv32_setWidth64_toNat i
  rw [BitVec.toNat_mul, BitVec.toNat_add, BitVec.toNat_add, hi,
    show (3#64 : BitVec 64).toNat = 3 from rfl, show (4#64 : BitVec 64).toNat = 4 from rfl,
    Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  omega

private theorem wl_lit_lt_of_idx {F_cur : List (List Nat)} {h : FullHdr} {ar : List (BitVec 32)}
    {p k : Nat} (ha : ArenaClausesInv F_cur h.cur_vars.toNat h.arena_len.toNat ar)
    (hp : p ∈ arenaClauseRefs ar h.arena_len.toNat) (hng : arenaClauseGarb ar p = false)
    (hbd : p + 3 + arenaClauseSize ar p ≤ ar.length) (hk : k < arenaClauseSize ar p) :
    (ar[p + 3 + k]'(by omega)).toNat < 2 * h.cur_vars.toNat := by
  have hmem : (ar[p + 3 + k]'(by omega)).toNat ∈ arenaClauseLits ar p :=
    (arenaClauseLits_mem_iff hbd).mpr ⟨k, hk, by
      rw [List.getElem?_eq_getElem (by omega), Option.getD_some]⟩
  exact ha.lits_lt p hp hng _ hmem

private theorem wl_mk_rank {F_cur : List (List Nat)}
    {hp : BitVec 64} {h hL : FullHdr} {vs : ArrVals} {R : Mem 64 → Prop}
    {wlenL wuL : BitVec 64} {ar wvec wstk wsort : List (BitVec 32)} {m : Mem 64} {p k idx : Nat}
    {Q : Tup Val [i64] → Mem 64 → Prop}
    {X : String → (as : List Ty) → Tup Val as → Mem 64 → Prop}
    (hhL : hL = (h.set_wlen wlenL).set_wusable wuL)
    (hok : WatchLargeOk hL ar vs.values vs.level wvec wstk wsort)
    (ha : ArenaClausesInv F_cur h.cur_vars.toNat h.arena_len.toNat ar)
    (hp_mem : p ∈ arenaClauseRefs ar h.arena_len.toNat) (hng : arenaClauseGarb ar p = false)
    (hk : k < arenaClauseSize ar p) (hidx : idx = p + 3 + k) (hlt : idx < ar.length)
    (hm : (array (t := i32) h.arena ar ⋆ array (t := i8) h.values vs.values ⋆
      array (t := i32) h.level vs.level ⋆ WLRankFrame h hL hp wvec wstk wsort R) m)
    (hK : ∀ r : BitVec 64, Q (r, ()) m) :
    collectLitRankSpec (h.values, h.level, ar[idx]'hlt, ()) m Q X := by
  have hL_al : hL.arena_len = h.arena_len := by rw [hhL]; rfl
  have hL_ac : hL.arena_cap = h.arena_cap := by rw [hhL]; rfl
  have hL_mv : hL.max_vars = h.max_vars := by rw [hhL]; rfl
  have hL_cv : hL.cur_vars = h.cur_vars := by rw [hhL]; rfl
  have hbd : p + 3 + arenaClauseSize ar p ≤ ar.length := by
    have := (ha.refs_wf p hp_mem).2.2.1; have := (ha.refs_wf p hp_mem).2.2.2.1
    have := hok.arena_len_le; have := hok.ar_len; rw [hL_al, hL_ac] at *; omega
  have hl_lt := wl_lit_lt_of_idx ha hp_mem hng hbd hk
  have hcv_le := hok.cur_vars_le; have hvl := hok.vals_len; have hll := hok.lvl_len
  simp only [hL_cv, hL_mv] at hcv_le hvl hll
  refine ⟨vs.values, vs.level,
    array (t := i32) h.arena ar ⋆ WLRankFrame h hL hp wvec wstk wsort R,
    by subst hidx; omega, by subst hidx; omega, by framecalc, hK⟩

private theorem wl_rank_swap_step
    {F_cur : List (List Nat)}
    {hp : BitVec 64} {h hL : FullHdr} {vs : ArrVals} {R : Mem 64 → Prop}
    {wlenL wuL : BitVec 64} {ar wvec wstk wsort : List (BitVec 32)} {m : Mem 64}
    {p sz0 a b ia ib : Nat} (hhL : hL = (h.set_wlen wlenL).set_wusable wuL)
    (hok : WatchLargeOk hL ar vs.values vs.level wvec wstk wsort)
    (ha : ArenaClausesInv F_cur h.cur_vars.toNat h.arena_len.toNat ar)
    (hw : WatchesInv F_cur h.cur_vars.toNat h.arena_len.toNat wlenL.toNat ar wvec wstk)
    (hwi : WLWatchInv hL ar wvec wstk p) (hperm : ArenaPermEq h.arena_len.toNat vs.arena ar)
    (hp_mem : p ∈ arenaClauseRefs ar h.arena_len.toNat)
    (hsz : arenaClauseSize ar p = sz0) (hng : arenaClauseGarb ar p = false)
    (ha_lt : a < arenaClauseSize ar p) (hb_lt : b < arenaClauseSize ar p)
    (hia : ia = p + 3 + a) (hib : ib = p + 3 + b) (hbd_a : ia < ar.length) (hbd_b : ib < ar.length)
    (hm : (array (t := i32) h.arena ((ar.set ia (ar[ib]'hbd_b)).set ib (ar[ia]'hbd_a)) ⋆
      array (t := i8) h.values vs.values ⋆ array (t := i32) h.level vs.level ⋆
      WLRankFrame h hL hp wvec wstk wsort R) m) :
    WLRankPost F_cur hp h hL vs R wlenL wvec wstk wsort p sz0 m := by
  have hL_cv : hL.cur_vars = h.cur_vars := by rw [hhL]; rfl
  have hL_al : hL.arena_len = h.arena_len := by rw [hhL]; rfl
  have hL_wl : hL.wlen = wlenL := by rw [hhL]; rfl
  obtain ⟨hok', ha', hw', hwi', hperm', hp', hsz', hng'⟩ :=
    wl_swap_pres (h := hL) hok (by rwa [hL_cv, hL_al]) (by rwa [hL_cv, hL_al, hL_wl]) hwi
      (by rwa [hL_al]) (by rwa [hL_al]) ha_lt hb_lt
  simp only [hL_cv, hL_al, hL_wl] at ha' hw' hperm' hp'
  refine ⟨_, hok', ha', hw', hwi', hperm', hp', hsz'.trans hsz, hng'.trans hng, ?_⟩
  subst hia; subst hib; exact hm

private theorem wl_oom_exit {F_cur : List (List Nat)}
    {hp : BitVec 64} {h h1 : FullHdr} {vs vs1 : ArrVals} {R : Mem 64 → Prop}
    {wlen1 wu1 : BitVec 64} {ar1 wvec1 wstk1 wsort1 : List (BitVec 32)} {m : Mem 64}
    {Q : Tup Val [] → Mem 64 → Prop}
    (h1_eq : h1 = (h.set_wlen wlen1).set_wusable wu1)
    (hvs1 : vs1 = { vs with arena := ar1, watch_vec := wvec1, watch_stk := wstk1, wsort := wsort1 })
    (hok1 : WatchLargeOk h1 ar1 vs.values vs.level wvec1 wstk1 wsort1)
    (ha1 : ArenaClausesInv F_cur h.cur_vars.toNat h.arena_len.toNat ar1)
    (hw1 : WatchesInv F_cur h.cur_vars.toNat h.arena_len.toNat wlen1.toNat ar1 wvec1 wstk1)
    (hsrch1 : arenaLargeSrchOk (arenaClauseRefs ar1 h.arena_len.toNat) ar1)
    (hwat1 : h.dense_mode = 0#64 → ∀ l < 2 * h.cur_vars.toNat,
      arenaWatchLargePairsOk (arenaClauseRefs ar1 h.arena_len.toNat) ar1 h.oom h.cur_vars.toNat l
        (arenaWatchLargePairs wstk1 (watchOff wvec1 l) (watchSize wvec1 l)))
    (hperm1 : ArenaPermEq h.arena_len.toNat vs.arena ar1)
    (hm : (Eq ((h1.set_oom 1#64).At hp) ⋆ ArrSet h1 watchLargeArrs vs1 ⋆ R) m)
    (hQ : ∀ (oom' wlen' wusable' : BitVec 64) (ar' wvec' wstk' wsort' : List (BitVec 32)) m',
      let h' := ((h.set_oom oom').set_wlen wlen').set_wusable wusable'
      let vs' := { vs with arena := ar', watch_vec := wvec', watch_stk := wstk', wsort := wsort' }
      WatchLargeOk h' ar' vs.values vs.level wvec' wstk' wsort' →
      ArenaClausesInv F_cur h.cur_vars.toNat h.arena_len.toNat ar' →
      arenaLargeSrchOk (arenaClauseRefs ar' h.arena_len.toNat) ar' →
      WatchesInv F_cur h.cur_vars.toNat h.arena_len.toNat wlen'.toNat ar' wvec' wstk' →
      (h'.dense_mode = 0#64 → ∀ l < 2 * h.cur_vars.toNat,
        arenaWatchLargePairsOk (arenaClauseRefs ar' h.arena_len.toNat) ar' oom'
          h.cur_vars.toNat l (arenaWatchLargePairs wstk' (watchOff wvec' l) (watchSize wvec' l))) →
      ArenaPermEq h.arena_len.toNat vs.arena ar' →
      (Eq (h'.At hp) ⋆ ArrSet h' watchLargeArrs vs' ⋆ R) m' → Q () m') :
    Q () m := by
  have hoom_eq : h1.set_oom 1#64 = ((h.set_oom 1#64).set_wlen wlen1).set_wusable wu1 := by
    rw [h1_eq, wl_set_oom_comm]
  refine hQ 1#64 wlen1 wu1 ar1 wvec1 wstk1 wsort1 m (by rw [← hoom_eq]; exact { hok1 with })
    ha1 hsrch1 hw1 (fun hdm l hl => by
      have ⟨hnd, hall⟩ := hwat1 (by cases h; exact hdm) l hl
      exact ⟨hnd, fun pr hmem =>
        ⟨(hall pr hmem).1, (hall pr hmem).2.1, fun h1 => by cases h1⟩⟩)
    hperm1 ?_
  rw [← hoom_eq, ← hvs1, ← ArrSet.congr_hdr (h := h1) (h' := h1.set_oom 1#64) rfl,
]
  exact hm

private theorem wl_push_pre {F_cur : List (List Nat)}
    {hp p : BitVec 64} {h h1 : FullHdr} {vs : ArrVals} {R : Mem 64 → Prop}
    {wlen1 wu1 : BitVec 64} {arS wvec1 wstk1 wsort1 : List (BitVec 32)} {m : Mem 64}
    {lit w0 : BitVec 32} (B : Nat → Nat) {Q : Tup Val [.bool] → Mem 64 → Prop}
    {X : String → (as : List Ty) → Tup Val as → Mem 64 → Prop}
    (h1_eq : h1 = (h.set_wlen wlen1).set_wusable wu1)
    (hok1 : WatchLargeOk h1 arS vs.values vs.level wvec1 wstk1 wsort1)
    (hw1 : WatchesInv F_cur h.cur_vars.toNat h.arena_len.toNat wlen1.toNat arS wvec1 wstk1)
    (hwat1 : h.dense_mode = 0#64 → ∀ l < 2 * h.cur_vars.toNat,
      arenaWatchLargePairsOk (arenaClauseRefs arS h.arena_len.toNat) arS h.oom h.cur_vars.toNat l
        (arenaWatchLargePairs wstk1 (watchOff wvec1 l) (watchSize wvec1 l)))
    (hlt1 : ∀ l < 2 * h.cur_vars.toNat,
      ∀ pr ∈ arenaWatchLargePairs wstk1 (watchOff wvec1 l) (watchSize wvec1 l), pr.2.toNat < B l)
    (hBlit : B lit.toNat ≤ p.toNat)
    (hp32 : (p.setWidth 32).toNat = p.toNat) (hp_lt : p.toNat < 0x80000000)
    (hpS : p.toNat ∈ arenaClauseRefs arS h.arena_len.toNat)
    (hw0_lt : w0.toNat < 2 * h.cur_vars.toNat)
    (hlit_slot : (arS[p.toNat + 3]?.getD 0#32).toNat = lit.toNat ∨
      (arS[p.toNat + 4]?.getD 0#32).toNat = lit.toNat)
    (hm : (Eq (h1.At hp) ⋆ ArrSet h1 watchLargeArrs
      { vs with arena := arS, watch_vec := wvec1, watch_stk := wstk1, wsort := wsort1 } ⋆
      R) m)
    (hK : ∀ (ok : Bool) (wlen2 wu2 : BitVec 64) (wvec2 wstk2 wsort2 : List (BitVec 32))
      (m2 : Mem 64),
      let h2 := (h.set_wlen wlen2).set_wusable wu2
      WatchLargeOk h2 arS vs.values vs.level wvec2 wstk2 wsort2 →
      WatchesInv F_cur h.cur_vars.toNat h.arena_len.toNat wlen2.toNat arS wvec2 wstk2 →
      (h.dense_mode = 0#64 → ∀ l < 2 * h.cur_vars.toNat,
        arenaWatchLargePairsOk (arenaClauseRefs arS h.arena_len.toNat) arS h.oom
          h.cur_vars.toNat l (arenaWatchLargePairs wstk2 (watchOff wvec2 l) (watchSize wvec2 l))) →
      (∀ l < 2 * h.cur_vars.toNat,
        ∀ pr ∈ arenaWatchLargePairs wstk2 (watchOff wvec2 l) (watchSize wvec2 l),
          pr.2.toNat < (if ok = true ∧ l = lit.toNat then p.toNat + 1 else B l)) →
      (Eq (h2.At hp) ⋆ ArrSet h2 watchLargeArrs
        { vs with arena := arS, watch_vec := wvec2, watch_stk := wstk2, wsort := wsort2 } ⋆
        R) m2 → Q (ok, ()) m2) :
    pushWatchImplRewatchSpec
      (hp, lit, w0 &&& 0x7FFFFFFF#32, p.setWidth 32, 2#32, ()) m Q X := by
  have h1_cv := congrArg FullHdr.cur_vars h1_eq; have h1_al := congrArg FullHdr.arena_len h1_eq
  have h1_wl := congrArg FullHdr.wlen h1_eq; have h1_dm := congrArg FullHdr.dense_mode h1_eq
  have h1_oom := congrArg FullHdr.oom h1_eq
  have hp32_ne : p.setWidth 32 ≠ 0xFFFFFFFF#32 := by
    intro heq; have : (p.setWidth 32).toNat = 0xFFFFFFFF := by rw [heq]; rfl
    rw [hp32] at this; omega
  let vs1 := { vs with arena := arS, watch_vec := wvec1, watch_stk := wstk1, wsort := wsort1 }
  have hb1 : WatchHdrBounds h1 := ⟨hok1.max_vars_lt, hok1.wcap_lt, hok1.cur_vars_le, hok1.wlen_le⟩
  refine ⟨h1, vs1, R, hb1, wl_arrLensOk_of_ok hok1,
    (by rw [h1_cv, h1_wl]; exact hw1.layout), (fun h_c => by cases h_c),
    (fun _ => ⟨(bv32_mask_7fffffff_basic _).2, hp32_ne⟩), hm, ?_⟩
  intro ok2 wvec2 wstk2 wsort2 wlen2 wu2 m2 _ _ hb2 hlen2 hlay2 hoth hok hfail hm2
  let h2 := pushWatchHdr h1 wlen2 wu2
  have h2_eq : h2 = (h.set_wlen wlen2).set_wusable wu2 := by
    dsimp only [h2]; rw [h1_eq]; cases h; rfl
  have hpost2 : PushWatchPost h1 wvec1 wstk1 lit (w0 &&& 0x7FFFFFFF#32) (p.setWidth 32)
      2#32 ok2 wlen2 wvec2 wstk2 wsort2 :=
    ⟨hb2.wlen_le, hlen2 .watch_vec (by decide), hlen2 .watch_stk (by decide),
      hlen2 .wsort (by decide), hlay2, hoth, hok, fun hf => (hfail hf).1⟩
  have hw2 := wl_watchesInv_of_push (h := h1) (by rwa [h1_cv, h1_al, h1_wl]) hpost2
    (bv32_mask_7fffffff_basic _).1 (by rw [hp32]; omega) (by rw [h1_al, hp32]; exact hpS)
  rw [h1_cv, h1_al] at hw2
  have hok2 : WatchLargeOk ((h.set_wlen wlen2).set_wusable wu2) arS vs.values vs.level
      wvec2 wstk2 wsort2 := by
    have hh2_eq : h2 = { h1 with wlen := wlen2, wusable := wu2 } := by cases h1; rfl
    rw [← h2_eq, hh2_eq]
    exact { hok1 with wlen_le := hpost2.1, wvec_len := hpost2.2.1, wstk_len := hpost2.2.2.1,
                      wsort_len := hpost2.2.2.2.1 }
  have hw0_m_lt : (w0 &&& 0x7FFFFFFF#32).toNat < 2 * h1.cur_vars.toNat := by
    rw [h1_cv, BitVec.toNat_and]; exact Nat.lt_of_le_of_lt Nat.and_le_left hw0_lt
  obtain ⟨hwat2, hlt2⟩ := wl_watchPairs_of_push (h := h1) (p := p.toNat) B
    (by rwa [h1_cv, h1_al, h1_wl]) (by rw [h1_dm, h1_al, h1_oom, h1_cv]; exact hwat1)
    (fun l hl pr hmem => hlt1 l (h1_cv ▸ hl) pr hmem) hBlit hpost2
    (bv32_mask_7fffffff_basic _).1 hw0_m_lt hp32 (by rw [h1_al]; exact hpS) hlit_slot
  rw [h1_dm, h1_al, h1_oom, h1_cv] at hwat2; rw [h1_cv] at hlt2
  exact hK ok2 wlen2 wu2 wvec2 wstk2 wsort2 m2 hok2 hw2 hwat2 hlt2 (by rw [← h2_eq]; exact hm2)

private noncomputable def wlPushClauseAst
    (hp arenaPtr p : BitVec 64) (J : Cont []) : Expr Val Cont [] :=
  Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var p, Arg.imm 1, ()) }
    fun p_26 =>
  Expr.let_ { sig := [i64, i64], code := OpCode.mul i64, args := (Arg.var p_26.fst, Arg.imm 4, ()) }
    fun p_27 =>
  Expr.let_
    { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var arenaPtr, Arg.var p_27.fst, ()) }
    fun p_28 =>
  Expr.store (t := i32) (Arg.imm 2) (Arg.var p_28.fst)
    (Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var p, Arg.imm 3, ()) }
      fun p_29 =>
    Expr.let_
      { sig := [i64, i64], code := OpCode.mul i64, args := (Arg.var p_29.fst, Arg.imm 4, ()) }
      fun p_30 =>
    Expr.let_
      { sig := [i64, i64], code := OpCode.add i64,
        args := (Arg.var arenaPtr, Arg.var p_30.fst, ()) } fun p_31 =>
    Expr.load i32 (Arg.var p_31.fst) fun ld_8 =>
    Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var p, Arg.imm 4, ()) }
      fun p_32 =>
    Expr.let_
      { sig := [i64, i64], code := OpCode.mul i64, args := (Arg.var p_32.fst, Arg.imm 4, ()) }
      fun p_33 =>
    Expr.let_
      { sig := [i64, i64], code := OpCode.add i64,
        args := (Arg.var arenaPtr, Arg.var p_33.fst, ()) } fun p_34 =>
    Expr.load i32 (Arg.var p_34.fst) fun ld =>
    Expr.group (fun (_ : Tup Cont [[]]) => Blocks.cons (fun (_ : Tup Val []) =>
      Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var hp, Arg.imm 760, ()) }
        fun p => Expr.store (t := i64) (Arg.imm 1) (Arg.var p.fst) (Expr.ret ())) Blocks.nil)
      fun (Js_3 : Tup Cont [[]]) =>
    Expr.let_
      { sig := [i32, i32], code := OpCode.and i32, args := (Arg.var ld, Arg.imm 2147483647, ()) }
      fun p_35 =>
    Expr.let_ { sig := [i64], code := OpCode.trunc 64 32, args := (Arg.var p, ()) } fun p_36 =>
    Expr.call (as := [i64, i32, i32, i32, i32]) (bs := [.bool]) "kissat_push_watch_impl"
      (Arg.var hp, Arg.var ld_8, Arg.var p_35.fst, Arg.var p_36.fst, Arg.imm 2, ())
      fun (p_37 : Tup Val [.bool]) =>
    Expr.jnz (Arg.var p_37.fst)
      (Expr.let_
        { sig := [i32, i32], code := OpCode.and i32,
          args := (Arg.var ld_8, Arg.imm 2147483647, ()) } fun p_38 =>
      Expr.let_ { sig := [i64], code := OpCode.trunc 64 32, args := (Arg.var p, ()) } fun p_39 =>
      Expr.call (as := [i64, i32, i32, i32, i32]) (bs := [.bool]) "kissat_push_watch_impl"
        (Arg.var hp, Arg.var ld, Arg.var p_38.fst, Arg.var p_39.fst, Arg.imm 2, ())
        fun (p_40 : Tup Val [.bool]) =>
      Expr.jnz (Arg.var p_40.fst) (Expr.jump J ()) (Expr.jump Js_3.fst ()))
      (Expr.jump Js_3.fst ()))

set_option framecalc.foldPk false in
private theorem wl_push_clause_wp (Γ : Env)
    (hPush : Γ.Has "kissat_push_watch_impl" pushWatchImplRewatchSpec)
    (Q : Post []) (X : XPost) (F_cur : List (List Nat)) (hp p : BitVec 64)
    (h hL : FullHdr) (vs : ArrVals) (R : Mem 64 → Prop)
    (wlenL wuL : BitVec 64) (arR wvecL wstkL wsortL : List (BitVec 32)) (J : Cont []) (mR : Mem 64)
    (hhL : hL = (h.set_wlen wlenL).set_wusable wuL)
    (hokR : WatchLargeOk hL arR vs.values vs.level wvecL wstkL wsortL)
    (haR : ArenaClausesInv F_cur h.cur_vars.toNat h.arena_len.toNat arR)
    (hwR : WatchesInv F_cur h.cur_vars.toNat h.arena_len.toNat wlenL.toNat arR wvecL wstkL)
    (hwiR : WLWatchInv hL arR wvecL wstkL p.toNat)
    (hpermR : ArenaPermEq h.arena_len.toNat vs.arena arR)
    (hpR : p.toNat ∈ arenaClauseRefs arR h.arena_len.toNat)
    (hngR : arenaClauseGarb arR p.toNat = false)
    (hmR : (Eq (hL.At hp) ⋆ array (t := i32) h.arena arR ⋆ array (t := i8) h.values vs.values ⋆
      array (t := i32) h.level vs.level ⋆ array (t := i32) h.watch_vec wvecL ⋆
      array (t := i32) h.watch_stk wstkL ⋆ array (t := i32) h.wsort wsortL ⋆ R) mR)
    (hJ : ∀ m', WLBase F_cur hp h vs R (p.toNat + 1) m' → J () m')
    (hQ : ∀ (oom' wlen' wusable' : BitVec 64) (ar' wvec' wstk' wsort' : List (BitVec 32)) m',
      let h' := ((h.set_oom oom').set_wlen wlen').set_wusable wusable'
      let vs' := { vs with arena := ar', watch_vec := wvec', watch_stk := wstk', wsort := wsort' }
      WatchLargeOk h' ar' vs.values vs.level wvec' wstk' wsort' →
      ArenaClausesInv F_cur h.cur_vars.toNat h.arena_len.toNat ar' →
      arenaLargeSrchOk (arenaClauseRefs ar' h.arena_len.toNat) ar' →
      WatchesInv F_cur h.cur_vars.toNat h.arena_len.toNat wlen'.toNat ar' wvec' wstk' →
      (h'.dense_mode = 0#64 → ∀ l < 2 * h.cur_vars.toNat,
        arenaWatchLargePairsOk (arenaClauseRefs ar' h.arena_len.toNat) ar' oom'
          h.cur_vars.toNat l (arenaWatchLargePairs wstk' (watchOff wvec' l) (watchSize wvec' l))) →
      ArenaPermEq h.arena_len.toNat vs.arena ar' →
      (Eq (h'.At hp) ⋆ ArrSet h' watchLargeArrs vs' ⋆ R) m' → Q () m') :
    wp Γ Q X (wlPushClauseAst hp h.arena p J) mR := by
  have hcfgL : h.CfgEq hL := by rw [hhL]; rfl
  have hL_al : hL.arena_len = h.arena_len := by rw [hhL]; rfl
  have hL_ac : hL.arena_cap = h.arena_cap := by rw [hhL]; rfl
  have hL_cv : hL.cur_vars = h.cur_vars := by rw [hhL]; rfl
  have hL_wl : hL.wlen = wlenL := by rw [hhL]; rfl
  have hL_dm : hL.dense_mode = h.dense_mode := by rw [hhL]; rfl
  have hL_oom : hL.oom = h.oom := by rw [hhL]; rfl
  have hac_lt := hokR.arena_cap_lt; have hal_le := hokR.arena_len_le
  rw [hL_ac] at hac_lt; rw [hL_al, hL_ac] at hal_le
  have hwf := haR.refs_wf p.toNat hpR; have hac := hac_lt; unfold dimacsBound at hac
  have hidx1 : ((p + 1#64) * 4#64).toNat / 4 = p.toNat + 1 := idx_add_mul4 p 1 (by omega)
  have hidx3 : ((p + 3#64) * 4#64).toNat / 4 = p.toNat + 3 := idx_add_mul4 p 3 (by omega)
  have hidx4 : ((p + 4#64) * 4#64).toNat / 4 = p.toNat + 4 := idx_add_mul4 p 4 (by omega)
  have harR_len : arR.length = h.arena_cap.toNat := by rw [← hL_ac]; exact hokR.ar_len
  have hp32 : (p.setWidth 32).toNat = p.toNat := bv64_setWidth32_toNat (by omega)
  unfold WLWatchInv at hwiR; rw [hL_al, hL_cv, hL_dm, hL_oom] at hwiR
  obtain ⟨hokS, haS, hwS, hwiS, hpermS, hpS, hszS, hngS⟩ := wl_set_search_pres (h := hL) hokR
      (by rwa [hL_cv, hL_al]) (by rwa [hL_cv, hL_al, hL_wl])
      (by unfold WLWatchInv; rw [hL_al, hL_dm, hL_cv, hL_oom]; exact hwiR)
      (by rwa [hL_al]) (by rwa [hL_al])
  rw [hL_cv, hL_al] at haS hwS; rw [hL_wl] at hwS; rw [hL_al] at hpermS hpS
  unfold WLWatchInv at hwiS; rw [hL_al, hL_dm, hL_cv, hL_oom] at hwiS
  have hngS' : arenaClauseGarb (arR.set (p.toNat + 1) 2#32) p.toNat = false := by
    rw [hngS]; exact hngR
  obtain ⟨hndS, hsrchS, hwatS, hltS⟩ := hwiS
  let arS := arR.set (p.toNat + 1) 2#32
  have harS_len : arS.length = h.arena_cap.toNat := by simp [arS, harR_len]
  have hbdS : p.toNat + 3 + arenaClauseSize arS p.toNat ≤ arS.length := by rw [hszS]; omega
  have hsz3S : 3 ≤ arenaClauseSize arS p.toNat := (haS.refs_wf p.toNat hpS).2.1
  let ld_8 := arS[((p + 3#64) * 4#64).toNat / 4]'(by rw [hidx3]; omega)
  let ld := arS[((p + 4#64) * 4#64).toNat / 4]'(by rw [hidx4]; omega)
  have hld8_eq : arS[p.toNat + 3]?.getD 0#32 = ld_8 := by
    dsimp only [ld_8]; simp only [hidx3]; rw [List.getElem?_eq_getElem (by omega)]; rfl
  have hld_eq : arS[p.toNat + 4]?.getD 0#32 = ld := by
    dsimp only [ld]; simp only [hidx4]; rw [List.getElem?_eq_getElem (by omega)]; rfl
  have hld8_lt : ld_8.toNat < 2 * h.cur_vars.toNat := by
    have h0 := wl_lit_lt_of_idx haS hpS hngS' hbdS (k := 0) (by omega)
    have hget0 : arS[p.toNat + 3 + 0]'(by omega) = ld_8 := by dsimp only [ld_8]; congr 1; omega
    exact hget0 ▸ h0
  have hld_lt : ld.toNat < 2 * h.cur_vars.toNat := by
    have h1 := wl_lit_lt_of_idx haS hpS hngS' hbdS (k := 1) (by omega)
    have hget1 : arS[p.toNat + 3 + 1]'(by omega) = ld := by dsimp only [ld]; congr 1; omega
    exact hget1 ▸ h1
  have hne_lits : ld.toNat ≠ ld_8.toNat := by
    have hnd_p := hndS p.toNat hpS hngS'
    have h0_eq : ((arenaClauseLits arS p.toNat).map (· / 2))[0]? = some (ld_8.toNat / 2) := by
      unfold arenaClauseLits
      rw [List.getElem?_map, List.getElem?_map, List.getElem?_take, ite_eq_left (by omega),
        List.getElem?_drop, Nat.add_zero]
      have hg0 : arS[p.toNat + 3]? = some ld_8 := by
        rw [List.getElem?_eq_getElem (by omega), Option.some_inj, ← hld8_eq,
          List.getElem?_eq_getElem (by omega)]; rfl
      rw [hg0]; rfl
    have h1_eq : ((arenaClauseLits arS p.toNat).map (· / 2))[1]? = some (ld.toNat / 2) := by
      unfold arenaClauseLits
      rw [List.getElem?_map, List.getElem?_map, List.getElem?_take, ite_eq_left (by omega),
        List.getElem?_drop]
      have hg1 : arS[p.toNat + 3 + 1]? = some ld := by
        rw [show p.toNat + 3 + 1 = p.toNat + 4 by omega, List.getElem?_eq_getElem (by omega),
          Option.some_inj, ← hld_eq, List.getElem?_eq_getElem (by omega)]; rfl
      rw [hg1]; rfl
    intro heq
    have hlen_l : 1 < ((arenaClauseLits arS p.toNat).map (· / 2)).length := by
      unfold arenaClauseLits; simp only [List.length_map, List.length_take, List.length_drop]; omega
    have h0_pos : 0 < ((arenaClauseLits arS p.toNat).map (· / 2)).length :=
      Nat.lt_trans Nat.zero_lt_one hlen_l
    have hnd_get := (List.pairwise_iff_getElem.mp hnd_p) 0 1 h0_pos hlen_l (by decide)
    have h0_g : some (((arenaClauseLits arS p.toNat).map (· / 2))[0]'h0_pos) =
        some (((arenaClauseLits arS p.toNat).map (· / 2))[1]'hlen_l) := by
      rw [← List.getElem?_eq_getElem h0_pos, ← List.getElem?_eq_getElem hlen_l, h0_eq, h1_eq, heq]
    exact hnd_get (Option.some.inj h0_g)
  unfold wlPushClauseAst
  sym =>
    fsteps_nogrp
    ftactic =>
      let vsS := { vs with arena := arS, watch_vec := wvecL, watch_stk := wstkL, wsort := wsortL }
    fjoin0 (fun mO =>
      ∃ hO wlenO wuO wvecO wstkO wsortO,
        hO = (h.set_wlen wlenO).set_wusable wuO ∧
        WatchLargeOk hO arS vs.values vs.level wvecO wstkO wsortO ∧
        WatchesInv F_cur h.cur_vars.toNat h.arena_len.toNat wlenO.toNat arS wvecO wstkO ∧
        (h.dense_mode = 0#64 → ∀ l < 2 * h.cur_vars.toNat,
          arenaWatchLargePairsOk (arenaClauseRefs arS h.arena_len.toNat) arS h.oom
            h.cur_vars.toNat l
              (arenaWatchLargePairs wstkO (watchOff wvecO l) (watchSize wvecO l))) ∧
        (Eq (hO.At hp) ⋆ ArrSet hO watchLargeArrs
          { vsS with watch_vec := wvecO, watch_stk := wstkO, wsort := wsortO } ⋆ R) mO)
    · fsteps_nogrp
      ftactic =>
        rename_i _ mO hO wlenO wuO wvecO wstkO wsortO hhO hokO hwO hwatO hmO _ _
        exact wl_oom_exit hhO rfl hokO haS hwO hsrchS hwatO hpermS (by framecalc) hQ
    · fsteps_nogrp
      ftactic =>
        rename_i pk hpk _ _ _ _
        have hpk_eq : pk = arS := by rw [hpk, hidx1]
        have hpk_ld8 : ∀ pf, pk[((p + 3#64) * 4#64).toNat / 4]'pf = ld_8 := fun pf =>
          Option.some.inj ((List.getElem?_eq_getElem pf).symm.trans (by
            rw [hpk_eq, List.getElem?_eq_getElem (by rw [hidx3]; omega)]))
        have hpk_ld : ∀ pf, pk[((p + 4#64) * 4#64).toNat / 4]'pf = ld := fun pf =>
          Option.some.inj ((List.getElem?_eq_getElem pf).symm.trans (by
            rw [hpk_eq, List.getElem?_eq_getElem (by rw [hidx4]; omega)]))
        refine wp_call_of_spec _ _ (hPush _ _ _ X ?_)
        refine wl_push_pre (R := R) (fun _ => p.toNat) hhL hokS hwS hwatS hltS (Nat.le_refl _)
          hp32 (by omega) hpS ?_ ?_
          (by dsimp only [Arg.val]; refine wl_mem_to_arrSet hcfgL ?_
              rw [← hidx1]; framecalc) ?_
        · rw [hpk_ld]; exact hld_lt
        · dsimp only [Arg.val]; rw [hpk_ld8]; exact Or.inl (by rw [hld8_eq])
        intro ok1 wlen1 wu1 wvec1 wstk1 wsort1 m1 h1 hok1 hw1 hwat1 hlt1 hm1
        rw [← wlHdrBox_eq] at hm1
        sym =>
          fsteps_nogrp
          · ftactic =>
              refine wp_call_of_spec _ _ (hPush _ m1 _ X ?_)
              refine wl_push_pre (R := R) (h1 := h1) _ rfl hok1 hw1 hwat1 hlt1 ?_
                hp32 (by omega) hpS ?_ ?_ hm1 ?_
              · dsimp only [Arg.val]; rw [hpk_ld, hpk_ld8]; simp [hne_lits]
              · rw [hpk_ld8]; exact hld8_lt
              · dsimp only [Arg.val]; rw [hpk_ld]; exact Or.inr (by rw [hld_eq])
              intro ok2 wlen2 wu2 wvec2 wstk2 wsort2 m2 h2 hok2 hw2 hwat2 hlt2 hm2
              rw [← wlHdrBox_eq] at hm2
              sym =>
                fsteps_nogrp
                · ftactic =>
                    have hlt2' : ∀ l < 2 * h.cur_vars.toNat,
                        ∀ pr ∈ arenaWatchLargePairs wstk2 (watchOff wvec2 l) (watchSize wvec2 l),
                          pr.2.toNat < p.toNat + 1 := fun l hl pr hmem => by
                      have := hlt2 l hl pr hmem
                      dsimp only [Arg.val] at this; rw [hpk_ld, hpk_ld8] at this
                      by_cases hc2 : ok2 = true ∧ l = ld.toNat
                      · simp only [hc2] at this; exact this
                      · simp only [hc2, ite_false] at this
                        by_cases hc1 : ok1 = true ∧ l = ld_8.toNat
                        · simp only [hc1] at this; exact this
                        · simp only [hc1, ite_false] at this; omega
                    exact ⟨h2, wlen2, wu2, arS, wvec2, wstk2, wsort2, rfl, hok2,
                      haS, hw2, ⟨hndS, hsrchS, hwat2, hlt2'⟩, hpermS,
                      wl_mem_from_arrSet rfl hm2⟩
                · ftactic =>
                    exact ⟨h2, wlen2, wu2, wvec2, wstk2, wsort2, rfl, hok2, hw2, hwat2, hm2⟩
          · ftactic => exact ⟨h1, wlen1, wu1, wvec1, wstk1, wsort1, rfl, hok1, hw1, hwat1, hm1⟩

private noncomputable def wlRank1Ast
    (arenaPtr valsPtr lvlPtr p : BitVec 64) (szv ii : BitVec 32)
    (tail : Expr Val Cont []) : Expr Val Cont [] := Expr.let_
    { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var p, Arg.imm 3, ()) } fun p_1 =>
  Expr.let_ { sig := [i64, i64], code := OpCode.mul i64, args := (Arg.var p_1.fst, Arg.imm 4, ()) }
    fun p_2 =>
  Expr.let_
    { sig := [i64, i64], code := OpCode.add i64,
      args := (Arg.var arenaPtr, Arg.var p_2.fst, ()) } fun p_3 =>
  Expr.load i32 (Arg.var p_3.fst) fun ld3 =>
  Expr.let_ { sig := [i32], code := OpCode.zext 32 64, args := (Arg.var ld3, ()) } fun p_4 =>
  Expr.let_
    { sig := [i64, i64], code := OpCode.add i64,
      args := (Arg.var valsPtr, Arg.var p_4.fst, ()) } fun p_5 =>
  Expr.load i8 (Arg.var p_5.fst) fun v3 =>
  Expr.let_ { sig := [i32], code := OpCode.trunc 32 8, args := (Arg.imm 0, ()) } fun p_6 =>
  Expr.let_ { sig := [i8], code := OpCode.sext 8 32, args := (Arg.var v3, ()) } fun p_7 =>
  Expr.let_ { sig := [i8], code := OpCode.sext 8 32, args := (Arg.var p_6.fst, ()) } fun p_8 =>
  Expr.let_
    { sig := [i32, i32], code := OpCode.cmp .sge i32 Ty.bool rfl,
      args := (Arg.var p_7.fst, Arg.var p_8.fst, ()) } fun p_sie =>
  Expr.group
    (fun (_ : Tup Cont [[i32, i32]]) =>
      Blocks.cons
        (fun (p_10 : Tup Val [i32, i32]) =>
          Expr.group
            (fun (_ : Tup Cont [[]]) =>
              Blocks.cons (fun (_ : Tup Val []) => tail) Blocks.nil)
            fun (Js_s : Tup Cont [[]]) =>
          Expr.let_
            { sig := [i32, i32], code := OpCode.cmp .ne i32 Ty.bool rfl,
              args := (Arg.var p_10.snd.fst, Arg.imm 1, ()) } fun p_27 =>
          Expr.jnz (Arg.var p_27.fst)
            (Expr.let_
              { sig := [i64, i64], code := OpCode.add i64,
                args := (Arg.var p, Arg.imm 4, ()) } fun p_28 =>
            Expr.let_
              { sig := [i64, i64], code := OpCode.mul i64,
                args := (Arg.var p_28.fst, Arg.imm 4, ()) } fun p_29 =>
            Expr.let_
              { sig := [i64, i64], code := OpCode.add i64,
                args := (Arg.var arenaPtr, Arg.var p_29.fst, ()) } fun p_30 =>
            Expr.load i32 (Arg.var p_30.fst) fun ld_10 =>
            Expr.let_
              { sig := [i64, i64], code := OpCode.add i64,
                args := (Arg.var p, Arg.imm 4, ()) } fun p_31 =>
            Expr.let_
              { sig := [i64, i64], code := OpCode.mul i64,
                args := (Arg.var p_31.fst, Arg.imm 4, ()) } fun p_32 =>
            Expr.let_
              { sig := [i64, i64], code := OpCode.add i64,
                args := (Arg.var arenaPtr, Arg.var p_32.fst, ()) } fun p_33 =>
            Expr.let_
              { sig := [i64, i64], code := OpCode.add i64,
                args := (Arg.var p, Arg.imm 3, ()) } fun p_34 =>
            Expr.let_
              { sig := [i32], code := OpCode.zext 32 64,
                args := (Arg.var p_10.snd.fst, ()) } fun p_35 =>
            Expr.let_
              { sig := [i64, i64], code := OpCode.add i64,
                args := (Arg.var p_34.fst, Arg.var p_35.fst, ()) } fun p_36 =>
            Expr.let_
              { sig := [i64, i64], code := OpCode.mul i64,
                args := (Arg.var p_36.fst, Arg.imm 4, ()) } fun p_37 =>
            Expr.let_
              { sig := [i64, i64], code := OpCode.add i64,
                args := (Arg.var arenaPtr, Arg.var p_37.fst, ()) } fun p_38 =>
            Expr.load i32 (Arg.var p_38.fst) fun ld_11 =>
            Expr.store (Arg.var ld_11) (Arg.var p_33.fst)
              (Expr.let_
                { sig := [i64, i64], code := OpCode.add i64,
                  args := (Arg.var p, Arg.imm 3, ()) } fun p_39 =>
              Expr.let_
                { sig := [i32], code := OpCode.zext 32 64,
                  args := (Arg.var p_10.snd.fst, ()) } fun p_a =>
              Expr.let_
                { sig := [i64, i64], code := OpCode.add i64,
                  args := (Arg.var p_39.fst, Arg.var p_a.fst, ()) } fun p_b =>
              Expr.let_
                { sig := [i64, i64], code := OpCode.mul i64,
                  args := (Arg.var p_b.fst, Arg.imm 4, ()) } fun p_c =>
              Expr.let_
                { sig := [i64, i64], code := OpCode.add i64,
                  args := (Arg.var arenaPtr, Arg.var p_c.fst, ()) } fun p_d =>
              Expr.store (Arg.var ld_10) (Arg.var p_d.fst) (Expr.jump Js_s.fst ())))
            (Expr.jump Js_s.fst ()))
        Blocks.nil) fun Js_out =>
  Expr.group
    (fun (_ : Tup Cont [[]]) =>
      Blocks.cons
        (fun (_ : Tup Val []) =>
          Expr.let_
            { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var p, Arg.imm 4, ()) }
            fun p_1 =>
          Expr.let_
            { sig := [i64, i64], code := OpCode.mul i64,
              args := (Arg.var p_1.fst, Arg.imm 4, ()) } fun p_2 =>
          Expr.let_
            { sig := [i64, i64], code := OpCode.add i64,
              args := (Arg.var arenaPtr, Arg.var p_2.fst, ()) } fun p_3 =>
          Expr.load i32 (Arg.var p_3.fst) fun ld_9 =>
          Expr.call (as := [i64, i64, i32]) (bs := [i64]) "kissat_collect_lit_rank"
            (Arg.var valsPtr, Arg.var lvlPtr, Arg.var ld_9, ()) fun (p_r : Tup Val [i64]) =>
          Expr.group
            (fun (_ : Tup Cont [[i32, i32, i64]]) =>
              Blocks.cons
                (fun (p_e : Tup Val [i32, i32, i64]) =>
                  Expr.jump Js_out.fst (Arg.var p_e.fst, Arg.var p_e.snd.fst, ()))
                Blocks.nil) fun (Js_exit : Tup Cont [[i32, i32, i64]]) =>
          Expr.group
            (fun (Js_4 : Tup Cont [[i32, i32, i64]]) =>
              Blocks.cons
                (fun (p_4 : Tup Val [i32, i32, i64]) =>
                  Expr.let_
                    { sig := [i32, i32], code := OpCode.cmp .ult i32 Ty.bool rfl,
                      args := (Arg.var p_4.fst, Arg.var szv, ()) } fun p_26 =>
                  Expr.jnz (Arg.var p_26.fst)
                    (Expr.let_
                      { sig := [i64, i64], code := OpCode.add i64,
                        args := (Arg.var p, Arg.imm 3, ()) } fun p_27 =>
                    Expr.let_
                      { sig := [i32], code := OpCode.zext 32 64,
                        args := (Arg.var p_4.fst, ()) } fun p_28 =>
                    Expr.let_
                      { sig := [i64, i64], code := OpCode.add i64,
                        args := (Arg.var p_27.fst, Arg.var p_28.fst, ()) } fun p_29 =>
                    Expr.let_
                      { sig := [i64, i64], code := OpCode.mul i64,
                        args := (Arg.var p_29.fst, Arg.imm 4, ()) } fun p_30 =>
                    Expr.let_
                      { sig := [i64, i64], code := OpCode.add i64,
                        args := (Arg.var arenaPtr, Arg.var p_30.fst, ()) } fun p_31 =>
                    Expr.load i32 (Arg.var p_31.fst) fun ld =>
                    Expr.group
                      (fun (_ : Tup Cont [[]]) =>
                        Blocks.cons
                          (fun (_ : Tup Val []) =>
                            Expr.call (as := [i64, i64, i32]) (bs := [i64])
                              "kissat_collect_lit_rank"
                              (Arg.var valsPtr, Arg.var lvlPtr, Arg.var ld, ())
                              fun (p_32 : Tup Val [i64]) =>
                            Expr.group
                              (fun (_ : Tup Cont [[i32, i64]]) =>
                                Blocks.cons
                                  (fun (p_33 : Tup Val [i32, i64]) =>
                                    Expr.let_
                                      { sig := [i32, i32], code := OpCode.add i32,
                                        args := (Arg.var p_4.fst, Arg.imm 1, ()) } fun p_n =>
                                    Expr.jump Js_4.fst (Arg.var p_n.fst, Arg.var p_33.fst,
                                      Arg.var p_33.snd.fst, ()))
                                  Blocks.nil) fun (Js : Tup Cont [[i32, i64]]) =>
                            Expr.let_
                              { sig := [i64, i64], code := OpCode.cmp .ugt i64 Ty.bool rfl,
                                args := (Arg.var p_32.fst, Arg.var p_4.snd.snd.fst, ()) }
                              fun p_33 =>
                            Expr.jnz (Arg.var p_33.fst)
                              (Expr.jump Js.fst (Arg.var p_4.fst, Arg.var p_32.fst, ()))
                              (Expr.jump Js.fst
                                (Arg.var p_4.snd.fst, Arg.var p_4.snd.snd.fst, ())))
                          Blocks.nil) fun (Js_nb : Tup Cont [[]]) =>
                    Expr.jnz (Arg.var p_sie.fst)
                      (Expr.let_
                        { sig := [i32], code := OpCode.zext 32 64,
                          args := (Arg.var ld, ()) } fun p_l =>
                      Expr.let_
                        { sig := [i64, i64], code := OpCode.add i64,
                          args := (Arg.var valsPtr, Arg.var p_l.fst, ()) } fun p_vl =>
                      Expr.load i8 (Arg.var p_vl.fst) fun vi =>
                      Expr.let_
                        { sig := [i32], code := OpCode.trunc 32 8,
                          args := (Arg.imm 0, ()) } fun p_z =>
                      Expr.let_
                        { sig := [i8], code := OpCode.sext 8 32,
                          args := (Arg.var vi, ()) } fun p_vi =>
                      Expr.let_
                        { sig := [i8], code := OpCode.sext 8 32,
                          args := (Arg.var p_z.fst, ()) } fun p_vz =>
                      Expr.let_
                        { sig := [i32, i32], code := OpCode.cmp .sge i32 Ty.bool rfl,
                          args := (Arg.var p_vi.fst, Arg.var p_vz.fst, ()) } fun p_ge =>
                      Expr.jnz (Arg.var p_ge.fst)
                        (Expr.jump Js_exit.fst
                          (Arg.var p_4.fst, Arg.var p_4.fst, Arg.var p_4.snd.snd.fst, ()))
                        (Expr.jump Js_nb.fst ()))
                      (Expr.jump Js_nb.fst ()))
                    (Expr.jump Js_exit.fst
                      (Arg.var p_4.fst, Arg.var p_4.snd.fst, Arg.var p_4.snd.snd.fst, ())))
                Blocks.nil) fun Js =>
          Expr.jump Js.fst (Arg.imm 2, Arg.imm 1, Arg.var p_r.fst, ()))
        Blocks.nil) fun (Js_if : Tup Cont [[]]) =>
  Expr.jnz (Arg.var p_sie.fst)
    (Expr.let_
      { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var p, Arg.imm 4, ()) } fun p_1 =>
    Expr.let_
      { sig := [i64, i64], code := OpCode.mul i64, args := (Arg.var p_1.fst, Arg.imm 4, ()) }
      fun p_2 =>
    Expr.let_
      { sig := [i64, i64], code := OpCode.add i64,
        args := (Arg.var arenaPtr, Arg.var p_2.fst, ()) } fun p_3 =>
    Expr.load i32 (Arg.var p_3.fst) fun ld4 =>
    Expr.let_ { sig := [i32], code := OpCode.zext 32 64, args := (Arg.var ld4, ()) } fun p_4 =>
    Expr.let_
      { sig := [i64, i64], code := OpCode.add i64,
        args := (Arg.var valsPtr, Arg.var p_4.fst, ()) } fun p_5 =>
    Expr.load i8 (Arg.var p_5.fst) fun v4 =>
    Expr.let_ { sig := [i32], code := OpCode.trunc 32 8, args := (Arg.imm 0, ()) } fun p_6 =>
    Expr.let_ { sig := [i8], code := OpCode.sext 8 32, args := (Arg.var v4, ()) } fun p_7 =>
    Expr.let_ { sig := [i8], code := OpCode.sext 8 32, args := (Arg.var p_6.fst, ()) } fun p_8 =>
    Expr.let_
      { sig := [i32, i32], code := OpCode.cmp .slt i32 Ty.bool rfl,
        args := (Arg.var p_7.fst, Arg.var p_8.fst, ()) } fun p_lt =>
    Expr.jnz (Arg.var p_lt.fst) (Expr.jump Js_if.fst ())
      (Expr.jump Js_out.fst (Arg.var ii, Arg.imm 1, ())))
    (Expr.jump Js_if.fst ())

private theorem wl_core_mk_rank
    {valsPtr lvlPtr arPtr : BitVec 64} {ar : List (BitVec 32)} {vals : List (BitVec 8)}
    {lvl : List (BitVec 32)} {Rf : Mem 64 → Prop} {m : Mem 64} {idx : Nat}
    {Q : Tup Val [i64] → Mem 64 → Prop}
    {X : String → (as : List Ty) → Tup Val as → Mem 64 → Prop}
    (hlt : idx < ar.length)
    (hvl : (ar[idx]'hlt).toNat < vals.length)
    (hll : (ar[idx]'hlt).toNat / 2 < lvl.length)
    (hm : (array (t := i32) arPtr ar ⋆ array (t := i8) valsPtr vals ⋆
      array (t := i32) lvlPtr lvl ⋆ Rf) m)
    (hK : ∀ r : BitVec 64, Q (r, ()) m) :
    collectLitRankSpec (valsPtr, lvlPtr, ar[idx]'hlt, ()) m Q X :=
  ⟨vals, lvl, array (t := i32) arPtr ar ⋆ Rf, hvl, hll, by framecalc, hK⟩

private theorem wl_rank1_core_wp (Γ : Env)
    (hRank : Γ.Has "kissat_collect_lit_rank" collectLitRankSpec)
    {Q : Post []} {X : XPost}
    {arPtr valsPtr lvlPtr p : BitVec 64} {szv ii : BitVec 32}
    {ar1 : List (BitVec 32)} {vals : List (BitVec 8)} {lvl : List (BitVec 32)}
    {Rf : Mem 64 → Prop} {tail : Expr Val Cont []} {m2 : Mem 64}
    (hsz3 : 3 ≤ szv.toNat)
    (hbd_ar : p.toNat + 3 + szv.toNat ≤ ar1.length)
    (hp_bound : p.toNat + 3 + szv.toNat < 2 ^ 61)
    (hlits_v : ∀ k < szv.toNat, ∀ hk : p.toNat + 3 + k < ar1.length,
      (ar1[p.toNat + 3 + k]'hk).toNat < vals.length)
    (hlits_l : ∀ k < szv.toNat, ∀ hk : p.toNat + 3 + k < ar1.length,
      (ar1[p.toNat + 3 + k]'hk).toNat / 2 < lvl.length)
    (hm1 : (array (t := i32) arPtr ar1 ⋆ array (t := i8) valsPtr vals ⋆
      array (t := i32) lvlPtr lvl ⋆ Rf) m2)
    (hPost : ∀ ar' m',
      (ar' = ar1 ∨ ∃ b : Nat, b < szv.toNat ∧
        ∃ (h1 : p.toNat + 4 < ar1.length) (hb : p.toNat + 3 + b < ar1.length),
          ar' = (ar1.set (p.toNat + 4) (ar1[p.toNat + 3 + b]'hb)).set
            (p.toNat + 3 + b) (ar1[p.toNat + 4]'h1)) →
      (array (t := i32) arPtr ar' ⋆ array (t := i8) valsPtr vals ⋆
        array (t := i32) lvlPtr lvl ⋆ Rf) m' →
      wp Γ Q X tail m') :
    wp Γ Q X (wlRank1Ast arPtr valsPtr lvlPtr p szv ii tail) m2 := by
  have hp3_idx : ((p + 3#64) * 4#64).toNat / 4 = p.toNat + 3 := idx_add_mul4 p 3 (by omega)
  have hp4_idx : ((p + 4#64) * 4#64).toNat / 4 = p.toNat + 4 := idx_add_mul4 p 4 (by omega)
  have hp3_lt : ((p + 3#64) * 4#64).toNat / 4 < ar1.length := by rw [hp3_idx]; omega
  have hp4_lt : ((p + 4#64) * 4#64).toNat / 4 < ar1.length := by rw [hp4_idx]; omega
  have hl0_vlt : ((ar1[((p + 3#64) * 4#64).toNat / 4]'hp3_lt).setWidth 64).toNat <
      vals.length := by
    rw [FC.bv32_setWidth64_toNat]; simpa only [hp3_idx] using hlits_v 0 (by omega) (by omega)
  have hl1_vlt : ((ar1[((p + 4#64) * 4#64).toNat / 4]'hp4_lt).setWidth 64).toNat <
      vals.length := by
    rw [FC.bv32_setWidth64_toNat]; simpa only [hp4_idx] using hlits_v 1 (by omega) (by omega)
  let PostC : Mem 64 → Prop := fun m' => ∃ ar',
    (ar' = ar1 ∨ ∃ b : Nat, b < szv.toNat ∧
      ∃ (h1 : p.toNat + 4 < ar1.length) (hb : p.toNat + 3 + b < ar1.length),
        ar' = (ar1.set (p.toNat + 4) (ar1[p.toNat + 3 + b]'hb)).set
          (p.toNat + 3 + b) (ar1[p.toNat + 4]'h1)) ∧
    (array (t := i32) arPtr ar' ⋆ array (t := i8) valsPtr vals ⋆
      array (t := i32) lvlPtr lvl ⋆ Rf) m'
  unfold wlRank1Ast
  sym =>
    fsteps_nogrp
    ftactic =>
      fjoin_same (fun (_, i1, ()) => i1.toNat < szv.toNat)
      · rename_i _ hi1_lt
        fjoin0 PostC
        · rename_i _ mP arP hrelP hmP
          exact hPost arP mP hrelP hmP
        · sym =>
            fsteps_nogrp
            · ftactic =>
                have h3i1 := idx_add3_zext_mul4 p i1 (by omega)
                refine ⟨_, Or.inr ⟨i1.toNat, hi1_lt, by omega, by omega, rfl⟩, ?_⟩
                simp only [hp4_idx, h3i1] at *; framecalc
            · ftactic => exact ⟨ar1, Or.inl rfl, hm1⟩
      · fjoin0_same
        · sym =>
            fsteps_nogrp
            ftactic =>
              refine wp_call_of_spec _ _ (hRank _ m2 _ X ?_)
              refine wl_core_mk_rank hp4_lt
                (by simpa only [hp4_idx] using hlits_v 1 (by omega) (by omega))
                (by simpa only [hp4_idx] using hlits_l 1 (by omega) (by omega)) hm1 (fun r1 => ?_)
              fjoin_same (fun (_, ib, _, ()) => ib.toNat < szv.toNat)
              · assumption
              · floop_inv
                  (inv := fun (jj, i1, _, ()) => i1.toNat < szv.toNat ∧ jj.toNat ≤ szv.toNat)
                  (μ := fun (jj, _, _, ()) => szv.toNat - jj.toNat)
                · sym =>
                    fsteps
                    ftactic =>
                      exact ⟨by change 1 < szv.toNat; omega, by change 2 ≤ szv.toNat; omega⟩
                · rename_i _ hLp1 hi1_lt hjj_le
                  sym =>
                    fsteps_nogrp
                    · ftactic =>
                        have hjj_lt : jj.toNat < szv.toNat := by assumption
                        have hp3j := idx_add3_zext_mul4 p jj (by omega)
                        have hp3j_lt :
                            ((p + 3#64 + jj.setWidth 64) * 4#64).toNat / 4 < ar1.length := by
                          rw [hp3j]; omega
                        have hlj_vlt : ((ar1[((p + 3#64 + jj.setWidth 64) * 4#64).toNat / 4]'
                            hp3j_lt).setWidth 64).toNat < vals.length := by
                          rw [FC.bv32_setWidth64_toNat]
                          simpa only [hp3j] using hlits_v jj.toNat hjj_lt (by omega)
                        fjoin0_same
                        · refine wp_call_of_spec _ _ (hRank _ m2 _ X ?_)
                          refine wl_core_mk_rank hp3j_lt
                            (by simpa only [hp3j] using hlits_v jj.toNat hjj_lt (by omega))
                            (by simpa only [hp3j] using hlits_l jj.toNat hjj_lt (by omega))
                            hm1 (fun rk => ?_)
                          have hnj : (jj + 1).toNat = jj.toNat + 1 := by
                            rw [BitVec.toNat_add, show (1 : BitVec 32).toNat = 1 from rfl,
                              Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (by omega) szv.isLt)]
                          fjoin_same (fun (ib, _, ()) => ib.toNat < szv.toNat)
                          · sym =>
                              fsteps_nogrp
                              · ftactic =>
                                  change szv.toNat - (jj + 1).toNat < szv.toNat - jj.toNat; omega
                              · ftactic => rename_i _ hib_lt; exact ⟨hib_lt, by rw [hnj]; omega⟩
                          · sym =>
                              fsteps_nogrp
                              · ftactic => exact hjj_lt
                              · ftactic => exact hi1_lt
                        · sym =>
                            fsteps_nogrp
                            all_goals ftactic => exact hjj_lt
                    · ftactic => exact hi1_lt
        · sym =>
            fsteps_nogrp
            all_goals ftactic => change 1 < szv.toNat; omega

private theorem wl_rank1_wp (Γ : Env)
    (hRank : Γ.Has "kissat_collect_lit_rank" collectLitRankSpec)
    (Q : Post []) (X : XPost) (F_cur : List (List Nat)) (hp p : BitVec 64)
    (h hL : FullHdr) (vs : ArrVals) (R : Mem 64 → Prop)
    (wlenL wuL : BitVec 64) (ar1 wvecL wstkL wsortL : List (BitVec 32))
    (szv ii : BitVec 32) (tail : Expr Val Cont []) (m2 : Mem 64)
    (hhL : hL = (h.set_wlen wlenL).set_wusable wuL)
    (hok1 : WatchLargeOk hL ar1 vs.values vs.level wvecL wstkL wsortL)
    (ha1 : ArenaClausesInv F_cur h.cur_vars.toNat h.arena_len.toNat ar1)
    (hw1 : WatchesInv F_cur h.cur_vars.toNat h.arena_len.toNat wlenL.toNat ar1 wvecL wstkL)
    (hwi1 : WLWatchInv hL ar1 wvecL wstkL p.toNat)
    (hperm1 : ArenaPermEq h.arena_len.toNat vs.arena ar1)
    (hp1 : p.toNat ∈ arenaClauseRefs ar1 h.arena_len.toNat)
    (hsz1 : arenaClauseSize ar1 p.toNat = szv.toNat) (hng1 : arenaClauseGarb ar1 p.toNat = false)
    (hm1 : (array (t := i32) h.arena ar1 ⋆ array (t := i8) h.values vs.values ⋆
      array (t := i32) h.level vs.level ⋆ WLRankFrame h hL hp wvecL wstkL wsortL R) m2)
    (hPostRank : ∀ m', WLRankPost F_cur hp h hL vs R wlenL wvecL wstkL wsortL p.toNat
      szv.toNat m' → wp Γ Q X tail m') :
    wp Γ Q X (wlRank1Ast h.arena h.values h.level p szv ii tail) m2 := by
  have hL_al : hL.arena_len = h.arena_len := by rw [hhL]; rfl
  have hL_ac : hL.arena_cap = h.arena_cap := by rw [hhL]; rfl
  have hL_cv : hL.cur_vars = h.cur_vars := by rw [hhL]; rfl
  have hL_mv : hL.max_vars = h.max_vars := by rw [hhL]; rfl
  have hac_lt := hok1.arena_cap_lt; have hal_le := hok1.arena_len_le
  rw [hL_ac] at hac_lt; rw [hL_al, hL_ac] at hal_le
  have hpwf := ha1.refs_wf p.toNat hp1; have hac := hac_lt; unfold dimacsBound at hac
  have hsz3 : 3 ≤ szv.toNat := by rw [← hsz1]; exact hpwf.2.1
  have har1_len : ar1.length = h.arena_cap.toNat := by rw [← hL_ac]; exact hok1.ar_len
  have hbd1 : p.toNat + 3 + arenaClauseSize ar1 p.toNat ≤ ar1.length := by omega
  have hvals_len : vs.values.length = 2 * h.max_vars.toNat := by simpa [hL_mv] using hok1.vals_len
  have hlvl_len : vs.level.length = h.max_vars.toNat := by simpa [hL_mv] using hok1.lvl_len
  have hcv_le1 : h.cur_vars.toNat ≤ h.max_vars.toNat := by
    simpa [hL_cv, hL_mv] using hok1.cur_vars_le
  refine wl_rank1_core_wp Γ hRank hsz3 (by omega) (by omega)
    (fun k hk _ => by
      have := wl_lit_lt_of_idx ha1 hp1 hng1 hbd1 (k := k) (by omega); omega)
    (fun k hk _ => by
      have := wl_lit_lt_of_idx ha1 hp1 hng1 hbd1 (k := k) (by omega); omega)
    hm1 fun ar' m' hrel hm' => hPostRank m' ?_
  rcases hrel with h_eq | ⟨b, hb_lt, h1_lt, h3b_lt, h_eq⟩
  · rw [h_eq] at hm'; exact ⟨ar1, hok1, ha1, hw1, hwi1, hperm1, hp1, hsz1, hng1, hm'⟩
  · rw [h_eq] at hm'
    exact wl_rank_swap_step hhL hok1 ha1 hw1 hwi1 hperm1 hp1 hsz1 hng1
      (a := 1) (b := b) (ia := p.toNat + 4) (ib := p.toNat + 3 + b)
      (by omega) (by omega) rfl rfl h1_lt h3b_lt hm'

private noncomputable def wlRank0Ast
    (arenaPtr valsPtr lvlPtr p : BitVec 64) (szv : BitVec 32)
    (tail : BitVec 32 → Expr Val Cont []) : Expr Val Cont [] :=
  Expr.group
    (fun (_ : Tup Cont [[i32]]) =>
      Blocks.cons (fun (p_1 : Tup Val [i32]) => tail p_1.fst) Blocks.nil)
    fun (Js_out : Tup Cont [[i32]]) =>
  Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var p, Arg.imm 3, ()) }
    fun p_1 =>
  Expr.let_ { sig := [i64, i64], code := OpCode.mul i64, args := (Arg.var p_1.fst, Arg.imm 4, ()) }
    fun p_2 =>
  Expr.let_
    { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var arenaPtr, Arg.var p_2.fst, ()) }
    fun p_3 =>
  Expr.load i32 (Arg.var p_3.fst) fun ld3 =>
  Expr.let_ { sig := [i32], code := OpCode.zext 32 64, args := (Arg.var ld3, ()) } fun p_4 =>
  Expr.let_
    { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var valsPtr, Arg.var p_4.fst, ()) }
    fun p_5 =>
  Expr.load i8 (Arg.var p_5.fst) fun v3 =>
  Expr.let_ { sig := [i32], code := OpCode.trunc 32 8, args := (Arg.imm 0, ()) } fun p_6 =>
  Expr.let_ { sig := [i8], code := OpCode.sext 8 32, args := (Arg.var v3, ()) } fun p_7 =>
  Expr.let_ { sig := [i8], code := OpCode.sext 8 32, args := (Arg.var p_6.fst, ()) } fun p_8 =>
  Expr.let_
    { sig := [i32, i32], code := OpCode.cmp .ne i32 Ty.bool rfl,
      args := (Arg.var p_7.fst, Arg.var p_8.fst, ()) } fun p_ne =>
  Expr.jnz (Arg.var p_ne.fst)
    (Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var p, Arg.imm 3, ()) }
      fun p_1 =>
    Expr.let_
      { sig := [i64, i64], code := OpCode.mul i64, args := (Arg.var p_1.fst, Arg.imm 4, ()) }
      fun p_2 =>
    Expr.let_
      { sig := [i64, i64], code := OpCode.add i64,
        args := (Arg.var arenaPtr, Arg.var p_2.fst, ()) } fun p_3 =>
    Expr.load i32 (Arg.var p_3.fst) fun ld_0 =>
    Expr.call (as := [i64, i64, i32]) (bs := [i64]) "kissat_collect_lit_rank"
      (Arg.var valsPtr, Arg.var lvlPtr, Arg.var ld_0, ()) fun (p_r : Tup Val [i64]) =>
    Expr.group
      (fun (_ : Tup Cont [[i32, i32, i64]]) =>
        Blocks.cons
          (fun (p_e : Tup Val [i32, i32, i64]) =>
            Expr.group
              (fun (_ : Tup Cont [[]]) =>
                Blocks.cons (fun (_ : Tup Val []) => Expr.jump Js_out.fst (Arg.var p_e.fst, ()))
                  Blocks.nil)
              fun (Js_s : Tup Cont [[]]) =>
            Expr.let_
              { sig := [i32, i32], code := OpCode.cmp .ne i32 Ty.bool rfl,
                args := (Arg.var p_e.snd.fst, Arg.imm 0, ()) } fun p_27 =>
            Expr.jnz (Arg.var p_27.fst)
              (Expr.let_
                { sig := [i64, i64], code := OpCode.add i64,
                  args := (Arg.var p, Arg.imm 3, ()) } fun p_28 =>
              Expr.let_
                { sig := [i64, i64], code := OpCode.mul i64,
                  args := (Arg.var p_28.fst, Arg.imm 4, ()) } fun p_29 =>
              Expr.let_
                { sig := [i64, i64], code := OpCode.add i64,
                  args := (Arg.var arenaPtr, Arg.var p_29.fst, ()) } fun p_30 =>
              Expr.load i32 (Arg.var p_30.fst) fun ld_10 =>
              Expr.let_
                { sig := [i64, i64], code := OpCode.add i64,
                  args := (Arg.var p, Arg.imm 3, ()) } fun p_31 =>
              Expr.let_
                { sig := [i64, i64], code := OpCode.mul i64,
                  args := (Arg.var p_31.fst, Arg.imm 4, ()) } fun p_32 =>
              Expr.let_
                { sig := [i64, i64], code := OpCode.add i64,
                  args := (Arg.var arenaPtr, Arg.var p_32.fst, ()) } fun p_33 =>
              Expr.let_
                { sig := [i64, i64], code := OpCode.add i64,
                  args := (Arg.var p, Arg.imm 3, ()) } fun p_34 =>
              Expr.let_
                { sig := [i32], code := OpCode.zext 32 64,
                  args := (Arg.var p_e.snd.fst, ()) } fun p_35 =>
              Expr.let_
                { sig := [i64, i64], code := OpCode.add i64,
                  args := (Arg.var p_34.fst, Arg.var p_35.fst, ()) } fun p_36 =>
              Expr.let_
                { sig := [i64, i64], code := OpCode.mul i64,
                  args := (Arg.var p_36.fst, Arg.imm 4, ()) } fun p_37 =>
              Expr.let_
                { sig := [i64, i64], code := OpCode.add i64,
                  args := (Arg.var arenaPtr, Arg.var p_37.fst, ()) } fun p_38 =>
              Expr.load i32 (Arg.var p_38.fst) fun ld_11 =>
              Expr.store (Arg.var ld_11) (Arg.var p_33.fst)
                (Expr.let_
                  { sig := [i64, i64], code := OpCode.add i64,
                    args := (Arg.var p, Arg.imm 3, ()) } fun p_39 =>
                Expr.let_
                  { sig := [i32], code := OpCode.zext 32 64,
                    args := (Arg.var p_e.snd.fst, ()) } fun p_a =>
                Expr.let_
                  { sig := [i64, i64], code := OpCode.add i64,
                    args := (Arg.var p_39.fst, Arg.var p_a.fst, ()) } fun p_b =>
                Expr.let_
                  { sig := [i64, i64], code := OpCode.mul i64,
                    args := (Arg.var p_b.fst, Arg.imm 4, ()) } fun p_c =>
                Expr.let_
                  { sig := [i64, i64], code := OpCode.add i64,
                    args := (Arg.var arenaPtr, Arg.var p_c.fst, ()) } fun p_d =>
                Expr.store (Arg.var ld_10) (Arg.var p_d.fst) (Expr.jump Js_s.fst ())))
              (Expr.jump Js_s.fst ()))
          Blocks.nil) fun (Js_exit : Tup Cont [[i32, i32, i64]]) =>
    Expr.group
      (fun (Js_4 : Tup Cont [[i32, i32, i64]]) =>
        Blocks.cons
          (fun (p_4 : Tup Val [i32, i32, i64]) =>
            Expr.let_
              { sig := [i32, i32], code := OpCode.cmp .ult i32 Ty.bool rfl,
                args := (Arg.var p_4.fst, Arg.var szv, ()) } fun p_26 =>
            Expr.jnz (Arg.var p_26.fst)
              (Expr.let_
                { sig := [i64, i64], code := OpCode.add i64,
                  args := (Arg.var p, Arg.imm 3, ()) } fun p_27 =>
              Expr.let_
                { sig := [i32], code := OpCode.zext 32 64,
                  args := (Arg.var p_4.fst, ()) } fun p_28 =>
              Expr.let_
                { sig := [i64, i64], code := OpCode.add i64,
                  args := (Arg.var p_27.fst, Arg.var p_28.fst, ()) } fun p_29 =>
              Expr.let_
                { sig := [i64, i64], code := OpCode.mul i64,
                  args := (Arg.var p_29.fst, Arg.imm 4, ()) } fun p_30 =>
              Expr.let_
                { sig := [i64, i64], code := OpCode.add i64,
                  args := (Arg.var arenaPtr, Arg.var p_30.fst, ()) } fun p_31 =>
              Expr.load i32 (Arg.var p_31.fst) fun ld =>
              Expr.let_ { sig := [i32], code := OpCode.zext 32 64, args := (Arg.var ld, ()) }
                fun p_l =>
              Expr.let_
                { sig := [i64, i64], code := OpCode.add i64,
                  args := (Arg.var valsPtr, Arg.var p_l.fst, ()) } fun p_vl =>
              Expr.load i8 (Arg.var p_vl.fst) fun vi =>
              Expr.let_ { sig := [i32], code := OpCode.trunc 32 8, args := (Arg.imm 0, ()) }
                fun p_z =>
              Expr.let_ { sig := [i8], code := OpCode.sext 8 32, args := (Arg.var vi, ()) }
                fun p_vi =>
              Expr.let_ { sig := [i8], code := OpCode.sext 8 32, args := (Arg.var p_z.fst, ()) }
                fun p_vz =>
              Expr.let_
                { sig := [i32, i32], code := OpCode.cmp .eq i32 Ty.bool rfl,
                  args := (Arg.var p_vi.fst, Arg.var p_vz.fst, ()) } fun p_eq =>
              Expr.jnz (Arg.var p_eq.fst)
                (Expr.jump Js_exit.fst
                  (Arg.var p_4.fst, Arg.var p_4.fst, Arg.var p_4.snd.snd.fst, ()))
                (Expr.call (as := [i64, i64, i32]) (bs := [i64]) "kissat_collect_lit_rank"
                  (Arg.var valsPtr, Arg.var lvlPtr, Arg.var ld, ())
                  fun (p_32 : Tup Val [i64]) =>
                Expr.group
                  (fun (_ : Tup Cont [[i32, i64]]) =>
                    Blocks.cons
                      (fun (p_33 : Tup Val [i32, i64]) =>
                        Expr.let_
                          { sig := [i32, i32], code := OpCode.add i32,
                            args := (Arg.var p_4.fst, Arg.imm 1, ()) } fun p_n =>
                        Expr.jump Js_4.fst (Arg.var p_n.fst, Arg.var p_33.fst,
                          Arg.var p_33.snd.fst, ()))
                      Blocks.nil) fun (Js : Tup Cont [[i32, i64]]) =>
                Expr.let_
                  { sig := [i64, i64], code := OpCode.cmp .ugt i64 Ty.bool rfl,
                    args := (Arg.var p_32.fst, Arg.var p_4.snd.snd.fst, ()) } fun p_33 =>
                Expr.jnz (Arg.var p_33.fst)
                  (Expr.jump Js.fst (Arg.var p_4.fst, Arg.var p_32.fst, ()))
                  (Expr.jump Js.fst (Arg.var p_4.snd.fst, Arg.var p_4.snd.snd.fst, ()))))
              (Expr.jump Js_exit.fst
                (Arg.var p_4.fst, Arg.var p_4.snd.fst, Arg.var p_4.snd.snd.fst, ())))
          Blocks.nil) fun Js =>
    Expr.jump Js.fst (Arg.imm 1, Arg.imm 0, Arg.var p_r.fst, ()))
    (Expr.jump Js_out.fst (Arg.imm 1, ()))

private theorem wl_rank0_core_wp (Γ : Env)
    (hRank : Γ.Has "kissat_collect_lit_rank" collectLitRankSpec)
    {Q : Post []} {X : XPost}
    {arPtr valsPtr lvlPtr p : BitVec 64} {szv : BitVec 32}
    {arL : List (BitVec 32)} {vals : List (BitVec 8)} {lvl : List (BitVec 32)}
    {Rf : Mem 64 → Prop} {tail : BitVec 32 → Expr Val Cont []} {ml : Mem 64}
    (hsz3 : 3 ≤ szv.toNat)
    (hbd_ar : p.toNat + 3 + szv.toNat ≤ arL.length)
    (hp_bound : p.toNat + 3 + szv.toNat < 2 ^ 61)
    (hlits_v : ∀ k < szv.toNat, ∀ hk : p.toNat + 3 + k < arL.length,
      (arL[p.toNat + 3 + k]'hk).toNat < vals.length)
    (hlits_l : ∀ k < szv.toNat, ∀ hk : p.toNat + 3 + k < arL.length,
      (arL[p.toNat + 3 + k]'hk).toNat / 2 < lvl.length)
    (hmL : (array (t := i32) arPtr arL ⋆ array (t := i8) valsPtr vals ⋆
      array (t := i32) lvlPtr lvl ⋆ Rf) ml)
    (hPost : ∀ (ii : BitVec 32) ar' m',
      (ar' = arL ∨ ∃ b : Nat, b < szv.toNat ∧
        ∃ (h0 : p.toNat + 3 < arL.length) (hb : p.toNat + 3 + b < arL.length),
          ar' = (arL.set (p.toNat + 3) (arL[p.toNat + 3 + b]'hb)).set
            (p.toNat + 3 + b) (arL[p.toNat + 3]'h0)) →
      (array (t := i32) arPtr ar' ⋆ array (t := i8) valsPtr vals ⋆
        array (t := i32) lvlPtr lvl ⋆ Rf) m' →
      wp Γ Q X (tail ii) m') :
    wp Γ Q X (wlRank0Ast arPtr valsPtr lvlPtr p szv tail) ml := by
  have hp3_idx : ((p + 3#64) * 4#64).toNat / 4 = p.toNat + 3 := idx_add_mul4 p 3 (by omega)
  have hp3_lt : ((p + 3#64) * 4#64).toNat / 4 < arL.length := by rw [hp3_idx]; omega
  have hl0_vlt : ((arL[((p + 3#64) * 4#64).toNat / 4]'hp3_lt).setWidth 64).toNat <
      vals.length := by
    rw [FC.bv32_setWidth64_toNat]; simpa only [hp3_idx] using hlits_v 0 (by omega) (by omega)
  let PostC : Mem 64 → Prop := fun m' => ∃ ar',
    (ar' = arL ∨ ∃ b : Nat, b < szv.toNat ∧
      ∃ (h0 : p.toNat + 3 < arL.length) (hb : p.toNat + 3 + b < arL.length),
        ar' = (arL.set (p.toNat + 3) (arL[p.toNat + 3 + b]'hb)).set
          (p.toNat + 3 + b) (arL[p.toNat + 3]'h0)) ∧
    (array (t := i32) arPtr ar' ⋆ array (t := i8) valsPtr vals ⋆
      array (t := i32) lvlPtr lvl ⋆ Rf) m'
  unfold wlRank0Ast
  fjoin (fun (ii, ()) m2 => PostC m2)
  · rename_i _ m2 ar1 hrel1 hm1
    exact hPost ii ar1 m2 hrel1 hm1
  · sym =>
      fsteps_nogrp
      · ftactic =>
          refine wp_call_of_spec _ _ (hRank _ ml _ X ?_)
          refine wl_core_mk_rank hp3_lt
            (by simpa only [hp3_idx] using hlits_v 0 (by omega) (by omega))
            (by simpa only [hp3_idx] using hlits_l 0 (by omega) (by omega)) hmL (fun r0 => ?_)
          fjoin_same (fun (_ii, i0, _, ()) => i0.toNat < szv.toNat)
          · rename_i _ hi0_lt
            fjoin0 PostC
            · sym =>
                fsteps
                ftactic =>
                  rename_i _ mP arP hrelP hmP
                  exact ⟨arP, hrelP, hmP⟩
            · sym =>
                fsteps_nogrp
                · ftactic =>
                    have h3i0 := idx_add3_zext_mul4 p i0 (by omega)
                    refine ⟨_, Or.inr ⟨i0.toNat, hi0_lt, by omega, by omega, rfl⟩, ?_⟩
                    simp only [hp3_idx, h3i0] at *; framecalc
                · ftactic => exact ⟨arL, Or.inl rfl, hmL⟩
          · floop_inv
              (inv := fun (ii, i0, _, ()) => i0.toNat < szv.toNat ∧ ii.toNat ≤ szv.toNat)
              (μ := fun (ii, _, _, ()) => szv.toNat - ii.toNat)
            · sym =>
                fsteps
                ftactic =>
                  exact ⟨by change 0 < szv.toNat; omega, by change 1 ≤ szv.toNat; omega⟩
            · rename_i _ hR0 hi0_lt hii_le
              sym =>
                fsteps_nogrp
                · ftactic =>
                    have hii_lt : ii.toNat < szv.toNat := by assumption
                    have hp3i := idx_add3_zext_mul4 p ii (by omega)
                    have hp3i_lt :
                        ((p + 3#64 + ii.setWidth 64) * 4#64).toNat / 4 < arL.length := by
                      rw [hp3i]; omega
                    have hli_vlt :
                        ((arL[((p + 3#64 + ii.setWidth 64) * 4#64).toNat / 4]'hp3i_lt).setWidth
                          64).toNat < vals.length := by
                      rw [FC.bv32_setWidth64_toNat]
                      simpa only [hp3i] using hlits_v ii.toNat hii_lt (by omega)
                    sym =>
                      fsteps_nogrp
                      · ftactic => exact hii_lt
                      · ftactic =>
                          refine wp_call_of_spec _ _ (hRank _ ml _ X ?_)
                          refine wl_core_mk_rank hp3i_lt
                            (by simpa only [hp3i] using hlits_v ii.toNat hii_lt (by omega))
                            (by simpa only [hp3i] using hlits_l ii.toNat hii_lt (by omega))
                            hmL (fun rk => ?_)
                          have hni : (ii + 1).toNat = ii.toNat + 1 := by
                            rw [BitVec.toNat_add, show (1 : BitVec 32).toNat = 1 from rfl,
                              Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (by omega) szv.isLt)]
                          fjoin_same (fun (ib, _, ()) => ib.toNat < szv.toNat)
                          · sym =>
                              fsteps_nogrp
                              · ftactic =>
                                  change szv.toNat - (ii + 1).toNat < szv.toNat - ii.toNat; omega
                              · ftactic =>
                                  rename_i _ hib_lt
                                  exact ⟨hib_lt, by rw [hni]; omega⟩
                          · sym =>
                              fsteps_nogrp
                              · ftactic => exact hii_lt
                              · ftactic => exact hi0_lt
                · ftactic => exact hi0_lt
      · ftactic => exact ⟨arL, Or.inl rfl, hmL⟩

private theorem wl_rank0_wp (Γ : Env)
    (hRank : Γ.Has "kissat_collect_lit_rank" collectLitRankSpec)
    (Q : Post []) (X : XPost) (F_cur : List (List Nat)) (hp p : BitVec 64)
    (h hL : FullHdr) (vs : ArrVals) (R : Mem 64 → Prop)
    (wlenL wuL : BitVec 64) (arL wvecL wstkL wsortL : List (BitVec 32))
    (szv : BitVec 32) (tail : BitVec 32 → Expr Val Cont []) (ml : Mem 64)
    (hhL : hL = (h.set_wlen wlenL).set_wusable wuL)
    (hokL : WatchLargeOk hL arL vs.values vs.level wvecL wstkL wsortL)
    (haL : ArenaClausesInv F_cur h.cur_vars.toNat h.arena_len.toNat arL)
    (hwL : WatchesInv F_cur h.cur_vars.toNat h.arena_len.toNat wlenL.toNat arL wvecL wstkL)
    (hwiL : WLWatchInv hL arL wvecL wstkL p.toNat)
    (hpermL : ArenaPermEq h.arena_len.toNat vs.arena arL)
    (hpL : p.toNat ∈ arenaClauseRefs arL h.arena_len.toNat)
    (hszL : arenaClauseSize arL p.toNat = szv.toNat) (hngL : arenaClauseGarb arL p.toNat = false)
    (hmL : (array (t := i32) h.arena arL ⋆ array (t := i8) h.values vs.values ⋆
      array (t := i32) h.level vs.level ⋆ WLRankFrame h hL hp wvecL wstkL wsortL R) ml)
    (hPostRank : ∀ (ii : BitVec 32) m',
      WLRankPost F_cur hp h hL vs R wlenL wvecL wstkL wsortL p.toNat szv.toNat m' →
        wp Γ Q X (tail ii) m') :
    wp Γ Q X (wlRank0Ast h.arena h.values h.level p szv tail) ml := by
  have hL_al : hL.arena_len = h.arena_len := by rw [hhL]; rfl
  have hL_ac : hL.arena_cap = h.arena_cap := by rw [hhL]; rfl
  have hL_cv : hL.cur_vars = h.cur_vars := by rw [hhL]; rfl
  have hL_mv : hL.max_vars = h.max_vars := by rw [hhL]; rfl
  have hac_lt := hokL.arena_cap_lt; have hal_le := hokL.arena_len_le
  rw [hL_ac] at hac_lt; rw [hL_al, hL_ac] at hal_le
  have hpwf := haL.refs_wf p.toNat hpL; have hac := hac_lt; unfold dimacsBound at hac
  have hsz3 : 3 ≤ szv.toNat := by rw [← hszL]; exact hpwf.2.1
  have harL_len : arL.length = h.arena_cap.toNat := by rw [← hL_ac]; exact hokL.ar_len
  have hbdL : p.toNat + 3 + arenaClauseSize arL p.toNat ≤ arL.length := by omega
  have hvals_len : vs.values.length = 2 * h.max_vars.toNat := by simpa [hL_mv] using hokL.vals_len
  have hlvl_len : vs.level.length = h.max_vars.toNat := by simpa [hL_mv] using hokL.lvl_len
  have hcv_leL : h.cur_vars.toNat ≤ h.max_vars.toNat := by
    simpa [hL_cv, hL_mv] using hokL.cur_vars_le
  refine wl_rank0_core_wp Γ hRank hsz3 (by omega) (by omega)
    (fun k hk _ => by
      have := wl_lit_lt_of_idx haL hpL hngL hbdL (k := k) (by omega); omega)
    (fun k hk _ => by
      have := wl_lit_lt_of_idx haL hpL hngL hbdL (k := k) (by omega); omega)
    hmL fun ii ar' m' hrel hm' => hPostRank ii m' ?_
  rcases hrel with h_eq | ⟨b, hb_lt, h0_lt, h3b_lt, h_eq⟩
  · rw [h_eq] at hm'; exact ⟨arL, hokL, haL, hwL, hwiL, hpermL, hpL, hszL, hngL, hm'⟩
  · rw [h_eq] at hm'
    exact wl_rank_swap_step hhL hokL haL hwL hwiL hpermL hpL hszL hngL
      (a := 0) (b := b) (ia := p.toNat + 3) (ib := p.toNat + 3 + b)
      (by omega) (by omega) rfl rfl h0_lt h3b_lt hm'

/-- WP soundness proof for `kissat_watch_large_clauses`. -/
public theorem kissat_watch_large_clauses_wp (Γ : Env)
    (hNext : Γ.Has "kissat_arena_next" arenaNextSpec)
    (hRank : Γ.Has "kissat_collect_lit_rank" collectLitRankSpec)
    (hPush : Γ.Has "kissat_push_watch_impl" pushWatchImplSpec) :
    ∀ a m Q X, watchLargeClausesSpec a m Q X →
      Func.wp Γ kissat_watch_large_clauses_body a m Q X := by
  have hPushR := pushWatchImplRewatchSpec_of_spec hPush
  rintro ⟨hp, ⟨⟩⟩ m Q X ⟨h, F_cur, ar0, vals0, lvl0, wvec0, wstk0, wsort0, R,
      hok0, ha0, hnd0, hsrch0, hw0, hpairs0, hm0, hQ_raw⟩
  let vs : ArrVals :=
    { ArrVals.empty with
      arena := ar0, values := vals0, level := lvl0,
      watch_vec := wvec0, watch_stk := wstk0, wsort := wsort0 }
  have hQ : ∀ (oom' wlen' wusable' : BitVec 64) (ar' wvec' wstk' wsort' : List (BitVec 32)) m',
      let h' := ((h.set_oom oom').set_wlen wlen').set_wusable wusable'
      let vs' := { vs with arena := ar', watch_vec := wvec', watch_stk := wstk', wsort := wsort' }
      WatchLargeOk h' ar' vs.values vs.level wvec' wstk' wsort' →
      ArenaClausesInv F_cur h.cur_vars.toNat h.arena_len.toNat ar' →
      arenaLargeSrchOk (arenaClauseRefs ar' h.arena_len.toNat) ar' →
      WatchesInv F_cur h.cur_vars.toNat h.arena_len.toNat wlen'.toNat ar' wvec' wstk' →
      (h'.dense_mode = 0#64 → ∀ l < 2 * h.cur_vars.toNat,
        arenaWatchLargePairsOk (arenaClauseRefs ar' h.arena_len.toNat) ar' oom'
          h.cur_vars.toNat l (arenaWatchLargePairs wstk' (watchOff wvec' l) (watchSize wvec' l))) →
      ArenaPermEq h.arena_len.toNat vs.arena ar' →
      (Eq (h'.At hp) ⋆ ArrSet h' watchLargeArrs vs' ⋆ R) m' → Q () m' :=
    fun oom' wlen' wu' ar' wvec' wstk' wsort' m' h1 h2 h3 h4 h5 h6 hm' =>
      hQ_raw oom' wlen' wu' ar' wvec' wstk' wsort' m' h1 h2 h3 h4 h5 h6
        (wl_mem_from_arrSet rfl hm')
  have hmv_lt := hok0.max_vars_lt; have hac_lt := hok0.arena_cap_lt; have hwc_lt := hok0.wcap_lt
  have hcv_le := hok0.cur_vars_le; have hal_le := hok0.arena_len_le
  have hmx := hmv_lt; have hac := hac_lt; have hwc := hwc_lt; unfold dimacsBound at hmx hac hwc
  let Inv : Tup Val [i64] → Mem 64 → Prop := fun (p, ()) ml =>
    ∃ (hL : FullHdr) (wlen' wusable' : BitVec 64) (ar' wvec' wstk' wsort' : List (BitVec 32)),
      hL = (h.set_wlen wlen').set_wusable wusable' ∧
      WatchLargeOk hL ar' vs.values vs.level wvec' wstk' wsort' ∧
      ArenaClausesInv F_cur h.cur_vars.toNat h.arena_len.toNat ar' ∧
      WatchesInv F_cur h.cur_vars.toNat h.arena_len.toNat wlen'.toNat ar' wvec' wstk' ∧
      WLWatchInv hL ar' wvec' wstk' p.toNat ∧ ArenaPermEq h.arena_len.toNat vs.arena ar' ∧
      (p.toNat = h.arena_len.toNat ∨ p.toNat ∈ arenaClauseRefs ar' h.arena_len.toNat) ∧
      (Eq (hL.At hp) ⋆ array (t := i32) h.arena ar' ⋆ array (t := i8) h.values vs.values ⋆
        array (t := i32) h.level vs.level ⋆ array (t := i32) h.watch_vec wvec' ⋆
        array (t := i32) h.watch_stk wstk' ⋆ array (t := i32) h.wsort wsort' ⋆ R) ml
  unfold Func.wp kissat_watch_large_clauses_body
  sym =>
    fsteps_nogrp
    ftactic =>
      fjoin (fun (_p, ()) mE => WLBase F_cur hp h vs R h.arena_len.toNat mE)
      · sym =>
          fsteps_nogrp
          ftactic =>
            rename_i _ mE hE wlenE wuE arE wvecE wstkE wsortE hhE hokE haE hwE hwiE hpermE hmE
            subst hhE
            refine hQ h.oom wlenE wuE arE wvecE wstkE wsortE mE ?_ haE hwiE.2.1 hwE
              (fun hdm => by cases h; exact hwiE.2.2.1 hdm) hpermE ?_
            · rw [wl_set_oom_self]; exact hokE
            · rw [wl_set_oom_self]; exact wl_mem_to_arrSet rfl hmE
      · floop_inv (inv := fun (p, ()) ml => Inv (p, ()) ml)
          (μ := fun (p, ()) => h.arena_len.toNat - p.toNat)
        · sym =>
            fsteps
            ftactic =>
              have hmem0 : (0 : BitVec 64).toNat = h.arena_len.toNat ∨
                  (0 : BitVec 64).toNat ∈ arenaClauseRefs vs.arena h.arena_len.toNat := by
                by_cases hz : h.arena_len.toNat = 0
                · exact Or.inl (by simp [hz])
                · exact Or.inr (arenaClauseRefs_zero_mem ha0 (by omega))
              have hwi0 : WLWatchInv h vs.arena vs.watch_vec vs.watch_stk (0#64).toNat :=
                ⟨hnd0, hsrch0,
                  (fun _ l hl => by
                    rw [hpairs0 l hl]; exact ⟨List.nodup_nil, fun _ h => nomatch h⟩),
                  (fun l hl _ hmem => by rw [hpairs0 l hl] at hmem; exact nomatch hmem)⟩
              refine ⟨h, h.wlen, h.wusable, vs.arena, vs.watch_vec, vs.watch_stk, vs.wsort,
                by cases h; rfl, hok0, ha0, hw0, hwi0, arenaPermEq_refl _ _, hmem0, ?_⟩
              framecalc
        · rename_i _ ml hLoop hL wlenL wuL arL wvecL wstkL wsortL hhL hokL haL hwL hwiL hpermL
            hpL hmL
          have hcfgL : h.CfgEq hL := by rw [hhL]; rfl
          have hL_al : hL.arena_len = h.arena_len := by rw [hhL]; rfl
          have hL_ac : hL.arena_cap = h.arena_cap := by rw [hhL]; rfl
          have hL_cv : hL.cur_vars = h.cur_vars := by rw [hhL]; rfl
          have hL_wl : hL.wlen = wlenL := by rw [hhL]; rfl
          have harL_len : arL.length = h.arena_cap.toNat := by rw [← hL_ac]; exact hokL.ar_len
          sym =>
            fsteps_nogrp
            · ftactic =>
                have hp_lt : p.toNat < h.arena_len.toNat := by
                  have hlt : p.toNat < hL.arena_len.toNat := by assumption
                  rwa [hL_al] at hlt
                have hp_mem : p.toNat ∈ arenaClauseRefs arL h.arena_len.toNat :=
                  hpL.resolve_left (by omega)
                have hpwf := haL.refs_wf p.toNat hp_mem
                have hp_ar : p.toNat < arL.length := by omega
                have hp2_ar : p.toNat + 2 < arL.length := by omega
                have hidxp : (p * 4#64).toNat / 4 = p.toNat := by
                  simpa using idx_add_mul4 p 0 (by omega)
                have hidxp2 : ((p + 2#64) * 4#64).toNat / 4 = p.toNat + 2 :=
                  idx_add_mul4 p 2 (by omega)
                have hp32 : (p.setWidth 32).toNat = p.toNat := bv64_setWidth32_toNat (by omega)
                sym =>
                  fsteps_nogrp
                  ftactic =>
                    refine wp_call_of_spec _ _ (hNext _ ml _ X ?_)
                    dsimp only [arenaNextSpec, vals, Arg.val]
                    refine ⟨hL, arL,
                      array (t := i8) h.values vs.values ⋆ array (t := i32) h.level vs.level ⋆
                      array (t := i32) h.watch_vec wvecL ⋆ array (t := i32) h.watch_stk wstkL ⋆
                      array (t := i32) h.wsort wsortL ⋆ R,
                      ⟨by rw [hL_al, hL_ac]; exact hal_le, by rw [hL_ac]; exact harL_len,
                        by rw [hL_ac]; omega⟩,
                      (by
                        rw [show hL.arena = h.arena from congrArg FullHdrCfg.arena hcfgL]
                        framecalc),
                      ?_⟩
                    have hnext_eq :
                        arenaNextOff arL hL.arena_len.toNat (p.setWidth 32).toNat =
                          arenaNextOff arL h.arena_len.toNat p.toNat := by rw [hp32, hL_al]
                    rw [hnext_eq]
                    let np32 := BitVec.ofNat 32 (arenaNextOff arL h.arena_len.toNat p.toNat)
                    have hnp_n : (np32.setWidth 64).toNat =
                        arenaNextOff arL h.arena_len.toNat p.toNat := by
                      dsimp only [np32]; rw [FC.bv32_setWidth64_toNat, bv32_ofNat_toNat (by omega)]
                    have hnp_mem : (np32.setWidth 64).toNat = h.arena_len.toNat ∨
                        (np32.setWidth 64).toNat ∈ arenaClauseRefs arL h.arena_len.toNat := by
                      rw [hnp_n]; exact arenaClauseRefs_next_mem haL hp_mem
                    have hwiL_p1 : WLWatchInv hL arL wvecL wstkL (p.toNat + 1) := by
                      refine ⟨hwiL.1, hwiL.2.1, hwiL.2.2.1, fun l hl pr hmem => ?_⟩
                      have := hwiL.2.2.2 l hl pr hmem; omega
                    have hbaseL : WLBase F_cur hp h vs R (p.toNat + 1) ml :=
                      ⟨hL, wlenL, wuL, arL, wvecL, wstkL, wsortL, hhL, hokL, haL, hwL, hwiL_p1,
                        hpermL, hmL⟩
                    sym =>
                      fsteps_nogrp
                      ftactic =>
                        fjoin0 (fun mJ => WLBase F_cur hp h vs R (p.toNat + 1) mJ)
                        · sym =>
                            fsteps_nogrp
                            · ftactic =>
                                have hnl : ¬ arenaNextOff arL h.arena_len.toNat p.toNat %
                                    2 ^ 32 % 2 ^ 64 ≤ p.toNat := by assumption
                                have hmod : arenaNextOff arL h.arena_len.toNat p.toNat %
                                    2 ^ 32 % 2 ^ 64 =
                                    arenaNextOff arL h.arena_len.toNat p.toNat := by
                                  rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
                                rw [hmod] at hnl; rw [show (BitVec.setWidth 64 np32).toNat =
                                  arenaNextOff arL h.arena_len.toNat p.toNat from hnp_n]; omega
                            · ftactic =>
                                rename_i _ mJ hE wlenE wuE arE wvecE wstkE wsortE hhE hokE haE hwE
                                  hwiE hpermE hmE
                                have hrefsE : arenaClauseRefs arE h.arena_len.toNat =
                                    arenaClauseRefs arL h.arena_len.toNat :=
                                  hpermE.1.trans hpermL.1.symm
                                have hnp_gt : p.toNat < (np32.setWidth 64).toNat := by
                                  have hnb := @arenaNextOff_bounds arL h.arena_len.toNat p.toNat
                                    (haL.refs_wf p.toNat hp_mem).1
                                  rw [hnp_n]; omega
                                have hwiE' : WLWatchInv hE arE wvecE wstkE
                                    (np32.setWidth 64).toNat := by
                                  refine ⟨hwiE.1, hwiE.2.1, hwiE.2.2.1, fun l hl pr hmem => ?_⟩
                                  have hcvE : hE.cur_vars = h.cur_vars := by rw [hhE]; rfl
                                  have hlt0 := hwiE.2.2.2 l (hcvE ▸ hl) pr hmem
                                  omega
                                exact ⟨hE, wlenE, wuE, arE, wvecE, wstkE, wsortE, hhE, hokE, haE,
                                  hwE, hwiE', hpermE,
                                  hnp_mem.imp id (fun hm_r => hrefsE.symm ▸ hm_r), hmE⟩
                        · rename_i _ hSkip
                          sym =>
                            fsteps_nogrp
                            · ftactic =>
                                have hgarb0 : (arL[p.toNat]'hp_ar &&& 0x00080000#32) = 0#32 := by
                                  have hg : (arL[(p * 4#64).toNat / 4]'(by rw [hidxp]; exact hp_ar)
                                      &&& 0x00080000#32) = 0#32 := by assumption
                                  simpa only [hidxp] using hg
                                have hng : arenaClauseGarb arL p.toNat = false := by
                                  unfold arenaClauseGarb arenaHdr
                                  rw [List.getElem?_eq_getElem hp_ar, Option.getD_some,
                                    bne_eq_false_iff_eq]; exact hgarb0
                                let szv :=
                                  arL[((p + 2#64) * 4#64).toNat / 4]'(by rw [hidxp2]; exact hp2_ar)
                                have hsz_eq : szv.toNat = arenaClauseSize arL p.toNat := by
                                  dsimp only [szv]; unfold arenaClauseSize
                                  rw [List.getElem?_eq_getElem hp2_ar, Option.getD_some]
                                  simp only [hidxp2]
                                have hpwf := haL.refs_wf p.toNat hp_mem
                                have hsz3 : 3 ≤ szv.toNat := by rw [hsz_eq]; exact hpwf.2.1
                                have hmL_b := wlRank_box hmL
                                exact wl_rank0_wp Γ hRank Q X F_cur hp p h hL vs R wlenL wuL arL
                                  wvecL wstkL wsortL szv
                                  (fun ii => wlRank1Ast h.arena h.values h.level p szv ii
                                    (wlPushClauseAst hp h.arena p _))
                                  ml hhL hokL haL hwL hwiL hpermL hp_mem hsz_eq.symm hng hmL_b
                                  (fun ii m2 ⟨ar1, hok1, ha1, hw1, hwi1, hperm1, hp1, hsz1, hng1,
                                      hm1⟩ =>
                                    wl_rank1_wp Γ hRank Q X F_cur hp p
                                      h hL vs R wlenL wuL ar1 wvecL wstkL wsortL
                                      szv ii (wlPushClauseAst hp h.arena p _) m2
                                      hhL hok1 ha1 hw1 hwi1 hperm1 hp1 hsz1 hng1 hm1
                                      (fun _ ⟨arR, hokR, haR, hwR, hwiR, hpermR, hpR, _, hngR,
                                          hmR⟩ =>
                                        wl_push_clause_wp Γ hPushR Q X F_cur hp p
                                          h hL vs R wlenL wuL arR wvecL wstkL wsortL _ _
                                          hhL hokR haR hwR hwiR hpermR hpR hngR (wlRank_unbox hmR)
                                          (fun _ hm' => hSkip _ hm') hQ))
                            · ftactic => exact hbaseL
                            · ftactic => exact hbaseL
                            · ftactic => exact hbaseL
            · ftactic =>
                have hp_eq : p.toNat = h.arena_len.toNat := hpL.resolve_right (fun hmem => by
                  have hwf := haL.refs_wf _ hmem
                  have : ¬ p.toNat < hL.arena_len.toNat := by assumption
                  rw [hL_al] at this; omega)
                have hwiL' : WLWatchInv hL arL wvecL wstkL h.arena_len.toNat :=
                  ⟨hwiL.1, hwiL.2.1, hwiL.2.2.1, fun l hl pr hmem => by
                    rw [← hp_eq]; exact hwiL.2.2.2 l hl pr hmem⟩
                exact ⟨hL, wlenL, wuL, arL, wvecL, wstkL, wsortL, hhL, hokL, haL, hwL, hwiL',
                  hpermL, hmL⟩

end LeanQbe.T.Examples.Kissat.Proofs.Collect
