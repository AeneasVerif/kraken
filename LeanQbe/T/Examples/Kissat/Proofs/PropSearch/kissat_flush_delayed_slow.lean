/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.PropSearch.Base
public import LeanQbe.T.Examples.Kissat.Spec.PropSearch.kissat_flush_delayed_slow
public import LeanQbe.T.Examples.Kissat.Spec.Watch.kissat_push_watch
public import LeanQbe.T.Examples.Kissat.Src.PropSearch
public import LeanQbe.T.Examples.Kissat.Proofs.PropSearch.Basic
public import LeanQbe.T.Examples.Kissat.Proofs.PropSearch.WatchFlushHelpers
public import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.ControlComb
import LeanQbe.T.Logic.FrameCalcExt.SubExpr
import LeanQbe.T.Examples.Kissat.Proofs.Common.BitVec
import LeanQbe.T.Examples.Kissat.Proofs.Lib.ArrSetLemmas

/-!
# FrameCalc WP Soundness Proof for `kissat_flush_delayed_slow`
(`Proofs.PropSearch.kissat_flush_delayed_slow`)

Verifies `Src.PropSearch.kissat_flush_delayed_slow_body` against
`Spec.PropSearch.flushDelayedSlowSpec`, and exports shared empty-slice append and
`FlushLoopInv` step helpers for `kissat_flush_delayed_watches`.
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.canonAddr true
set_option framecalc.normIdx true
set_option framecalc.foldPk true

namespace LeanQbe.T.Examples.Kissat.Proofs.PropSearch

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.FC
open scoped LeanQbe.T.FC
open LeanQbe.T.FC.Ext
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Arena
open LeanQbe.T.Examples.Kissat.Spec.Dense
open LeanQbe.T.Examples.Kissat.Spec.Watch
open LeanQbe.T.Examples.Kissat.Spec.PropSearch
open LeanQbe.T.Examples.Kissat.Proofs.Common
open LeanQbe.T.Examples.Kissat.Proofs.Dense
open LeanQbe.T.Examples.Kissat.Proofs.Watch
open LeanQbe.T.Examples.Kissat.Src.PropSearch

/-- Flattened spatial footprint for delayed watch flush proofs. -/
public abbrev FlushMem (hp : BitVec 64) (h : FullHdr)
    (wvec wstk wsort del : List (BitVec 32)) (R : Mem 64 → Prop) : Mem 64 → Prop :=
  Eq (h.At hp) ⋆ (array (t := i32) h.watch_vec wvec ⋆
    (array (t := i32) h.watch_stk wstk ⋆ (array (t := i32) h.wsort wsort ⋆
    (array (t := i32) h.delayed del ⋆ R))))

fc_unfold FlushMem

/-- Header-config-normalized variant of `FlushMem` using `h0`'s static array pointers. -/
public abbrev FlushMemCfg (hp : BitVec 64) (h h0 : FullHdr)
    (wvec wstk wsort del : List (BitVec 32)) (R : Mem 64 → Prop) : Mem 64 → Prop :=
  Eq (h.At hp) ⋆ (array (t := i32) h0.watch_vec wvec ⋆
    (array (t := i32) h0.watch_stk wstk ⋆ (array (t := i32) h0.wsort wsort ⋆
    (array (t := i32) h0.delayed del ⋆ R))))

fc_unfold FlushMemCfg

public theorem flushMem_to_cfg {hp : BitVec 64} {h0 h : FullHdr} (hc : h0.CfgEq h)
    {wvec wstk wsort del : List (BitVec 32)} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : FlushMem hp h wvec wstk wsort del R m) :
    FlushMemCfg hp h h0 wvec wstk wsort del R m := by
  have hwv : h.watch_vec = h0.watch_vec := congrArg FullHdrCfg.watch_vec hc
  have hws : h.watch_stk = h0.watch_stk := congrArg FullHdrCfg.watch_stk hc
  have hwso : h.wsort = h0.wsort := congrArg FullHdrCfg.wsort hc
  have hdl : h.delayed = h0.delayed := congrArg FullHdrCfg.delayed hc
  dsimp only [FlushMem] at hm
  dsimp only [FlushMemCfg]
  rwa [hwv, hws, hwso, hdl] at hm

public theorem flushMem_of_cfg {hp : BitVec 64} {h0 h : FullHdr} (hc : h0.CfgEq h)
    {wvec wstk wsort del : List (BitVec 32)} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : FlushMemCfg hp h h0 wvec wstk wsort del R m) :
    FlushMem hp h wvec wstk wsort del R m := by
  have hwv : h.watch_vec = h0.watch_vec := congrArg FullHdrCfg.watch_vec hc
  have hws : h.watch_stk = h0.watch_stk := congrArg FullHdrCfg.watch_stk hc
  have hwso : h.wsort = h0.wsort := congrArg FullHdrCfg.wsort hc
  have hdl : h.delayed = h0.delayed := congrArg FullHdrCfg.delayed hc
  dsimp only [FlushMemCfg] at hm
  dsimp only [FlushMem]
  rwa [← hwv, ← hws, ← hwso, ← hdl] at hm

public theorem flushMem_unchanged {hp : BitVec 64} {h0 h : FullHdr} (hc : h0.CfgEq h)
    {wvec wvec' wstk wstk' wsort del : List (BitVec 32)} {R : Mem 64 → Prop} {m : Mem 64}
    (hwv : wvec = wvec') (hws : wstk = wstk')
    (hm : FlushMemCfg hp h h0 wvec wstk wsort del R m) :
    FlushMem hp h wvec' wstk' wsort del R m := by
  subst hwv hws; exact flushMem_of_cfg hc hm

public theorem list_set2_eq {α : Type _} {xs0 xs1 xs2 : List α} {i1 i2 : Nat} {v1 v2 : α}
    (h2 : xs2 = xs1.set i2 v2) (h1 : xs1 = xs0.set i1 v1) :
    xs2 = (xs0.set i1 v1).set i2 v2 := by
  rw [h2, h1]

/-- Canonical header updater `(h0.set_wlen wlen).set_wusable wu`. -/
public noncomputable abbrev flushHdr (h0 : FullHdr) (wlen wu : BitVec 64) : FullHdr :=
  (h0.set_wlen wlen).set_wusable wu

/-- Canonical `ArrVals` updater for `watch_vec`, `watch_stk`, and `wsort`. -/
@[expose] public def flushVals (vs0 : ArrVals)
    (wvec wstk wsort : List (BitVec 32)) : ArrVals :=
  ((vs0.set .watch_vec wvec).set .watch_stk wstk).set .wsort wsort

public theorem flushHdr_self (h : FullHdr) : flushHdr h h.wlen h.wusable = h := by
  cases h; rfl

public theorem flushHdr_comp (h0 : FullHdr) (wl1 wu1 wl2 wu2 : BitVec 64) :
    flushHdr (flushHdr h0 wl1 wu1) wl2 wu2 = flushHdr h0 wl2 wu2 := rfl

public theorem flushHdr_eq_self (h0 : FullHdr) (wl wu : BitVec 64) :
    flushHdr h0 wl wu = flushHdr h0 (flushHdr h0 wl wu).wlen (flushHdr h0 wl wu).wusable := rfl

private theorem flushHdr_set_wusable {h0 h : FullHdr} (heq : h = flushHdr h0 h.wlen h.wusable)
    (wu2 : BitVec 64) :
    h.set_wusable wu2 = flushHdr h0 h.wlen wu2 := by
  rw [heq]; rfl

private theorem flushHdr_set_wlen {h0 h : FullHdr} (heq : h = flushHdr h0 h.wlen h.wusable)
    (wl2 : BitVec 64) :
    h.set_wlen wl2 = flushHdr h0 wl2 h.wusable := by
  rw [heq]; rfl

private theorem flushMem_set_wlen {hp : BitVec 64} {h0 h : FullHdr}
    (heq : h = flushHdr h0 h.wlen h.wusable)
    {wvec wvec' wstk wstk' wsort del : List (BitVec 32)} {R : Mem 64 → Prop} {m : Mem 64}
    {wl' : BitVec 64}
    (hwv : wvec = wvec') (hws : wstk = wstk')
    (hm : FlushMemCfg hp (h.set_wlen wl') h0 wvec wstk wsort del R m) :
    FlushMem hp (flushHdr h0 wl' h.wusable) wvec' wstk' wsort del R m := by
  subst hwv hws
  rw [← flushHdr_set_wlen heq]
  exact flushMem_of_cfg (by rw [heq]; rfl) hm

private theorem flushHdr_pushWatch {h0 h : FullHdr} (heq : h = flushHdr h0 h.wlen h.wusable)
    (wl2 wu2 : BitVec 64) :
    pushWatchHdr h wl2 wu2 = flushHdr h0 wl2 wu2 := by
  rw [heq]; rfl

public theorem flushHdr_cfgEq (h0 : FullHdr) (wl wu : BitVec 64) :
    h0.CfgEq (flushHdr h0 wl wu) := rfl

public theorem flushVals_self (vs : ArrVals) :
    flushVals vs vs.watch_vec vs.watch_stk vs.wsort = vs := by
  cases vs; rfl

@[simp] public theorem flushVals_watch_vec (vs0 : ArrVals) (wv ws wso : List (BitVec 32)) :
    (flushVals vs0 wv ws wso).watch_vec = wv := rfl

@[simp] private theorem flushVals_watch_stk (vs0 : ArrVals) (wv ws wso : List (BitVec 32)) :
    (flushVals vs0 wv ws wso).watch_stk = ws := rfl

@[simp] private theorem flushVals_wsort (vs0 : ArrVals) (wv ws wso : List (BitVec 32)) :
    (flushVals vs0 wv ws wso).wsort = wso := rfl

@[simp] private theorem flushVals_delayed (vs0 : ArrVals) (wv ws wso : List (BitVec 32)) :
    (flushVals vs0 wv ws wso).delayed = vs0.delayed := rfl

public theorem flushVals_comp (vs0 : ArrVals)
    (wv1 ws1 wso1 wv2 ws2 wso2 : List (BitVec 32)) :
    flushVals (flushVals vs0 wv1 ws1 wso1) wv2 ws2 wso2 = flushVals vs0 wv2 ws2 wso2 := by
  cases vs0; rfl

public theorem flushMem_of_delayed {hp : BitVec 64} {h0 : FullHdr} {vs0 : ArrVals}
    {R : Mem 64 → Prop} {m : Mem 64} (hm : (DelayedFlushMem hp h0 vs0 ⋆ R) m) :
    FlushMem hp h0 vs0.watch_vec vs0.watch_stk vs0.wsort vs0.delayed R m := by
  rw [DelayedFlushMem, arrSet_delayedFlush_split_watchPush] at hm
  simp only [watchPushArrs, ArrSet, ArrSet.sepL, List.map, arrset_simp, sep_emp, sep_assoc] at hm
  exact hm

public theorem flushMem_to_delayed {hp : BitVec 64} {h0 h : FullHdr} {vs0 : ArrVals}
    {wvec wstk wsort : List (BitVec 32)} {R : Mem 64 → Prop} {m : Mem 64}
    (hc : h0.CfgEq h) (heq : h = flushHdr h0 h.wlen h.wusable)
    (hm : FlushMem hp h wvec wstk wsort vs0.delayed R m) :
    (DelayedFlushMem hp (flushHdr h0 h.wlen h.wusable) (flushVals vs0 wvec wstk wsort) ⋆ R) m := by
  rw [DelayedFlushMem, arrSet_delayedFlush_split_watchPush]
  have hc' := flushHdr_cfgEq h0 h.wlen h.wusable
  rw [← ArrSet.congr_hdr hc' (as := watchPushArrs)]
  simp only [watchPushArrs, ArrSet, ArrSet.sepL, List.map, arrset_simp, sep_emp, sep_assoc]
  rw [← heq]
  have hwv : h.watch_vec = h0.watch_vec := congrArg FullHdrCfg.watch_vec hc
  have hws : h.watch_stk = h0.watch_stk := congrArg FullHdrCfg.watch_stk hc
  have hwso : h.wsort = h0.wsort := congrArg FullHdrCfg.wsort hc
  have hdl : h.delayed = h0.delayed := congrArg FullHdrCfg.delayed hc
  dsimp only [FlushMem] at hm
  simp only [flushVals_watch_vec, flushVals_watch_stk, flushVals_wsort, flushVals_delayed]
  rw [hwv, hws, hwso, hdl] at hm
  rwa [hdl]

private theorem flushMem_to_watchPush {hp : BitVec 64} {h0 h : FullHdr} {vs0 : ArrVals}
    {wvec wstk wsort : List (BitVec 32)} {R : Mem 64 → Prop} {m : Mem 64}
    (hc : h0.CfgEq h) (hm : FlushMem hp h wvec wstk wsort vs0.delayed R m) :
    let vs := flushVals vs0 wvec wstk wsort
    (Eq (h.At hp) ⋆ ArrSet h watchPushArrs vs ⋆
      (array (t := i32) h0.delayed vs0.delayed ⋆ R)) m := by
  dsimp only
  simp only [watchPushArrs, ArrSet, ArrSet.sepL, List.map, arrset_simp, sep_emp, sep_assoc]
  have hdl : h.delayed = h0.delayed := congrArg FullHdrCfg.delayed hc
  dsimp only [FlushMem] at hm
  rwa [hdl] at hm

private theorem flushMem_of_watchPush {hp : BitVec 64} {h0 h1 : FullHdr} {vs0 : ArrVals}
    {wlen2 wu2 : BitVec 64} {wvec1 wstk1 wsort1 wvec2 wstk2 wsort2 : List (BitVec 32)}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hc1 : h0.CfgEq h1)
    (hm :
      let h2 := pushWatchHdr h1 wlen2 wu2
      let vs1 := flushVals vs0 wvec1 wstk1 wsort1
      let vs2 := ((vs1.set .watch_vec wvec2).set .watch_stk wstk2).set .wsort wsort2
      (Eq (h2.At hp) ⋆ ArrSet h2 watchPushArrs vs2 ⋆
        (array (t := i32) h0.delayed vs0.delayed ⋆ R)) m) :
    FlushMem hp (pushWatchHdr h1 wlen2 wu2) wvec2 wstk2 wsort2 vs0.delayed R m := by
  dsimp only at hm
  simp only [watchPushArrs, ArrSet, ArrSet.sepL, List.map, arrset_simp, sep_emp, sep_assoc] at hm
  have hdl : (pushWatchHdr h1 wlen2 wu2).delayed = h0.delayed :=
    congrArg FullHdrCfg.delayed hc1
  dsimp only [FlushMem]
  rwa [hdl]

private theorem mul2_idx_ne {a b : Nat} (h : a ≠ b) :
    2 * b ≠ 2 * a ∧ 2 * b + 1 ≠ 2 * a ∧ 2 * b ≠ 2 * a + 1 ∧ 2 * b + 1 ≠ 2 * a + 1 :=
  have hdiv : ∀ x, 2 * x / 2 = x := fun x => Nat.mul_div_right x (by decide : 0 < 2)
  have hmod0 : ∀ x, 2 * x % 2 = 0 := fun x => Nat.mul_mod_right 2 x
  have hmod1 : ∀ x, (2 * x + 1) % 2 = 1 := fun x => by
    rw [Nat.add_comm, Nat.add_mul_mod_self_left]
  ⟨fun he => h ((hdiv a).symm.trans ((congrArg (· / 2) he.symm).trans (hdiv b))),
   fun he => absurd ((hmod1 b).symm.trans ((congrArg (· % 2) he).trans (hmod0 a))) (by decide),
   fun he => absurd ((hmod0 b).symm.trans ((congrArg (· % 2) he).trans (hmod1 a))) (by decide),
   fun he => h (Nat.add_right_cancel he |> fun h2 =>
     (hdiv a).symm.trans ((congrArg (· / 2) h2.symm).trans (hdiv b)))⟩

/-- In-place watch append into a previously empty watch slice (`rsz = 0`, `0 < wlen`,
`wlen + 2 ≤ wcap`). -/
private theorem watchAppend_empty_ok {cv wl rw : Nat} {wvec wstk : List (BitVec 32)}
    {ow cr : BitVec 32}
    (hlay : WatchStackLayout cv wl wvec wstk) (hrw : rw < 2 * cv)
    (h2rw1 : 2 * rw + 1 < wvec.length) (hsz0 : watchSize wvec rw = 0)
    (hwl_pos : 0 < wl) (hwl_32 : wl < 2 ^ 32) (hwl2_le : wl + 2 ≤ wstk.length)
    (how_ne : ow ≠ 0xFFFFFFFF#32) (hcr_ne : cr ≠ 0xFFFFFFFF#32) :
    let wvec' := (wvec.set (2 * rw) (BitVec.ofNat 32 wl)).set (2 * rw + 1) 2#32
    let wstk' := (wstk.set wl ow).set (wl + 1) cr
    WatchStackLayout cv (wl + 2) wvec' wstk' ∧
    (∀ l < 2 * cv, l ≠ rw →
      watchSize wvec' l = watchSize wvec l ∧
      ∀ k < watchSize wvec l, wstk'[watchOff wvec' l + k]? = wstk[watchOff wvec l + k]?) ∧
    watchSize wvec' rw = watchSize wvec rw + 2 ∧
    (∀ k < watchSize wvec rw, wstk'[watchOff wvec' rw + k]? = wstk[watchOff wvec rw + k]?) ∧
    wstk'[watchOff wvec' rw + watchSize wvec rw]? = some ow ∧
    wstk'[watchOff wvec' rw + watchSize wvec rw + 1]? = some cr := by
  intro wvec' wstk'
  have h2rw0 : 2 * rw < wvec.length := Nat.lt_trans (Nat.lt_succ_self _) h2rw1
  have hwl1_lt : wl + 1 < wstk.length := hwl2_le
  have hwl0_lt : wl < wstk.length := Nat.lt_trans (Nat.lt_succ_self _) hwl1_lt
  have hoff_rw : watchOff wvec' rw = wl := by
    unfold watchOff; dsimp only [wvec']
    rw [List.getElem?_set_ne (Nat.ne_of_gt (Nat.lt_succ_self _)),
      List.getElem?_set_self h2rw0, Option.getD_some]
    exact bv32_ofNat_toNat hwl_32
  have hsz_rw : watchSize wvec' rw = 2 := by
    unfold watchSize; dsimp only [wvec']
    rw [List.getElem?_set_self ((List.length_set ..).symm ▸ h2rw1), Option.getD_some]; rfl
  have hoff_ne : ∀ j, j ≠ rw → watchOff wvec' j = watchOff wvec j := fun j hj => by
    have ⟨hn0, hn1, _, _⟩ := mul2_idx_ne hj
    unfold watchOff; dsimp only [wvec']
    rw [List.getElem?_set_ne hn1, List.getElem?_set_ne hn0]
  have hsz_ne : ∀ j, j ≠ rw → watchSize wvec' j = watchSize wvec j := fun j hj => by
    have ⟨_, _, hn2, hn3⟩ := mul2_idx_ne hj
    unfold watchSize; dsimp only [wvec']
    rw [List.getElem?_set_ne hn3, List.getElem?_set_ne hn2]
  have hdisj_wl : ∀ j < 2 * cv, ∀ k < watchSize wvec j, watchOff wvec j + k < wl := fun j hj k hk =>
    Nat.lt_of_lt_of_le (Nat.add_lt_add_left hk _) (hlay.bounds j hj)
  have hstk_pre : ∀ idx < wl, wstk'[idx]? = wstk[idx]? := fun idx hi => by
    dsimp only [wstk']
    rw [List.getElem?_set_ne (Nat.ne_of_gt (Nat.lt_trans hi (Nat.lt_succ_self _))),
      List.getElem?_set_ne (Nat.ne_of_gt hi)]
  have hstk_at0 : wstk'[wl]? = some ow := by
    dsimp only [wstk']
    rw [List.getElem?_set_ne (Nat.ne_of_gt (Nat.lt_succ_self _)), List.getElem?_set_self hwl0_lt]
  have hstk_at1 : wstk'[wl + 1]? = some cr := by
    dsimp only [wstk']; rw [List.getElem?_set_self ((List.length_set ..).symm ▸ hwl1_lt)]
  have hlay' : WatchStackLayout cv (wl + 2) wvec' wstk' := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro l hl
      by_cases hlrw : l = rw
      · subst l; rw [hoff_rw, hsz_rw]; exact Nat.le_refl _
      · rw [hoff_ne l hlrw, hsz_ne l hlrw]
        exact Nat.le_trans (hlay.bounds l hl) (Nat.le_add_right wl 2)
    · intro l hl hp
      by_cases hlrw : l = rw
      · subst l; rw [hoff_rw]; exact hwl_pos
      · rw [hoff_ne l hlrw]; rw [hsz_ne l hlrw] at hp; exact hlay.pos_off l hl hp
    · intro l1 l2 hl1 hl2 hne hp1 hp2
      by_cases h1 : l1 = rw
      · subst h1; rw [hoff_rw, hsz_rw, hoff_ne l2 hne.symm, hsz_ne l2 hne.symm]
        exact Or.inr (hlay.bounds l2 hl2)
      · by_cases h2 : l2 = rw
        · subst h2; rw [hoff_ne l1 h1, hsz_ne l1 h1, hoff_rw, hsz_rw]
          exact Or.inl (hlay.bounds l1 hl1)
        · rw [hoff_ne l1 h1, hsz_ne l1 h1, hoff_ne l2 h2, hsz_ne l2 h2]
          rw [hsz_ne l1 h1] at hp1; rw [hsz_ne l2 h2] at hp2
          exact hlay.disjoint l1 l2 hl1 hl2 hne hp1 hp2
    · intro l hl k hk
      by_cases hlrw : l = rw
      · subst l; rw [hoff_rw]; rw [hsz_rw] at hk
        rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hk) with hk0 | hk1
        · cases Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ hk0)
          rw [Nat.add_zero, hstk_at0]; exact fun h => how_ne (Option.some.inj h)
        · subst hk1; rw [hstk_at1]; exact fun h => hcr_ne (Option.some.inj h)
      · rw [hoff_ne l hlrw]; rw [hsz_ne l hlrw] at hk
        rw [hstk_pre _ (hdisj_wl l hl k hk)]; exact hlay.no_sentinel l hl k hk
  refine ⟨hlay', fun l hl hne => ⟨hsz_ne l hne, fun k hk => ?_⟩, ?_, ?_, ?_, ?_⟩
  · rw [hoff_ne l hne]; exact hstk_pre _ (hdisj_wl l hl k hk)
  · rw [hsz_rw, hsz0]
  · intro k hk; rw [hsz0] at hk; exact False.elim (Nat.not_lt_zero k hk)
  · rw [hoff_rw, hsz0, Nat.add_zero, hstk_at0]
  · rw [hoff_rw, hsz0, Nat.add_zero, hstk_at1]

/-- Loop step helper for `FlushLoopInv` extracting `ow.toNat < 2 * cur_vars` inside
`pairs_pres` from the incoming `DelayedWatchesPairsOk` hypothesis. -/
private theorem flushLoopInv_step {F_cur : List (List Nat)} {h0 h h' : FullHdr}
    {vs0 vs vs' : ArrVals} {idx0 idx dlen skip_lit : Nat}
    {rw : Nat} {ow cr : BitVec 32} {ok : Bool}
    (hfl : FlushLoopInv F_cur h0 h vs0 vs idx0 idx dlen skip_lit)
    (hdok : DelayedWatchesOk h0.cur_vars.toNat h0.arena_len.toNat vs0.arena vs0.delayed dlen
      skip_lit)
    (hcv_eq : h.cur_vars = h0.cur_vars) (hal_eq : h.arena_len = h0.arena_len)
    (hcv' : h'.cur_vars = h.cur_vars) (hal' : h'.arena_len = h.arena_len)
    (hcfg' : h.CfgEq h') (hb' : PropSearchHdrBounds h')
    (hl' : ArrLensOk h' delayedFlushArrs vs')
    (hun' : vs'.arena = vs.arena ∧ vs'.delayed = vs.delayed)
    (hlay' : WatchStackLayout h'.cur_vars.toNat h'.wlen.toNat vs'.watch_vec vs'.watch_stk)
    (hidx_lt : idx < dlen)
    (hdel_rw : (vs.delayed[3 * idx]?.getD 0#32).toNat = rw)
    (hdel_ow : vs.delayed[3 * idx + 1]? = some ow)
    (hdel_cr : vs.delayed[3 * idx + 2]? = some cr)
    (hother : ∀ l < 2 * h.cur_vars.toNat, l ≠ rw →
      watchSize vs'.watch_vec l = watchSize vs.watch_vec l ∧
      ∀ k < watchSize vs.watch_vec l,
        vs'.watch_stk[watchOff vs'.watch_vec l + k]? = vs.watch_stk[watchOff vs.watch_vec l + k]?)
    (hok_t : ok = true →
      watchSize vs'.watch_vec rw = watchSize vs.watch_vec rw + 2 ∧
      (∀ k < watchSize vs.watch_vec rw,
        vs'.watch_stk[watchOff vs'.watch_vec rw + k]? =
          vs.watch_stk[watchOff vs.watch_vec rw + k]?) ∧
      vs'.watch_stk[watchOff vs'.watch_vec rw + watchSize vs.watch_vec rw]? = some ow ∧
      vs'.watch_stk[watchOff vs'.watch_vec rw + watchSize vs.watch_vec rw + 1]? = some cr)
    (hok_f : ok = false →
      watchSize vs'.watch_vec rw = watchSize vs.watch_vec rw ∧
      ∀ k < watchSize vs.watch_vec rw,
        vs'.watch_stk[watchOff vs'.watch_vec rw + k]? =
          vs.watch_stk[watchOff vs.watch_vec rw + k]?) :
    FlushLoopInv F_cur h0 h' vs0 vs' idx0 (idx + 1) dlen skip_lit := by
  have hdok_h : DelayedWatchesOk h.cur_vars.toNat h.arena_len.toNat vs.arena vs.delayed dlen
      skip_lit := by
    rwa [hcv_eq, hal_eq, hfl.unowned.1, hfl.unowned.2]
  have ⟨hrw_lt, hrw_ne, how_f, hcr_lt, hcr_ref⟩ := hdok_h idx hidx_lt
  rw [hdel_rw] at hrw_lt hrw_ne
  have how_f' : (ow &&& pwBinFlag) = 0#32 := by
    have : vs.delayed[3 * idx + 1]?.getD 0#32 = ow := by rw [hdel_ow]; rfl
    rwa [this] at how_f
  have hcr_lt' : cr.toNat < 0x80000000 := by
    have : vs.delayed[3 * idx + 2]?.getD 0#32 = cr := by rw [hdel_cr]; rfl
    rwa [this] at hcr_lt
  have hcr_ref' : cr.toNat ∈ arenaClauseRefs vs.arena h.arena_len.toNat := by
    have : vs.delayed[3 * idx + 2]?.getD 0#32 = cr := by rw [hdel_cr]; rfl
    rwa [this] at hcr_ref
  have hdel_cr' : (vs.delayed[3 * idx + 2]?.getD 0#32).toNat = cr.toNat := by
    rw [hdel_cr]; rfl
  have hpw := pushWatch_preserves_watches (F_cur := F_cur) (wl := h.wlen.toNat)
    (wl' := h'.wlen.toNat) (skip_lit := skip_lit) (hcv'.symm ▸ hlay') hrw_lt how_f' hcr_lt'
    hcr_ref' hother hok_t hok_f
  refine ⟨hfl.cfg.trans hcfg', hb', hl', ⟨hun'.1.trans hfl.unowned.1, hun'.2.trans hfl.unowned.2⟩,
    hlay', fun hw0 => ?_, fun hsk off q p end_v hsw0 => ?_, fun hsl0 l hl hne => ?_,
    fun hdp hsl0 hwlp0 => ?_, fun hsk => ?_⟩
  · have hw1 := hfl.watches_pres hw0
    have hw2 := hpw.1 hw1
    rwa [hcv', hal', hun'.1]
  · have hsk_h : skip_lit < 2 * h.cur_vars.toNat := by rwa [hcv_eq]
    have hsw1 := hfl.split_pres hsk off q p end_v hsw0
    have hsw2 := hpw.2 hrw_ne hsk_h (watchOff vs.watch_vec skip_lit)
      (watchOff vs.watch_vec skip_lit + (q - off))
      (watchOff vs.watch_vec skip_lit + (p - off))
      (watchOff vs.watch_vec skip_lit + (end_v - off)) hsw1
    rw [Nat.add_sub_cancel_left, Nat.add_sub_cancel_left, Nat.add_sub_cancel_left] at hsw2
    rwa [hcv', hal', hun'.1]
  · rw [hcv', hal', hun'.1]
    have hl_h : l < 2 * h.cur_vars.toNat := by rwa [← hcv']
    have hsl1 := hfl.other_slices_pres hsl0
    by_cases hlrw : l = rw
    · subst l
      cases hok : ok
      · obtain ⟨hsz, hpre⟩ := hok_f hok
        rw [hsz]; exact Dense.watchSliceOk_relocate hpre (hsl1 rw hrw_lt hrw_ne)
      · obtain ⟨hsz, hpre, hw0, hw1⟩ := hok_t hok
        rw [hsz]; exact watchSliceOk_append_large hpre (hsl1 rw hrw_lt hrw_ne)
          hw0 hw1 how_f' hcr_lt' hcr_ref'
    · obtain ⟨hsz, hpre⟩ := hother l hl_h hlrw
      rw [hsz]; exact Dense.watchSliceOk_relocate hpre (hsl1 l hl_h hne)
  · obtain ⟨hdp1, hwlp1⟩ := hfl.pairs_pres hdp hsl0 hwlp0
    have how_lt : ow.toNat < 2 * h.cur_vars.toNat := by
      have hslot := (hdp1.2 idx (Nat.le_refl _) hidx_lt).1
      have : vs.delayed[3 * idx + 1]?.getD 0#32 = ow := by rw [hdel_ow]; rfl
      rwa [this] at hslot
    have hsl1 := hfl.other_slices_pres hsl0
    have hp := pushWatch_preserves_delayedPairs hdok_h hrw_lt how_lt how_f' hcr_lt' hcr_ref'
      hidx_lt hdel_rw hdel_cr' hother hok_t hok_f hdp1 hsl1 hwlp1
    rw [hcv', hal', hun'.1, hun'.2]
    exact hp
  · have hsk_h : skip_lit < 2 * h.cur_vars.toNat := by rwa [hcv_eq]
    have ⟨hs1, hk1⟩ := hfl.skip_pres hsk
    have ⟨hs2, hk2⟩ := hother skip_lit hsk_h hrw_ne.symm
    exact ⟨hs2.trans hs1, fun k hk => (hk2 k (by rwa [hs1])).trans (hk1 k hk)⟩

/-- Delayed-watch array lengths update under `flushVals`. -/
private theorem flushVals_lensOk {h0 h' : FullHdr} {vs0 : ArrVals}
    (hc : h0.CfgEq h') (hl0 : ArrLensOk h0 delayedFlushArrs vs0)
    {wvec' wstk' wsort' : List (BitVec 32)}
    (hwv : wvec'.length = 4 * h0.max_vars.toNat)
    (hws : wstk'.length = h0.wcap.toNat)
    (hwso : wsort'.length = 2 * h0.max_vars.toNat) :
    ArrLensOk h' delayedFlushArrs (flushVals vs0 wvec' wstk' wsort') := by
  have hmv : h'.max_vars = h0.max_vars := congrArg FullHdrCfg.max_vars hc
  have hwc : h'.wcap = h0.wcap := congrArg FullHdrCfg.wcap hc
  exact propArrLensOk_set (propArrLensOk_set (propArrLensOk_set (arrLensOk_congr_hdr hc hl0)
    (by rw [expectedArrLen_watch_vec, hmv]; exact hwv))
    (by rw [expectedArrLen_watch_stk, hwc]; exact hws))
    (by rw [expectedArrLen_wsort, hmv]; exact hwso)

/-- Delayed-watch bounds update when `wlen` stays within `wcap`. -/
public theorem propSearchHdrBounds_flushHdr {h0 : FullHdr} (hb0 : PropSearchHdrBounds h0)
    {wl wu : BitVec 64} (hwl : wl.toNat ≤ h0.wcap.toNat) :
    PropSearchHdrBounds (flushHdr h0 wl wu) where
  dense :=
    { max_vars_lt := hb0.dense.max_vars_lt
      arena_cap_lt := hb0.dense.arena_cap_lt
      wcap_lt := hb0.dense.wcap_lt
      cur_vars_le := hb0.dense.cur_vars_le
      arena_len_le := hb0.dense.arena_len_le
      wlen_le := hwl
      trail_end_le := hb0.dense.trail_end_le
      propagated_le := hb0.dense.propagated_le }
  delayed_cap_lt := hb0.delayed_cap_lt

public theorem delayed_get_eq {del : List (BitVec 32)} {k i : Nat} (hk : i = k)
    (hi : i < del.length) : del[k]? = some (del[i]'hi) := by
  subst hk; exact List.getElem?_eq_getElem hi

private theorem bv32_add2_eq (x : BitVec 32) :
    BitVec.setWidth 32 (BitVec.setWidth 64 x + 2#64) = BitVec.ofNat 32 (x.toNat + 2) := by
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.toNat_setWidth, BitVec.toNat_add]

private theorem bv32_trunc_u64 (x : BitVec 64) :
    BitVec.setWidth 32 x = BitVec.ofNat 32 x.toNat := by
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.toNat_setWidth]

public theorem bv32_toNat_eq_zero_of_setWidth64 {x : BitVec 32}
    (h : BitVec.setWidth 64 x = 0) : x.toNat = 0 := by
  have ht := congrArg BitVec.toNat h
  simp only [BitVec.toNat_setWidth] at ht
  rwa [Nat.mod_eq_of_lt (Nat.lt_trans x.isLt (by decide))] at ht

public theorem u64_add2_mod_le {x c : Nat} (hx : x ≤ c) (hc : c < 2 ^ 31)
    (h : (x + BitVec.toNat (2 : BitVec 64)) % 2 ^ 64 ≤ c) : x + 2 ≤ c := by
  have h2 : BitVec.toNat (2 : BitVec 64) = 2 := rfl
  have hlt : x + 2 < 2 ^ 64 :=
    Nat.lt_trans (Nat.add_lt_add_right (Nat.lt_of_le_of_lt hx hc) 2) (by decide)
  rw [h2, Nat.mod_eq_of_lt hlt] at h
  exact h

public theorem bv32_sum_eq_u64_toNat {a b : BitVec 32} {c : BitVec 64}
    (h : BitVec.setWidth 64 a + BitVec.setWidth 64 b = c) :
    a.toNat + b.toNat = c.toNat := by
  have ht := congrArg BitVec.toNat h
  have ha : a.toNat < 2 ^ 64 := Nat.lt_trans a.isLt (by decide)
  have hb : b.toNat < 2 ^ 64 := Nat.lt_trans b.isLt (by decide)
  have hab : a.toNat + b.toNat < 2 ^ 64 :=
    Nat.lt_trans (Nat.add_lt_add a.isLt b.isLt) (by decide)
  simp only [BitVec.toNat_add, BitVec.toNat_setWidth] at ht
  rw [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb, Nat.mod_eq_of_lt hab] at ht
  exact ht

private theorem delayed_entry_facts {cv al dlen skip_lit idx : Nat}
    {ar del : List (BitVec 32)} {rw ow cr : BitVec 32}
    (hdok : DelayedWatchesOk cv al ar del dlen skip_lit) (hidx_lt : idx < dlen)
    (hd0 : del[3 * idx]? = some rw) (hd1 : del[3 * idx + 1]? = some ow)
    (hd2 : del[3 * idx + 2]? = some cr) :
    rw.toNat < 2 * cv ∧ ow ≠ 0xFFFFFFFF#32 ∧ cr ≠ 0xFFFFFFFF#32 := by
  obtain ⟨hrw_lt, _, how_f, hcr_lt, _⟩ := hdok idx hidx_lt
  rw [hd0, Option.getD_some] at hrw_lt
  rw [hd1, Option.getD_some] at how_f
  rw [hd2, Option.getD_some] at hcr_lt
  exact ⟨hrw_lt, bv32_ne_sentinel_of_flag0 how_f,
    fun h => by rw [h] at hcr_lt; revert hcr_lt; decide⟩

private theorem flush_inPlace_common {F_cur : List (List Nat)} {h0 h : FullHdr}
    {vs0 : ArrVals} {wvec wstk wsort wvec' wstk' : List (BitVec 32)}
    {idx0 idx dlen skip_lit : Nat} {rw ow cr : BitVec 32} {wl' wu' : BitVec 64}
    (heq : h = flushHdr h0 h.wlen h.wusable)
    (hb0 : PropSearchHdrBounds h0) (hl0 : ArrLensOk h0 delayedFlushArrs vs0)
    (hdok : DelayedWatchesOk h0.cur_vars.toNat h0.arena_len.toNat vs0.arena vs0.delayed dlen
      skip_lit)
    (hfl : FlushLoopInv F_cur h0 h vs0 (flushVals vs0 wvec wstk wsort) idx0 idx dlen skip_lit)
    (hidx_lt : idx < dlen)
    (hd0 : vs0.delayed[3 * idx]? = some rw) (hd1 : vs0.delayed[3 * idx + 1]? = some ow)
    (hd2 : vs0.delayed[3 * idx + 2]? = some cr)
    (hwl'_le : wl'.toNat ≤ h0.wcap.toNat)
    (hwv'_len : wvec'.length = 4 * h0.max_vars.toNat)
    (hws'_len : wstk'.length = h0.wcap.toNat)
    (hwso_len : wsort.length = 2 * h0.max_vars.toNat)
    (happ :
      WatchStackLayout h0.cur_vars.toNat wl'.toNat wvec' wstk' ∧
      (∀ l < 2 * h0.cur_vars.toNat, l ≠ rw.toNat →
        watchSize wvec' l = watchSize wvec l ∧
        ∀ k < watchSize wvec l, wstk'[watchOff wvec' l + k]? = wstk[watchOff wvec l + k]?) ∧
      watchSize wvec' rw.toNat = watchSize wvec rw.toNat + 2 ∧
      (∀ k < watchSize wvec rw.toNat,
        wstk'[watchOff wvec' rw.toNat + k]? = wstk[watchOff wvec rw.toNat + k]?) ∧
      wstk'[watchOff wvec' rw.toNat + watchSize wvec rw.toNat]? = some ow ∧
      wstk'[watchOff wvec' rw.toNat + watchSize wvec rw.toNat + 1]? = some cr) :
    FlushLoopInv F_cur h0 (flushHdr h0 wl' wu') vs0 (flushVals vs0 wvec' wstk' wsort)
      idx0 (idx + 1) dlen skip_lit := by
  let h' := flushHdr h0 wl' wu'
  have hcv_h : h.cur_vars = h0.cur_vars := by rw [heq]; rfl
  have hal_h : h.arena_len = h0.arena_len := by rw [heq]; rfl
  have hcfg' : h.CfgEq h' := by rw [heq]; rfl
  have hwl_h' : h'.wlen = wl' := rfl
  have hcv_h' : h'.cur_vars = h0.cur_vars := rfl
  have hlay' : WatchStackLayout h'.cur_vars.toNat h'.wlen.toNat wvec' wstk' := by
    rw [hcv_h', hwl_h']; exact happ.1
  refine flushLoopInv_step (ok := true) hfl hdok hcv_h hal_h hcv_h.symm
    (by rw [hal_h]; rfl) hcfg' (propSearchHdrBounds_flushHdr hb0 hwl'_le)
    (flushVals_lensOk (flushHdr_cfgEq h0 wl' wu') hl0 hwv'_len hws'_len hwso_len)
    ⟨rfl, rfl⟩ hlay' hidx_lt
    (by change (vs0.delayed[3 * idx]?.getD 0#32).toNat = rw.toNat; rw [hd0]; rfl)
    hd1 hd2
    (fun l hl hne => happ.2.1 l (hcv_h ▸ hl) hne)
    (fun _ => ⟨happ.2.2.1, happ.2.2.2.1, happ.2.2.2.2.1, happ.2.2.2.2.2⟩)
    (fun h => absurd h (by decide))

private theorem rw_2idx1_lt {rw cv mv len : Nat}
    (hrw : rw < 2 * cv) (hcv : cv ≤ mv) (hlen : len = 4 * mv) : 2 * rw + 1 < len :=
  have hrw_mv : rw < 2 * mv := Nat.lt_of_lt_of_le hrw (Nat.mul_le_mul_left 2 hcv)
  have hwv4 : 4 * mv = 2 * (2 * mv) := Nat.mul_assoc 2 2 mv
  show 2 * rw + 2 ≤ len from
    (hlen.trans hwv4) ▸ (Nat.mul_succ 2 rw ▸ Nat.mul_le_mul_left 2 (Nat.succ_le_of_lt hrw_mv))

/-- Shared `FlushLoopInv` step for Branch 1: overwriting trailing `0xFFFFFFFF` sentinel slots. -/
public theorem flush_sentinel_loopInv {F_cur : List (List Nat)} {h0 h : FullHdr}
    {vs0 : ArrVals} {wvec wstk wsort : List (BitVec 32)}
    {idx0 idx dlen skip_lit : Nat} {rw ow cr off_bv sz_bv : BitVec 32} (wu' : BitVec 64)
    (heq : h = flushHdr h0 h.wlen h.wusable)
    (hb0 : PropSearchHdrBounds h0) (hl0 : ArrLensOk h0 delayedFlushArrs vs0)
    (hdok : DelayedWatchesOk h0.cur_vars.toNat h0.arena_len.toNat vs0.arena vs0.delayed dlen
      skip_lit)
    (hfl : FlushLoopInv F_cur h0 h vs0 (flushVals vs0 wvec wstk wsort) idx0 idx dlen skip_lit)
    (hidx_lt : idx < dlen)
    (hd0 : vs0.delayed[3 * idx]? = some rw) (hd1 : vs0.delayed[3 * idx + 1]? = some ow)
    (hd2 : vs0.delayed[3 * idx + 2]? = some cr)
    (hwv_len : wvec.length = 4 * h0.max_vars.toNat)
    (hws_len : wstk.length = h0.wcap.toNat) (hwso_len : wsort.length = 2 * h0.max_vars.toNat)
    (hoff : wvec[2 * rw.toNat]? = some off_bv) (hsz : wvec[2 * rw.toNat + 1]? = some sz_bv)
    (hsz_pos : 0 < sz_bv.toNat) (hend2_le : off_bv.toNat + sz_bv.toNat + 2 ≤ h.wlen.toNat)
    (hs0 : wstk[sz_bv.toNat + off_bv.toNat]? = some 0xFFFFFFFF#32)
    (hs1 : wstk[sz_bv.toNat + off_bv.toNat + 1]? = some 0xFFFFFFFF#32) :
    let wvec' := wvec.set (2 * rw.toNat + 1)
      (BitVec.setWidth 32 (BitVec.setWidth 64 sz_bv + 2#64))
    let wstk' := (wstk.set (sz_bv.toNat + off_bv.toNat) ow).set
      (sz_bv.toNat + off_bv.toNat + 1) cr
    FlushLoopInv F_cur h0 (flushHdr h0 h.wlen wu') vs0 (flushVals vs0 wvec' wstk' wsort)
      idx0 (idx + 1) dlen skip_lit := by
  obtain ⟨hrw_lt, how_ne, hcr_ne⟩ := delayed_entry_facts hdok hidx_lt hd0 hd1 hd2
  have hcv_le : h0.cur_vars.toNat ≤ h0.max_vars.toNat := hb0.toWatchHdrBounds.cur_vars_le
  have hwc_lt32 := propSearchHdrBounds_wcap_lt32 hb0
  have hwc_h : h.wcap = h0.wcap := by rw [heq]; rfl
  have hcv_h : h.cur_vars = h0.cur_vars := by rw [heq]; rfl
  have hwl_le : h.wlen.toNat ≤ h0.wcap.toNat := by
    rw [← hwc_h]; exact hfl.bounds.toWatchHdrBounds.wlen_le
  have h2rw1 := rw_2idx1_lt hrw_lt hcv_le hwv_len
  have hoff_eq : watchOff wvec rw.toNat = off_bv.toNat := by
    unfold watchOff; rw [hoff, Option.getD_some]
  have hsz_eq : watchSize wvec rw.toNat = sz_bv.toNat := by
    unfold watchSize; rw [hsz, Option.getD_some]
  have hlay : WatchStackLayout h0.cur_vars.toNat h.wlen.toNat wvec wstk := by
    simpa only [flushVals_watch_vec, flushVals_watch_stk, hcv_h] using hfl.layout
  have hcomm : sz_bv.toNat + off_bv.toNat =
      watchOff wvec rw.toNat + watchSize wvec rw.toNat := by
    rw [hoff_eq, hsz_eq, Nat.add_comm]
  have hend2_wv : watchOff wvec rw.toNat + watchSize wvec rw.toNat + 2 ≤ h.wlen.toNat := by
    rw [hoff_eq, hsz_eq]; exact hend2_le
  have hsz2_lt32 : watchSize wvec rw.toNat + 2 < 2 ^ 32 :=
    Nat.lt_trans (Nat.lt_of_le_of_lt
      (Nat.le_trans (Nat.le_add_left _ (watchOff wvec rw.toNat)) hend2_wv)
      (Nat.lt_of_le_of_lt hwl_le hwc_lt32)) (by decide)
  have hend1_ws : watchOff wvec rw.toNat + watchSize wvec rw.toNat + 1 < wstk.length :=
    hws_len.symm ▸ Nat.le_trans hend2_wv hwl_le
  have hres := watchAppend_sentinel_ok hlay hrw_lt h2rw1 (hsz_eq ▸ hsz_pos) hsz2_lt32
    hend2_wv (by rwa [← hcomm]) (by rwa [← hcomm]) hend1_ws how_ne hcr_ne
  dsimp only
  rw [hcomm, bv32_add2_eq, ← hsz_eq]
  exact flush_inPlace_common heq hb0 hl0 hdok hfl hidx_lt hd0 hd1 hd2 hwl_le
    (by rw [List.length_set, hwv_len]) (by rw [List.length_set, List.length_set, hws_len])
    hwso_len hres

/-- Shared `FlushLoopInv` step for Branch 2: appending at `wlen` onto an existing slice. -/
public theorem flush_end_loopInv {F_cur : List (List Nat)} {h0 h : FullHdr}
    {vs0 : ArrVals} {wvec wstk wsort : List (BitVec 32)}
    {idx0 idx dlen skip_lit : Nat} {rw ow cr off_bv sz_bv : BitVec 32} (wu' : BitVec 64)
    (heq : h = flushHdr h0 h.wlen h.wusable)
    (hb0 : PropSearchHdrBounds h0) (hl0 : ArrLensOk h0 delayedFlushArrs vs0)
    (hdok : DelayedWatchesOk h0.cur_vars.toNat h0.arena_len.toNat vs0.arena vs0.delayed dlen
      skip_lit)
    (hfl : FlushLoopInv F_cur h0 h vs0 (flushVals vs0 wvec wstk wsort) idx0 idx dlen skip_lit)
    (hidx_lt : idx < dlen)
    (hd0 : vs0.delayed[3 * idx]? = some rw) (hd1 : vs0.delayed[3 * idx + 1]? = some ow)
    (hd2 : vs0.delayed[3 * idx + 2]? = some cr)
    (hwv_len : wvec.length = 4 * h0.max_vars.toNat)
    (hws_len : wstk.length = h0.wcap.toNat) (hwso_len : wsort.length = 2 * h0.max_vars.toNat)
    (hoff : wvec[2 * rw.toNat]? = some off_bv) (hsz : wvec[2 * rw.toNat + 1]? = some sz_bv)
    (hsz_pos : 0 < sz_bv.toNat) (hend_eq : off_bv.toNat + sz_bv.toNat = h.wlen.toNat)
    (hwl2_le : h.wlen.toNat + 2 ≤ h0.wcap.toNat) :
    let wvec' := wvec.set (2 * rw.toNat + 1)
      (BitVec.setWidth 32 (BitVec.setWidth 64 sz_bv + 2#64))
    let wstk' := (wstk.set h.wlen.toNat ow).set (h.wlen.toNat + 1) cr
    FlushLoopInv F_cur h0 (flushHdr h0 (h.wlen + 2#64) wu') vs0
      (flushVals vs0 wvec' wstk' wsort) idx0 (idx + 1) dlen skip_lit := by
  obtain ⟨hrw_lt, how_ne, hcr_ne⟩ := delayed_entry_facts hdok hidx_lt hd0 hd1 hd2
  have hcv_le : h0.cur_vars.toNat ≤ h0.max_vars.toNat := hb0.toWatchHdrBounds.cur_vars_le
  have hwc_lt32 := propSearchHdrBounds_wcap_lt32 hb0
  have hcv_h : h.cur_vars = h0.cur_vars := by rw [heq]; rfl
  have h2rw1 := rw_2idx1_lt hrw_lt hcv_le hwv_len
  have hoff_eq : watchOff wvec rw.toNat = off_bv.toNat := by
    unfold watchOff; rw [hoff, Option.getD_some]
  have hsz_eq : watchSize wvec rw.toNat = sz_bv.toNat := by
    unfold watchSize; rw [hsz, Option.getD_some]
  have hlay : WatchStackLayout h0.cur_vars.toNat h.wlen.toNat wvec wstk := by
    simpa only [flushVals_watch_vec, flushVals_watch_stk, hcv_h] using hfl.layout
  have hwl2_lt32 : h.wlen.toNat + 2 < 2 ^ 32 :=
    Nat.lt_trans (Nat.lt_of_le_of_lt hwl2_le hwc_lt32) (by decide)
  have hadd2 : (h.wlen + 2#64).toNat = h.wlen.toNat + 2 :=
    bv64_add2_toNat (Nat.lt_trans hwl2_lt32 (by decide))
  have hsz2_lt32 : watchSize wvec rw.toNat + 2 < 2 ^ 32 :=
    Nat.lt_of_le_of_lt
      (Nat.add_le_add_right
        (hend_eq ▸ hsz_eq ▸ Nat.le_add_left sz_bv.toNat off_bv.toNat) 2)
      hwl2_lt32
  have hres := watchAppend_end_ok hlay hrw_lt h2rw1 (hsz_eq ▸ hsz_pos) hsz2_lt32
    (by rw [hoff_eq, hsz_eq]; exact hend_eq) (hws_len.symm ▸ hwl2_le) how_ne hcr_ne
  rw [← hadd2] at hres
  dsimp only
  rw [bv32_add2_eq, ← hsz_eq]
  exact flush_inPlace_common heq hb0 hl0 hdok hfl hidx_lt hd0 hd1 hd2 (hadd2.symm ▸ hwl2_le)
    (by rw [List.length_set, hwv_len]) (by rw [List.length_set, List.length_set, hws_len])
    hwso_len hres

/-- Shared `FlushLoopInv` step for Branch 3: allocating a fresh 2-slot slice at `wlen`. -/
public theorem flush_empty_loopInv {F_cur : List (List Nat)} {h0 h : FullHdr}
    {vs0 : ArrVals} {wvec wstk wsort : List (BitVec 32)}
    {idx0 idx dlen skip_lit : Nat} {rw ow cr sz_bv : BitVec 32} (wu' : BitVec 64)
    (heq : h = flushHdr h0 h.wlen h.wusable)
    (hb0 : PropSearchHdrBounds h0) (hl0 : ArrLensOk h0 delayedFlushArrs vs0)
    (hdok : DelayedWatchesOk h0.cur_vars.toNat h0.arena_len.toNat vs0.arena vs0.delayed dlen
      skip_lit)
    (hfl : FlushLoopInv F_cur h0 h vs0 (flushVals vs0 wvec wstk wsort) idx0 idx dlen skip_lit)
    (hidx_lt : idx < dlen)
    (hd0 : vs0.delayed[3 * idx]? = some rw) (hd1 : vs0.delayed[3 * idx + 1]? = some ow)
    (hd2 : vs0.delayed[3 * idx + 2]? = some cr)
    (hwv_len : wvec.length = 4 * h0.max_vars.toNat)
    (hws_len : wstk.length = h0.wcap.toNat) (hwso_len : wsort.length = 2 * h0.max_vars.toNat)
    (hsz : wvec[2 * rw.toNat + 1]? = some sz_bv) (hsz0 : sz_bv.toNat = 0)
    (hwl_pos : 0 < h.wlen.toNat) (hwl2_le : h.wlen.toNat + 2 ≤ h0.wcap.toNat) :
    let wvec' := (wvec.set (2 * rw.toNat) (BitVec.setWidth 32 h.wlen)).set (2 * rw.toNat + 1) 2#32
    let wstk' := (wstk.set h.wlen.toNat ow).set (h.wlen.toNat + 1) cr
    FlushLoopInv F_cur h0 (flushHdr h0 (h.wlen + 2#64) wu') vs0
      (flushVals vs0 wvec' wstk' wsort) idx0 (idx + 1) dlen skip_lit := by
  obtain ⟨hrw_lt, how_ne, hcr_ne⟩ := delayed_entry_facts hdok hidx_lt hd0 hd1 hd2
  have hcv_le : h0.cur_vars.toNat ≤ h0.max_vars.toNat := hb0.toWatchHdrBounds.cur_vars_le
  have hwc_lt32 := propSearchHdrBounds_wcap_lt32 hb0
  have hcv_h : h.cur_vars = h0.cur_vars := by rw [heq]; rfl
  have h2rw1 := rw_2idx1_lt hrw_lt hcv_le hwv_len
  have hsz_eq : watchSize wvec rw.toNat = 0 := by
    unfold watchSize; rw [hsz, Option.getD_some]; exact hsz0
  have hlay : WatchStackLayout h0.cur_vars.toNat h.wlen.toNat wvec wstk := by
    simpa only [flushVals_watch_vec, flushVals_watch_stk, hcv_h] using hfl.layout
  have hwl2_lt32 : h.wlen.toNat + 2 < 2 ^ 32 :=
    Nat.lt_trans (Nat.lt_of_le_of_lt hwl2_le hwc_lt32) (by decide)
  have hadd2 : (h.wlen + 2#64).toNat = h.wlen.toNat + 2 :=
    bv64_add2_toNat (Nat.lt_trans hwl2_lt32 (by decide))
  have hres := watchAppend_empty_ok hlay hrw_lt h2rw1 hsz_eq hwl_pos
    (Nat.lt_of_le_of_lt (Nat.le_add_right h.wlen.toNat 2) hwl2_lt32)
    (hws_len.symm ▸ hwl2_le) how_ne hcr_ne
  rw [← hadd2] at hres
  dsimp only
  rw [bv32_trunc_u64]
  exact flush_inPlace_common heq hb0 hl0 hdok hfl hidx_lt hd0 hd1 hd2 (hadd2.symm ▸ hwl2_le)
    (by rw [List.length_set, List.length_set, hwv_len])
    (by rw [List.length_set, List.length_set, hws_len]) hwso_len hres

/-- Shared helper for calling `kissat_push_watch(h, rw, ow, cr, 2u)` inside delayed flush proofs. -/
private theorem flush_delayed_push_call {F_cur : List (List Nat)} {hp : BitVec 64}
    {h0 h : FullHdr} {vs0 : ArrVals} {R : Mem 64 → Prop}
    {wvec wstk wsort : List (BitVec 32)}
    {idx0 idx dlen skip_lit : Nat} {rw ow cr : BitVec 32}
    {m : Mem 64} {Q' : Post [.bool]} {X : XPost}
    (heq : h = flushHdr h0 h.wlen h.wusable)
    (hl0 : ArrLensOk h0 delayedFlushArrs vs0)
    (hdok : DelayedWatchesOk h0.cur_vars.toNat h0.arena_len.toNat vs0.arena vs0.delayed dlen
      skip_lit)
    (hfl : FlushLoopInv F_cur h0 h vs0 (flushVals vs0 wvec wstk wsort) idx0 idx dlen skip_lit)
    (hm : FlushMem hp h wvec wstk wsort vs0.delayed R m)
    (hidx_lt : idx < dlen)
    (hrw_eq : vs0.delayed[3 * idx]? = some rw)
    (how_eq : vs0.delayed[3 * idx + 1]? = some ow)
    (hcr_eq : vs0.delayed[3 * idx + 2]? = some cr)
    (hk : ∀ (ok : Bool) (h' : FullHdr)
      (wvec' wstk' wsort' : List (BitVec 32)) (m' : Mem 64),
      h' = flushHdr h0 h'.wlen h'.wusable →
      FlushLoopInv F_cur h0 h' vs0 (flushVals vs0 wvec' wstk' wsort')
        idx0 (idx + 1) dlen skip_lit →
      FlushMem hp h' wvec' wstk' wsort' vs0.delayed R m' →
      Q' (ok, ()) m') :
    pushWatchSpec (hp, rw, ow, cr, 2#32, ()) m Q' X := by
  have hdok_entry := hdok idx hidx_lt
  have how_f : (ow &&& pwBinFlag) = 0#32 := by
    have h1 : vs0.delayed[3 * idx + 1]?.getD 0#32 = ow := by rw [how_eq]; rfl
    rw [h1] at hdok_entry; exact hdok_entry.2.2.1
  have hcr_lt : cr.toNat < 0x80000000 := by
    have h2 : vs0.delayed[3 * idx + 2]?.getD 0#32 = cr := by rw [hcr_eq]; rfl
    rw [h2] at hdok_entry; exact hdok_entry.2.2.2.1
  have how_ne : ow ≠ 0xFFFFFFFF#32 := bv32_ne_sentinel_of_flag0 how_f
  have hcr_ne : cr ≠ 0xFFFFFFFF#32 := by
    intro h; subst h; revert hcr_lt; decide
  refine ⟨h, flushVals vs0 wvec wstk wsort,
    array (t := i32) h0.delayed vs0.delayed ⋆ R,
    hfl.bounds.toWatchHdrBounds,
    arrLensOk_mono watchPushArrs_subset_delayedFlush hfl.lens,
    hfl.layout,
    fun h => absurd h (by decide),
    fun _ => ⟨how_ne, hcr_ne⟩,
    flushMem_to_watchPush hfl.cfg hm,
    fun ok wvec' wstk' wsort' wlen' wu' m' hb' hl' hlay' hother hok_t hok_f hm' => ?_⟩
  let h' := pushWatchHdr h wlen' wu'
  have heq' : h' = flushHdr h0 h'.wlen h'.wusable := by
    dsimp only [h']; rw [flushHdr_pushWatch heq wlen' wu']; rfl
  have hb_ps : PropSearchHdrBounds h' := propSearchHdrBounds_pushWatchHdr hfl.bounds hb'
  have hc' : h0.CfgEq h' := hfl.cfg.trans (rfl : h.CfgEq h')
  have hmv' : h'.max_vars = h0.max_vars := congrArg FullHdrCfg.max_vars hc'
  have hwc' : h'.wcap = h0.wcap := congrArg FullHdrCfg.wcap hc'
  have hwv_len : wvec'.length = 4 * h0.max_vars.toNat := by
    have h1 := hl' .watch_vec (by decide)
    dsimp only [ArrVals.get, ArrVals.set, flushVals, expectedArrLen] at h1
    rwa [hmv'] at h1
  have hws_len : wstk'.length = h0.wcap.toNat := by
    have h1 := hl' .watch_stk (by decide)
    dsimp only [ArrVals.get, ArrVals.set, flushVals, expectedArrLen] at h1
    rwa [hwc'] at h1
  have hwso_len : wsort'.length = 2 * h0.max_vars.toNat := by
    have h1 := hl' .wsort (by decide)
    dsimp only [ArrVals.get, ArrVals.set, flushVals, expectedArrLen] at h1
    rwa [hmv'] at h1
  have hl_ps : ArrLensOk h' delayedFlushArrs (flushVals vs0 wvec' wstk' wsort') :=
    flushVals_lensOk hc' hl0 hwv_len hws_len hwso_len
  have hcv_h : h.cur_vars = h0.cur_vars := by rw [heq]; rfl
  have hal_h : h.arena_len = h0.arena_len := by rw [heq]; rfl
  have hfl' := flushLoopInv_step (h' := h') (rw := rw.toNat) (ow := ow)
    (cr := cr) (ok := ok) hfl hdok hcv_h hal_h rfl rfl (rfl : h.CfgEq h') hb_ps hl_ps
    ⟨rfl, rfl⟩ hlay' hidx_lt
    (by change (vs0.delayed[3 * idx]?.getD 0#32).toNat = rw.toNat; rw [hrw_eq]; rfl)
    (by change vs0.delayed[3 * idx + 1]? = some ow; exact how_eq)
    (by change vs0.delayed[3 * idx + 2]? = some cr; exact hcr_eq)
    (fun l hl hne => hother l (hcv_h ▸ hl) hne)
    (fun hok => by
      obtain ⟨_, _, hsz, hpre, ha0, ha1⟩ := hok_t hok
      exact ⟨hsz, hpre, ha0, ha1 rfl⟩)
    (fun hok => by
      obtain ⟨hfn, _⟩ := hok_f hok
      have hrw_lt := (hdok idx hidx_lt).1
      rw [show (vs0.delayed[3 * idx]?.getD 0#32).toNat = rw.toNat by rw [hrw_eq]; rfl] at hrw_lt
      exact hfn (hcv_h.symm ▸ hrw_lt))
  exact hk ok h' wvec' wstk' wsort' m' heq' hfl' (flushMem_of_watchPush hfl.cfg hm')

private abbrev SlowPost (hp : BitVec 64) (F_cur : List (List Nat))
    (h0 : FullHdr) (vs0 : ArrVals) (idx0 dlen skip_lit : Nat)
    (R : Mem 64 → Prop) (Q : Post [.bool]) : Prop :=
  ∀ (ok : Bool) (wlen' wu' : BitVec 64)
    (wvec' wstk' wsort' : List (BitVec 32)) (m' : Mem 64),
    let h' := (h0.set_wlen wlen').set_wusable wu'
    let vs' := ((vs0.set .watch_vec wvec').set .watch_stk wstk').set .wsort wsort'
    FlushWatchesPost F_cur h0 h' vs0 vs' idx0 dlen skip_lit →
    (DelayedFlushMem hp h' vs' ⋆ R) m' → Q (ok, ()) m'

private def SlowCtx (Γ : Env) (hp : BitVec 64) (F_cur : List (List Nat))
    (h0 : FullHdr) (vs0 : ArrVals) (idx0 dlen skip_lit : Nat)
    (R : Mem 64 → Prop) (Q : Post [.bool]) : Prop :=
  Γ.Has "kissat_push_watch" pushWatchSpec ∧
  PropSearchHdrBounds h0 ∧
  ArrLensOk h0 delayedFlushArrs vs0 ∧
  DelayedWatchesOk h0.cur_vars.toNat h0.arena_len.toNat vs0.arena vs0.delayed dlen skip_lit ∧
  SlowPost hp F_cur h0 vs0 idx0 dlen skip_lit R Q

private theorem slow_exit {hp : BitVec 64} {F_cur : List (List Nat)} {h0 h : FullHdr}
    {vs0 : ArrVals} {idx0 idx dlen skip_lit : Nat} {R : Mem 64 → Prop} {Q : Post [.bool]}
    {wvec wstk wsort : List (BitVec 32)} {m : Mem 64}
    (hpost : SlowPost hp F_cur h0 vs0 idx0 dlen skip_lit R Q)
    (heq : h = flushHdr h0 h.wlen h.wusable)
    (hfl : FlushLoopInv F_cur h0 h vs0 (flushVals vs0 wvec wstk wsort) idx0 idx dlen skip_lit)
    (hm : FlushMem hp h wvec wstk wsort vs0.delayed R m) (ok : Bool) : Q (ok, ()) m :=
  have hp' := hfl.toPost
  have hm' := flushMem_to_delayed hfl.cfg heq hm
  have heq' : (h0.set_wlen h.wlen).set_wusable h.wusable = h := heq.symm
  hpost ok h.wlen h.wusable wvec wstk wsort m
    (by rw [heq']; exact hp') hm'

/-! ## Boxed Subexpression Slices & 2-Atom Helpers for `kissat_flush_delayed_slow` -/

private theorem s_perm2 {A B C : Mem 64 → Prop} {m : Mem 64}
    (hm : (A ⋆ (B ⋆ C)) m) : (B ⋆ (A ⋆ C)) m := by
  framecalc

private theorem s_perm3 {A B C D : Mem 64 → Prop} {m : Mem 64}
    (hm : (A ⋆ (B ⋆ (C ⋆ D))) m) : (C ⋆ (A ⋆ (B ⋆ D))) m := by
  framecalc

private theorem s_perm3_un {A B C D : Mem 64 → Prop} {m : Mem 64}
    (hm : (C ⋆ (A ⋆ (B ⋆ D))) m) : (A ⋆ (B ⋆ (C ⋆ D))) m := by
  framecalc

private theorem s_perm5 {A B C D E F : Mem 64 → Prop} {m : Mem 64}
    (hm : (A ⋆ (B ⋆ (C ⋆ (D ⋆ (E ⋆ F))))) m) :
    (E ⋆ (A ⋆ (B ⋆ (C ⋆ (D ⋆ F))))) m := by
  framecalc

private theorem s_mul3_lt_pow64 {idx dcap : Nat} (hi : idx ≤ dcap) (hc : dcap < 2 ^ 31) :
    3 * idx < 2 ^ 64 :=
  Nat.lt_of_le_of_lt (Nat.mul_le_mul_left 3 hi)
    (Nat.lt_trans (Nat.mul_lt_mul_of_pos_left hc (by decide : 0 < 3)) (by decide))

private theorem s_bv64_add1_eq_lt {w : BitVec 64} {n : Nat}
    (h1 : w.toNat + 1 < n) (hn : n < 2 ^ 61) :
    (w + 1#64).toNat = w.toNat + 1 ∧ (w + 1#64).toNat < n := by
  have heq : (w + 1#64).toNat = w.toNat + 1 :=
    bv64_add1_toNat (Nat.lt_trans h1 (Nat.lt_trans hn (by decide)))
  exact ⟨heq, heq.symm ▸ h1⟩

private theorem s_bv64_u32_add_eq {a b : BitVec 32} :
    (BitVec.setWidth 64 a + BitVec.setWidth 64 b).toNat = a.toNat + b.toNat := by
  have ha : a.toNat < 2 ^ 64 := Nat.lt_trans a.isLt (by decide)
  have hb : b.toNat < 2 ^ 64 := Nat.lt_trans b.isLt (by decide)
  have hab : a.toNat + b.toNat < 2 ^ 64 :=
    Nat.lt_trans (Nat.add_lt_add a.isLt b.isLt) (by decide)
  simp only [BitVec.toNat_add, BitVec.toNat_setWidth,
    Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb, Nat.mod_eq_of_lt hab]

private theorem s_del_idx3_bounds {idx dcap len : Nat}
    (hlen : len = 3 * dcap) (hdc : dcap < 2 ^ 31) (hidx : idx < dcap) :
    3 * idx < len ∧ 3 * idx + 1 < len ∧ 3 * idx + 2 < len ∧ len < 2 ^ 61 ∧
      (BitVec.ofNat 64 (3 * idx)).toNat = 3 * idx ∧
      (BitVec.ofNat 64 (3 * idx) + 1#64).toNat = 3 * idx + 1 ∧
      (BitVec.ofNat 64 (3 * idx) + 2#64).toNat = 3 * idx + 2 := by
  have h3 : 3 * idx + 3 ≤ len :=
    hlen ▸ (Nat.mul_succ 3 idx ▸ Nat.mul_le_mul_left 3 (Nat.succ_le_of_lt hidx))
  have h2 : 3 * idx + 2 < len := h3
  have h1 : 3 * idx + 1 < len := Nat.lt_trans (Nat.lt_succ_self _) h2
  have h0 : 3 * idx < len := Nat.lt_trans (Nat.lt_succ_self _) h1
  have hlt61 : len < 2 ^ 61 :=
    Nat.lt_trans (hlen ▸ Nat.mul_lt_mul_of_pos_left hdc (by decide : 0 < 3)) (by decide)
  have hj : (BitVec.ofNat 64 (3 * idx)).toNat = 3 * idx :=
    bv64_ofNat_toNat (Nat.lt_trans h0 (Nat.lt_trans hlt61 (by decide)))
  have hj1 : (BitVec.ofNat 64 (3 * idx) + 1#64).toNat = 3 * idx + 1 := by
    rw [(s_bv64_add1_eq_lt (w := BitVec.ofNat 64 (3 * idx)) (hj.symm ▸ h1) hlt61).1, hj]
  have hj2 : (BitVec.ofNat 64 (3 * idx) + 2#64).toNat = 3 * idx + 2 := by
    rw [BitVec.toNat_add, hj]
    exact Nat.mod_eq_of_lt (Nat.lt_trans h2 (Nat.lt_trans hlt61 (by decide)))
  exact ⟨h0, h1, h2, hlt61, hj, hj1, hj2⟩

private theorem s_wvec_idx2_bounds {rw mv len : Nat}
    (hlen : len = 4 * mv) (hmv : 2 * mv < 2 ^ 32) (hrw : rw < 2 * mv) :
    2 * rw < len ∧ 2 * rw + 1 < len ∧ len < 2 ^ 61 := by
  have hwv4 : 4 * mv = 2 * (2 * mv) := Nat.mul_assoc 2 2 mv
  have h2 : 2 * rw + 2 ≤ len :=
    (hlen.trans hwv4) ▸ (Nat.mul_succ 2 rw ▸ Nat.mul_le_mul_left 2 (Nat.succ_le_of_lt hrw))
  have h1 : 2 * rw + 1 < len := h2
  have h0 : 2 * rw < len := Nat.lt_trans (Nat.lt_succ_self _) h1
  have hlt61 : len < 2 ^ 61 :=
    Nat.lt_trans ((hlen.trans hwv4) ▸ Nat.mul_lt_mul_of_pos_left hmv (by decide : 0 < 2))
      (by decide)
  exact ⟨h0, h1, hlt61⟩

private theorem s_wstk_len_lt61 {len wcap : Nat} (hlen : len = wcap) (hwc : wcap < 2 ^ 31) :
    len < 2 ^ 61 :=
  Nat.lt_trans (hlen ▸ hwc) (by decide)

private theorem s_bv64_add3_eq {j : BitVec 64} {idx dcap : Nat}
    (hj : j.toNat = 3 * idx) (hlt : idx < dcap) (hcap : dcap < 2 ^ 31) :
    j + 3 = BitVec.ofNat 64 (3 * (idx + 1)) := by
  apply BitVec.eq_of_toNat_eq
  have h1 : 3 * (idx + 1) < 2 ^ 64 := s_mul3_lt_pow64 (Nat.succ_le_of_lt hlt) hcap
  change (j + 3#64).toNat = _
  rw [bv64_add3_toNat (hj.symm ▸ (Nat.mul_succ 3 idx ▸ h1)), hj, bv64_ofNat_toNat h1]
  exact (Nat.mul_succ 3 idx).symm

private c0_subexpr_slice! sPreLoop from kissat_flush_delayed_slow_body at []
  cut [kBody at [to_jnz, jnzT, to_group]]
private c0_subexpr sBody from kissat_flush_delayed_slow_body at [to_jnz, jnzT, to_group]
private c0_subexpr_slice! sEntryHdr from sPreLoop at []
  cut [kDel at [to_load, loadSkip]]
private c0_subexpr sEntryRest from sPreLoop at [to_load, loadSkip]
private c0_subexpr sAfterEntry from sPreLoop at [to_call]
private c0_subexpr_slice! sFirstCall from sAfterEntry at []
  cut [kInit at [callSkip, jnzT]]
private c0_subexpr sAfterCall from sAfterEntry at [callSkip, jnzT]
private c0_subexpr sInitHdr from sAfterCall at []
private c0_subexpr! sLoop from sBody at [body 0]
private c0_subexpr_slice! sLoopHead from sLoop at []
  cut [kIn at [to_jnz, jnzT], kOut at [to_jnz, jnzF]]
private c0_subexpr sInLoop from sLoop at [to_jnz, jnzT]
private c0_subexpr_slice! sLoadEntry from sInLoop at []
  cut [kDisp at [to_group]]
private c0_subexpr_slice! sLoadDel from sLoadEntry at []
  cut [kHdr at [to_load 3, loadSkip]]
private c0_subexpr sLoadAfterDel from sLoadEntry at [to_load 3, loadSkip]
private c0_subexpr_slice! sLoadHdr2 from sLoadAfterDel at []
  cut [kWv at [to_load 2, loadSkip]]
private c0_subexpr sLoadWvec from sLoadAfterDel at [to_load 2, loadSkip]
private c0_subexpr sDisp from sInLoop at [to_group]

private c0_subexpr_slice! sSentinelPre from sDisp at [entry, entry]
  cut [kLoads at [to_jnz, jnzT, to_jnz, jnzT]]
private c0_subexpr_slice! sSentinelLds from sDisp
  at [entry, entry, to_jnz, jnzT, to_jnz, jnzT]
  cut [kStore at [to_jnz, jnzT, to_jnz, jnzT]]
private c0_subexpr sSentinelSt from sDisp
  at [entry, entry, to_jnz, jnzT, to_jnz, jnzT, to_jnz, jnzT, to_jnz, jnzT]
private c0_subexpr_slice! sSentinelSt1 from sSentinelSt at []
  cut [kSt2 at [to_store 2, storeSkip]]
private c0_subexpr sSentinelWu from sSentinelSt at [to_store 3, storeSkip]
private c0_subexpr sSentinelWuSt from sSentinelWu at [entry, to_jnz, jnzT]

private c0_subexpr_slice! sEndChk from sDisp at [entry, body 0, entry, entry]
  cut [kStore at [to_jnz, jnzT, to_jnz, jnzT, to_jnz, jnzT]]
private c0_subexpr sEndSt from sDisp
  at [entry, body 0, entry, entry, to_jnz, jnzT, to_jnz, jnzT, to_jnz, jnzT]
private c0_subexpr_slice! sEndSt1 from sEndSt at []
  cut [kSt2 at [to_store 2, storeSkip]]
private c0_subexpr sEndSt2 from sEndSt at [to_store 2, storeSkip]
private c0_subexpr_slice! sWvecBump from sEndSt2 at []
  cut [kBump at [to_store, storeSkip]]
private c0_subexpr sStoreWlen from sEndSt2 at [to_store, storeSkip]

private c0_subexpr_slice! sEmptyChk from sDisp at [entry, body 0, entry, body 0, entry, entry]
  cut [kStore at [to_jnz, jnzT, to_jnz, jnzT, to_jnz, jnzT]]
private c0_subexpr sEmptySt from sDisp
  at [entry, body 0, entry, body 0, entry, entry, to_jnz, jnzT, to_jnz, jnzT, to_jnz, jnzT]
private c0_subexpr_slice! sEmptySt1 from sEmptySt at []
  cut [kSt2 at [to_store 2, storeSkip]]

private c0_subexpr sPush from sDisp at [entry, body 0, entry, body 0, entry, body 0]
private c0_subexpr sPushReload from sPush at [callSkip, jnzT]

private theorem sEntryHdr_wp {Γ : Env} {Q : Post [.bool]} {X : XPost} {m : Mem 64}
    {hp : BitVec 64} {h0 : FullHdr} {R_hdr : Mem 64 → Prop}
    {kDel : BitVec 64 → Expr Val Cont [.bool]}
    (hm : (Eq (h0.At hp) ⋆ R_hdr) m) (hk : wp Γ Q X (kDel h0.delayed) m) :
    wp Γ Q X (sEntryHdr hp kDel) m := by
  unfold sEntryHdr
  sym =>
    fsteps_nogrp
    · ftactic => exact hk

private theorem sInitHdr_wp {Γ : Env} {Q : Post [.bool]} {X : XPost} {m : Mem 64}
    {hp j : BitVec 64} {h1 : FullHdr} {R_hdr : Mem 64 → Prop}
    {kBody : BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → Expr Val Cont [.bool]}
    {delPtr : BitVec 64}
    (hm : (Eq (h1.At hp) ⋆ R_hdr) m)
    (hk : wp Γ Q X (kBody delPtr (j + 3) h1.watch_vec h1.watch_stk h1.wcap) m) :
    wp Γ Q X (sInitHdr hp j kBody delPtr) m := by
  unfold sInitHdr
  sym =>
    fsteps_nogrp
    · ftactic => exact hk

private theorem sLoadHdr2_wp {Γ : Env} {Q : Post [.bool]} {X : XPost} {m : Mem 64}
    {hp : BitVec 64} {hL : FullHdr} {R_hdr : Mem 64 → Prop}
    {kWv : BitVec 64 → BitVec 64 → Expr Val Cont [.bool]}
    (hm : (Eq (hL.At hp) ⋆ R_hdr) m)
    (hk : wp Γ Q X (kWv hL.wlen hL.wusable) m) :
    wp Γ Q X (sLoadHdr2 hp kWv) m := by
  unfold sLoadHdr2
  sym =>
    fsteps_nogrp
    · ftactic => exact hk

private theorem sPushReload_wp {Γ : Env} {Q : Post [.bool]} {X : XPost} {m : Mem 64}
    {hp : BitVec 64} {h' : FullHdr} {R_hdr : Mem 64 → Prop} {kOk : Cont [i64]}
    (hm : (Eq (h'.At hp) ⋆ R_hdr) m) (hk : kOk (h'.watch_stk, ()) m) :
    wp Γ Q X (sPushReload hp (kOk, ())) m := by
  unfold sPushReload
  sym =>
    fsteps_nogrp

private theorem sStoreWlen_wp {Γ : Env} {Q : Post [.bool]} {X : XPost} {ml : Mem 64}
    {hp wstkPtr : BitVec 64} {hL : FullHdr} {R_hdr : Mem 64 → Prop} {kOk : Cont [i64]}
    (hm : (Eq (hL.At hp) ⋆ R_hdr) ml)
    (hk : ∀ m' : Mem 64, (Eq ((hL.set_wlen (hL.wlen + 2#64)).At hp) ⋆ R_hdr) m' →
      kOk (wstkPtr, ()) m') :
    wp Γ Q X (sStoreWlen hp wstkPtr hL.wlen (kOk, ())) ml := by
  unfold sStoreWlen
  sym =>
    fsteps_nogrp
    · ftactic => assumption

private theorem sSentinelWuSt_wp {Γ : Env} {Q : Post [.bool]} {X : XPost} {ml : Mem 64}
    {hp wu : BitVec 64} {hL : FullHdr} {R_hdr : Mem 64 → Prop} {kWu : Cont []}
    (hm : (Eq (hL.At hp) ⋆ R_hdr) ml)
    (hk : ∀ m' : Mem 64, (Eq ((hL.set_wusable (wu - 2#64)).At hp) ⋆ R_hdr) m' → kWu () m') :
    wp Γ Q X (sSentinelWuSt hp wu (kWu, ())) ml := by
  unfold sSentinelWuSt
  sym =>
    fsteps_nogrp
    · ftactic => assumption

private theorem sSentinelWu_wp {Γ : Env} {Q : Post [.bool]} {X : XPost} {ml : Mem 64}
    {hp wstkPtr : BitVec 64} {h0 hL : FullHdr} {R_hdr : Mem 64 → Prop} {kOk : Cont [i64]}
    (heqL : hL = flushHdr h0 hL.wlen hL.wusable)
    (hm : (Eq (hL.At hp) ⋆ R_hdr) ml)
    (hk : ∀ (wu' : BitVec 64) (m' : Mem 64),
      (Eq ((flushHdr h0 hL.wlen wu').At hp) ⋆ R_hdr) m' → kOk (wstkPtr, ()) m') :
    wp Γ Q X (sSentinelWu hp wstkPtr hL.wusable (kOk, ())) ml := by
  unfold sSentinelWu
  refine wp_join0 (fun m' => ∃ wu' : BitVec 64,
      (Eq ((flushHdr h0 hL.wlen wu').At hp) ⋆ R_hdr) m')
    (fun _ m' ⟨wu', hm'⟩ => by rw [Blocks.get_here]; exact hk wu' m' hm') ?_
  intro Jw hJw
  sym =>
    fstep
    fstep
    · ftactic =>
        have hw := flushHdr_set_wusable heqL (hL.wusable - 2#64)
        dsimp only [flushHdr] at hw
        exact sSentinelWuSt_wp hm fun m' hm' => hJw m' ⟨hL.wusable - 2#64, by rwa [← hw]⟩
    · ftactic =>
        exact hJw ml ⟨hL.wusable, heqL ▸ hm⟩

private theorem sLoadDel_wp {Γ : Env} {Q : Post [.bool]} {X : XPost} {ml : Mem 64}
    {delPtr : BitVec 64} {del : List (BitVec 32)} {R_del : Mem 64 → Prop}
    {idx dcap : Nat}
    {kHdr : BitVec 32 → BitVec 32 → BitVec 32 → Expr Val Cont [.bool]}
    (hdl_len : del.length = 3 * dcap) (hdcap_lt : dcap < 2 ^ 31) (hidx_lt : idx < dcap)
    (hm : (array (t := i32) delPtr del ⋆ R_del) ml)
    (hk : ∀ (h3i0 : 3 * idx < del.length) (h3i1 : 3 * idx + 1 < del.length)
      (h3i2 : 3 * idx + 2 < del.length),
      wp Γ Q X (kHdr (del[3 * idx]'h3i0) (del[3 * idx + 1]'h3i1) (del[3 * idx + 2]'h3i2)) ml) :
    wp Γ Q X (sLoadDel delPtr (BitVec.ofNat 64 (3 * idx)) kHdr) ml := by
  obtain ⟨h3i0, h3i1, h3i2, hdl_lt61, hj0, hj1, hj2⟩ :=
    s_del_idx3_bounds hdl_len hdcap_lt hidx_lt
  have hbd0 : (BitVec.ofNat 64 (3 * idx)).toNat < del.length := hj0.symm ▸ h3i0
  have hbd1 : (BitVec.ofNat 64 (3 * idx) + 1#64).toNat < del.length := hj1.symm ▸ h3i1
  have hbd2 : (BitVec.ofNat 64 (3 * idx) + 2#64).toNat < del.length := hj2.symm ▸ h3i2
  have _ := hdl_lt61; have _ := hbd0; have _ := hbd1; have _ := hbd2
  unfold sLoadDel
  sym =>
    fsteps_nogrp
    · ftactic => exact hk h3i0 h3i1 h3i2

private theorem sLoadWvec_wp {Γ : Env} {Q : Post [.bool]} {X : XPost} {ml : Mem 64}
    {wvecPtr wlen wu : BitVec 64} {wvec : List (BitVec 32)} {R_wv : Mem 64 → Prop}
    {rw ow cr : BitVec 32} {mv : Nat}
    {kDisp : BitVec 32 → BitVec 32 → BitVec 32 → BitVec 64 → BitVec 64 →
      BitVec 64 → BitVec 64 → BitVec 64 → Expr Val Cont [.bool]}
    (hwv_len : wvec.length = 4 * mv) (hmv_lt : 2 * mv < 2 ^ 32) (hrw_lt : rw.toNat < 2 * mv)
    (hm : (array (t := i32) wvecPtr wvec ⋆ R_wv) ml)
    (hk : ∀ (hwv_b0 : 2 * rw.toNat < wvec.length) (hwv_b1 : 2 * rw.toNat + 1 < wvec.length),
      wvec.length < 2 ^ 61 →
      wp Γ Q X (kDisp rw ow cr wlen wu (BitVec.setWidth 64 rw <<< 1#64)
        (BitVec.setWidth 64 (wvec[2 * rw.toNat]'hwv_b0))
        (BitVec.setWidth 64 (wvec[2 * rw.toNat + 1]'hwv_b1))) ml) :
    wp Γ Q X (sLoadWvec wvecPtr kDisp rw ow cr wlen wu) ml := by
  obtain ⟨hwv_b0, hwv_b1, hwv_lt61⟩ := s_wvec_idx2_bounds hwv_len hmv_lt hrw_lt
  have hrw64 := bv64_shl1_u32 rw
  have hrw64_1 := bv64_shl1_u32_add1 rw
  have hrw64_bd : (BitVec.setWidth 64 rw <<< 1#64).toNat < wvec.length := hrw64.symm ▸ hwv_b0
  have hrw64_1_bd : (BitVec.setWidth 64 rw <<< 1#64 + 1#64).toNat < wvec.length :=
    hrw64_1.symm ▸ hwv_b1
  have _ := hrw64_bd; have _ := hrw64_1_bd
  unfold sLoadWvec
  sym =>
    fsteps_nogrp
    · ftactic =>
        have hsh : BitVec.setWidth 64 rw <<< (1 : Nat) = BitVec.setWidth 64 rw <<< 1#64 := rfl
        rw [hsh]
        exact hk hwv_b0 hwv_b1 hwv_lt61

private theorem sWvecBump_wp {Γ : Env} {Q : Post [.bool]} {X : XPost} {ml : Mem 64}
    {wvecPtr : BitVec 64} {rw sz_bv : BitVec 32}
    {wvec : List (BitVec 32)} {R_wv : Mem 64 → Prop}
    {kBump : Expr Val Cont [.bool]}
    (hwv_lt61 : wvec.length < 2 ^ 61) (hwv_b1 : 2 * rw.toNat + 1 < wvec.length)
    (hm : (array (t := i32) wvecPtr wvec ⋆ R_wv) ml)
    (hOk : ∀ (m' : Mem 64),
      let wvec' := wvec.set (2 * rw.toNat + 1)
        (BitVec.setWidth 32 (BitVec.setWidth 64 sz_bv + 2#64))
      (array (t := i32) wvecPtr wvec' ⋆ R_wv) m' →
      wp Γ Q X kBump m') :
    wp Γ Q X (sWvecBump wvecPtr (BitVec.setWidth 64 rw <<< 1#64)
      (BitVec.setWidth 64 sz_bv) kBump) ml := by
  have hrw64_1 := bv64_shl1_u32_add1 rw
  have hrw64_1_bd : (BitVec.setWidth 64 rw <<< 1#64 + 1#64).toNat < wvec.length :=
    hrw64_1.symm ▸ hwv_b1
  have _ := hwv_lt61; have _ := hrw64_1_bd
  unfold sWvecBump
  sym =>
    fsteps_nogrp
    · ftactic =>
        exact hOk _ (by rw [← (by assumption : _ = wvec.set _ _)]; assumption)

private theorem sEndSt1_wp {Γ : Env} {Q : Post [.bool]} {X : XPost} {ml : Mem 64}
    {wstkPtr wlen : BitVec 64} {ow cr : BitVec 32}
    {wstk : List (BitVec 32)} {R_ws : Mem 64 → Prop}
    {kSt2 : Expr Val Cont [.bool]}
    (hws_lt61 : wstk.length < 2 ^ 61) (hwl2_ws : wlen.toNat + 2 ≤ wstk.length)
    (hm : (array (t := i32) wstkPtr wstk ⋆ R_ws) ml)
    (hOk : ∀ (m' : Mem 64),
      let wstk' := (wstk.set wlen.toNat ow).set (wlen.toNat + 1) cr
      (array (t := i32) wstkPtr wstk' ⋆ R_ws) m' →
      wp Γ Q X kSt2 m') :
    wp Γ Q X (sEndSt1 wstkPtr ow cr wlen kSt2) ml := by
  have hwl1_ws : wlen.toNat + 1 < wstk.length := hwl2_ws
  have hwl0_ws : wlen.toNat < wstk.length := Nat.lt_trans (Nat.lt_succ_self _) hwl1_ws
  obtain ⟨hwl1_eq, hwl1_bd⟩ := s_bv64_add1_eq_lt hwl1_ws hws_lt61
  have _ := hwl0_ws; have _ := hwl1_eq; have _ := hwl1_bd
  unfold sEndSt1
  sym =>
    fsteps_nogrp
    · ftactic =>
        have hws_eq2 : _ = (wstk.set wlen.toNat ow).set (wlen.toNat + 1) cr :=
          list_set2_eq (by assumption) (by assumption)
        exact hOk _ (by rw [← hws_eq2]; assumption)

private theorem sSentinelPre_wp {Γ : Env} {Q : Post [.bool]} {X : XPost} {ml : Mem 64}
    {wlen : BitVec 64} {off_bv sz_bv : BitVec 32}
    {kFail : Cont []} {kLoads : Expr Val Cont [.bool]}
    (hwl_le : wlen.toNat ≤ 2 ^ 61)
    (hOk : 0 < sz_bv.toNat → off_bv.toNat + sz_bv.toNat + 2 ≤ wlen.toNat → wp Γ Q X kLoads ml)
    (hFail : kFail () ml) :
    wp Γ Q X (sSentinelPre wlen (BitVec.setWidth 64 off_bv)
      (BitVec.setWidth 64 sz_bv) (kFail, ()) kLoads) ml := by
  have _ := hwl_le
  unfold sSentinelPre
  sym =>
    fsteps_nogrp
    · ftactic => exact hOk (by assumption) (by assumption)

private theorem sSentinelLds_wp {Γ : Env} {Q : Post [.bool]} {X : XPost} {ml : Mem 64}
    {wstkPtr : BitVec 64} {off_bv sz_bv : BitVec 32}
    {wstk : List (BitVec 32)} {R_stk : Mem 64 → Prop}
    {kFail : Cont []} {kStore : Expr Val Cont [.bool]}
    (hws_lt61 : wstk.length < 2 ^ 61)
    (h0_bd : off_bv.toNat + sz_bv.toNat < wstk.length)
    (h1_bd : off_bv.toNat + sz_bv.toNat + 1 < wstk.length)
    (hm : (array (t := i32) wstkPtr wstk ⋆ R_stk) ml)
    (hOk :
      wstk[off_bv.toNat + sz_bv.toNat]? = some 0xFFFFFFFF#32 →
      wstk[off_bv.toNat + sz_bv.toNat + 1]? = some 0xFFFFFFFF#32 →
      wp Γ Q X kStore ml)
    (hFail : kFail () ml) :
    wp Γ Q X (sSentinelLds wstkPtr (BitVec.setWidth 64 off_bv)
      (BitVec.setWidth 64 sz_bv) (kFail, ()) kStore) ml := by
  have hsum := s_bv64_u32_add_eq (a := off_bv) (b := sz_bv)
  have hsum0_bd : (BitVec.setWidth 64 off_bv + BitVec.setWidth 64 sz_bv).toNat < wstk.length :=
    hsum.symm ▸ h0_bd
  obtain ⟨hsum1, hsum1_bd⟩ :=
    s_bv64_add1_eq_lt (w := BitVec.setWidth 64 off_bv + BitVec.setWidth 64 sz_bv)
      (hsum.symm ▸ h1_bd) hws_lt61
  have _ := hsum; have _ := hsum0_bd; have _ := hsum1; have _ := hsum1_bd
  unfold sSentinelLds
  sym =>
    fsteps_nogrp
    · ftactic =>
        have hs0 : wstk[off_bv.toNat + sz_bv.toNat]? = some 0xFFFFFFFF#32 := by
          rw [List.getElem?_eq_getElem h0_bd]; exact congrArg some (by assumption)
        have hs1 : wstk[off_bv.toNat + sz_bv.toNat + 1]? = some 0xFFFFFFFF#32 := by
          rw [List.getElem?_eq_getElem h1_bd]; exact congrArg some (by assumption)
        exact hOk hs0 hs1

private theorem sSentinelSt1_wp {Γ : Env} {Q : Post [.bool]} {X : XPost} {ml : Mem 64}
    {wstkPtr : BitVec 64} {ow cr off_bv sz_bv : BitVec 32}
    {wstk : List (BitVec 32)} {R_ws : Mem 64 → Prop}
    {kSt2 : Expr Val Cont [.bool]}
    (hws_lt61 : wstk.length < 2 ^ 61)
    (h0_bd : off_bv.toNat + sz_bv.toNat < wstk.length)
    (h1_bd : off_bv.toNat + sz_bv.toNat + 1 < wstk.length)
    (hm : (array (t := i32) wstkPtr wstk ⋆ R_ws) ml)
    (hOk : ∀ (m' : Mem 64),
      let wstk' := (wstk.set (off_bv.toNat + sz_bv.toNat) ow).set
        (off_bv.toNat + sz_bv.toNat + 1) cr
      (array (t := i32) wstkPtr wstk' ⋆ R_ws) m' →
      wp Γ Q X kSt2 m') :
    wp Γ Q X (sSentinelSt1 wstkPtr ow cr (BitVec.setWidth 64 off_bv)
      (BitVec.setWidth 64 sz_bv) kSt2) ml := by
  have hsum := s_bv64_u32_add_eq (a := off_bv) (b := sz_bv)
  have hsum0_bd : (BitVec.setWidth 64 off_bv + BitVec.setWidth 64 sz_bv).toNat < wstk.length :=
    hsum.symm ▸ h0_bd
  obtain ⟨hsum1, hsum1_bd⟩ :=
    s_bv64_add1_eq_lt (w := BitVec.setWidth 64 off_bv + BitVec.setWidth 64 sz_bv)
      (hsum.symm ▸ h1_bd) hws_lt61
  have _ := hsum0_bd; have _ := hsum1; have _ := hsum1_bd
  unfold sSentinelSt1
  sym =>
    fsteps_nogrp
    · ftactic =>
        have hws_eq2 : _ =
            (wstk.set (off_bv.toNat + sz_bv.toNat) ow).set
              (off_bv.toNat + sz_bv.toNat + 1) cr :=
          list_set2_eq (by assumption) (by assumption)
        exact hOk _ (by rw [← hws_eq2]; assumption)

private theorem sEndChk_wp {Γ : Env} {Q : Post [.bool]} {X : XPost} {ml : Mem 64}
    {wcap wlen : BitVec 64} {off_bv sz_bv : BitVec 32}
    {kFail : Cont []} {kStore : Expr Val Cont [.bool]}
    (hwc_lt32 : wcap.toNat < 2 ^ 31) (hwl_le : wlen.toNat ≤ wcap.toNat)
    (hOk : 0 < sz_bv.toNat → off_bv.toNat + sz_bv.toNat = wlen.toNat →
      wlen.toNat + 2 ≤ wcap.toNat → wp Γ Q X kStore ml)
    (hFail : kFail () ml) :
    wp Γ Q X (sEndChk wcap wlen (BitVec.setWidth 64 off_bv)
      (BitVec.setWidth 64 sz_bv) (kFail, ()) kStore) ml := by
  have _ := hwc_lt32; have _ := hwl_le
  unfold sEndChk
  sym =>
    fsteps_nogrp
    · ftactic =>
        exact hOk (by assumption) (bv32_sum_eq_u64_toNat (by assumption)) (by assumption)

private theorem sEmptyChk_wp {Γ : Env} {Q : Post [.bool]} {X : XPost} {ml : Mem 64}
    {wcap wlen : BitVec 64} {sz_bv : BitVec 32}
    {kFail : Cont []} {kStore : Expr Val Cont [.bool]}
    (hwc_lt32 : wcap.toNat < 2 ^ 31) (hwl_le : wlen.toNat ≤ wcap.toNat)
    (hOk : sz_bv.toNat = 0 → 0 < wlen.toNat → wlen.toNat + 2 ≤ wcap.toNat → wp Γ Q X kStore ml)
    (hFail : kFail () ml) :
    wp Γ Q X (sEmptyChk wcap wlen (BitVec.setWidth 64 sz_bv) (kFail, ()) kStore) ml := by
  have _ := hwc_lt32; have _ := hwl_le
  unfold sEmptyChk
  sym =>
    fsteps_nogrp
    · ftactic =>
        exact hOk (bv32_toNat_eq_zero_of_setWidth64 (by assumption))
          (by assumption : BitVec.toNat (0 : BitVec 64) < wlen.toNat)
          (by assumption)

private theorem sEmptySt1_wp {Γ : Env} {Q : Post [.bool]} {X : XPost} {ml : Mem 64}
    {wvecPtr wlen : BitVec 64} {rw : BitVec 32}
    {wvec : List (BitVec 32)} {R_wv : Mem 64 → Prop}
    {kSt2 : Expr Val Cont [.bool]}
    (hwv_lt61 : wvec.length < 2 ^ 61)
    (hwv_b0 : 2 * rw.toNat < wvec.length) (hwv_b1 : 2 * rw.toNat + 1 < wvec.length)
    (hm : (array (t := i32) wvecPtr wvec ⋆ R_wv) ml)
    (hOk : ∀ (m' : Mem 64),
      let wvec' := (wvec.set (2 * rw.toNat) (BitVec.setWidth 32 wlen)).set (2 * rw.toNat + 1) 2#32
      (array (t := i32) wvecPtr wvec' ⋆ R_wv) m' →
      wp Γ Q X kSt2 m') :
    wp Γ Q X (sEmptySt1 wvecPtr wlen (BitVec.setWidth 64 rw <<< 1#64) kSt2) ml := by
  have hrw64 := bv64_shl1_u32 rw
  have hrw64_1 := bv64_shl1_u32_add1 rw
  have hrw64_bd : (BitVec.setWidth 64 rw <<< 1#64).toNat < wvec.length := hrw64.symm ▸ hwv_b0
  have hrw64_1_bd : (BitVec.setWidth 64 rw <<< 1#64 + 1#64).toNat < wvec.length :=
    hrw64_1.symm ▸ hwv_b1
  have _ := hwv_lt61; have _ := hrw64_bd; have _ := hrw64_1_bd
  unfold sEmptySt1
  sym =>
    fsteps_nogrp
    · ftactic =>
        have hwv_eq2 : _ =
            (wvec.set (2 * rw.toNat) (BitVec.setWidth 32 wlen)).set (2 * rw.toNat + 1) 2#32 :=
          list_set2_eq (by assumption) (by assumption)
        exact hOk _ (by rw [← hwv_eq2]; assumption)

private abbrev SlowLoopSt : Type :=
  Nat × FullHdr × List (BitVec 32) × List (BitVec 32) × List (BitVec 32)

private abbrev SlowStepSt : Type :=
  FullHdr × List (BitVec 32) × List (BitVec 32) × List (BitVec 32)

private def SlowStepInv (F_cur : List (List Nat)) (hp : BitVec 64) (h0 : FullHdr)
    (vs0 : ArrVals) (idx0 idx dlen skip_lit : Nat) (R : Mem 64 → Prop)
    (st : SlowStepSt) (m' : Mem 64) : Prop :=
  st.1 = flushHdr h0 st.1.wlen st.1.wusable ∧
  FlushLoopInv F_cur h0 st.1 vs0 (flushVals vs0 st.2.1 st.2.2.1 st.2.2.2) idx0 (idx + 1) dlen
    skip_lit ∧
  FlushMem hp st.1 st.2.1 st.2.2.1 st.2.2.2 vs0.delayed R m'

private theorem sPush_wp {Γ : Env} {Q : Post [.bool]} {X : XPost} {ml : Mem 64}
    {hp : BitVec 64} {F_cur : List (List Nat)} {h0 hL : FullHdr} {vs0 : ArrVals}
    {idx0 idx dlen skip_lit : Nat} {wvec wstk wsort : List (BitVec 32)} {R : Mem 64 → Prop}
    {rw ow cr : BitVec 32} {kOk : Cont [i64]}
    (hctx : SlowCtx Γ hp F_cur h0 vs0 idx0 dlen skip_lit R Q)
    (heqL : hL = flushHdr h0 hL.wlen hL.wusable)
    (hfl : FlushLoopInv F_cur h0 hL vs0 (flushVals vs0 wvec wstk wsort) idx0 idx dlen skip_lit)
    (hidx_lt : idx < dlen)
    (hd0 : vs0.delayed[3 * idx]? = some rw) (hd1 : vs0.delayed[3 * idx + 1]? = some ow)
    (hd2 : vs0.delayed[3 * idx + 2]? = some cr)
    (hm_l : FlushMemCfg hp hL h0 wvec wstk wsort vs0.delayed R ml)
    (hOk : ∀ (st : SlowStepSt) (m' : Mem 64),
      SlowStepInv F_cur hp h0 vs0 idx0 idx dlen skip_lit R st m' →
      kOk (h0.watch_stk, ()) m') :
    wp Γ Q X (sPush hp rw ow cr (kOk, ())) ml := by
  unfold sPush
  c0_hcall hctx.1
  refine flush_delayed_push_call heqL hctx.2.2.1 hctx.2.2.2.1 hfl
    (flushMem_of_cfg hfl.cfg hm_l) hidx_lt hd0 hd1 hd2
    fun ok' h' wvec' wstk' wsort' m' heq' hfl' hm' => ?_
  sym =>
    fstep
    · ftactic =>
        have hws' : h'.watch_stk = h0.watch_stk := congrArg FullHdrCfg.watch_stk hfl'.cfg
        exact sPushReload_wp hm' (hws' ▸ hOk (h', wvec', wstk', wsort') m' ⟨heq', hfl', hm'⟩)
    · ftactic =>
        exact slow_exit hctx.2.2.2.2 heq' hfl' hm' false

private theorem sDisp_wp {Γ : Env} {Q : Post [.bool]} {X : XPost} {ml : Mem 64}
    {hp : BitVec 64} {F_cur : List (List Nat)} {h0 hL : FullHdr} {vs0 : ArrVals}
    {idx0 idx dlen skip_lit : Nat} {wvec wstk wsort : List (BitVec 32)} {R : Mem 64 → Prop}
    {kLoop : Cont [i64, i64]}
    (hctx : SlowCtx Γ hp F_cur h0 vs0 idx0 dlen skip_lit R Q)
    (hdc_lt32 : h0.delayed_cap.toNat < 2 ^ 31) (hwc_lt32 : h0.wcap.toNat < 2 ^ 31)
    (hdlen_cap : dlen ≤ h0.delayed_cap.toNat)
    (hidx_lt : idx < dlen) (heqL : hL = flushHdr h0 hL.wlen hL.wusable)
    (hfl : FlushLoopInv F_cur h0 hL vs0 (flushVals vs0 wvec wstk wsort) idx0 idx dlen skip_lit)
    (hwv_len : wvec.length = 4 * h0.max_vars.toNat)
    (hws_len : wstk.length = h0.wcap.toNat)
    (hwso_len : wsort.length = 2 * h0.max_vars.toNat)
    (hwv_L : hL.wlen.toNat ≤ h0.wcap.toNat)
    (hwv_lt61 : wvec.length < 2 ^ 61) (hws_lt61 : wstk.length < 2 ^ 61)
    (h3i0 : 3 * idx < vs0.delayed.length) (h3i1 : 3 * idx + 1 < vs0.delayed.length)
    (h3i2 : 3 * idx + 2 < vs0.delayed.length)
    (hwv_b0 : 2 * (vs0.delayed[3 * idx]'h3i0).toNat < wvec.length)
    (hwv_b1 : 2 * (vs0.delayed[3 * idx]'h3i0).toNat + 1 < wvec.length)
    (hm_l : FlushMemCfg hp hL h0 wvec wstk wsort vs0.delayed R ml)
    (hNext : ∀ (st : SlowStepSt) (m' : Mem 64),
      SlowStepInv F_cur hp h0 vs0 idx0 idx dlen skip_lit R st m' →
      kLoop (BitVec.ofNat 64 (3 * (idx + 1)), h0.watch_stk, ()) m') :
    wp Γ Q X (sDisp hp h0.watch_vec h0.wcap (kLoop, ())
      (BitVec.ofNat 64 (3 * idx)) h0.watch_stk
      (vs0.delayed[3 * idx]'h3i0) (vs0.delayed[3 * idx + 1]'h3i1)
      (vs0.delayed[3 * idx + 2]'h3i2) hL.wlen hL.wusable
      (BitVec.setWidth 64 (vs0.delayed[3 * idx]'h3i0) <<< 1#64)
      (BitVec.setWidth 64 (wvec[2 * (vs0.delayed[3 * idx]'h3i0).toNat]'hwv_b0))
      (BitVec.setWidth 64 (wvec[2 * (vs0.delayed[3 * idx]'h3i0).toNat + 1]'hwv_b1))) ml := by
  let rw := vs0.delayed[3 * idx]'h3i0
  let ow := vs0.delayed[3 * idx + 1]'h3i1
  let cr := vs0.delayed[3 * idx + 2]'h3i2
  let off_bv := wvec[2 * rw.toNat]'hwv_b0
  let sz_bv := wvec[2 * rw.toNat + 1]'hwv_b1
  let ridx := BitVec.setWidth 64 rw <<< 1#64
  let doff := BitVec.setWidth 64 off_bv
  let dsz := BitVec.setWidth 64 sz_bv
  let j := BitVec.ofNat 64 (3 * idx)
  have hd0 := delayed_get_eq rfl h3i0
  have hd1 := delayed_get_eq rfl h3i1
  have hd2 := delayed_get_eq rfl h3i2
  have hoff := delayed_get_eq rfl hwv_b0
  have hsz := delayed_get_eq rfl hwv_b1
  have hlt_cap := Nat.lt_of_lt_of_le hidx_lt hdlen_cap
  have hj_val : j.toNat = 3 * idx :=
    bv64_ofNat_toNat (s_mul3_lt_pow64 (Nat.le_of_lt hlt_cap) hdc_lt32)
  unfold sDisp
  let StepInv := SlowStepInv F_cur hp h0 vs0 idx0 idx dlen skip_lit R
  refine wp_join_state1 (t := i64) (α := SlowStepSt)
    (fun _ => h0.watch_stk) StepInv ?_ ?_
  · intro Js st m' hst
    rw [Blocks.get_here]
    change kLoop (j + 3, h0.watch_stk, ()) m'
    rw [s_bv64_add3_eq hj_val hlt_cap hdc_lt32]
    exact hNext st m' hst
  · intro Js hJs
    refine wp_join0 (fun m'' => m'' = ml) ?_ ?_
    · intro Js1 m'' hm''
      subst m''
      rw [Blocks.get_here]
      refine wp_join_state1 (t := i64) (α := SlowStepSt)
        (fun _ => h0.watch_stk) StepInv
        (fun _ st m' hst => by rw [Blocks.get_here]; exact hJs st m' hst) ?_
      intro Js2_out hJs2_out
      refine wp_join0 (fun m'' => m'' = ml) ?_ ?_
      · intro Js2 m'' hm''
        subst m''
        rw [Blocks.get_here]
        refine wp_join_state1 (t := i64) (α := SlowStepSt)
          (fun _ => h0.watch_stk) StepInv
          (fun _ st m' hst => by rw [Blocks.get_here]; exact hJs2_out st m' hst) ?_
        intro Js3_out hJs3_out
        refine wp_join0 (fun m'' => m'' = ml) ?_ ?_
        · intro Js3 m'' hm''
          subst m''
          rw [Blocks.get_here]
          exact sPush_wp hctx heqL hfl hidx_lt hd0 hd1 hd2 hm_l hJs3_out
        · intro Js3 hJs3
          exact sEmptyChk_wp
            (kStore := sEmptySt hp h0.watch_vec h0.watch_stk ow cr hL.wlen ridx (Js3_out, ()))
            hwc_lt32 hwv_L
            (fun hsz0 hwl_pos hwl2_le =>
              sEmptySt1_wp
                (kSt2 := sEndSt1 h0.watch_stk ow cr hL.wlen
                  (sStoreWlen hp h0.watch_stk hL.wlen (Js3_out, ())))
                hwv_lt61 hwv_b0 hwv_b1 (s_perm2 hm_l) fun _ hm1 =>
                sEndSt1_wp (kSt2 := sStoreWlen hp h0.watch_stk hL.wlen (Js3_out, ()))
                  hws_lt61 (hws_len.symm ▸ hwl2_le) (s_perm3 (s_perm2 hm1)) fun _ hm2 =>
                  sStoreWlen_wp (s_perm2 hm2) fun m' hm' =>
                    hJs3_out (flushHdr h0 (hL.wlen + 2#64) hL.wusable, _, _, wsort) m'
                      ⟨flushHdr_eq_self _ _ _,
                        flush_empty_loopInv hL.wusable heqL hctx.2.1 hctx.2.2.1 hctx.2.2.2.1
                          hfl hidx_lt hd0 hd1 hd2 hwv_len hws_len hwso_len hsz hsz0 hwl_pos hwl2_le,
                        flushMem_set_wlen heqL rfl rfl (s_perm3_un (s_perm2 hm'))⟩)
            (hJs3 ml rfl)
      · intro Js2 hJs2
        exact sEndChk_wp
          (kStore := sEndSt hp h0.watch_vec h0.watch_stk ow cr hL.wlen ridx dsz (Js2_out, ()))
          hwc_lt32 hwv_L
          (fun hsz_pos hend_eq hwl2_le =>
            sEndSt1_wp (kSt2 := sEndSt2 hp h0.watch_vec h0.watch_stk hL.wlen ridx dsz (Js2_out, ()))
              hws_lt61 (hws_len.symm ▸ hwl2_le) (s_perm3 hm_l) fun _ hm1 =>
              sWvecBump_wp (kBump := sStoreWlen hp h0.watch_stk hL.wlen (Js2_out, ()))
                hwv_lt61 hwv_b1 (s_perm2 (s_perm3_un hm1)) fun _ hm2 =>
                sStoreWlen_wp (s_perm2 hm2) fun m' hm' =>
                  hJs2_out (flushHdr h0 (hL.wlen + 2#64) hL.wusable, _, _, wsort) m'
                    ⟨flushHdr_eq_self _ _ _,
                      flush_end_loopInv hL.wusable heqL hctx.2.1 hctx.2.2.1 hctx.2.2.2.1
                        hfl hidx_lt hd0 hd1 hd2 hwv_len hws_len hwso_len hoff hsz
                        hsz_pos hend_eq hwl2_le,
                      flushMem_set_wlen heqL rfl rfl hm'⟩)
          (hJs2 ml rfl)
    · intro Js1 hJs1
      have hwl_ws : hL.wlen.toNat ≤ wstk.length := hws_len.symm ▸ hwv_L
      refine sSentinelPre_wp
        (kLoads := sSentinelLds h0.watch_stk doff dsz (Js1, ())
          (sSentinelSt hp h0.watch_vec h0.watch_stk ow cr hL.wusable ridx doff dsz (Js, ())))
        (Nat.le_of_lt (Nat.lt_of_le_of_lt hwl_ws hws_lt61)) ?_ (hJs1 ml rfl)
      intro hsz_pos hend2_le
      have h1_bd : off_bv.toNat + sz_bv.toNat + 1 < wstk.length := Nat.le_trans hend2_le hwl_ws
      have h0_bd : off_bv.toNat + sz_bv.toNat < wstk.length :=
        Nat.lt_trans (Nat.lt_succ_self _) h1_bd
      refine sSentinelLds_wp
        (kStore := sSentinelSt hp h0.watch_vec h0.watch_stk ow cr hL.wusable ridx doff dsz
          (Js, ()))
        hws_lt61 h0_bd h1_bd (s_perm3 hm_l) ?_ (hJs1 ml rfl)
      intro hs0 hs1
      refine sSentinelSt1_wp
        (kSt2 := sWvecBump h0.watch_vec ridx dsz
          (sSentinelWu hp h0.watch_stk hL.wusable (Js, ())))
        hws_lt61 h0_bd h1_bd (s_perm3 hm_l) fun _ hm1 => ?_
      refine sWvecBump_wp (kBump := sSentinelWu hp h0.watch_stk hL.wusable (Js, ()))
        hwv_lt61 hwv_b1 (s_perm2 (s_perm3_un hm1)) fun _ hm2 => ?_
      refine sSentinelWu_wp heqL (s_perm2 hm2) fun wu' m' hm' => ?_
      have hcomm := Nat.add_comm off_bv.toNat sz_bv.toNat
      have hfl_wu := flush_sentinel_loopInv wu' heqL hctx.2.1 hctx.2.2.1 hctx.2.2.2.1
        hfl hidx_lt hd0 hd1 hd2 hwv_len hws_len hwso_len hoff hsz
        hsz_pos hend2_le (hcomm ▸ hs0) (hcomm ▸ hs1)
      dsimp only at hfl_wu
      rw [← hcomm] at hfl_wu
      exact hJs (flushHdr h0 hL.wlen wu', _, _, wsort) m'
        ⟨flushHdr_eq_self _ _ _, hfl_wu,
          flushMem_of_cfg (flushHdr_cfgEq h0 hL.wlen wu') hm'⟩

private theorem s_flushLoopInv_lens {F_cur : List (List Nat)} {h0 hL : FullHdr} {vs0 : ArrVals}
    {wvec wstk wsort : List (BitVec 32)} {idx0 idx dlen skip_lit : Nat}
    (hfl : FlushLoopInv F_cur h0 hL vs0 (flushVals vs0 wvec wstk wsort) idx0 idx dlen skip_lit) :
    wvec.length = 4 * h0.max_vars.toNat ∧
      wstk.length = h0.wcap.toNat ∧
      wsort.length = 2 * h0.max_vars.toNat ∧
      hL.wlen.toNat ≤ h0.wcap.toNat := by
  have hcc : hL.wcap = h0.wcap := congrArg FullHdrCfg.wcap hfl.cfg
  have hmv : hL.max_vars = h0.max_vars := congrArg FullHdrCfg.max_vars hfl.cfg
  have hwv : wvec.length = 4 * h0.max_vars.toNat := by
    have h1 := hfl.lens .watch_vec (by decide)
    dsimp only [ArrVals.get, ArrVals.set, flushVals, expectedArrLen] at h1
    rwa [hmv] at h1
  have hws : wstk.length = h0.wcap.toNat := by
    have h1 := hfl.lens .watch_stk (by decide)
    dsimp only [ArrVals.get, ArrVals.set, flushVals, expectedArrLen] at h1
    rwa [hcc] at h1
  have hwso : wsort.length = 2 * h0.max_vars.toNat := by
    have h1 := hfl.lens .wsort (by decide)
    dsimp only [ArrVals.get, ArrVals.set, flushVals, expectedArrLen] at h1
    rwa [hmv] at h1
  have hwl : hL.wlen.toNat ≤ h0.wcap.toNat := by
    rw [← hcc]; exact hfl.bounds.toWatchHdrBounds.wlen_le
  exact ⟨hwv, hws, hwso, hwl⟩

private theorem sLoopHead_wp {Γ : Env} {Q : Post [.bool]} {X : XPost} {ml : Mem 64}
    {di : BitVec 64} {idx dlen dcap : Nat}
    {kIn kOut : Expr Val Cont [.bool]}
    (hidx_le : idx ≤ dlen) (hdlen_cap : dlen ≤ dcap) (hdc_lt32 : dcap < 2 ^ 31)
    (hdi : di.toNat = 3 * dlen)
    (hIn : idx < dlen → wp Γ Q X kIn ml)
    (hOut : wp Γ Q X kOut ml) :
    wp Γ Q X (sLoopHead di (BitVec.ofNat 64 (3 * idx)) kIn kOut) ml := by
  have h3i : (BitVec.ofNat 64 (3 * idx)).toNat = 3 * idx :=
    bv64_ofNat_toNat (s_mul3_lt_pow64 (Nat.le_trans hidx_le hdlen_cap) hdc_lt32)
  have _ := h3i
  unfold sLoopHead
  sym =>
    fsteps_nogrp
    · ftactic =>
        exact hIn (Nat.lt_of_mul_lt_mul_left (hdi ▸ (by assumption : 3 * idx < di.toNat)))
    · ftactic => exact hOut

private theorem sLoop_wp {Γ : Env} {Q : Post [.bool]} {X : XPost} {ml : Mem 64}
    {hp di : BitVec 64} {F_cur : List (List Nat)} {h0 hL : FullHdr} {vs0 : ArrVals}
    {idx0 idx dlen skip_lit : Nat} {wvec wstk wsort : List (BitVec 32)} {R : Mem 64 → Prop}
    {kLoop : Cont [i64, i64]}
    (hctx : SlowCtx Γ hp F_cur h0 vs0 idx0 dlen skip_lit R Q)
    (hdl_len : vs0.delayed.length = 3 * h0.delayed_cap.toNat)
    (hdc_lt32 : h0.delayed_cap.toNat < 2 ^ 31)
    (hmv_lt32 : 2 * h0.max_vars.toNat < 2 ^ 32)
    (hwc_lt32 : h0.wcap.toNat < 2 ^ 31)
    (hdlen_cap : dlen ≤ h0.delayed_cap.toNat) (hdi : di.toNat = 3 * dlen)
    (hidx_le : idx ≤ dlen) (heqL : hL = flushHdr h0 hL.wlen hL.wusable)
    (hfl : FlushLoopInv F_cur h0 hL vs0 (flushVals vs0 wvec wstk wsort) idx0 idx dlen skip_lit)
    (hm_f : FlushMem hp hL wvec wstk wsort vs0.delayed R ml)
    (hNext : idx < dlen → ∀ (st : SlowStepSt) (m' : Mem 64),
      SlowStepInv F_cur hp h0 vs0 idx0 idx dlen skip_lit R st m' →
      kLoop (BitVec.ofNat 64 (3 * (idx + 1)), h0.watch_stk, ()) m') :
    wp Γ Q X (sLoop hp di h0.delayed h0.watch_vec h0.wcap (kLoop, ())
      (BitVec.ofNat 64 (3 * idx)) h0.watch_stk) ml :=
  let j := BitVec.ofNat 64 (3 * idx)
  let kd := sDisp hp h0.watch_vec h0.wcap (kLoop, ()) j h0.watch_stk
  sLoopHead_wp
    (kIn := sInLoop hp h0.delayed h0.watch_vec h0.wcap (kLoop, ()) j h0.watch_stk)
    (kOut := Expr.ret (Arg.imm true, ()))
    hidx_le hdlen_cap hdc_lt32 hdi
    (fun hidx_lt =>
      have hm_l := flushMem_to_cfg hfl.cfg hm_f
      let ⟨hwv_len, hws_len, hwso_len, hwv_L⟩ := s_flushLoopInv_lens hfl
      have hrw_mv : (vs0.delayed[3 * idx]?.getD 0#32).toNat < 2 * h0.max_vars.toNat :=
        Nat.lt_of_lt_of_le (hctx.2.2.2.1 idx hidx_lt).1
          (Nat.mul_le_mul_left 2 hctx.2.1.toWatchHdrBounds.cur_vars_le)
      have hws_lt61 : wstk.length < 2 ^ 61 := s_wstk_len_lt61 hws_len hwc_lt32
      have hlt_cap := Nat.lt_of_lt_of_le hidx_lt hdlen_cap
      sLoadDel_wp
        (kHdr := fun rw ow cr =>
          sLoadHdr2 hp fun wl wu => sLoadWvec h0.watch_vec kd rw ow cr wl wu)
        hdl_len hdc_lt32 hlt_cap (s_perm5 hm_l)
        fun h3i0 h3i1 h3i2 =>
          have hrw_eq :
              (vs0.delayed[3 * idx]?.getD 0#32).toNat = (vs0.delayed[3 * idx]'h3i0).toNat :=
            congrArg (fun o => (o.getD 0#32).toNat) (List.getElem?_eq_getElem h3i0)
          sLoadHdr2_wp
            (kWv := fun wl wu =>
              sLoadWvec h0.watch_vec kd (vs0.delayed[3 * idx]'h3i0)
                (vs0.delayed[3 * idx + 1]'h3i1) (vs0.delayed[3 * idx + 2]'h3i2) wl wu)
            hm_l
            (sLoadWvec_wp (kDisp := kd) hwv_len hmv_lt32 (hrw_eq ▸ hrw_mv) (s_perm2 hm_l)
              fun hwv_b0 hwv_b1 hwv_lt61 =>
                sDisp_wp hctx hdc_lt32 hwc_lt32 hdlen_cap hidx_lt heqL hfl
                  hwv_len hws_len hwso_len hwv_L hwv_lt61 hws_lt61 h3i0 h3i1 h3i2 hwv_b0 hwv_b1
                  hm_l (hNext hidx_lt)))
    (slow_exit hctx.2.2.2.2 heqL hfl hm_f true)

private theorem sBody_wp {Γ : Env} {Q : Post [.bool]} {X : XPost} {m1 : Mem 64}
    {hp j di : BitVec 64} {F_cur : List (List Nat)} {h0 h1 : FullHdr} {vs0 : ArrVals}
    {idx0 dlen skip_lit : Nat} {wvec1 wstk1 wsort1 : List (BitVec 32)} {R : Mem 64 → Prop}
    (hctx : SlowCtx Γ hp F_cur h0 vs0 idx0 dlen skip_lit R Q)
    (hdl_len : vs0.delayed.length = 3 * h0.delayed_cap.toNat)
    (hdc_lt32 : h0.delayed_cap.toNat < 2 ^ 31)
    (hmv_lt32 : 2 * h0.max_vars.toNat < 2 ^ 32)
    (hwc_lt32 : h0.wcap.toNat < 2 ^ 31)
    (hj0 : j.toNat = 3 * idx0) (hidx0 : idx0 < dlen)
    (hdlen_cap : dlen ≤ h0.delayed_cap.toNat) (hdi : di.toNat = 3 * dlen)
    (heq1 : h1 = flushHdr h0 h1.wlen h1.wusable)
    (hfl1 : FlushLoopInv F_cur h0 h1 vs0 (flushVals vs0 wvec1 wstk1 wsort1)
      idx0 (idx0 + 1) dlen skip_lit)
    (hm1 : FlushMem hp h1 wvec1 wstk1 wsort1 vs0.delayed R m1) :
    wp Γ Q X (sBody hp di h0.delayed (j + 3) h1.watch_vec h1.watch_stk h1.wcap) m1 := by
  have hcw1 : h1.watch_vec = h0.watch_vec := congrArg FullHdrCfg.watch_vec hfl1.cfg
  have hst1 : h1.watch_stk = h0.watch_stk := congrArg FullHdrCfg.watch_stk hfl1.cfg
  have hcc1 : h1.wcap = h0.wcap := congrArg FullHdrCfg.wcap hfl1.cfg
  rw [hcw1, hst1, hcc1, s_bv64_add3_eq hj0 (Nat.lt_of_lt_of_le hidx0 hdlen_cap) hdc_lt32]
  unfold sBody
  refine wp_while_state (ts := [i64, i64]) (α := SlowLoopSt)
    (fun st => (BitVec.ofNat 64 (3 * st.1), h0.watch_stk, ()))
    (fun st => dlen - st.1)
    (fun st ml =>
      st.1 ≤ dlen ∧
      st.2.1 = flushHdr h0 st.2.1.wlen st.2.1.wusable ∧
      FlushLoopInv F_cur h0 st.2.1 vs0
        (flushVals vs0 st.2.2.1 st.2.2.2.1 st.2.2.2.2) idx0 st.1 dlen skip_lit ∧
      FlushMem hp st.2.1 st.2.2.1 st.2.2.2.1 st.2.2.2.2 vs0.delayed R ml)
    ?_ ?_
  · intro J hJ
    exact hJ (idx0 + 1, h1, wvec1, wstk1, wsort1) m1
      ⟨Nat.succ_le_of_lt hidx0, heq1, hfl1, hm1⟩
  · intro J st ml ⟨hidx_le, heqL, hfl, hm_f⟩ hRec
    fsplit_wp (sLoop_wp hctx hdl_len hdc_lt32 hmv_lt32 hwc_lt32 hdlen_cap hdi
      hidx_le heqL hfl hm_f ?_)
    intro hidx_lt st' m' ⟨heq', hfl', hm'⟩
    exact hRec (st.1 + 1, st'.1, st'.2.1, st'.2.2.1, st'.2.2.2) m'
      (Nat.sub_lt_sub_left hidx_lt (Nat.lt_succ_self st.1))
      ⟨Nat.succ_le_of_lt hidx_lt, heq', hfl', hm'⟩

private theorem sFirstCall_wp {Γ : Env} {Q : Post [.bool]} {X : XPost} {m : Mem 64}
    {hp : BitVec 64} {F_cur : List (List Nat)} {h0 : FullHdr} {vs0 : ArrVals}
    {idx0 dlen skip_lit : Nat} {rw ow cr : BitVec 32} {R : Mem 64 → Prop}
    {kInit : Expr Val Cont [.bool]}
    (hctx : SlowCtx Γ hp F_cur h0 vs0 idx0 dlen skip_lit R Q)
    (hfl0 : FlushLoopInv F_cur h0 h0 vs0
      (flushVals vs0 vs0.watch_vec vs0.watch_stk vs0.wsort) idx0 idx0 dlen skip_lit)
    (hm_f0 : FlushMem hp h0 vs0.watch_vec vs0.watch_stk vs0.wsort vs0.delayed R m)
    (hidx0 : idx0 < dlen)
    (hd0 : vs0.delayed[3 * idx0]? = some rw)
    (hd1 : vs0.delayed[3 * idx0 + 1]? = some ow)
    (hd2 : vs0.delayed[3 * idx0 + 2]? = some cr)
    (hOk : ∀ (h1 : FullHdr) (wvec1 wstk1 wsort1 : List (BitVec 32)) (m1 : Mem 64),
      h1 = flushHdr h0 h1.wlen h1.wusable →
      FlushLoopInv F_cur h0 h1 vs0 (flushVals vs0 wvec1 wstk1 wsort1)
        idx0 (idx0 + 1) dlen skip_lit →
      FlushMem hp h1 wvec1 wstk1 wsort1 vs0.delayed R m1 →
      wp Γ Q X kInit m1) :
    wp Γ Q X (sFirstCall hp rw ow cr kInit) m := by
  unfold sFirstCall
  c0_hcall hctx.1
  refine flush_delayed_push_call (flushHdr_self h0).symm hctx.2.2.1 hctx.2.2.2.1 hfl0 hm_f0
    hidx0 hd0 hd1 hd2 fun ok1 h1 wvec1 wstk1 wsort1 m1 heq1 hfl1 hm1 => ?_
  sym =>
    fstep
    · ftactic => exact hOk h1 wvec1 wstk1 wsort1 m1 heq1 hfl1 hm1
    · ftactic => exact slow_exit hctx.2.2.2.2 heq1 hfl1 hm1 false

/-- FrameCalc WP soundness proof for `kissat_flush_delayed_slow`. -/
public theorem kissat_flush_delayed_slow_wp (Γ : Env)
    (hPush : Γ.Has "kissat_push_watch" pushWatchSpec) :
    ∀ a m Q X, flushDelayedSlowSpec a m Q X →
      Func.wp Γ kissat_flush_delayed_slow_body a m Q X := by
  rintro ⟨hp, j, di, ⟨⟩⟩ m Q X
    ⟨F_cur, h0, vs0, idx0, dlen, skip_lit, R, hb0, hl0, hlay0, hj0, hdi, hidx0, hdlen_cap,
      hdok, hm0, hQ⟩
  have hctx : SlowCtx Γ hp F_cur h0 vs0 idx0 dlen skip_lit R Q :=
    ⟨hPush, hb0, hl0, hdok, hQ⟩
  have hdl_len : vs0.delayed.length = 3 * h0.delayed_cap.toNat := hl0 .delayed (by decide)
  have hdc_lt32 := propSearchHdrBounds_delayed_cap_lt32 hb0
  have hmv_lt32 := propSearchHdrBounds_max_vars_lt32 hb0
  have hwc_lt32 := propSearchHdrBounds_wcap_lt32 hb0
  have hm_f0 := flushMem_of_delayed hm0
  have hfl0 : FlushLoopInv F_cur h0 h0 vs0
      (flushVals vs0 vs0.watch_vec vs0.watch_stk vs0.wsort) idx0 idx0 dlen skip_lit := by
    rw [flushVals_self]; exact FlushLoopInv.refl F_cur hb0 hl0 hlay0 idx0 dlen skip_lit
  have hlt0 := Nat.lt_of_lt_of_le hidx0 hdlen_cap
  have hj_bv : j = BitVec.ofNat 64 (3 * idx0) :=
    BitVec.eq_of_toNat_eq
      (hj0.trans (bv64_ofNat_toNat (s_mul3_lt_pow64 (Nat.le_of_lt hlt0) hdc_lt32)).symm)
  subst hj_bv
  let kb := sBody hp di
  exact wp_congr_expr (sPreLoop_eq hp (BitVec.ofNat 64 (3 * idx0)) di)
    (sEntryHdr_wp (kDel := fun d => sEntryRest hp (BitVec.ofNat 64 (3 * idx0)) kb d) hm_f0
      (sLoadDel_wp (kHdr := sAfterEntry hp (BitVec.ofNat 64 (3 * idx0)) kb h0.delayed)
        hdl_len hdc_lt32 hlt0 (s_perm5 hm_f0)
        fun h3i0 h3i1 h3i2 =>
          sFirstCall_wp (kInit := sAfterCall hp (BitVec.ofNat 64 (3 * idx0)) kb h0.delayed)
            hctx hfl0 hm_f0 hidx0
            (delayed_get_eq rfl h3i0) (delayed_get_eq rfl h3i1) (delayed_get_eq rfl h3i2)
            fun h1 wvec1 wstk1 wsort1 m1 heq1 hfl1 hm1 =>
              sInitHdr_wp (kBody := kb) hm1
                (sBody_wp hctx hdl_len hdc_lt32 hmv_lt32 hwc_lt32 hj0 hidx0 hdlen_cap hdi
                  heq1 hfl1 hm1)))

end LeanQbe.T.Examples.Kissat.Proofs.PropSearch
