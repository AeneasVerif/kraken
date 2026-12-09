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
    flushHdr (flushHdr h0 wl1 wu1) wl2 wu2 = flushHdr h0 wl2 wu2 := by
  cases h0; rfl

public theorem flushHdr_eq_self (h0 : FullHdr) (wl wu : BitVec 64) :
    flushHdr h0 wl wu = flushHdr h0 (flushHdr h0 wl wu).wlen (flushHdr h0 wl wu).wusable := by
  cases h0; rfl

public theorem flushHdr_set_wusable {h0 h : FullHdr} (heq : h = flushHdr h0 h.wlen h.wusable)
    (wu2 : BitVec 64) :
    h.set_wusable wu2 = flushHdr h0 h.wlen wu2 := by
  rw [heq]; cases h0; rfl

public theorem flushHdr_set_wlen {h0 h : FullHdr} (heq : h = flushHdr h0 h.wlen h.wusable)
    (wl2 : BitVec 64) :
    h.set_wlen wl2 = flushHdr h0 wl2 h.wusable := by
  rw [heq]; cases h0; rfl

public theorem flushMem_set_wlen {hp : BitVec 64} {h0 h : FullHdr}
    (heq : h = flushHdr h0 h.wlen h.wusable)
    {wvec wvec' wstk wstk' wsort del : List (BitVec 32)} {R : Mem 64 → Prop} {m : Mem 64}
    {wl' : BitVec 64}
    (hwv : wvec = wvec') (hws : wstk = wstk')
    (hm : FlushMemCfg hp (h.set_wlen wl') h0 wvec wstk wsort del R m) :
    FlushMem hp (flushHdr h0 wl' h.wusable) wvec' wstk' wsort del R m := by
  subst hwv hws
  rw [← flushHdr_set_wlen heq]
  exact flushMem_of_cfg (by rw [heq]; rfl) hm

public theorem flushMem_set_wusable {hp : BitVec 64} {h0 h : FullHdr}
    (heq : h = flushHdr h0 h.wlen h.wusable)
    {wvec wvec' wstk wstk' wsort del : List (BitVec 32)} {R : Mem 64 → Prop} {m : Mem 64}
    {wu' : BitVec 64}
    (hwv : wvec = wvec') (hws : wstk = wstk')
    (hm : FlushMemCfg hp (h.set_wusable wu') h0 wvec wstk wsort del R m) :
    FlushMem hp (flushHdr h0 h.wlen wu') wvec' wstk' wsort del R m := by
  subst hwv hws
  rw [← flushHdr_set_wusable heq]
  exact flushMem_of_cfg (by rw [heq]; rfl) hm

public theorem flushHdr_pushWatch {h0 h : FullHdr} (heq : h = flushHdr h0 h.wlen h.wusable)
    (wl2 wu2 : BitVec 64) :
    pushWatchHdr h wl2 wu2 = flushHdr h0 wl2 wu2 := by
  rw [heq]; cases h0; rfl

public theorem flushHdr_cfgEq (h0 : FullHdr) (wl wu : BitVec 64) :
    h0.CfgEq (flushHdr h0 wl wu) := rfl

public theorem flushVals_self (vs : ArrVals) :
    flushVals vs vs.watch_vec vs.watch_stk vs.wsort = vs := by
  cases vs; rfl

@[simp] public theorem flushVals_watch_vec (vs0 : ArrVals) (wv ws wso : List (BitVec 32)) :
    (flushVals vs0 wv ws wso).watch_vec = wv := rfl

@[simp] public theorem flushVals_watch_stk (vs0 : ArrVals) (wv ws wso : List (BitVec 32)) :
    (flushVals vs0 wv ws wso).watch_stk = ws := rfl

@[simp] public theorem flushVals_wsort (vs0 : ArrVals) (wv ws wso : List (BitVec 32)) :
    (flushVals vs0 wv ws wso).wsort = wso := rfl

@[simp] public theorem flushVals_delayed (vs0 : ArrVals) (wv ws wso : List (BitVec 32)) :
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

public theorem flushMem_to_watchPush {hp : BitVec 64} {h0 h : FullHdr} {vs0 : ArrVals}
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

public theorem flushMem_of_watchPush {hp : BitVec 64} {h0 h1 : FullHdr} {vs0 : ArrVals}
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

/-- In-place watch append into a previously empty watch slice (`rsz = 0`, `0 < wlen`,
`wlen + 2 ≤ wcap`). -/
public theorem watchAppend_empty_ok {cv wl rw : Nat} {wvec wstk : List (BitVec 32)}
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
  have hoff_rw : watchOff wvec' rw = wl := by
    unfold watchOff; dsimp only [wvec']
    rw [List.getElem?_set_ne (by omega), List.getElem?_set_self (by omega), Option.getD_some]
    exact bv32_ofNat_toNat hwl_32
  have hsz_rw : watchSize wvec' rw = 2 := by
    unfold watchSize; dsimp only [wvec']
    rw [List.getElem?_set_self (by simp; omega), Option.getD_some]; rfl
  have hoff_ne : ∀ j, j ≠ rw → watchOff wvec' j = watchOff wvec j := fun j hj => by
    unfold watchOff; dsimp only [wvec']
    rw [List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega)]
  have hsz_ne : ∀ j, j ≠ rw → watchSize wvec' j = watchSize wvec j := fun j hj => by
    unfold watchSize; dsimp only [wvec']
    rw [List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega)]
  have hdisj_wl : ∀ j < 2 * cv, ∀ k < watchSize wvec j, watchOff wvec j + k < wl := fun j hj k hk =>
    Nat.lt_of_lt_of_le (Nat.add_lt_add_left hk _) (hlay.bounds j hj)
  have hstk_pre : ∀ idx < wl, wstk'[idx]? = wstk[idx]? := fun idx hi => by
    dsimp only [wstk']; rw [List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega)]
  have hstk_at0 : wstk'[wl]? = some ow := by
    dsimp only [wstk']; rw [List.getElem?_set_ne (by omega), List.getElem?_set_self (by omega)]
  have hstk_at1 : wstk'[wl + 1]? = some cr := by
    dsimp only [wstk']; rw [List.getElem?_set_self (by simp; omega)]
  have hlay' : WatchStackLayout cv (wl + 2) wvec' wstk' := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro l hl
      by_cases hlrw : l = rw
      · subst l; rw [hoff_rw, hsz_rw]; exact Nat.le_refl _
      · rw [hoff_ne l hlrw, hsz_ne l hlrw]; exact Nat.le_trans (hlay.bounds l hl) (by omega)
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
        · have hk0' : k = 0 := by omega
          subst hk0'; rw [Nat.add_zero, hstk_at0]; simpa using how_ne
        · subst hk1; rw [hstk_at1]; simpa using hcr_ne
      · rw [hoff_ne l hlrw]; rw [hsz_ne l hlrw] at hk
        rw [hstk_pre _ (hdisj_wl l hl k hk)]; exact hlay.no_sentinel l hl k hk
  refine ⟨hlay', fun l hl hne => ⟨hsz_ne l hne, fun k hk => ?_⟩, ?_, ?_, ?_, ?_⟩
  · rw [hoff_ne l hne]; exact hstk_pre _ (hdisj_wl l hl k hk)
  · rw [hsz_rw, hsz0]
  · intro k hk; omega
  · rw [hoff_rw, hsz0, Nat.add_zero, hstk_at0]
  · rw [hoff_rw, hsz0, Nat.add_zero, hstk_at1]

/-- Loop step helper for `FlushLoopInv` extracting `ow.toNat < 2 * cur_vars` inside
`pairs_pres` from the incoming `DelayedWatchesPairsOk` hypothesis. -/
public theorem flushLoopInv_step {F_cur : List (List Nat)} {h0 h h' : FullHdr}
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
    simp only [Nat.add_sub_cancel_left] at hsw2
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
public theorem flushVals_lensOk {h0 h' : FullHdr} {vs0 : ArrVals}
    (hc : h0.CfgEq h') (hl0 : ArrLensOk h0 delayedFlushArrs vs0)
    {wvec' wstk' wsort' : List (BitVec 32)}
    (hwv : wvec'.length = 4 * h0.max_vars.toNat)
    (hws : wstk'.length = h0.wcap.toNat)
    (hwso : wsort'.length = 2 * h0.max_vars.toNat) :
    ArrLensOk h' delayedFlushArrs (flushVals vs0 wvec' wstk' wsort') := by
  have hmv : h'.max_vars = h0.max_vars := congrArg FullHdrCfg.max_vars hc
  have hwc : h'.wcap = h0.wcap := congrArg FullHdrCfg.wcap hc
  exact propArrLensOk_set (propArrLensOk_set (propArrLensOk_set (arrLensOk_congr_hdr hc hl0)
    (by rw [expectedArrLen, hmv]; exact hwv))
    (by rw [expectedArrLen, hwc]; exact hws))
    (by rw [expectedArrLen, hmv]; exact hwso)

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
  rw [h2, Nat.mod_eq_of_lt (by omega)] at h
  exact h

public theorem bv32_sum_eq_u64_toNat {a b : BitVec 32} {c : BitVec 64}
    (h : BitVec.setWidth 64 a + BitVec.setWidth 64 b = c) :
    a.toNat + b.toNat = c.toNat := by
  have ht := congrArg BitVec.toNat h
  have ha : a.toNat < 2 ^ 64 := Nat.lt_trans a.isLt (by decide)
  have hb : b.toNat < 2 ^ 64 := Nat.lt_trans b.isLt (by decide)
  have hab : a.toNat + b.toNat < 2 ^ 64 := by have := a.isLt; have := b.isLt; omega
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
    (fun l hl hne => by
      have ⟨hsz, hpre⟩ := happ.2.1 l (hcv_h ▸ hl) hne
      simpa only [flushVals_watch_vec, flushVals_watch_stk] using ⟨hsz, hpre⟩)
    (fun _ => by
      obtain ⟨_, _, hsz, hpre, ha0, ha1⟩ := happ
      simpa only [flushVals_watch_vec, flushVals_watch_stk] using ⟨hsz, hpre, ha0, ha1⟩)
    (fun h => absurd h (by decide))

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
  have h2rw1 : 2 * rw.toNat + 1 < wvec.length := by omega
  have hoff_eq : watchOff wvec rw.toNat = off_bv.toNat := by
    unfold watchOff; rw [hoff, Option.getD_some]
  have hsz_eq : watchSize wvec rw.toNat = sz_bv.toNat := by
    unfold watchSize; rw [hsz, Option.getD_some]
  have hlay : WatchStackLayout h0.cur_vars.toNat h.wlen.toNat wvec wstk := by
    simpa only [flushVals_watch_vec, flushVals_watch_stk, hcv_h] using hfl.layout
  have hcomm : sz_bv.toNat + off_bv.toNat =
      watchOff wvec rw.toNat + watchSize wvec rw.toNat := by
    rw [hoff_eq, hsz_eq, Nat.add_comm]
  have hres := watchAppend_sentinel_ok hlay hrw_lt h2rw1 (hsz_eq ▸ hsz_pos) (by omega)
    (by rw [hoff_eq, hsz_eq]; exact hend2_le)
    (by rwa [← hcomm]) (by rwa [← hcomm]) (by omega) how_ne hcr_ne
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
  have h2rw1 : 2 * rw.toNat + 1 < wvec.length := by omega
  have hoff_eq : watchOff wvec rw.toNat = off_bv.toNat := by
    unfold watchOff; rw [hoff, Option.getD_some]
  have hsz_eq : watchSize wvec rw.toNat = sz_bv.toNat := by
    unfold watchSize; rw [hsz, Option.getD_some]
  have hlay : WatchStackLayout h0.cur_vars.toNat h.wlen.toNat wvec wstk := by
    simpa only [flushVals_watch_vec, flushVals_watch_stk, hcv_h] using hfl.layout
  have hadd2 : (h.wlen + 2#64).toNat = h.wlen.toNat + 2 := bv64_add2_toNat (by omega)
  have hres := watchAppend_end_ok hlay hrw_lt h2rw1 (hsz_eq ▸ hsz_pos) (by omega)
    (by rw [hoff_eq, hsz_eq]; exact hend_eq) (by omega) how_ne hcr_ne
  rw [← hadd2] at hres
  dsimp only
  rw [bv32_add2_eq, ← hsz_eq]
  exact flush_inPlace_common heq hb0 hl0 hdok hfl hidx_lt hd0 hd1 hd2 (by omega)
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
  have h2rw1 : 2 * rw.toNat + 1 < wvec.length := by omega
  have hsz_eq : watchSize wvec rw.toNat = 0 := by
    unfold watchSize; rw [hsz, Option.getD_some]; exact hsz0
  have hlay : WatchStackLayout h0.cur_vars.toNat h.wlen.toNat wvec wstk := by
    simpa only [flushVals_watch_vec, flushVals_watch_stk, hcv_h] using hfl.layout
  have hadd2 : (h.wlen + 2#64).toNat = h.wlen.toNat + 2 := bv64_add2_toNat (by omega)
  have hres := watchAppend_empty_ok hlay hrw_lt h2rw1 hsz_eq hwl_pos (by omega) (by omega)
    how_ne hcr_ne
  rw [← hadd2] at hres
  dsimp only
  rw [bv32_trunc_u64]
  exact flush_inPlace_common heq hb0 hl0 hdok hfl hidx_lt hd0 hd1 hd2 (by omega)
    (by rw [List.length_set, List.length_set, hwv_len])
    (by rw [List.length_set, List.length_set, hws_len]) hwso_len hres

/-- Shared helper for calling `kissat_push_watch(h, rw, ow, cr, 2u)` inside delayed flush proofs. -/
public theorem flush_delayed_push_call {F_cur : List (List Nat)} {hp : BitVec 64}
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
    have := hl' .watch_vec (by decide)
    dsimp only [ArrVals.get, ArrVals.set, expectedArrLen] at this
    rwa [hmv'] at this
  have hws_len : wstk'.length = h0.wcap.toNat := by
    have := hl' .watch_stk (by decide)
    dsimp only [ArrVals.get, ArrVals.set, expectedArrLen] at this
    rwa [hwc'] at this
  have hwso_len : wsort'.length = 2 * h0.max_vars.toNat := by
    have := hl' .wsort (by decide)
    dsimp only [ArrVals.get, ArrVals.set, expectedArrLen] at this
    rwa [hmv'] at this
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
    (fun l hl hne => by
      have ⟨hsz, hpre⟩ := hother l (hcv_h ▸ hl) hne
      simpa only [flushVals_watch_vec, flushVals_watch_stk] using ⟨hsz, hpre⟩)
    (fun hok => by
      obtain ⟨_, _, hsz, hpre, ha0, ha1⟩ := hok_t hok
      simpa only [flushVals_watch_vec, flushVals_watch_stk] using ⟨hsz, hpre, ha0, ha1 rfl⟩)
    (fun hok => by
      obtain ⟨hfn, _⟩ := hok_f hok
      have hrw_lt := (hdok idx hidx_lt).1
      rw [show (vs0.delayed[3 * idx]?.getD 0#32).toNat = rw.toNat by rw [hrw_eq]; rfl] at hrw_lt
      obtain ⟨hsz, hpre⟩ := hfn (by rw [hcv_h]; exact hrw_lt)
      simpa only [flushVals_watch_vec, flushVals_watch_stk] using ⟨hsz, hpre⟩)
  exact hk ok h' wvec' wstk' wsort' m' heq' hfl' (flushMem_of_watchPush hfl.cfg hm')

private structure SlowCtx (Γ : Env) (hp : BitVec 64) (F_cur : List (List Nat))
    (h0 : FullHdr) (vs0 : ArrVals) (idx0 dlen skip_lit : Nat)
    (R : Mem 64 → Prop) (Q : Post [.bool]) : Prop where
  push : Γ.Has "kissat_push_watch" pushWatchSpec
  bounds0 : PropSearchHdrBounds h0
  lens0 : ArrLensOk h0 delayedFlushArrs vs0
  dok : DelayedWatchesOk h0.cur_vars.toNat h0.arena_len.toNat vs0.arena vs0.delayed dlen
    skip_lit
  post : ∀ (ok : Bool) (wlen' wu' : BitVec 64)
    (wvec' wstk' wsort' : List (BitVec 32)) (m' : Mem 64),
    let h' := (h0.set_wlen wlen').set_wusable wu'
    let vs' := ((vs0.set .watch_vec wvec').set .watch_stk wstk').set .wsort wsort'
    FlushWatchesPost F_cur h0 h' vs0 vs' idx0 dlen skip_lit →
    (DelayedFlushMem hp h' vs' ⋆ R) m' → Q (ok, ()) m'

private theorem slow_exit {hp : BitVec 64} {F_cur : List (List Nat)} {h0 h : FullHdr}
    {vs0 : ArrVals} {idx0 idx dlen skip_lit : Nat} {R : Mem 64 → Prop} {Q : Post [.bool]}
    {wvec wstk wsort : List (BitVec 32)} {m : Mem 64}
    (hpost : ∀ (ok : Bool) (wlen' wu' : BitVec 64)
      (wvec' wstk' wsort' : List (BitVec 32)) (m' : Mem 64),
      let h' := (h0.set_wlen wlen').set_wusable wu'
      let vs' := ((vs0.set .watch_vec wvec').set .watch_stk wstk').set .wsort wsort'
      FlushWatchesPost F_cur h0 h' vs0 vs' idx0 dlen skip_lit →
      (DelayedFlushMem hp h' vs' ⋆ R) m' → Q (ok, ()) m')
    (heq : h = flushHdr h0 h.wlen h.wusable)
    (hfl : FlushLoopInv F_cur h0 h vs0 (flushVals vs0 wvec wstk wsort) idx0 idx dlen skip_lit)
    (hm : FlushMem hp h wvec wstk wsort vs0.delayed R m) (ok : Bool) : Q (ok, ()) m :=
  have hp' := hfl.toPost
  have hm' := flushMem_to_delayed hfl.cfg heq hm
  have heq' : (h0.set_wlen h.wlen).set_wusable h.wusable = h := heq.symm
  hpost ok h.wlen h.wusable wvec wstk wsort m
    (by rw [heq']; exact hp') hm'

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
  clear hPush hb0 hl0 hdok hm0 hQ hlay0
  unfold Func.wp kissat_flush_delayed_slow_body
  sym =>
    fsteps_nogrp
    · ftactic =>
        c0_hcall hctx.push
        refine flush_delayed_push_call (flushHdr_self h0).symm hctx.lens0 hctx.dok hfl0 hm_f0
          hidx0 (delayed_get_eq (by omega) _) (delayed_get_eq (by omega) _)
          (delayed_get_eq (by omega) _)
          fun ok1 h1 wvec1 wstk1 wsort1 m1 heq1 hfl1 hm1 => ?_
        clear hfl0 hm_f0
        sym =>
          fsteps_nogrp
          · ftactic =>
              have hcw1 : h1.watch_vec = h0.watch_vec := congrArg FullHdrCfg.watch_vec hfl1.cfg
              have hcc1 : h1.wcap = h0.wcap := congrArg FullHdrCfg.wcap hfl1.cfg
              rw [hcw1, hcc1]
              clear hcw1 hcc1
              let St := Nat × FullHdr × List (BitVec 32) × List (BitVec 32) × List (BitVec 32)
              refine wp_while_state (ts := [i64, i64]) (α := St)
                (fun st => (BitVec.ofNat 64 (3 * st.1), h0.watch_stk, ()))
                (fun st => dlen - st.1)
                (fun (idx, hL, wvec, wstk, wsort) ml =>
                  idx ≤ dlen ∧
                  hL = flushHdr h0 hL.wlen hL.wusable ∧
                  FlushLoopInv F_cur h0 hL vs0 (flushVals vs0 wvec wstk wsort)
                    idx0 idx dlen skip_lit ∧
                  FlushMem hp hL wvec wstk wsort vs0.delayed R ml)
                ?_ ?_
              · intro J hJ
                sym =>
                  fsteps_nogrp
                  · ftactic =>
                      have hst_eq : h1.watch_stk = h0.watch_stk :=
                        congrArg FullHdrCfg.watch_stk hfl1.cfg
                      have hj_eq : j + 3 = BitVec.ofNat 64 (3 * (idx0 + 1)) := by
                        apply BitVec.eq_of_toNat_eq
                        change (j + 3#64).toNat = _
                        rw [bv64_add3_toNat (by omega), bv64_ofNat_toNat (by omega), hj0]
                        omega
                      rw [hst_eq, hj_eq]
                      exact hJ (idx0 + 1, h1, wvec1, wstk1, wsort1) m1 ⟨by omega, heq1, hfl1, hm1⟩
              · intro J ⟨idx, hL, wvec, wstk, wsort⟩ ml ⟨hidx_le, heqL, hfl, hm_l⟩ hRec
                rw [Blocks.get_here]
                dsimp only
                have hcc : hL.wcap = h0.wcap := congrArg FullHdrCfg.wcap hfl.cfg
                have hmv : hL.max_vars = h0.max_vars := congrArg FullHdrCfg.max_vars hfl.cfg
                have hwv_len : wvec.length = 4 * h0.max_vars.toNat := by
                  have h1' := hfl.lens .watch_vec (by decide)
                  dsimp only [ArrVals.get, ArrVals.set, flushVals, expectedArrLen] at h1'
                  rwa [hmv] at h1'
                have hws_len : wstk.length = h0.wcap.toNat := by
                  have h1' := hfl.lens .watch_stk (by decide)
                  dsimp only [ArrVals.get, ArrVals.set, flushVals, expectedArrLen] at h1'
                  rwa [hcc] at h1'
                have hwso_len : wsort.length = 2 * h0.max_vars.toNat := by
                  have h1' := hfl.lens .wsort (by decide)
                  dsimp only [ArrVals.get, ArrVals.set, flushVals, expectedArrLen] at h1'
                  rwa [hmv] at h1'
                replace hm_l := flushMem_to_cfg hfl.cfg hm_l
                clear hc ok1 h1 wvec1 wstk1 wsort1 m1 heq1 hfl1 hm1
                sym =>
                  fsteps_nogrp
                  · ftactic =>
                      have hidx_lt : idx < dlen := by omega
                      obtain ⟨hrw_lt, hrw_ne, how_f, hcr_lt, _⟩ := hctx.dok idx hidx_lt
                      have hrw_eq :
                          (vs0.delayed[3 * idx]?.getD 0#32).toNat = vs0.delayed[3 * idx].toNat := by
                        rw [List.getElem?_eq_getElem (by omega)]; rfl
                      have hrw_lt' : vs0.delayed[3 * idx].toNat < 2 * h0.cur_vars.toNat :=
                        hrw_eq ▸ hrw_lt
                      have hcv_le : h0.cur_vars.toNat ≤ h0.max_vars.toNat :=
                        hctx.bounds0.toWatchHdrBounds.cur_vars_le
                      have hrw64 := bv64_shl1_u32 vs0.delayed[3 * idx]
                      have hrw64_1 := bv64_shl1_u32_add1 vs0.delayed[3 * idx]
                      have hwv_b0 : 2 * vs0.delayed[3 * idx].toNat < wvec.length := by omega
                      have hwv_b1 : 2 * vs0.delayed[3 * idx].toNat + 1 < wvec.length := by omega
                      have hcv_L : hL.cur_vars = h0.cur_vars := by rw [heqL]; rfl
                      have hwv_L : hL.wlen.toNat ≤ h0.wcap.toNat := by
                        rw [← hcc]; exact hfl.bounds.toWatchHdrBounds.wlen_le
                      have hlay_b :
                          wvec[2 * vs0.delayed[3 * idx].toNat].toNat +
                          wvec[2 * vs0.delayed[3 * idx].toNat + 1].toNat ≤ hL.wlen.toNat := by
                        have hb := hfl.layout.bounds vs0.delayed[3 * idx].toNat
                          (by rw [hcv_L]; exact hrw_lt')
                        simpa only [flushVals_watch_vec, watchOff, watchSize,
                          List.getElem?_eq_getElem hwv_b0, List.getElem?_eq_getElem hwv_b1,
                          Option.getD_some] using hb
                      let StepSt := FullHdr × List (BitVec 32) × List (BitVec 32) × List (BitVec 32)
                      let StepInv : StepSt → Mem 64 → Prop := fun (h', wvec', wstk', wsort') m' =>
                        h' = flushHdr h0 h'.wlen h'.wusable ∧
                        FlushLoopInv F_cur h0 h' vs0 (flushVals vs0 wvec' wstk' wsort')
                          idx0 (idx + 1) dlen skip_lit ∧
                        FlushMem hp h' wvec' wstk' wsort' vs0.delayed R m'
                      sym =>
                        fsteps_nogrp
                        · ftactic =>
                            refine wp_join_state1 (t := i64) (α := StepSt)
                              (fun _ => h0.watch_stk) StepInv ?_ ?_
                            · intro Js ⟨h', wvec', wstk', wsort'⟩ m' ⟨heq', hfl', hm'⟩
                              rw [Blocks.get_here]
                              sym =>
                                fsteps_nogrp
                                · ftactic =>
                                    have hj_next : BitVec.ofNat 64 (3 * idx) + 3 =
                                        BitVec.ofNat 64 (3 * (idx + 1)) := by
                                      apply BitVec.eq_of_toNat_eq
                                      have hbv : (BitVec.ofNat 64 (3 * idx)).toNat = 3 * idx :=
                                        bv64_ofNat_toNat (by omega)
                                      change (BitVec.ofNat 64 (3 * idx) + 3#64).toNat = _
                                      rw [bv64_add3_toNat (by omega), hbv,
                                        bv64_ofNat_toNat (by omega)]
                                      omega
                                    rw [hj_next]
                                    exact hRec (idx + 1, h', wvec', wstk', wsort') m' (by omega)
                                      ⟨by omega, heq', hfl', hm'⟩
                            · intro Js hJs
                              refine wp_join0 (fun m'' => m'' = ml) ?_ ?_
                              · intro Js1 m'' hm''
                                subst m''
                                rw [Blocks.get_here]
                                refine wp_join_state1 (t := i64) (α := StepSt)
                                  (fun _ => h0.watch_stk) StepInv
                                  (fun _ st m' hst => by
                                    rw [Blocks.get_here]; exact hJs st m' hst) ?_
                                intro Js2_out hJs2_out
                                refine wp_join0 (fun m'' => m'' = ml) ?_ ?_
                                · intro Js2 m'' hm''
                                  subst m''
                                  rw [Blocks.get_here]
                                  refine wp_join_state1 (t := i64) (α := StepSt)
                                    (fun _ => h0.watch_stk) StepInv
                                    (fun _ st m' hst => by
                                      rw [Blocks.get_here]; exact hJs2_out st m' hst) ?_
                                  intro Js3_out hJs3_out
                                  refine wp_join0 (fun m'' => m'' = ml) ?_ ?_
                                  · intro Js3 m'' hm''
                                    subst m''
                                    rw [Blocks.get_here]
                                    c0_hcall hctx.push
                                    refine flush_delayed_push_call heqL hctx.lens0 hctx.dok hfl
                                      (flushMem_of_cfg hfl.cfg hm_l) hidx_lt
                                      (delayed_get_eq rfl (by omega))
                                      (delayed_get_eq rfl (by omega))
                                      (delayed_get_eq rfl (by omega))
                                      fun ok' h' wvec' wstk' wsort' m' heq' hfl' hm' => ?_
                                    sym =>
                                      fsteps_nogrp
                                      · ftactic =>
                                          have hws' : h'.watch_stk = h0.watch_stk :=
                                            congrArg FullHdrCfg.watch_stk hfl'.cfg
                                          rw [hws']
                                          exact hJs3_out (h', wvec', wstk', wsort') m'
                                            ⟨heq', hfl', hm'⟩
                                      · ftactic =>
                                          exact slow_exit hctx.post heq' hfl' hm' false
                                  · intro Js3 hJs3
                                    sym =>
                                      fsteps_nogrp
                                      · ftactic =>
                                          have hfl' := flush_empty_loopInv hL.wusable heqL
                                            hctx.bounds0 hctx.lens0 hctx.dok hfl hidx_lt
                                            (delayed_get_eq rfl (by omega))
                                            (delayed_get_eq rfl (by omega))
                                            (delayed_get_eq rfl (by omega))
                                            hwv_len hws_len hwso_len
                                            (delayed_get_eq rfl hwv_b1)
                                            (bv32_toNat_eq_zero_of_setWidth64 (by assumption))
                                            (by simpa using (by assumption :
                                              BitVec.toNat (0 : BitVec 64) < hL.wlen.toNat))
                                            (u64_add2_mod_le hwv_L hwc_lt32 (by bv_omega))
                                          exact hJs3_out (flushHdr h0 (hL.wlen + 2#64) hL.wusable,
                                              _, _, wsort) _
                                            ⟨flushHdr_eq_self _ _ _, hfl',
                                              flushMem_set_wlen heqL
                                                (list_set2_eq (by assumption) (by assumption))
                                                (list_set2_eq (by assumption) (by assumption))
                                                (by assumption)⟩
                                      · ftactic => rfl
                                      · ftactic => rfl
                                      · ftactic => rfl
                                · intro Js2 hJs2
                                  sym =>
                                    fsteps_nogrp
                                    · ftactic =>
                                        have hfl' := flush_end_loopInv hL.wusable heqL
                                          hctx.bounds0 hctx.lens0 hctx.dok hfl hidx_lt
                                          (delayed_get_eq rfl (by omega))
                                          (delayed_get_eq rfl (by omega))
                                          (delayed_get_eq rfl (by omega))
                                          hwv_len hws_len hwso_len
                                          (delayed_get_eq rfl hwv_b0) (delayed_get_eq rfl hwv_b1)
                                          (by assumption)
                                          (bv32_sum_eq_u64_toNat (by assumption))
                                          (u64_add2_mod_le hwv_L hwc_lt32 (by bv_omega))
                                        exact hJs2_out (flushHdr h0 (hL.wlen + 2#64) hL.wusable,
                                            _, _, wsort) _
                                          ⟨flushHdr_eq_self _ _ _, hfl',
                                            flushMem_set_wlen heqL (by assumption)
                                              (list_set2_eq (by assumption) (by assumption))
                                              (by assumption)⟩
                                    · ftactic => rfl
                                    · ftactic => rfl
                                    · ftactic => rfl
                              · intro Js1 hJs1
                                sym =>
                                  fsteps_nogrp
                                  · ftactic =>
                                      let hfl_wu := fun wu' => flush_sentinel_loopInv wu' heqL
                                        hctx.bounds0 hctx.lens0 hctx.dok hfl hidx_lt
                                        (delayed_get_eq rfl (by omega))
                                        (delayed_get_eq rfl (by omega))
                                        (delayed_get_eq rfl (by omega))
                                        hwv_len hws_len hwso_len
                                        (delayed_get_eq rfl hwv_b0) (delayed_get_eq rfl hwv_b1)
                                        (by assumption) (by assumption)
                                        (by rw [List.getElem?_eq_getElem (by omega)]
                                            exact congrArg some (by assumption))
                                        (by rw [List.getElem?_eq_getElem (by omega)]
                                            exact congrArg some (by assumption))
                                      refine wp_join_state0 StepInv
                                        (fun _ st m' hst => by
                                          rw [Blocks.get_here]; exact hJs st m' hst) ?_
                                      intro Js_wu hJs_wu
                                      sym =>
                                        fsteps_nogrp
                                        · ftactic =>
                                            exact hJs_wu (flushHdr h0 hL.wlen (hL.wusable - 2#64),
                                                _, _, wsort) _
                                              ⟨flushHdr_eq_self _ _ _, hfl_wu _,
                                                flushMem_set_wusable heqL (by assumption)
                                                  (list_set2_eq (by assumption) (by assumption))
                                                  (by assumption)⟩
                                        · ftactic =>
                                            exact hJs_wu (hL, _, _, wsort) _
                                              ⟨heqL, heqL.symm ▸ hfl_wu hL.wusable,
                                                flushMem_unchanged hfl.cfg (by assumption)
                                                  (list_set2_eq (by assumption) (by assumption))
                                                  (by assumption)⟩
                                  · ftactic => rfl
                                  · ftactic => rfl
                                  · ftactic => rfl
                                  · ftactic => rfl
                  · ftactic =>
                      exact slow_exit hctx.post heqL hfl (flushMem_of_cfg hfl.cfg hm_l) true
          · ftactic =>
              exact slow_exit hctx.post heq1 hfl1 hm1 false

end LeanQbe.T.Examples.Kissat.Proofs.PropSearch
