/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Backtrack.kissat_backtrack
public import LeanQbe.T.Examples.Kissat.Spec.Tiers.kissat_get_tier1_limit
public import LeanQbe.T.Examples.Kissat.Spec.Tiers.kissat_get_tier2_limit
public import LeanQbe.T.Examples.Kissat.Spec.Tiers.kissat_delaying
public import LeanQbe.T.Examples.Kissat.Spec.Tiers.kissat_get_watermark
public import LeanQbe.T.Examples.Kissat.Spec.Vivify.kissat_vivify_tier
public import LeanQbe.T.Examples.Kissat.Spec.Tiers.kissat_bump_delay
public import LeanQbe.T.Examples.Kissat.Spec.Tiers.kissat_reduce_delay
public import LeanQbe.T.Examples.Kissat.Spec.Tiers.kissat_sync_tier_limits
public import LeanQbe.T.Examples.Kissat.Spec.PropSearch.kissat_flush_trail
public import LeanQbe.T.Examples.Kissat.Spec.Vivify.kissat_vivify
public import LeanQbe.T.Examples.Kissat.Src.Vivify
public import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Examples.Kissat.Proofs.Vivify.Basic
import LeanQbe.T.Examples.Kissat.Proofs.Vivify.Deps
import LeanQbe.T.Examples.Kissat.Proofs.Vivify.VivDecide
import LeanQbe.T.Examples.Kissat.Proofs.Vivify.TierHelpers
import LeanQbe.T.Examples.Kissat.Proofs.Dense.Basic
import LeanQbe.T.Examples.Kissat.Proofs.Tiers.Basic
import LeanQbe.T.Examples.Kissat.Proofs.Tiers.kissat_sync_tier_limits
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.ControlComb

/-!
# WP Soundness Proof for `kissat_vivify`
(`Proofs.Vivify.kissat_vivify`)
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.canonAddr true
set_option framecalc.normIdx true

namespace LeanQbe.T.Examples.Kissat.Proofs.Vivify

open Std.Sat Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.FC
open scoped LeanQbe.T.FC
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Backtrack
open LeanQbe.T.Examples.Kissat.Spec.Dense
open LeanQbe.T.Examples.Kissat.Spec.PropSearch
open LeanQbe.T.Examples.Kissat.Spec.Tiers
open LeanQbe.T.Examples.Kissat.Spec.Vivify
open LeanQbe.T.Examples.Kissat.Src.Vivify

private abbrev tLet {ts qs rs : List Ty} (op : OpCode ts qs) (args : Tup (Arg Val) ts)
    (k : Tup Val qs → Expr Val Cont rs) : Expr Val Cont rs :=
  Expr.let_ { sig := ts, code := op, args := args } k

private structure VivTopInv (F0 : CNF Nat) (hp : BitVec 64) (h0 : FullHdr)
    (vs0 : ArrVals) (ext0 : List (BitVec 64)) (ext : List (BitVec 64))
    (h : FullHdr) (vs : ArrVals) : Prop where
  cfg : h0.CfgEq h
  m6 : M6Geom hp ext
  m6_rel : VivM6Rel ext0 ext
  bounds : DenseHdrBounds h
  cap : VivCapBounds h
  lens : ArrLensOk h vivFullArrs vs
  core : ∃ F_cur, CoreWitnessInv F0 F_cur h vs
  nodup : ArenaVarsNodup h.arena_len.toNat vs.arena
  lm : VivLitMarksClear h.max_vars.toNat vs.lit_mark
  mrk : VivMrkZero h.max_vars.toNat vs.mark
  dm : h.dense_mode = 0#64
  cl0 : h.cur_level = 0#64
  prob : h.probing = h0.probing
  fuel : h.fuel.toNat ≤ h0.fuel.toNat
  tl : h.tmp_len = h0.tmp_len
  mcl : h.min_clr_len = h0.min_clr_len
  extl : h.extend_len = h0.extend_len
  alen : h.arena_len = h0.arena_len
  refs : arenaClauseRefs vs.arena h.arena_len.toNat =
    arenaClauseRefs vs0.arena h0.arena_len.toNat
  dw : (h0.oom = 0#64 → DenseWatchLargeOk h0 vs0) → h.oom = 0#64 → DenseWatchLargeOk h vs
  unowned : ∀ a, a ∉ vivFullArrs → vs a = vs0 a
  gu23 : vs.glue_used[23]? = vs0.glue_used[23]?

private theorem viv_top_m6Rel_ensure {hp sw : BitVec 64}
    {ext0 ext : List (BitVec 64)}
    (hm6 : M6Geom hp ext) (hrel : VivM6Rel ext0 ext) :
    M6Geom hp (m6Ensure sw ext) ∧ VivM6Rel ext0 (m6Ensure sw ext) := by
  have hm6' : M6Geom hp (m6Ensure sw ext) :=
    ⟨hm6.cfg, Tiers.m6Ensure_len sw hm6.len⟩
  have hrel' : VivM6Rel ext0 (m6Ensure sw ext) := vivM6Rel_trans hrel fun hci => by
    rw [Tiers.m6Ensure_of_init sw hci]
    exact vivM6Rel_refl ext hci
  exact ⟨hm6', hrel'⟩

private theorem viv_top_bt0_call {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {F0 : CNF Nat} {F_cur : List (List Nat)}
    (hBt : Γ.Has "kissat_backtrack" Backtrack.backtrackSpec)
    {hp : BitVec 64} {ext : List (BitVec 64)} {h : FullHdr} {vs : ArrVals}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hm6 : M6Geom hp ext) (hdb : DenseHdrBounds h) (hcb : VivCapBounds h)
    (hlen : ArrLensOk h vivFullArrs vs) (hw : CoreWitnessInv F0 F_cur h vs)
    (hnd : ArenaVarsNodup h.arena_len.toNat vs.arena)
    (hlm : VivLitMarksClear h.max_vars.toNat vs.lit_mark)
    (hmrk : VivMrkZero h.max_vars.toNat vs.mark) (hdm : h.dense_mode = 0#64)
    (hne0 : h.cur_level ≠ 0#64)
    (hm : (Eq (h.At hp) ⋆ array64 (hp - 2304#64) ext ⋆ ArrSet h vivFullArrs vs ⋆ R) m)
    (k : Tup Val [] → Expr Val Cont rs)
    (hk : ∀ (h' : FullHdr) (vs' : ArrVals) (m' : Mem 64),
      VivTopInv F0 hp h vs ext ext h' vs' →
      (Eq (h'.At hp) ⋆ array64 (hp - 2304#64) ext ⋆ ArrSet h' vivFullArrs vs' ⋆ R) m' →
      wp Γ Q X (k ()) m') :
    wp Γ Q X (@Expr.call Val Cont rs "kissat_backtrack" [i64, i64] []
      (Arg.var hp, Arg.imm 0#64, ()) k) m := by
  refine viv_tier_bt0_call hBt hdb hcb hlen hw hnd hlm hmrk hdm hne0 hm k ?_
  intro h' vs' m' hcfg hdb' hcb' hlen' hw' hnd' hlm' hmrk' hdm' hcl' hprob' hfl' hal' htl' hmcl'
    hext' hoom' hdw' har' _ hgu' hun' hm'
  exact hk h' vs' m'
    ⟨hcfg, hm6, vivM6Rel_refl ext, hdb', hcb', hlen', ⟨F_cur, hw'⟩, hnd', hlm', hmrk',
      hdm', hcl', hprob', by rw [hfl']; exact Nat.le_refl _, htl', hmcl', hext', hal',
      by rw [hal', har'], fun hdw0 hoom_r => hdw' (hdw0 (hoom'.symm ▸ hoom_r)),
      hun', by rw [hgu']⟩ hm'

private theorem viv_top_of_ext {F0 : CNF Nat} {hp : BitVec 64} {h0 h : FullHdr}
    {vs0 vs : ArrVals} {ext0 ext ext' : List (BitVec 64)}
    (hinv : VivTopInv F0 hp h0 vs0 ext0 ext h vs)
    (hm6' : M6Geom hp ext') (hrel' : VivM6Rel ext0 ext') :
    VivTopInv F0 hp h0 vs0 ext0 ext' h vs :=
  { hinv with m6 := hm6', m6_rel := hrel' }

private theorem viv_top_of_hdr_ext {F0 : CNF Nat} {hp : BitVec 64} {h0 h h' : FullHdr}
    {vs0 vs : ArrVals} {ext0 ext ext' : List (BitVec 64)}
    (hinv : VivTopInv F0 hp h0 vs0 ext0 ext h vs)
    (hcfg : h.CfgEq h') (hm6' : M6Geom hp ext') (hrel' : VivM6Rel ext0 ext')
    (hcv : h'.cur_vars = h.cur_vars) (hal : h'.arena_len = h.arena_len)
    (hwl : h'.wlen = h.wlen) (hte : h'.trail_end = h.trail_end)
    (hpr : h'.propagated = h.propagated) (hdm : h'.dense_mode = h.dense_mode)
    (hcl : h'.cur_level = h.cur_level) (hinc : h'.inconsistent = h.inconsistent)
    (hfl : h'.fuel = h.fuel) (hprob : h'.probing = h.probing)
    (htl : h'.tmp_len = h.tmp_len) (hmcl : h'.min_clr_len = h.min_clr_len)
    (hext : h'.extend_len = h.extend_len) (hoom : h'.oom = h.oom) :
    VivTopInv F0 hp h0 vs0 ext0 ext' h' vs :=
  have hmv : h'.max_vars = h.max_vars := congrArg FullHdrCfg.max_vars hcfg
  have hac : h'.arena_cap = h.arena_cap := congrArg FullHdrCfg.arena_cap hcfg
  have hwc : h'.wcap = h.wcap := congrArg FullHdrCfg.wcap hcfg
  have hdb' : DenseHdrBounds h' :=
    { max_vars_lt := by rw [hmv]; exact hinv.bounds.max_vars_lt
      arena_cap_lt := by rw [hac]; exact hinv.bounds.arena_cap_lt
      wcap_lt := by rw [hwc]; exact hinv.bounds.wcap_lt
      cur_vars_le := by rw [hcv, hmv]; exact hinv.bounds.cur_vars_le
      arena_len_le := by rw [hal, hac]; exact hinv.bounds.arena_len_le
      wlen_le := by rw [hwl, hwc]; exact hinv.bounds.wlen_le
      trail_end_le := by rw [hte, hcv]; exact hinv.bounds.trail_end_le
      propagated_le := by rw [hpr, hte]; exact hinv.bounds.propagated_le }
  let ⟨F_cur, hw⟩ := hinv.core
  have hw' : CoreWitnessInv F0 F_cur h' vs :=
    viv_core_congr hw hcv hal hwl hte hcl hdm hinc rfl rfl rfl rfl rfl rfl rfl rfl rfl
  { cfg := hinv.cfg.trans hcfg
    m6 := hm6'
    m6_rel := hrel'
    bounds := hdb'
    cap := viv_capBounds_of_cfgEq hcfg hinv.cap
    lens := viv_arrLensOk_of_cfgEq hcfg hinv.lens
    core := ⟨F_cur, hw'⟩
    nodup := by rw [hal]; exact hinv.nodup
    lm := by rw [hmv]; exact hinv.lm
    mrk := by rw [hmv]; exact hinv.mrk
    dm := hdm.trans hinv.dm
    cl0 := hcl.trans hinv.cl0
    prob := hprob.trans hinv.prob
    fuel := by rw [hfl]; exact hinv.fuel
    tl := htl.trans hinv.tl
    mcl := hmcl.trans hinv.mcl
    extl := hext.trans hinv.extl
    alen := hal.trans hinv.alen
    refs := by rw [hal]; exact hinv.refs
    dw := fun hdw0 hoom' => viv_denseWatchLargeOk_of_arenaKeep (hinv.dw hdw0 (hoom ▸ hoom'))
      hdm hcv hal (fun ho => hoom.symm.trans ho) rfl rfl (by rw [hal]) (fun _ _ => ⟨rfl, rfl, rfl⟩)
    unowned := hinv.unowned
    gu23 := hinv.gu23 }

private theorem viv_top_ret_done {F0 : CNF Nat} {hp res : BitVec 64} {h0 h : FullHdr}
    {vs0 vs : ArrVals} {ext0 ext : List (BitVec 64)} {m : Mem 64} {R : Mem 64 → Prop}
    (hinv : VivTopInv F0 hp h0 vs0 ext0 ext h vs)
    (hres : res = 1#64 ∨ res = 2#64 ∨ res = 20#64) (huns : res = 20#64 → F0.Unsat)
    (Q : Post [i64])
    (hQ : ∀ (r : BitVec 64) (ext' : List (BitVec 64)) (h' : FullHdr) (vs' : ArrVals)
      (m' : Mem 64),
      h0.CfgEq h' → M6Geom hp ext' → VivM6Rel ext0 ext' → DenseHdrBounds h' →
      ArrLensOk h' vivFullArrs vs' → (∃ F_cur', CoreWitnessInv F0 F_cur' h' vs') →
      ArenaVarsNodup h'.arena_len.toNat vs'.arena →
      VivLitMarksClear h'.max_vars.toNat vs'.lit_mark →
      VivMrkZero h'.max_vars.toNat vs'.mark → h'.dense_mode = 0#64 →
      h'.cur_level = 0#64 → h'.probing = h0.probing → h'.fuel.toNat ≤ h0.fuel.toNat →
      h'.tmp_len = h0.tmp_len → h'.min_clr_len = h0.min_clr_len →
      h'.extend_len = h0.extend_len → h'.arena_len = h0.arena_len →
      arenaClauseRefs vs'.arena h'.arena_len.toNat =
        arenaClauseRefs vs0.arena h0.arena_len.toNat →
      ((h0.oom = 0#64 → DenseWatchLargeOk h0 vs0) → h'.oom = 0#64 → DenseWatchLargeOk h' vs') →
      (∀ a, a ∉ vivFullArrs → vs' a = vs0 a) →
      (r = 1#64 ∨ r = 2#64 ∨ r = 20#64) → (r = 20#64 → F0.Unsat) →
      vs'.glue_used[23]? = vs0.glue_used[23]? →
      (Eq (h'.At hp) ⋆ array64 (hp - 2304#64) ext' ⋆ ArrSet h' vivFullArrs vs' ⋆ R) m' →
      Q (r, ()) m')
    (hm : (Eq (h.At hp) ⋆ array64 (hp - 2304#64) ext ⋆ ArrSet h vivFullArrs vs ⋆ R) m) :
    Q (res, ()) m :=
  hQ res ext h vs m hinv.cfg hinv.m6 hinv.m6_rel hinv.bounds hinv.lens hinv.core
    hinv.nodup hinv.lm hinv.mrk hinv.dm hinv.cl0 hinv.prob hinv.fuel hinv.tl hinv.mcl hinv.extl
    hinv.alen hinv.refs hinv.dw hinv.unowned hres huns hinv.gu23 hm

private theorem viv_top_delay_call {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {F0 : CNF Nat} {hp : BitVec 64} {h0 h : FullHdr} {vs0 vs : ArrVals}
    {ext0 ext : List (BitVec 64)} {R : Mem 64 → Prop} {m : Mem 64}
    (hDelay : Γ.Has "kissat_delaying" Spec.Tiers.delayingSpec)
    (hinv : VivTopInv F0 hp h0 vs0 ext0 ext h vs)
    (hm : (Eq (h.At hp) ⋆ array64 (hp - 2304#64) ext ⋆ ArrSet h vivFullArrs vs ⋆ R) m)
    (k : Tup Val [.bool] → Expr Val Cont rs)
    (hk : ∀ (r : Bool) (ext' : List (BitVec 64)) (m' : Mem 64),
      VivTopInv F0 hp h0 vs0 ext0 ext' h vs →
      (Eq (h.At hp) ⋆ array64 (hp - 2304#64) ext' ⋆ ArrSet h vivFullArrs vs ⋆ R) m' →
      wp Γ Q X (k (r, ())) m') :
    wp Γ Q X (@Expr.call Val Cont rs "kissat_delaying" [i64, i64] [.bool]
      (Arg.var hp, Arg.imm 3#64, ()) k) m := by
  refine wp_call_of_spec _ _ (hDelay (hp, 3#64, ()) m _ X
    ⟨h, ext, ArrSet h vivFullArrs vs ⋆ R, hinv.m6, by framecalc using hm,
      fun r ext' m' hm6' hrel' hm' => ?_⟩)
  exact hk r ext' m' (viv_top_of_ext hinv hm6' (vivM6Rel_trans hinv.m6_rel hrel'))
    (by framecalc using hm')

private theorem viv_top_getWm_call {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {F0 : CNF Nat} {hp wmId : BitVec 64} {h0 h : FullHdr} {vs0 vs : ArrVals}
    {ext0 ext : List (BitVec 64)} {R : Mem 64 → Prop} {m : Mem 64}
    (hGetWm : Γ.Has "kissat_get_watermark" Spec.Tiers.getWatermarkSpec)
    (hinv : VivTopInv F0 hp h0 vs0 ext0 ext h vs)
    (hm : (Eq (h.At hp) ⋆ array64 (hp - 2304#64) ext ⋆ ArrSet h vivFullArrs vs ⋆ R) m)
    (hwm : wmId.toNat < 8)
    (k : Tup Val [i64] → Expr Val Cont rs)
    (hk : ∀ (r : BitVec 64) (ext' : List (BitVec 64)) (m' : Mem 64),
      VivTopInv F0 hp h0 vs0 ext0 ext' h vs →
      (Eq (h.At hp) ⋆ array64 (hp - 2304#64) ext' ⋆ ArrSet h vivFullArrs vs ⋆ R) m' →
      wp Γ Q X (k (r, ())) m') :
    wp Γ Q X (@Expr.call Val Cont rs "kissat_get_watermark" [i64, i64] [i64]
      (Arg.var hp, Arg.imm wmId, ()) k) m := by
  have hm_wm : (Eq (h.At hp) ⋆ array64 (hp - 2304#64) ext ⋆
      (ArrSet h vivFullArrs vs ⋆ R)) m := by framecalc using hm
  rw [Proofs.Tiers.hdr_ext_to_wmMem_false h hp ext (ArrSet h vivFullArrs vs ⋆ R)] at hm_wm
  refine wp_call_of_spec _ _ (by
    have hs := hGetWm (hp, wmId, ()) m (fun r m' => wp Γ Q X (k r) m') X
    dsimp only [getWatermarkSpec] at hs
    simp only [hwm, ↓reduceIte] at hs
    exact hs ⟨false, ext, h.switched, _, hwm, hinv.m6.len, (fun hc => by cases hc), hm_wm,
      fun r ext' m' hi' heq _ _ hm' => by
        rw [← Proofs.Tiers.hdr_ext_to_wmMem_false h hp ext' (ArrSet h vivFullArrs vs ⋆ R)] at hm'
        have hm6' : M6Geom hp ext' := ⟨hinv.m6.cfg, hi'.1⟩
        have hrel' : VivM6Rel ext0 ext' := vivM6Rel_trans hinv.m6_rel fun hci => by
          rw [heq hci]; exact vivM6Rel_refl ext hci
        exact hk r ext' m' (viv_top_of_ext hinv hm6' hrel') (by framecalc using hm')⟩)

private theorem viv_top_tier_call {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {F0 : CNF Nat} {hp tier_mode budget tick_lim : BitVec 64} {h0 h : FullHdr}
    {vs0 vs : ArrVals} {ext0 ext : List (BitVec 64)} {R : Mem 64 → Prop} {m : Mem 64}
    (hTier : Γ.Has "kissat_vivify_tier" vivifyTierSpec)
    (hdw0 : h0.oom = 0#64 → DenseWatchLargeOk h0 vs0)
    (hinv : VivTopInv F0 hp h0 vs0 ext0 ext h vs)
    (hm : (Eq (h.At hp) ⋆ array64 (hp - 2304#64) ext ⋆ ArrSet h vivFullArrs vs ⋆ R) m)
    (k : Tup Val [i64] → Expr Val Cont rs)
    (hk : ∀ (r : BitVec 64) (ext' : List (BitVec 64)) (h' : FullHdr) (vs' : ArrVals)
      (m' : Mem 64),
      VivTopInv F0 hp h0 vs0 ext0 ext' h' vs' →
      (r = 1#64 ∨ r = 2#64 ∨ r = 20#64) → (r = 20#64 → F0.Unsat) →
      (Eq (h'.At hp) ⋆ array64 (hp - 2304#64) ext' ⋆ ArrSet h' vivFullArrs vs' ⋆ R) m' →
      wp Γ Q X (k (r, ())) m') :
    wp Γ Q X (@Expr.call Val Cont rs "kissat_vivify_tier" [i64, i64, i64, i64] [i64]
      (Arg.var hp, Arg.imm tier_mode, Arg.var budget, Arg.var tick_lim, ()) k) m := by
  have ⟨F_cur, hw⟩ := hinv.core
  refine wp_call_of_spec _ _ (hTier (hp, tier_mode, budget, tick_lim, ()) m _ X
    ⟨F0, F_cur, ext, h, vs, R, hinv.m6, hinv.bounds, hinv.cap, hinv.lens, hw,
      hinv.nodup, hinv.dw hdw0, hinv.lm, hinv.mrk, hinv.dm, hm,
      fun r ext' h' vs' m' hcfg hm6' hrel' hdb' hlen' ⟨F_cur', hw'⟩ hnd' hlm' hmrk' hdm'
        hcl0' hprob' _ hfl' htl' hmcl' hext' hal' harefs' hdw' hun' hgu' hret' huns' hm' => ?_⟩)
  exact hk r ext' h' vs' m'
    { cfg := hinv.cfg.trans hcfg
      m6 := hm6'
      m6_rel := vivM6Rel_trans hinv.m6_rel hrel'
      bounds := hdb'
      cap := viv_capBounds_of_cfgEq hcfg hinv.cap
      lens := hlen'
      core := ⟨F_cur', hw'⟩
      nodup := hnd'
      lm := hlm'
      mrk := hmrk'
      dm := hdm'
      cl0 := hcl0' hinv.cl0
      prob := hprob'.trans hinv.prob
      fuel := Nat.le_trans hfl' hinv.fuel
      tl := htl'.trans hinv.tl
      mcl := hmcl'.trans hinv.mcl
      extl := hext'.trans hinv.extl
      alen := hal'.trans hinv.alen
      refs := harefs'.trans hinv.refs
      dw := fun hdw0 => hdw' (hinv.dw hdw0)
      unowned := fun a ha => (hun' a ha).trans (hinv.unowned a ha)
      gu23 := hgu'.trans hinv.gu23 }
    hret' huns' hm'

private theorem viv_top_bump_call {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {F0 : CNF Nat} {hp : BitVec 64} {h0 h : FullHdr} {vs0 vs : ArrVals}
    {ext0 ext : List (BitVec 64)} {R : Mem 64 → Prop} {m : Mem 64}
    (hBump : Γ.Has "kissat_bump_delay" Spec.Tiers.bumpDelaySpec)
    (hinv : VivTopInv F0 hp h0 vs0 ext0 ext h vs)
    (hm : (Eq (h.At hp) ⋆ array64 (hp - 2304#64) ext ⋆ ArrSet h vivFullArrs vs ⋆ R) m)
    (k : Tup Val [] → Expr Val Cont rs)
    (hk : ∀ (ext' : List (BitVec 64)) (m' : Mem 64),
      VivTopInv F0 hp h0 vs0 ext0 ext' h vs →
      (Eq (h.At hp) ⋆ array64 (hp - 2304#64) ext' ⋆ ArrSet h vivFullArrs vs ⋆ R) m' →
      wp Γ Q X (k ()) m') :
    wp Γ Q X (@Expr.call Val Cont rs "kissat_bump_delay" [i64, i64] []
      (Arg.var hp, Arg.imm 3#64, ()) k) m := by
  refine wp_call_of_spec _ _ (hBump (hp, 3#64, ()) m _ X
    ⟨h, ext, ArrSet h vivFullArrs vs ⋆ R, hinv.m6, by framecalc using hm,
      fun ext' m' hm6' hrel' hm' => ?_⟩)
  exact hk ext' m' (viv_top_of_ext hinv hm6' (vivM6Rel_trans hinv.m6_rel hrel'))
    (by framecalc using hm')

private theorem viv_top_reduce_call {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {F0 : CNF Nat} {hp : BitVec 64} {h0 h : FullHdr} {vs0 vs : ArrVals}
    {ext0 ext : List (BitVec 64)} {R : Mem 64 → Prop} {m : Mem 64}
    (hReduce : Γ.Has "kissat_reduce_delay" Spec.Tiers.reduceDelaySpec)
    (hinv : VivTopInv F0 hp h0 vs0 ext0 ext h vs)
    (hm : (Eq (h.At hp) ⋆ array64 (hp - 2304#64) ext ⋆ ArrSet h vivFullArrs vs ⋆ R) m)
    (k : Tup Val [] → Expr Val Cont rs)
    (hk : ∀ (ext' : List (BitVec 64)) (m' : Mem 64),
      VivTopInv F0 hp h0 vs0 ext0 ext' h vs →
      (Eq (h.At hp) ⋆ array64 (hp - 2304#64) ext' ⋆ ArrSet h vivFullArrs vs ⋆ R) m' →
      wp Γ Q X (k ()) m') :
    wp Γ Q X (@Expr.call Val Cont rs "kissat_reduce_delay" [i64, i64] []
      (Arg.var hp, Arg.imm 3#64, ()) k) m := by
  refine wp_call_of_spec _ _ (hReduce (hp, 3#64, ()) m _ X
    ⟨h, ext, ArrSet h vivFullArrs vs ⋆ R, hinv.m6, by framecalc using hm,
      fun ext' m' hm6' hrel' hm' => ?_⟩)
  exact hk ext' m' (viv_top_of_ext hinv hm6' (vivM6Rel_trans hinv.m6_rel hrel'))
    (by framecalc using hm')

private theorem viv_top_sync_call {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {F0 : CNF Nat} {hp : BitVec 64} {h0 h : FullHdr} {vs0 vs : ArrVals}
    {ext0 ext : List (BitVec 64)} {R : Mem 64 → Prop} {m : Mem 64}
    (hSync : Γ.Has "kissat_sync_tier_limits" Spec.Tiers.syncTierLimitsSpec)
    (hinv : VivTopInv F0 hp h0 vs0 ext0 ext h vs)
    (hm : (Eq (h.At hp) ⋆ array64 (hp - 2304#64) ext ⋆ ArrSet h vivFullArrs vs ⋆ R) m)
    (k : Tup Val [] → Expr Val Cont rs)
    (hk : ∀ (ext' : List (BitVec 64)) (h' : FullHdr) (m' : Mem 64),
      VivTopInv F0 hp h0 vs0 ext0 ext' h' vs →
      (Eq (h'.At hp) ⋆ array64 (hp - 2304#64) ext' ⋆ ArrSet h' vivFullArrs vs ⋆ R) m' →
      wp Γ Q X (k ()) m') :
    wp Γ Q X (@Expr.call Val Cont rs "kissat_sync_tier_limits" [i64] []
      (Arg.var hp, ()) k) m := by
  refine wp_call_of_spec _ _ (hSync (hp, ()) m _ X
    ⟨h, ext, ArrSet h vivFullArrs vs ⋆ R, hinv.m6, by framecalc using hm, fun m' hm' => ?_⟩)
  obtain ⟨hm6', hrel'⟩ := viv_top_m6Rel_ensure (sw := h.switched) hinv.m6 hinv.m6_rel
  let h' := syncTierHdr h.switched h ext
  have hcfg : h.CfgEq h' := by cases h; dsimp [h', syncTierHdr]; split <;> rfl
  have hinv' : VivTopInv F0 hp h0 vs0 ext0 (m6Ensure h.switched ext) h' vs :=
    viv_top_of_hdr_ext hinv hcfg hm6' hrel'
      (by cases h; dsimp [h', syncTierHdr]; split <;> rfl)
      (by cases h; dsimp [h', syncTierHdr]; split <;> rfl)
      (by cases h; dsimp [h', syncTierHdr]; split <;> rfl)
      (by cases h; dsimp [h', syncTierHdr]; split <;> rfl)
      (by cases h; dsimp [h', syncTierHdr]; split <;> rfl)
      (by cases h; dsimp [h', syncTierHdr]; split <;> rfl)
      (by cases h; dsimp [h', syncTierHdr]; split <;> rfl)
      (by cases h; dsimp [h', syncTierHdr]; split <;> rfl)
      (by cases h; dsimp [h', syncTierHdr]; split <;> rfl)
      (by cases h; dsimp [h', syncTierHdr]; split <;> rfl)
      (by cases h; dsimp [h', syncTierHdr]; split <;> rfl)
      (by cases h; dsimp [h', syncTierHdr]; split <;> rfl)
      (by cases h; dsimp [h', syncTierHdr]; split <;> rfl)
      (by cases h; dsimp [h', syncTierHdr]; split <;> rfl)
  rw [ArrSet.congr_hdr hcfg] at hm'
  exact hk (m6Ensure h.switched ext) h' m' hinv' (by framecalc using hm')

private theorem viv_top_set_tier1 {F0 : CNF Nat} {hp : BitVec 64} {h0 h : FullHdr}
    {vs0 vs : ArrVals} {ext0 ext : List (BitVec 64)} {v : BitVec 64}
    (hinv : VivTopInv F0 hp h0 vs0 ext0 ext h vs)
    (hm6' : M6Geom hp (m6Ensure h.switched ext))
    (hrel' : VivM6Rel ext0 (m6Ensure h.switched ext)) :
    VivTopInv F0 hp h0 vs0 ext0 (m6Ensure h.switched ext) (h.set_tier1 v) vs ∧
      h.CfgEq (h.set_tier1 v) :=
  let h' := h.set_tier1 v
  have hcfg : h.CfgEq h' := by cases h; rfl
  ⟨viv_top_of_hdr_ext hinv hcfg hm6' hrel'
      (by cases h; rfl) (by cases h; rfl) (by cases h; rfl) (by cases h; rfl)
      (by cases h; rfl) (by cases h; rfl) (by cases h; rfl) (by cases h; rfl)
      (by cases h; rfl) (by cases h; rfl) (by cases h; rfl) (by cases h; rfl)
      (by cases h; rfl) (by cases h; rfl),
    hcfg⟩

private theorem viv_top_set_tier2_same {F0 : CNF Nat} {hp : BitVec 64} {h0 h : FullHdr}
    {vs0 vs : ArrVals} {ext0 ext : List (BitVec 64)} (v : BitVec 64)
    (hinv : VivTopInv F0 hp h0 vs0 ext0 ext h vs) :
    VivTopInv F0 hp h0 vs0 ext0 ext (h.set_tier2 v) vs ∧ h.CfgEq (h.set_tier2 v) :=
  let h' := h.set_tier2 v
  have hcfg : h.CfgEq h' := by cases h; rfl
  ⟨viv_top_of_hdr_ext hinv hcfg hinv.m6 hinv.m6_rel
      (by cases h; rfl) (by cases h; rfl) (by cases h; rfl) (by cases h; rfl)
      (by cases h; rfl) (by cases h; rfl) (by cases h; rfl) (by cases h; rfl)
      (by cases h; rfl) (by cases h; rfl) (by cases h; rfl) (by cases h; rfl)
      (by cases h; rfl) (by cases h; rfl),
    hcfg⟩

private theorem viv_top_clamp_tier2_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    {F0 : CNF Nat} {hp : BitVec 64} {h0 h3_0 : FullHdr} {vs0 vs1 : ArrVals}
    {ext0 ext3 : List (BitVec 64)} {R : Mem 64 → Prop} {m3 : Mem 64} {J : Cont []}
    (hinv3_0 : VivTopInv F0 hp h0 vs0 ext0 ext3 h3_0 vs1)
    (hm3_0 : (Eq (h3_0.At hp) ⋆ array64 (hp - 2304#64) ext3 ⋆
      ArrSet h3_0 vivFullArrs vs1 ⋆ R) m3)
    (hJt2 : ∀ h3 m3',
      VivTopInv F0 hp h0 vs0 ext0 ext3 h3 vs1 →
      (Eq (h3.At hp) ⋆ array64 (hp - 2304#64) ext3 ⋆ ArrSet h3 vivFullArrs vs1 ⋆ R) m3' →
      J () m3') :
    wp Γ Q X
      (Expr.load i64 (Arg.var (hp + 704#64)) fun ld =>
       tLet (.add i64) (Arg.var hp, Arg.imm 696#64, ()) fun p =>
       Expr.load i64 (Arg.var p.fst) fun ld_1 =>
       tLet (.cmp .ult i64 .bool (by decide)) (Arg.var ld, Arg.var ld_1, ()) fun p =>
       Expr.jnz (Arg.var p.fst)
         (tLet (.add i64) (Arg.var hp, Arg.imm 696#64, ()) fun p =>
          Expr.load i64 (Arg.var p.fst) fun ld =>
          tLet (.add i64) (Arg.var hp, Arg.imm 704#64, ()) fun p =>
          Expr.store (t := i64) (Arg.var ld) (Arg.var p.fst) (Expr.jump J ()))
         (Expr.jump J ())) m3 := by
  dsimp only [tLet]
  sym =>
    fsteps_nogrp
    · ftactic =>
        rename_i m3b hm3b
        obtain ⟨hinv3b, hcfg3b⟩ := viv_top_set_tier2_same h3_0.tier1 hinv3_0
        rw [ArrSet.congr_hdr hcfg3b] at hm3b
        exact hJt2 (h3_0.set_tier2 h3_0.tier1) m3b hinv3b (by framecalc using hm3b)
    · ftactic => exact hJt2 h3_0 m3 hinv3_0 hm3_0

private theorem viv_top_set_tier2 {F0 : CNF Nat} {hp : BitVec 64} {h0 h : FullHdr}
    {vs0 vs : ArrVals} {ext0 ext : List (BitVec 64)} {v : BitVec 64}
    (hinv : VivTopInv F0 hp h0 vs0 ext0 ext h vs)
    (hm6' : M6Geom hp (m6Ensure h.switched ext))
    (hrel' : VivM6Rel ext0 (m6Ensure h.switched ext)) :
    VivTopInv F0 hp h0 vs0 ext0 (m6Ensure h.switched ext) (h.set_tier2 v) vs ∧
      h.CfgEq (h.set_tier2 v) :=
  let h' := h.set_tier2 v
  have hcfg : h.CfgEq h' := by cases h; rfl
  ⟨viv_top_of_hdr_ext hinv hcfg hm6' hrel'
      (by cases h; rfl) (by cases h; rfl) (by cases h; rfl) (by cases h; rfl)
      (by cases h; rfl) (by cases h; rfl) (by cases h; rfl) (by cases h; rfl)
      (by cases h; rfl) (by cases h; rfl) (by cases h; rfl) (by cases h; rfl)
      (by cases h; rfl) (by cases h; rfl),
    hcfg⟩

private theorem viv_top_flush_call {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {F0 : CNF Nat} {hp : BitVec 64} {h0 h : FullHdr} {vs0 vs : ArrVals}
    {ext0 ext : List (BitVec 64)} {R : Mem 64 → Prop} {m : Mem 64}
    (hFlush : Γ.Has "kissat_flush_trail" Spec.PropSearch.flushTrailSpec)
    (hdw0 : h0.oom = 0#64 → DenseWatchLargeOk h0 vs0)
    (hinv : VivTopInv F0 hp h0 vs0 ext0 ext h vs)
    (hoom : h.oom = 0#64)
    (hm : (Eq (h.At hp) ⋆ array64 (hp - 2304#64) ext ⋆ ArrSet h vivFullArrs vs ⋆ R) m)
    (k : Tup Val [i64] → Expr Val Cont rs)
    (hk : ∀ (r : BitVec 64) (ext' : List (BitVec 64)) (h' : FullHdr) (vs' : ArrVals)
      (m' : Mem 64),
      VivTopInv F0 hp h0 vs0 ext0 ext' h' vs' →
      (r = 20#64 → F0.Unsat) →
      (Eq (h'.At hp) ⋆ array64 (hp - 2304#64) ext' ⋆ ArrSet h' vivFullArrs vs' ⋆ R) m' →
      wp Γ Q X (k (r, ())) m') :
    wp Γ Q X (@Expr.call Val Cont rs "kissat_flush_trail" [i64] [i64]
      (Arg.var hp, ()) k) m := by
  have hsub : flushTrailArrs ⊆ vivFullArrs := by decide
  obtain ⟨F_cur, hw⟩ := hinv.core
  have hpsb : PropSearchHdrBounds h :=
    ⟨hinv.bounds, by have := hinv.cap.delayed_cap_lt; omega⟩
  refine wp_call_of_spec _ _ (hFlush (hp, ()) m _ X
    ⟨F0, F_cur, h, ext, vs, ArrSet h (vivFullArrs.filter (· ∉ flushTrailArrs)) vs ⋆ R,
      hinv.m6, hpsb, viv_arrLensOk_subset hsub hinv.lens, hw, fun _ => hinv.dw hdw0 hoom,
      hinv.nodup, hinv.dm,
      viv_carve_xin hsub vivFullArrs_nodup flushTrailArrs_nodup hm,
      fun r h' ext' vs' m' hm6' hm6s hpres hpsb' hlen_f hun_f hgu_f hcore' _ _ hdw_f hnd' hperm
        hret' hcl_le hfl_le _ _ _ hr20 hr0 hr1 hm' => ?_⟩)
  have hcfg : h.CfgEq h' := hpres.cfg
  have hmv : h'.max_vars = h.max_vars := congrArg FullHdrCfg.max_vars hcfg
  have hlm_eq : vs'.lit_mark = vs.lit_mark := hun_f .lit_mark (by decide)
  have hmrk_eq : vs'.mark = vs.mark := hun_f .mark (by decide)
  have hcl0' : h'.cur_level = 0#64 := by
    rw [hinv.cl0] at hcl_le
    exact BitVec.eq_of_toNat_eq (Nat.le_zero.mp hcl_le)
  have hdf := hpres.toDenseHdrFrame
  have hinv' : VivTopInv F0 hp h0 vs0 ext0 ext' h' vs' :=
    { cfg := hinv.cfg.trans hcfg
      m6 := hm6'
      m6_rel := vivM6Rel_trans hinv.m6_rel hm6s.toW2aRel
      bounds := hpsb'.dense
      cap := viv_capBounds_of_cfgEq hcfg hinv.cap
      lens := viv_arrLensOk_merge hcfg hinv.lens hlen_f hun_f
      core := hcore'
      nodup := hnd'
      lm := by rw [hmv, hlm_eq]; exact hinv.lm
      mrk := by rw [hmv, hmrk_eq]; exact hinv.mrk
      dm := hpres.dense_mode.trans hinv.dm
      cl0 := hcl0'
      prob := hpres.probing.trans hinv.prob
      fuel := Nat.le_trans hfl_le hinv.fuel
      tl := hdf.tmp_len.trans hinv.tl
      mcl := hdf.min_clr_len.trans hinv.mcl
      extl := hdf.extend_len.trans hinv.extl
      alen := hpres.arena_len.trans hinv.alen
      refs := by rw [hpres.arena_len, hperm.1]; exact hinv.refs
      dw := fun _ hoom' => hdw_f.2 hoom'
      unowned := fun a ha => (hun_f a (fun hs => ha (hsub hs))).trans (hinv.unowned a ha)
      gu23 := hgu_f.trans hinv.gu23 }
  exact hk r ext' h' vs' m' hinv' (fun h20 => (hr20 h20).1)
    (viv_merge_xin hsub vivFullArrs_nodup flushTrailArrs_nodup hcfg hun_f hm')

private theorem viv_top_tier_budget_wp {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {F0 : CNF Nat} {hp tier_mode lim bud : BitVec 64} {h0 h : FullHdr}
    {vs0 vs : ArrVals} {ext0 ext : List (BitVec 64)} {R : Mem 64 → Prop} {m : Mem 64}
    (hTier : Γ.Has "kissat_vivify_tier" vivifyTierSpec)
    (hdw0 : h0.oom = 0#64 → DenseWatchLargeOk h0 vs0)
    (hinv : VivTopInv F0 hp h0 vs0 ext0 ext h vs)
    (hm : (Eq (h.At hp) ⋆ array64 (hp - 2304#64) ext ⋆ ArrSet h vivFullArrs vs ⋆ R) m)
    {J : Cont [i64, i64]}
    (hJ : ∀ (r' tlim' : BitVec 64) (ext' : List (BitVec 64)) (h' : FullHdr) (vs' : ArrVals)
      (m' : Mem 64),
      VivTopInv F0 hp h0 vs0 ext0 ext' h' vs' →
      (r' = 1#64 ∨ r' = 2#64 ∨ r' = 20#64) → (r' = 20#64 → F0.Unsat) →
      (Eq (h'.At hp) ⋆ array64 (hp - 2304#64) ext' ⋆ ArrSet h' vivFullArrs vs' ⋆ R) m' →
      J (r', tlim', ()) m') :
    wp Γ Q X
      (@Expr.group Val Cont rs [[i64]]
        (fun _ => Blocks.cons (fun p =>
          @Expr.call Val Cont rs "kissat_vivify_tier" [i64, i64, i64, i64] [i64]
            (Arg.var hp, Arg.imm tier_mode, Arg.imm 4294967295#64, Arg.var p.fst, ())
            fun p_r => Expr.jump J (Arg.var p_r.fst, Arg.var p.fst, ())) Blocks.nil)
        (fun Js =>
          tLet (OpCode.not i64) (Arg.imm 0#64, ()) fun p_not =>
          tLet (OpCode.sub i64) (Arg.var p_not.fst, Arg.var bud, ()) fun p_max =>
          tLet (OpCode.cmp CmpOp.ugt i64) (Arg.var lim, Arg.var p_max.fst, ()) fun p_cmp =>
          Expr.jnz (Arg.var p_cmp.fst)
            (tLet (OpCode.not i64) (Arg.imm 0#64, ()) fun p_inf =>
              Expr.jump Js.fst (Arg.var p_inf.fst, ()))
            (tLet (OpCode.add i64) (Arg.var lim, Arg.var bud, ()) fun p_sum =>
              Expr.jump Js.fst (Arg.var p_sum.fst, ())))) m := by
  refine wp_join_state1 (t := i64) (α := BitVec 64) id (fun _ mt => mt = m) ?_ ?_
  · intro _ tlim mt hmt
    subst mt
    rw [Blocks.get_here]
    sym =>
      fsteps_nogrp
      ftactic =>
        refine viv_top_tier_call hTier hdw0 hinv hm _ ?_
        intro r' ext' h' vs' m' hinv' hr' hu' hm'
        sym =>
          fsteps_nogrp
          ftactic => exact hJ r' tlim ext' h' vs' m' hinv' hr' hu' hm'
  · intro _ hJt
    sym =>
      fsteps_nogrp
      all_goals ftactic => rfl

private theorem viv_top_mode0_delay_wp {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {F0 : CNF Nat} {hp r4 tlim4 vb ub : BitVec 64} {h0 h10 : FullHdr}
    {vs0 vs10 : ArrVals} {ext0 ext10 : List (BitVec 64)} {R : Mem 64 → Prop} {m10 : Mem 64}
    (hBump : Γ.Has "kissat_bump_delay" Spec.Tiers.bumpDelaySpec)
    (hReduce : Γ.Has "kissat_reduce_delay" Spec.Tiers.reduceDelaySpec)
    (hinv10 : VivTopInv F0 hp h0 vs0 ext0 ext10 h10 vs10)
    (hm10 : (Eq (h10.At hp) ⋆ array64 (hp - 2304#64) ext10 ⋆ ArrSet h10 vivFullArrs vs10 ⋆ R) m10)
    {J4 : Cont [i64, i64]}
    (hJ4 : ∀ (ext' : List (BitVec 64)) (m' : Mem 64),
      VivTopInv F0 hp h0 vs0 ext0 ext' h10 vs10 →
      (Eq (h10.At hp) ⋆ array64 (hp - 2304#64) ext' ⋆ ArrSet h10 vivFullArrs vs10 ⋆ R) m' →
      J4 (r4, tlim4, ()) m') :
    wp Γ Q X
      (@Expr.group Val Cont rs [[]]
        (fun _ => Blocks.cons (fun _ => Expr.jump J4 (Arg.var r4, Arg.var tlim4, ())) Blocks.nil)
        (fun Js =>
          tLet (OpCode.cmp CmpOp.ne i64) (Arg.var r4, Arg.imm 20#64, ()) fun p_ne =>
          Expr.jnz (Arg.var p_ne.fst)
            (@Expr.group Val Cont rs [[i64]]
              (fun _ => Blocks.cons (fun p =>
                tLet (OpCode.add i64) (Arg.var hp, Arg.imm 1056#64, ()) fun p_1 =>
                Expr.load i64 (Arg.var p_1.fst) fun ld =>
                tLet (OpCode.sub i64) (Arg.var ld, Arg.var vb, ()) fun p_2 =>
                tLet (OpCode.add i64) (Arg.var p_2.fst, Arg.var p.fst, ()) fun p_y =>
                @Expr.group Val Cont rs [[]]
                  (fun _ => Blocks.cons (fun _ => Expr.jump Js.fst ()) Blocks.nil)
                  (fun Js_a =>
                    @Expr.group Val Cont rs [[]]
                      (fun _ => Blocks.cons (fun _ =>
                        @Expr.call Val Cont rs "kissat_bump_delay" [i64, i64] []
                          (Arg.var hp, Arg.imm 3#64, ()) fun _ => Expr.jump Js_a.fst ())
                        Blocks.nil)
                      (fun Js_b =>
                        tLet (OpCode.cmp CmpOp.eq i64) (Arg.var h10.res_sz, Arg.imm 0#64, ())
                          fun p_3 =>
                        Expr.jnz (Arg.var p_3.fst) (Expr.jump Js_b.fst ())
                          (tLet (OpCode.mul i64) (Arg.var p_y.fst, Arg.imm 100#64, ()) fun p_m =>
                          tLet (OpCode.cmp CmpOp.ult i64) (Arg.var p_m.fst, Arg.var h10.res_sz, ())
                            fun p_lt =>
                          Expr.jnz (Arg.var p_lt.fst) (Expr.jump Js_b.fst ())
                            (@Expr.call Val Cont rs "kissat_reduce_delay" [i64, i64] []
                              (Arg.var hp, Arg.imm 3#64, ()) fun _ =>
                              Expr.jump Js_a.fst ()))))) Blocks.nil)
              (fun Js_1 =>
                tLet (OpCode.add i64) (Arg.var hp, Arg.imm 792#64, ()) fun p_a =>
                Expr.load i64 (Arg.var p_a.fst) fun ld =>
                tLet (OpCode.cmp CmpOp.ugt i64) (Arg.var ub, Arg.var ld, ()) fun p_gt =>
                Expr.jnz (Arg.var p_gt.fst)
                  (tLet (OpCode.add i64) (Arg.var hp, Arg.imm 792#64, ()) fun p_a2 =>
                  Expr.load i64 (Arg.var p_a2.fst) fun ld2 =>
                  tLet (OpCode.sub i64) (Arg.var ub, Arg.var ld2, ()) fun p_d =>
                  Expr.jump Js_1.fst (Arg.var p_d.fst, ()))
                  (Expr.jump Js_1.fst (Arg.imm 0#64, ()))))
            (Expr.jump Js.fst ()))) m10 := by
  let InvD : List (BitVec 64) → Mem 64 → Prop := fun extd md =>
    VivTopInv F0 hp h0 vs0 ext0 extd h10 vs10 ∧
      (Eq (h10.At hp) ⋆ array64 (hp - 2304#64) extd ⋆ ArrSet h10 vivFullArrs vs10 ⋆ R) md
  refine wp_join_state0 (α := List (BitVec 64)) InvD ?_ ?_
  · intro _ extd md ⟨hinvd, hmd⟩
    rw [Blocks.get_here]
    sym =>
      fsteps_nogrp
      ftactic => exact hJ4 extd md hinvd hmd
  · intro _ hJd
    sym =>
      fsteps_nogrp
      · ftactic =>
          refine wp_join_state1 (t := i64) (α := BitVec 64) id (fun _ md => md = m10) ?_ ?_
          · intro _ du md hmd
            subst md
            rw [Blocks.get_here]
            sym =>
              fsteps_nogrp
              ftactic =>
                refine wp_join_state0 (α := List (BitVec 64)) InvD ?_ ?_
                · intro _ extd md ⟨hinvd, hmd⟩
                  rw [Blocks.get_here]
                  sym =>
                    fsteps_nogrp
                    ftactic => exact hJd extd md ⟨hinvd, hmd⟩
                · intro _ hJa
                  refine wp_join0 (fun md => md = m10) ?_ ?_
                  · intro _ md hmd
                    subst md
                    rw [Blocks.get_here]
                    refine viv_top_bump_call hBump hinv10 hm10 _ ?_
                    intro extd md hinvd hmd
                    sym =>
                      fsteps_nogrp
                      ftactic => exact hJa extd md ⟨hinvd, hmd⟩
                  · intro _ hJb
                    sym =>
                      fsteps_nogrp
                      · ftactic => first | exact rfl | exact hJb m10 rfl
                      · ftactic => first | exact rfl | exact hJb m10 rfl
                      · ftactic =>
                          refine viv_top_reduce_call hReduce hinv10 hm10 _ ?_
                          intro extd md hinvd hmd
                          sym =>
                            fsteps_nogrp
                            ftactic => exact hJa extd md ⟨hinvd, hmd⟩
          · intro _ hJdu
            sym =>
              fsteps_nogrp
              all_goals ftactic => rfl
      · ftactic => exact hJd ext10 m10 ⟨hinv10, hm10⟩

private theorem viv_top_flush_tail_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    {F0 : CNF Nat} {hp r4 : BitVec 64} {h0 h11 : FullHdr}
    {vs0 vs10 : ArrVals} {ext0 ext11 : List (BitVec 64)} {R : Mem 64 → Prop} {m11 : Mem 64}
    (hFlushTrail : Γ.Has "kissat_flush_trail" Spec.PropSearch.flushTrailSpec)
    (hdw0 : h0.oom = 0#64 → DenseWatchLargeOk h0 vs0)
    (hinv11 : VivTopInv F0 hp h0 vs0 ext0 ext11 h11 vs10)
    (hr4 : r4 = 1#64 ∨ r4 = 2#64 ∨ r4 = 20#64) (hu4 : r4 = 20#64 → F0.Unsat)
    (hm11 : (Eq (h11.At hp) ⋆ array64 (hp - 2304#64) ext11 ⋆ ArrSet h11 vivFullArrs vs10 ⋆ R) m11)
    (hQ : ∀ (r : BitVec 64) (ext' : List (BitVec 64)) (h' : FullHdr) (vs' : ArrVals)
      (m' : Mem 64),
      h0.CfgEq h' → M6Geom hp ext' → VivM6Rel ext0 ext' → DenseHdrBounds h' →
      ArrLensOk h' vivFullArrs vs' → (∃ F_cur', CoreWitnessInv F0 F_cur' h' vs') →
      ArenaVarsNodup h'.arena_len.toNat vs'.arena →
      VivLitMarksClear h'.max_vars.toNat vs'.lit_mark →
      VivMrkZero h'.max_vars.toNat vs'.mark → h'.dense_mode = 0#64 →
      h'.cur_level = 0#64 → h'.probing = h0.probing → h'.fuel.toNat ≤ h0.fuel.toNat →
      h'.tmp_len = h0.tmp_len → h'.min_clr_len = h0.min_clr_len →
      h'.extend_len = h0.extend_len → h'.arena_len = h0.arena_len →
      arenaClauseRefs vs'.arena h'.arena_len.toNat =
        arenaClauseRefs vs0.arena h0.arena_len.toNat →
      ((h0.oom = 0#64 → DenseWatchLargeOk h0 vs0) → h'.oom = 0#64 → DenseWatchLargeOk h' vs') →
      (∀ a, a ∉ vivFullArrs → vs' a = vs0 a) →
      (r = 1#64 ∨ r = 2#64 ∨ r = 20#64) → (r = 20#64 → F0.Unsat) →
      vs'.glue_used[23]? = vs0.glue_used[23]? →
      (Eq (h'.At hp) ⋆ array64 (hp - 2304#64) ext' ⋆ ArrSet h' vivFullArrs vs' ⋆ R) m' →
      Q (r, ()) m') :
    wp Γ Q X
      (@Expr.group Val Cont [i64] [[i64]]
        (fun _ => Blocks.cons (fun p => Expr.ret (Arg.var p.fst, ())) Blocks.nil)
        (fun Js =>
          tLet (OpCode.cmp CmpOp.eq i64) (Arg.var r4, Arg.imm 1#64, ()) fun p1 =>
          Expr.jnz (Arg.var p1.fst)
            (tLet (OpCode.add i64) (Arg.var hp, Arg.imm 1024#64, ()) fun p2 =>
             Expr.load i64 (Arg.var p2.fst) fun ld1 =>
             tLet (OpCode.cmp CmpOp.eq i64) (Arg.var ld1, Arg.imm 0#64, ()) fun p3 =>
             Expr.jnz (Arg.var p3.fst)
               (tLet (OpCode.add i64) (Arg.var hp, Arg.imm 760#64, ()) fun p4 =>
                Expr.load i64 (Arg.var p4.fst) fun ld2 =>
                tLet (OpCode.cmp CmpOp.eq i64) (Arg.var ld2, Arg.imm 0#64, ()) fun p5 =>
                Expr.jnz (Arg.var p5.fst)
                  (tLet (OpCode.add i64) (Arg.var hp, Arg.imm 160#64, ()) fun p6 =>
                   Expr.load i64 (Arg.var p6.fst) fun ld3 =>
                   tLet (OpCode.cmp CmpOp.eq i64) (Arg.var ld3, Arg.imm 0#64, ()) fun p7 =>
                   Expr.jnz (Arg.var p7.fst)
                     (tLet (OpCode.add i64) (Arg.var hp, Arg.imm 512#64, ()) fun p8 =>
                      Expr.load i64 (Arg.var p8.fst) fun ld4 =>
                      tLet (OpCode.cmp CmpOp.ugt i64) (Arg.var ld4, Arg.imm 0#64, ()) fun p9 =>
                      Expr.jnz (Arg.var p9.fst)
                        (@Expr.group Val Cont [i64] [[i64]]
                          (fun _ => Blocks.cons (fun p => Expr.jump Js.fst (Arg.var p.fst, ()))
                            Blocks.nil)
                          (fun Js2 =>
                            @Expr.call Val Cont [i64] "kissat_flush_trail" [i64] [i64]
                              (Arg.var hp, ()) fun p10 =>
                            tLet (OpCode.cmp CmpOp.eq i64) (Arg.var p10.fst, Arg.imm 20#64, ())
                              fun p11 =>
                            Expr.jnz (Arg.var p11.fst)
                              (Expr.jump Js2.fst (Arg.imm 20#64, ()))
                              (Expr.jump Js2.fst (Arg.var r4, ()))))
                        (Expr.jump Js.fst (Arg.var r4, ())))
                     (Expr.jump Js.fst (Arg.var r4, ())))
                  (Expr.jump Js.fst (Arg.var r4, ())))
               (Expr.jump Js.fst (Arg.var r4, ())))
            (Expr.jump Js.fst (Arg.var r4, ())))) m11 := by
  let FlushSt := BitVec 64 × List (BitVec 64) × FullHdr × ArrVals
  let InvFlush : FlushSt → Mem 64 → Prop := fun st mf =>
    VivTopInv F0 hp h0 vs0 ext0 st.2.1 st.2.2.1 st.2.2.2 ∧
      (st.1 = 1#64 ∨ st.1 = 2#64 ∨ st.1 = 20#64) ∧ (st.1 = 20#64 → F0.Unsat) ∧
      (Eq (st.2.2.1.At hp) ⋆ array64 (hp - 2304#64) st.2.1 ⋆
        ArrSet st.2.2.1 vivFullArrs st.2.2.2 ⋆ R) mf
  refine wp_join_state (ts := [i64]) (α := FlushSt)
    (fun st => (st.1, ())) InvFlush ?_ (fun _ hJf => by
      sym =>
        fsteps_nogrp
        · ftactic =>
            refine wp_join_state (ts := [i64]) (α := FlushSt)
              (fun st => (st.1, ())) InvFlush
              (fun _ st mf hst => by
                rw [Blocks.get_here]
                exact hJf st mf hst)
              (fun _ hJf2 => by
                refine viv_top_flush_call hFlushTrail hdw0 hinv11 (by assumption) hm11 _ ?_
                intro rft ext12 h12 vs12 m12 hinv12 hu12 hm12
                sym =>
                  fsteps_nogrp
                  · ftactic =>
                      exact hJf2 (20#64, ext12, h12, vs12) m12
                        ⟨hinv12, Or.inr (Or.inr rfl),
                          fun _ => hu12 (by grind (instances := 0)), hm12⟩
                  · ftactic =>
                      exact hJf2 (r4, ext12, h12, vs12) m12
                        ⟨hinv12, hr4, hu4, hm12⟩)
        all_goals ftactic =>
          exact hJf (r4, ext11, h11, vs10) m11 ⟨hinv11, hr4, hu4, hm11⟩)
  intro _ ⟨rf, extf, hf, vsf⟩ mf ⟨hinvf, hrf, huf, hmf⟩
  rw [Blocks.get_here]
  sym =>
    fsteps_nogrp
    ftactic => exact viv_top_ret_done hinvf hrf huf Q hQ hmf

/-- WP soundness proof for `kissat_vivify` against `vivifySpec`. -/
public theorem kissat_vivify_wp (Γ : Env)
    (hBt : Γ.Has "kissat_backtrack" Backtrack.backtrackSpec)
    (hT1 : Γ.Has "kissat_get_tier1_limit" Spec.Tiers.getTier1LimitSpec)
    (hT2 : Γ.Has "kissat_get_tier2_limit" Spec.Tiers.getTier2LimitSpec)
    (hDelay : Γ.Has "kissat_delaying" Spec.Tiers.delayingSpec)
    (hGetWm : Γ.Has "kissat_get_watermark" Spec.Tiers.getWatermarkSpec)
    (hTier : Γ.Has "kissat_vivify_tier" vivifyTierSpec)
    (hBump : Γ.Has "kissat_bump_delay" Spec.Tiers.bumpDelaySpec)
    (hReduce : Γ.Has "kissat_reduce_delay" Spec.Tiers.reduceDelaySpec)
    (hSync : Γ.Has "kissat_sync_tier_limits" Spec.Tiers.syncTierLimitsSpec)
    (hFlushTrail : Γ.Has "kissat_flush_trail" Spec.PropSearch.flushTrailSpec) :
    ∀ a m Q X, vivifySpec a m Q X →
      Func.wp Γ kissat_vivify_body a m Q X := by
  rintro ⟨hp, ⟨⟩⟩ m Q X
    ⟨F0, F_cur, ext, h, vs, R, hm6, hdb, hcb, hlen, hw, hnd, hdw0, hlm, hmrk, hdm, hm, hQ⟩
  unfold Func.wp kissat_vivify_body
  let Inv0 : FullHdr × ArrVals → Mem 64 → Prop := fun (h1, vs1) m1 =>
    VivTopInv F0 hp h vs ext ext h1 vs1 ∧
      (Eq (h1.At hp) ⋆ array64 (hp - 2304#64) ext ⋆ ArrSet h1 vivFullArrs vs1 ⋆ R) m1
  refine wp_join_state0 (α := FullHdr × ArrVals) Inv0 ?_ ?_
  · intro _ (h1, vs1) m1 ⟨hinv1, hm1⟩
    rw [Blocks.get_here]
    refine wp_call_of_spec _ _ (hT1 (hp, true, ()) m1 _ X
      ⟨h1, ext, ArrSet h1 vivFullArrs vs1 ⋆ R, hinv1.m6, by framecalc using hm1,
        fun m1p hm1p => ?_⟩)
    obtain ⟨hm6_1p, hrel_1p⟩ := viv_top_m6Rel_ensure (sw := h1.switched) hinv1.m6 hinv1.m6_rel
    sym =>
      fsteps_nogrp
      ftactic =>
        rename_i m2 hm2
        let h2 := h1.set_tier1 (getTier1Val h1.switched h1.stable ext true)
        obtain ⟨hinv2, hcfg12⟩ := viv_top_set_tier1 hinv1 hm6_1p hrel_1p
        rw [ArrSet.congr_hdr hcfg12] at hm2
        have hm2' : (Eq (h2.At hp) ⋆ array64 (hp - 2304#64) (m6Ensure h1.switched ext) ⋆
            ArrSet h2 vivFullArrs vs1 ⋆ R) m2 := by framecalc using hm2
        refine wp_call_of_spec _ _ (hT2 (hp, true, ()) m2 _ X
          ⟨h2, m6Ensure h1.switched ext, ArrSet h2 vivFullArrs vs1 ⋆ R, hinv2.m6,
            by framecalc using hm2', fun m2p hm2p => ?_⟩)
        obtain ⟨hm6_2p, hrel_2p⟩ := viv_top_m6Rel_ensure (sw := h2.switched) hinv2.m6 hinv2.m6_rel
        sym =>
          fsteps_nogrp
          ftactic =>
            rename_i m3 hm3
            let h3_0 := h2.set_tier2 (getTier2Val h2.switched (m6Ensure h1.switched ext) true)
            obtain ⟨hinv3_0, hcfg23⟩ := viv_top_set_tier2 hinv2 hm6_2p hrel_2p
            rw [ArrSet.congr_hdr hcfg23] at hm3
            have hm3_0 : (Eq (h3_0.At hp) ⋆
                array64 (hp - 2304#64) (m6Ensure h2.switched (m6Ensure h1.switched ext)) ⋆
                ArrSet h3_0 vivFullArrs vs1 ⋆ R) m3 := by framecalc using hm3
            let ext3 := m6Ensure h2.switched (m6Ensure h1.switched ext)
            let InvT2 : FullHdr → Mem 64 → Prop := fun h3 m3' =>
              VivTopInv F0 hp h vs ext ext3 h3 vs1 ∧
                (Eq (h3.At hp) ⋆ array64 (hp - 2304#64) ext3 ⋆
                  ArrSet h3 vivFullArrs vs1 ⋆ R) m3'
            refine wp_join_state0 (α := FullHdr) InvT2 ?_ (fun _ hJt2 =>
              viv_top_clamp_tier2_wp hinv3_0 hm3_0 (fun h3' m3' hinv' hm' =>
                hJt2 h3' m3' ⟨hinv', hm'⟩))
            intro _ h3 m3 ⟨hinv3, hm3'⟩
            clear hm3_0 hinv3_0 hcfg23 hm3 hinv2 hcfg12 hm2' hm2 hm1
            rw [Blocks.get_here]
            let StW := List (BitVec 64)
            let InvW : BitVec 64 × StW → Mem 64 → Prop := fun (_, extw) mw =>
              VivTopInv F0 hp h vs ext extw h3 vs1 ∧
                (Eq (h3.At hp) ⋆ array64 (hp - 2304#64) extw ⋆
                  ArrSet h3 vivFullArrs vs1 ⋆ R) mw
            refine wp_join_state (ts := [i64]) (α := BitVec 64 × StW)
              (fun st => (st.1, ())) InvW ?_ (fun _ hJw0 => by
                refine viv_top_delay_call hDelay hinv3 hm3' _ ?_
                intro bdel ext4 m4 hinv4 hm4
                sym =>
                  fsteps_nogrp
                  · ftactic => exact hJw0 (0#64, ext4) m4 ⟨hinv4, hm4⟩
                  · ftactic => exact hJw0 (3#64, ext4) m4 ⟨hinv4, hm4⟩)
            intro _ ⟨w0, ext4⟩ m4 ⟨hinv4, hm4⟩
            rw [Blocks.get_here]
            refine wp_join_state1 (t := i64) (α := BitVec 64) id (fun _ mw => mw = m4) ?_
              (fun _ _ => by sym => fsteps_nogrp; all_goals ftactic => rfl)
            intro _ w1 mw hmw; subst mw; rw [Blocks.get_here]
            refine wp_join_state1 (t := i64) (α := BitVec 64) id (fun _ mw => mw = m4) ?_
              (fun _ _ => by sym => fsteps_nogrp; all_goals ftactic => rfl)
            intro _ w2 mw hmw; subst mw; rw [Blocks.get_here]
            refine wp_join_state1 (t := i64) (α := BitVec 64) id (fun _ mw => mw = m4) ?_
              (fun _ _ => by sym => fsteps_nogrp; all_goals ftactic => rfl)
            intro _ w3 mw hmw; subst mw; rw [Blocks.get_here]
            sym =>
              fsteps_nogrp
              · ftactic =>
                  exact viv_top_ret_done hinv4 (Or.inl rfl) (fun h => by cases h) Q hQ hm4
              · ftactic =>
                  refine viv_top_getWm_call hGetWm hinv4 hm4 (by decide) _ ?_
                  intro last_p ext5 m5 hinv5 hm5
                  refine wp_join_state1 (t := i64) (α := BitVec 64) id
                    (fun _ md => md = m5) ?_
                    (fun _ _ => by sym => fsteps_nogrp; all_goals ftactic => rfl)
                  intro _ delta md hmd; subst md; rw [Blocks.get_here]
                  refine wp_join_state1 (t := i64) (α := BitVec 64) id
                    (fun _ md => md = m5) ?_
                    (fun _ _ => by sym => fsteps_nogrp; all_goals ftactic => rfl)
                  intro _ eff_ref md hmd; subst md; rw [Blocks.get_here]
                  sym =>
                    fsteps_nogrp
                    ftactic =>
                      refine wp_join_state (ts := [i64, i64]) (α := BitVec 64 × BitVec 64)
                        (fun (a, b) => (a, b, ())) (fun _ mw => mw = m5) ?_
                        (fun _ hJw12 => by
                          sym =>
                            fsteps_nogrp
                            all_goals ftactic => exact hJw12 (_, _) m5 rfl)
                      intro _ ⟨w1', w2'⟩ mw hmw; subst mw; rw [Blocks.get_here]
                      refine viv_top_getWm_call hGetWm hinv5 hm5 (by decide) _ ?_
                      intro lim0 ext6 m6 hinv6 hm6
                      let TierSt := BitVec 64 × BitVec 64 × StW × FullHdr × ArrVals
                      let InvTier : TierSt → Mem 64 → Prop := fun st mt =>
                        VivTopInv F0 hp h vs ext st.2.2.1 st.2.2.2.1 st.2.2.2.2 ∧
                          (st.1 = 1#64 ∨ st.1 = 2#64 ∨ st.1 = 20#64) ∧ (st.1 = 20#64 → F0.Unsat) ∧
                          (Eq (st.2.2.2.1.At hp) ⋆ array64 (hp - 2304#64) st.2.2.1 ⋆
                            ArrSet st.2.2.2.1 vivFullArrs st.2.2.2.2 ⋆ R) mt
                      refine wp_join_state (ts := [i64, i64])
                        (fun st => (st.1, st.2.1, ())) InvTier ?_ (fun _ hJ1 => by
                          sym =>
                            fsteps_nogrp
                            · ftactic =>
                                refine viv_top_tier_budget_wp hTier hdw0 hinv6 hm6 ?_
                                intro r' tlim' ext' h' vs' m' hinv' hr' hu' hm'
                                exact hJ1 (r', tlim', ext', h', vs') m' ⟨hinv', hr', hu', hm'⟩
                            · ftactic =>
                                exact hJ1 (1#64, lim0, ext6, h3, vs1) m6
                                  ⟨hinv6, Or.inl rfl, (fun h => by cases h), hm6⟩)
                      intro _ ⟨r1, lim1, ext7, h7, vs7⟩ m7 ⟨hinv7, hr1, hu1, hm7⟩
                      rw [Blocks.get_here]
                      refine wp_join_state (ts := [i64, i64])
                        (fun st => (st.1, st.2.1, ())) InvTier ?_ (fun _ hJ2 => by
                          sym =>
                            fsteps_nogrp
                            · ftactic =>
                                refine viv_top_tier_budget_wp hTier hdw0 hinv7 hm7 ?_
                                intro r' tlim' ext' h' vs' m' hinv' hr' hu' hm'
                                exact hJ2 (r', tlim', ext', h', vs') m' ⟨hinv', hr', hu', hm'⟩
                            all_goals ftactic =>
                              exact hJ2 (r1, lim1, ext7, h7, vs7) m7 ⟨hinv7, hr1, hu1, hm7⟩)
                      intro _ ⟨r2, lim2, ext8, h8, vs8⟩ m8 ⟨hinv8, hr2, hu2, hm8⟩
                      rw [Blocks.get_here]
                      refine wp_join_state (ts := [i64, i64])
                        (fun st => (st.1, st.2.1, ())) InvTier ?_ (fun _ hJ3 => by
                          sym =>
                            fsteps_nogrp
                            · ftactic =>
                                refine viv_top_tier_budget_wp hTier hdw0 hinv8 hm8 ?_
                                intro r' tlim' ext' h' vs' m' hinv' hr' hu' hm'
                                exact hJ3 (r', tlim', ext', h', vs') m' ⟨hinv', hr', hu', hm'⟩
                            all_goals ftactic =>
                              exact hJ3 (r2, lim2, ext8, h8, vs8) m8 ⟨hinv8, hr2, hu2, hm8⟩)
                      intro _ ⟨r3, lim3, ext9, h9, vs9⟩ m9 ⟨hinv9, hr3, hu3, hm9⟩
                      rw [Blocks.get_here]
                      refine wp_join_state (ts := [i64, i64])
                        (fun st => (st.1, st.2.1, ())) InvTier ?_ (fun _ hJ4 => by
                          sym =>
                            fsteps_nogrp
                            · ftactic =>
                                refine wp_join_state1 (t := i64) (α := BitVec 64) id
                                  (fun _ mt => mt = m9) ?_
                                  (fun _ _ => by sym => fsteps_nogrp; all_goals ftactic => rfl)
                                intro _ tlim4 mt hmt; subst mt; rw [Blocks.get_here]
                                sym =>
                                  fsteps_nogrp
                                  ftactic =>
                                    refine viv_top_tier_call hTier hdw0 hinv9 hm9 _ ?_
                                    intro r4' ext10 h10 vs10 m10 hinv10 hr4' hu4' hm10
                                    sym =>
                                      fsteps_nogrp
                                      ftactic =>
                                        refine viv_top_mode0_delay_wp hBump hReduce
                                          hinv10 hm10 ?_
                                        intro ext' m' hinv' hm'
                                        exact hJ4 (r4', tlim4, ext', h10, vs10) m'
                                          ⟨hinv', hr4', hu4', hm'⟩
                            all_goals ftactic =>
                              exact hJ4 (r3, lim3, ext9, h9, vs9) m9 ⟨hinv9, hr3, hu3, hm9⟩)
                      intro _ ⟨r4, lim4, ext10, h10, vs10⟩ m10 ⟨hinv10, hr4, hu4, hm10⟩
                      rw [Blocks.get_here]
                      refine viv_top_sync_call hSync hinv10 hm10 _ ?_
                      intro ext11 h11 m11 hinv11 hm11
                      exact viv_top_flush_tail_wp hFlushTrail hdw0 hinv11 hr4 hu4 hm11 hQ
  · intro _ hJbt
    sym =>
      fsteps_nogrp
      · ftactic =>
          have hne0 : h.cur_level ≠ 0#64 := by grind (instances := 0)
          refine viv_top_bt0_call hBt hm6 hdb hcb hlen hw hnd hlm hmrk hdm hne0 hm _ ?_
          intro h1 vs1 m1 hinv1 hm1
          sym =>
            fsteps_nogrp
            ftactic => exact hJbt (h1, vs1) m1 ⟨hinv1, hm1⟩
      · ftactic =>
          exact hJbt (h, vs) m
            ⟨⟨rfl, hm6, vivM6Rel_refl ext, hdb, hcb, hlen, ⟨F_cur, hw⟩, hnd, hlm, hmrk,
              hdm, by grind (instances := 0), rfl, Nat.le_refl _, rfl, rfl, rfl, rfl, rfl, id,
              (fun _ _ => rfl), rfl⟩, hm⟩

end LeanQbe.T.Examples.Kissat.Proofs.Vivify
