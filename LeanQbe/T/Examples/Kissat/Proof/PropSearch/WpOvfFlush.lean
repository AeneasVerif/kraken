/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Proof.PropSearch.Spec
public import LeanQbe.T.Examples.Kissat.Proof.PropSearch.BcpPropHelpers
public import LeanQbe.T.Examples.Kissat.Src.PropSearch
public import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Logic.C0Step
import LeanQbe.T.Logic.C0HeadStep
import LeanQbe.T.Logic.ControlComb
meta import LeanQbe.T.Logic.C0Step
meta import LeanQbe.T.Logic.C0HeadStep
import LeanQbe.T.Examples.Kissat.Proof.Spec.Tactics
import LeanQbe.T.Examples.Kissat.Proof.Spec.Tactics1

/-!
# Canonical WP Proofs for `PropSearch`: Overflow & Delayed Watch Flush (`WpOvfFlush`)

Self-contained `CanonicalEnv` `Func.wp` proofs (`0` legacy `Full*` imports, `<= 1,500` LOC,
`<= 450` LOC/decl, `<= 100` cols, `0` `@[expose]` on theorems):
1. `kissat_propagate_watch_overflow_wp` (`fullPropLitOvfHotSpec`).
2. `kissat_flush_delayed_slow_wp` (`fidPropFlushSlowSpec`, factored loop step).
3. `kissat_flush_delayed_watches_wp` (`fidPropFlushDelSpec`, factored loop step).
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Proof.PropSearch

open Std Std.Sat Std.ExtHashMap
open LeanQbe.T LeanQbe.T.C0Step LeanQbe.T.C0HeadStep LeanQbe.T.ProofUtil
open LeanQbe.T.Examples.Kissat
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Src.PropSearch
open LeanQbe.T.Examples.Kissat.Proof.Spec
open LeanQbe.T.Examples.Kissat.Proof.PropSearch.Spec
open scoped LeanQbe.T.Examples.Kissat.Proof.Spec.FullArenaTactics
open scoped LeanQbe.T.Examples.Kissat.Proof.PropSearch.BcpPropTactics
open Kraken.Bedrock2.Test

@[local bv_c0] private theorem p0_bv64_0_toNat : (0 : BitVec 64).toNat = 0 := rfl
@[local bv_c0] private theorem p0_bv64_1_toNat : (1 : BitVec 64).toNat = 1 := rfl
@[local bv_c0] private theorem p0_bv64_2_toNat : (2 : BitVec 64).toNat = 2 := rfl

local macro "p0_hsplit" : tactic =>
  `(tactic| (c0_hsplit; all_goals try simp only [bv_c0, Nat.reduceMod] at hc))

/-! ## 1. `kissat_propagate_watch_overflow_wp` -/

theorem kissat_propagate_watch_overflow_wp (Γ : Env)
    (hPush : Γ.Has "kissat_push_watch" fullWatchPushSpec) :
    ∀ args m Q X, fullPropLitOvfHotSpec args m Q X →
      Func.wp Γ kissat_propagate_watch_overflow_body args m Q X := by
  rintro ⟨h, rw, w0, cref, ⟨⟩⟩ m Q X hsp
  unfold Func.wp kissat_propagate_watch_overflow_body
  c0_hsteps_nogrp
  exact wp_call_of_spec _ _ (hPush _ _ _ _ hsp)

/-! ## 2. `kissat_flush_delayed_slow_wp` (`fidPropFlushSlowSpec`) -/

private theorem p0_slow_init_step {c : FullCfg} {F_cur : List (List Nat)}
    {st0 : FullState} {wvec1 wstk1 wsort1 : List (BitVec 32)} {wlen1 : Nat} {wu1 j0 : BitVec 64}
    {idx0 dlen skip_lit : Nat}
    (hdel_len0 : st0.scratch.delayed.length = 3 * c.delayed_cap)
    (hj0_eq : j0.toNat = 3 * idx0) (h3i0_lt : 3 * idx0 + 2 < st0.scratch.delayed.length)
    (hj0_1 : (j0 + 1#64).toNat = 3 * idx0 + 1) (hj0_2 : (j0 + 2#64).toNat = 3 * idx0 + 2)
    (hidx0_lt : idx0 < dlen) (hdel0 : DelayedWatchesOk st0.core st0.scratch.delayed dlen skip_lit)
    (hlay1 : WatchStackLayout
      { st0.core with wvec := wvec1, wstk := wstk1, wlen := wlen1, wusable := wu1 })
    (hrlit0_lt : (st0.scratch.delayed[j0.toNat]'(by omega)).toNat < 2 * st0.core.cur_vars)
    (hrlit0_ne : (st0.scratch.delayed[j0.toNat]'(by omega)).toNat ≠ skip_lit)
    (how0_f : (st0.scratch.delayed[(j0 + 1#64).toNat]'(by rw [hj0_1]; omega) &&&
      0x80000000#32) = 0#32)
    (hcr0_lt : (st0.scratch.delayed[(j0 + 2#64).toNat]'(by rw [hj0_2]; omega)).toNat <
      0x80000000)
    (hcr0_ref : (st0.scratch.delayed[(j0 + 2#64).toNat]'(by rw [hj0_2]; omega)).toNat ∈
      fullArenaClauseRefsCore st0.core)
    (hpres_o0 :
      let rw0 := st0.scratch.delayed[j0.toNat]'(by omega)
      let st1 : FullState :=
        { st0 with
          core := { st0.core with
            wvec := wvec1, wstk := wstk1, wlen := wlen1, wusable := wu1 }
          scratch := { st0.scratch with wsort := wsort1 } }
      ∀ l < 2 * st0.core.cur_vars, l ≠ rw0.toNat →
        fullWatchSize st1 l = fullWatchSize st0 l ∧
        ∀ k < fullWatchSize st0 l,
          wstk1[fullWatchOff st1 l + k]? = st0.core.wstk[fullWatchOff st0 l + k]?)
    (htrue :
      let rw0 := st0.scratch.delayed[j0.toNat]'(by omega)
      let ow0 := st0.scratch.delayed[(j0 + 1#64).toNat]'(by rw [hj0_1]; omega)
      let cr0 := st0.scratch.delayed[(j0 + 2#64).toNat]'(by rw [hj0_2]; omega)
      let k1 : FullCoreState := { st0.core with
        wvec := wvec1, wstk := wstk1, wlen := wlen1, wusable := wu1 }
      fullWatchSizeCore k1 rw0.toNat = fullWatchSizeCore st0.core rw0.toNat + 2 ∧
      (∀ k < fullWatchSizeCore st0.core rw0.toNat,
        wstk1[fullWatchOffCore k1 rw0.toNat + k]? =
          st0.core.wstk[fullWatchOffCore st0.core rw0.toNat + k]?) ∧
      wstk1[fullWatchOffCore k1 rw0.toNat + fullWatchSizeCore st0.core rw0.toNat]? = some ow0 ∧
      wstk1[fullWatchOffCore k1 rw0.toNat + fullWatchSizeCore st0.core rw0.toNat + 1]? =
        some cr0) :
    let st1 : FullState :=
      { st0 with
        core := { st0.core with
          wvec := wvec1, wstk := wstk1, wlen := wlen1, wusable := wu1 }
        scratch := { st0.scratch with wsort := wsort1 } }
    (WatchesInv F_cur st0.core → WatchesInv F_cur st1.core) ∧
    (skip_lit < 2 * st0.core.cur_vars →
      ∀ off q p end_v, SplitWatchesInv F_cur st0.core skip_lit off q p end_v →
        let off' := fullWatchOffCore st1.core skip_lit
        SplitWatchesInv F_cur st1.core skip_lit off'
          (off' + (q - off)) (off' + (p - off)) (off' + (end_v - off))) ∧
    FlushWlpInv F_cur st0 st1 idx0 (idx0 + 1) dlen skip_lit := by
  let rw0 := st0.scratch.delayed[j0.toNat]'(by omega)
  let ow0 := st0.scratch.delayed[(j0 + 1#64).toNat]'(by rw [hj0_1]; omega)
  let cr0 := st0.scratch.delayed[(j0 + 2#64).toNat]'(by rw [hj0_2]; omega)
  let st1 : FullState :=
    { st0 with
      core := { st0.core with
        wvec := wvec1, wstk := wstk1, wlen := wlen1, wusable := wu1 }
      scratch := { st0.scratch with wsort := wsort1 } }
  have hpush0 : fullWatchSizeCore st1.core rw0.toNat = fullWatchSizeCore st0.core rw0.toNat + 2 ∧
      (∀ idx < fullWatchSizeCore st0.core rw0.toNat,
        st1.core.wstk[fullWatchOffCore st1.core rw0.toNat + idx]? =
          st0.core.wstk[fullWatchOffCore st0.core rw0.toNat + idx]?) ∧
      st1.core.wstk[fullWatchOffCore st1.core rw0.toNat +
        fullWatchSizeCore st0.core rw0.toNat]? = some ow0 ∧
      st1.core.wstk[fullWatchOffCore st1.core rw0.toNat +
        fullWatchSizeCore st0.core rw0.toNat + 1]? = some cr0 :=
    htrue
  have hstep0 := p0_flush_true_preserves (F_cur := F_cur) (k := st0.core) (k' := st1.core)
    (skip_lit := skip_lit) (lit := rw0) (w0 := ow0) (cref := cr0)
    rfl (fun _ h => h) hlay1 hrlit0_lt hrlit0_ne how0_f hcr0_lt hcr0_ref
    (by simpa [st1, fullWatchSize, fullWatchOff] using hpres_o0) hpush0
  have hdg0 := p0_slow_del_get hdel_len0 hj0_eq h3i0_lt hj0_1 hj0_2 rfl rfl rfl hdel0
  exact ⟨hstep0.1, hstep0.2,
    FlushWlpInv.refl.step_true rfl rfl rfl rfl rfl hidx0_lt hdg0.1 hdg0.2.1 hdg0.2.2.1
      hrlit0_lt hrlit0_ne how0_f hcr0_lt hcr0_ref
      (by simpa [st1, fullWatchSize, fullWatchOff] using hpres_o0) hpush0 hdel0⟩

private theorem p0_slow_push_false_ret {Q : Post [.bool]} {c : FullCfg}
    {F_cur : List (List Nat)} {st0 st st_p : FullState}
    {wvec' wstk' wsort' : List (BitVec 32)} {wlen' : Nat} {wu' : BitVec 64}
    {mp : Mem 64} {R : Mem 64 → Prop} {idx0 idx dlen skip_lit : Nat} {rw_v : BitVec 32}
    (hcv_eq : st.core.cur_vars = st0.core.cur_vars)
    (hcore_eq : st.core =
      { st0.core with
        wvec := st.core.wvec, wstk := st.core.wstk,
        wlen := st.core.wlen, wusable := st.core.wusable })
    (hst_p : st_p =
      { st0 with
        core := { st0.core with
          wvec := wvec', wstk := wstk', wlen := wlen', wusable := wu' }
        scratch := { st0.scratch with wsort := wsort' } })
    (hlen_p' : st_p.LengthsOk c) (hlay_p' : WatchStackLayout st_p.core)
    (hwat_pres : WatchesInv F_cur st0.core → WatchesInv F_cur st.core)
    (hsw_pres : skip_lit < 2 * st0.core.cur_vars →
      ∀ off q p end_v, SplitWatchesInv F_cur st0.core skip_lit off q p end_v →
        let off' := fullWatchOffCore st.core skip_lit
        SplitWatchesInv F_cur st.core skip_lit off'
          (off' + (q - off)) (off' + (p - off)) (off' + (end_v - off)))
    (hfl : FlushWlpInv F_cur st0 st idx0 idx dlen skip_lit)
    (hpres_o : ∀ l < 2 * st.core.cur_vars, l ≠ rw_v.toNat →
      let k_n : FullCoreState :=
        { st.core with wvec := wvec', wstk := wstk', wlen := wlen', wusable := wu' }
      fullWatchSizeCore k_n l = fullWatchSizeCore st.core l ∧
      ∀ k < fullWatchSizeCore st.core l,
        wstk'[fullWatchOffCore k_n l + k]? = st.core.wstk[fullWatchOffCore st.core l + k]?)
    (hpres_r : rw_v.toNat < 2 * st.core.cur_vars →
      let k_n : FullCoreState :=
        { st.core with wvec := wvec', wstk := wstk', wlen := wlen', wusable := wu' }
      fullWatchSizeCore k_n rw_v.toNat = fullWatchSizeCore st.core rw_v.toNat ∧
      ∀ k < fullWatchSizeCore st.core rw_v.toNat,
        wstk'[fullWatchOffCore k_n rw_v.toNat + k]? =
          st.core.wstk[fullWatchOffCore st.core rw_v.toNat + k]?)
    (hmp' : (FullMem c st_p ⋆ R) mp)
    (hQ : ∀ (ok : Bool) wvec' wstk' wlen' wu' wsort' m',
      let st' : FullState :=
        { st0 with
          core := { st0.core with
            wvec := wvec', wstk := wstk', wlen := wlen', wusable := wu' }
          scratch := { st0.scratch with wsort := wsort' } }
      st'.LengthsOk c → WatchStackLayout st'.core →
      (WatchesInv F_cur st0.core → WatchesInv F_cur st'.core) →
      (skip_lit < 2 * st0.core.cur_vars →
        ∀ off q p end_v, SplitWatchesInv F_cur st0.core skip_lit off q p end_v →
          let off' := fullWatchOffCore st'.core skip_lit
          SplitWatchesInv F_cur st'.core skip_lit off'
            (off' + (q - off)) (off' + (p - off)) (off' + (end_v - off))) →
      (DelayedWatchesPairsOk st0.core st0.scratch.delayed idx0 dlen skip_lit →
        (∀ l < 2 * st0.core.cur_vars, l ≠ skip_lit →
          WatchSliceOk F_cur st0.core l (fullWatchOffCore st0.core l)
            (fullWatchSizeCore st0.core l)) →
        (∀ l < 2 * st0.core.cur_vars, l ≠ skip_lit →
          WatchLargePairsOk { st0.core with oom := 0#64 } l
            (watchLargePairs st0.core.wstk (fullWatchOffCore st0.core l)
              (fullWatchSizeCore st0.core l))) →
        ∀ l < 2 * st'.core.cur_vars, l ≠ skip_lit →
          WatchLargePairsOk { st'.core with oom := 0#64 } l
            (watchLargePairs st'.core.wstk (fullWatchOffCore st'.core l)
              (fullWatchSizeCore st'.core l))) →
      (skip_lit < 2 * st0.core.cur_vars →
        fullWatchSizeCore st'.core skip_lit = fullWatchSizeCore st0.core skip_lit ∧
        ∀ j < fullWatchSizeCore st0.core skip_lit,
          st'.core.wstk[fullWatchOffCore st'.core skip_lit + j]? =
            st0.core.wstk[fullWatchOffCore st0.core skip_lit + j]?) →
      (FullMem c st' ⋆ R) m' → Q (ok, ()) m') :
    Q (false, ()) mp := by
  subst hst_p
  have hcore_p' :
      ({ st.core with
          wvec := wvec', wstk := wstk', wlen := wlen', wusable := wu' } : FullCoreState) =
      { st0.core with wvec := wvec', wstk := wstk', wlen := wlen', wusable := wu' } := by
    rw [hcore_eq]
  have hpres_o' : ∀ l < 2 * st.core.cur_vars, l ≠ rw_v.toNat →
      fullWatchSizeCore
        { st0.core with wvec := wvec', wstk := wstk', wlen := wlen', wusable := wu' } l =
        fullWatchSizeCore st.core l ∧
      ∀ idx < fullWatchSizeCore st.core l,
        wstk'[fullWatchOffCore
          { st0.core with wvec := wvec', wstk := wstk', wlen := wlen', wusable := wu' } l +
          idx]? = st.core.wstk[fullWatchOffCore st.core l + idx]? :=
    fun l hl hne => by
      simpa only [← hcore_p'] using hpres_o l hl hne
  have hpres_r' : rw_v.toNat < 2 * st.core.cur_vars →
      fullWatchSizeCore
        { st0.core with wvec := wvec', wstk := wstk', wlen := wlen', wusable := wu' }
        rw_v.toNat = fullWatchSizeCore st.core rw_v.toNat ∧
      ∀ idx < fullWatchSizeCore st.core rw_v.toNat,
        wstk'[fullWatchOffCore
          { st0.core with wvec := wvec', wstk := wstk', wlen := wlen', wusable := wu' }
          rw_v.toNat + idx]? =
          st.core.wstk[fullWatchOffCore st.core rw_v.toNat + idx]? := fun h => by
    simpa only [← hcore_p'] using hpres_r h
  have hstep := p0_flush_false_preserves (F_cur := F_cur) (k := st.core)
    (k' := { st0.core with wvec := wvec', wstk := wstk', wlen := wlen', wusable := wu' })
    (skip_lit := skip_lit) (lit := rw_v) (by rw [hcore_eq])
    (fun r hr => by unfold fullArenaClauseRefsCore at hr ⊢; rw [hcore_eq] at hr; exact hr)
    hlay_p' hpres_o' hpres_r'
  let st_f : FullState :=
    { st0 with
      core := { st0.core with
        wvec := wvec', wstk := wstk', wlen := wlen', wusable := wu' }
      scratch := { st0.scratch with wsort := wsort' } }
  have hfw := hfl.finish_false (st' := st_f) hcv_eq (by rw [hcore_eq]) (by rw [hcore_eq])
    (by rw [hcore_eq]) fun l hl =>
      if h : l = rw_v.toNat then by subst h; exact hpres_r' hl else hpres_o' l hl h
  refine hQ false wvec' wstk' wlen' wu' wsort' mp hlen_p' hlay_p'
    (fun hw0 => hstep.1 (hwat_pres hw0)) ?_ hfw.1 hfw.2 hmp'
  intro hsk off q p end_v hsw0
  have hsw1 := hsw_pres hsk off q p end_v hsw0
  have hsw2 := hstep.2 (hcv_eq ▸ hsk)
    (fullWatchOffCore st.core skip_lit)
    (fullWatchOffCore st.core skip_lit + (q - off))
    (fullWatchOffCore st.core skip_lit + (p - off))
    (fullWatchOffCore st.core skip_lit + (end_v - off)) hsw1
  simpa [Nat.add_sub_cancel_left] using hsw2

private theorem p0_full_core_congr {st : FullState}
    {ws1 ws2 wv1 wv2 : List (BitVec 32)} {wl1 wl2 : Nat} {wu1 wu2 : BitVec 64}
    (hws : ws1 = ws2) (hwv : wv1 = wv2) (hwl : wl1 = wl2) (hwu : wu1 = wu2) :
    ({ st with
        core := { st.core with wstk := ws1, wvec := wv1, wlen := wl1, wusable := wu1 } } :
      FullState) =
    { st with
      core := { st.core with wstk := ws2, wvec := wv2, wlen := wl2, wusable := wu2 } } := by
  subst hws hwv hwl hwu; rfl

private theorem p0_sz_add2_bv {rsz_w : BitVec 32} {sz0 : Nat}
    (h : (rsz_w.setWidth 64).toNat = sz0) (hlt : sz0 + 2 < 2 ^ 64) :
    (rsz_w.setWidth 64 + 2).setWidth 32 = BitVec.ofNat 32 (sz0 + 2) := by
  apply BitVec.eq_of_toNat_eq
  rw [show (2 : BitVec 64) = 2#64 from rfl, BitVec.toNat_setWidth, BitVec.toNat_add,
    h, BitVec.toNat_ofNat]
  change ((sz0 + 2) % 2 ^ 64) % 2 ^ 32 = (sz0 + 2) % 2 ^ 32
  rw [Nat.mod_eq_of_lt hlt]

theorem kissat_flush_delayed_slow_wp (Γ : Env)
    (hPush : Γ.Has "kissat_push_watch" fullWatchPushSpec) :
    ∀ a m Q X, fidPropFlushSlowSpec a m Q X → Func.wp Γ kissat_flush_delayed_slow_body a m Q X := by
  rintro ⟨h, j0, di, ⟨⟩⟩ m0 Q X
    ⟨c, F_cur, st0, R, idx0, dlen, skip_lit, rfl, hlen0, hlay0, hj0_eq, hdi_eq, hidx0_lt,
     hdlen_le, hdel0, hm0, hQ⟩
  have hdelc : c.delayed_cap < dimacsBound := c.hdel
  have hwc : c.wcap < 2 * dimacsBound := c.hwcap
  have hmaxv : c.max_vars < 2 * dimacsBound := c.hmaxv
  unfold dimacsBound at hdelc hwc hmaxv
  have hdel_len0 := hlen0.scratch_ok.delayed_len_arr
  obtain ⟨h3i0_lt, hj0_1, hj0_2, hj0_3, hrlit0_lt, hrlit0_ne, how0_f, hcr0_lt, hcr0_ref,
    how0_ne, hcr0_ne, _, _⟩ :=
    p0_slow_delayed_entry hdelc hdel_len0 hj0_eq hidx0_lt hdlen_le rfl rfl rfl hdel0
  let rw0 := st0.scratch.delayed[j0.toNat]'(by omega)
  let ow0 := st0.scratch.delayed[(j0 + 1#64).toNat]'(by rw [hj0_1]; omega)
  let cr0 := st0.scratch.delayed[(j0 + 2#64).toNat]'(by rw [hj0_2]; omega)
  unfold Func.wp kissat_flush_delayed_slow_body
  c0_hsteps_nogrp
  refine LeanQbe.T.wp_call_of_spec _ _ (hPush _ _ _ _ ?_)
  refine ⟨c, st0, R, rfl, hlen0, hlay0, fun h => absurd h (by decide),
    fun _ => ⟨how0_ne, hcr0_ne⟩, hm0,
    fun pok0 wvec1 wstk1 wlen1 wu1 wsort1 mp0 hlen1 hlay1 hpres_o0 hpok0_t hpok0_f hmp0 => ?_⟩
  let st1 : FullState :=
    { st0 with
      core := { st0.core with wvec := wvec1, wstk := wstk1, wlen := wlen1, wusable := wu1 }
      scratch := { st0.scratch with wsort := wsort1 } }
  c0_hsteps_nogrp
  · have hpok0_eq : pok0 = true := by assumption
    have ⟨_, _, hsz1, hpre1, hw0_1, hw1_1⟩ := hpok0_t hpok0_eq
    have hstep0 := p0_slow_init_step (c := c) (F_cur := F_cur) hdel_len0 hj0_eq h3i0_lt hj0_1 hj0_2
      hidx0_lt hdel0 hlay1 hrlit0_lt hrlit0_ne how0_f hcr0_lt hcr0_ref hpres_o0
      ⟨hsz1, hpre1,
        hw0_1.trans (congrArg some (p0_getElem_idx (by rw [BitVec.toNat_add]; rfl) _ _)),
        (hw1_1 rfl).trans (congrArg some (p0_getElem_idx (by rw [BitVec.toNat_add]; rfl) _ _))⟩
    clear hpok0_t hpok0_f hpres_o0 hm0
    c0_hsteps_nogrp
    refine wp_loop_inv (ts := [i64, i64])
      (fun (j_v, wstk_v, ()) mj => ∃ (st : FullState) (idx : Nat),
        j_v.toNat = 3 * idx ∧ idx ≤ dlen ∧ wstk_v = c.pWstk ∧
        st.core = { st0.core with
          wvec := st.core.wvec, wstk := st.core.wstk,
          wlen := st.core.wlen, wusable := st.core.wusable } ∧
        st.scratch = { st0.scratch with wsort := st.scratch.wsort } ∧
        st.LengthsOk c ∧ WatchStackLayout st.core ∧
        (WatchesInv F_cur st0.core → WatchesInv F_cur st.core) ∧
        (skip_lit < 2 * st0.core.cur_vars →
          ∀ off q p end_v, SplitWatchesInv F_cur st0.core skip_lit off q p end_v →
            let off' := fullWatchOffCore st.core skip_lit
            SplitWatchesInv F_cur st.core skip_lit off'
              (off' + (q - off)) (off' + (p - off)) (off' + (end_v - off))) ∧
        FlushWlpInv F_cur st0 st idx0 idx dlen skip_lit ∧
        (FullMem c st ⋆ R) mj)
      (fun (j_v, _, ()) _ => 3 * dlen - j_v.toNat) ?_ ?_
    · intro Jl hJl
      refine hJl (j0 + 3#64, c.pWstk, ()) mp0
        ⟨st1, idx0 + 1, hj0_3, hidx0_lt, rfl, rfl, rfl, hlen1, hlay1, hstep0.1,
         fun hsk off q p end_v hsw0 => hstep0.2.1 hsk off q p end_v hsw0, hstep0.2.2, hmp0⟩
    · rintro Jl ⟨j_v, wstk_v, ⟨⟩⟩ mj ⟨st, idx, hj_eq, hidx_le, hwv_p, hcore_eq, hsc_eq,
        hlen, hlay, hwat_pres, hsw_pres, hfl, hmj⟩ hJl
      subst hwv_p
      clear hstep0 hmp0 hlay1 hlen1 hlay0 hlen0 st1
      have hdel_len := hlen.scratch_ok.delayed_len_arr
      have hcv_le := hlen.core_ok.cur_vars_le
      have hwv_len := hlen.core_ok.wvec_len
      have hws_len := hlen.core_ok.wstk_len_arr
      have hwlen_le := hlen.core_ok.wlen_le
      have hcv_eq : st.core.cur_vars = st0.core.cur_vars := by rw [hcore_eq]
      have har_eq : st.core.arena = st0.core.arena := by rw [hcore_eq]
      have hal_eq : st.core.arena_len = st0.core.arena_len := by rw [hcore_eq]
      have href_eq : fullArenaClauseRefsCore st.core = fullArenaClauseRefsCore st0.core := by
        unfold fullArenaClauseRefsCore; rw [har_eq, hal_eq]
      have hdel_eq : st.scratch.delayed = st0.scratch.delayed := by rw [hsc_eq]
      dsimp only [Blocks.get_here, Blocks.get_there]
      c0_hsteps_nogrp
      · have hlt_j : j_v.toNat < di.toNat := hc
        have hidx_lt : idx < dlen := by omega
        obtain ⟨h3i_lt, hj1_nat, hj2_nat, hj3_nat, hrw_lt0, hrw_ne, how_f, hcr_lt_st,
          hcr_ref_st, how_ne, hcr_ne, hrw64_0, hrw64p1_0⟩ :=
          p0_slow_delayed_entry hdelc hdel_len hj_eq hidx_lt hdlen_le hdel_eq hcv_eq href_eq hdel0
        let rw_v := st.scratch.delayed[j_v.toNat]'(by omega)
        let ow_v := st.scratch.delayed[(j_v + 1#64).toNat]'(by rw [hj1_nat]; omega)
        let cr_v := st.scratch.delayed[(j_v + 2#64).toNat]'(by rw [hj2_nat]; omega)
        have hdg := p0_slow_del_get hdel_len hj_eq h3i_lt hj1_nat hj2_nat
          hcv_eq hdel_eq href_eq hdel0
        have hrw_lt : rw_v.toNat < 2 * st.core.cur_vars := hrw_lt0
        have hrw64_nat : (rw_v.setWidth 64 <<< (1 : Nat)).toNat = 2 * rw_v.toNat := hrw64_0
        have hrw64p1_nat :
            ((rw_v.setWidth 64 <<< (1 : Nat)) + 1#64).toNat = 2 * rw_v.toNat + 1 := hrw64p1_0
        have hwv_i0 : (rw_v.setWidth 64 <<< (1 : Nat)).toNat < st.core.wvec.length := by
          rw [hwv_len, hrw64_nat]; omega
        have hwv_i1 : ((rw_v.setWidth 64 <<< (1 : Nat)) + 1#64).toNat < st.core.wvec.length := by
          rw [hwv_len, hrw64p1_nat]; omega
        let roff_w := st.core.wvec[(rw_v.setWidth 64 <<< (1 : Nat)).toNat]'hwv_i0
        let rsz_w := st.core.wvec[((rw_v.setWidth 64 <<< (1 : Nat)) + 1#64).toNat]'hwv_i1
        have hroff_eq : (roff_w.setWidth 64).toNat = fullWatchOffCore st.core rw_v.toNat := by
          rw [zext_toNat _ (by decide)]; unfold fullWatchOffCore
          rw [List.getElem?_eq_getElem (by rw [hwv_len]; omega), Option.getD_some]
          exact congrArg BitVec.toNat (by dsimp only [roff_w]; exact p0_getElem_idx hrw64_nat _ _)
        have hrsz_eq : (rsz_w.setWidth 64).toNat = fullWatchSizeCore st.core rw_v.toNat := by
          rw [zext_toNat _ (by decide)]; unfold fullWatchSizeCore
          rw [List.getElem?_eq_getElem (by rw [hwv_len]; omega), Option.getD_some]
          exact congrArg BitVec.toNat
            (by dsimp only [rsz_w]; exact p0_getElem_idx hrw64p1_nat _ _)
        have hbd_rw := hlay.bounds rw_v.toNat hrw_lt
        have hrend_nat : (roff_w.setWidth 64 + rsz_w.setWidth 64).toNat =
            fullWatchOffCore st.core rw_v.toNat + fullWatchSizeCore st.core rw_v.toNat := by
          rw [BitVec.toNat_add, hroff_eq, hrsz_eq, Nat.mod_eq_of_lt (by omega)]
        have hrend1_nat : (roff_w.setWidth 64 + rsz_w.setWidth 64 + 1#64).toNat =
            fullWatchOffCore st.core rw_v.toNat + fullWatchSizeCore st.core rw_v.toNat + 1 := by
          rw [BitVec.toNat_add, hrend_nat]; change (_ + 1) % 2 ^ 64 = _
          exact Nat.mod_eq_of_lt (by omega)
        have hwl_nat : (BitVec.ofNat 64 st.core.wlen).toNat = st.core.wlen :=
          p0_bv64_ofNat (by omega)
        have hmod_wl1 : (st.core.wlen + 1) % 2 ^ 64 = st.core.wlen + 1 :=
          Nat.mod_eq_of_lt (by omega)
        have hmod_wl2 : (st.core.wlen + 2) % 2 ^ 64 = st.core.wlen + 2 :=
          Nat.mod_eq_of_lt (by omega)
        have htr32 :
            (BitVec.ofNat 64 st.core.wlen).setWidth 32 = BitVec.ofNat 32 st.core.wlen := by
          apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_ofNat]
        have hrv_w0 : st.core.wvec[2 * st.scratch.delayed[j_v.toNat].toNat % 2 ^ 64]'(by
            change 2 * rw_v.toNat % 2 ^ 64 < st.core.wvec.length
            rw [hwv_len, Nat.mod_eq_of_lt (by omega : 2 * rw_v.toNat < 2 ^ 64)]; omega) =
            roff_w := by
          dsimp only [roff_w]
          exact p0_getElem_idx
            ((Nat.mod_eq_of_lt (by omega : 2 * rw_v.toNat < 2 ^ 64)).trans hrw64_nat.symm) _ _
        have hrv_w1 : st.core.wvec[(2 * st.scratch.delayed[j_v.toNat].toNat + 1) % 2 ^ 64]'(by
            change (2 * rw_v.toNat + 1) % 2 ^ 64 < st.core.wvec.length
            rw [hwv_len, Nat.mod_eq_of_lt (by omega : 2 * rw_v.toNat + 1 < 2 ^ 64)]; omega) =
            rsz_w := by
          dsimp only [rsz_w]
          exact p0_getElem_idx
            ((Nat.mod_eq_of_lt (by omega : 2 * rw_v.toNat + 1 < 2 ^ 64)).trans hrw64p1_nat.symm)
            _ _
        have hroff_t : roff_w.toNat = fullWatchOffCore st.core rw_v.toNat := by
          rw [← hroff_eq, zext_toNat _ (by decide)]
        have hrsz_t : rsz_w.toNat = fullWatchSizeCore st.core rw_v.toNat := by
          rw [← hrsz_eq, zext_toNat _ (by decide)]
        have hmod_2rw : 2 * st.scratch.delayed[j_v.toNat].toNat % 2 ^ 64 = 2 * rw_v.toNat :=
          Nat.mod_eq_of_lt (by omega)
        have hmod_2rw1 : (2 * st.scratch.delayed[j_v.toNat].toNat + 1) % 2 ^ 64 =
            2 * rw_v.toNat + 1 := Nat.mod_eq_of_lt (by omega)
        have hmod_2rw1_rv : (2 * rw_v.toNat + 1) % 2 ^ 64 = 2 * rw_v.toNat + 1 :=
          Nat.mod_eq_of_lt (by omega)
        have hrv_w0_raw : st.core.wvec[2 * rw_v.toNat]'(by rw [hwv_len]; omega) = roff_w := by
          simpa only [hmod_2rw] using hrv_w0
        have hrv_w1_raw : st.core.wvec[2 * rw_v.toNat + 1]'(by rw [hwv_len]; omega) = rsz_w := by
          simpa only [hmod_2rw1] using hrv_w1
        c0_hsteps_nogrp
        refine wp_join_group (ts := [i64])
          (fun (wstk_n, ()) mn => ∃ (st_n : FullState),
            wstk_n = c.pWstk ∧
            st_n.core = { st0.core with
              wvec := st_n.core.wvec, wstk := st_n.core.wstk,
              wlen := st_n.core.wlen, wusable := st_n.core.wusable } ∧
            st_n.scratch = { st0.scratch with wsort := st_n.scratch.wsort } ∧
            st_n.LengthsOk c ∧ WatchStackLayout st_n.core ∧
            (WatchesInv F_cur st0.core → WatchesInv F_cur st_n.core) ∧
            (skip_lit < 2 * st0.core.cur_vars →
              ∀ off q p end_v, SplitWatchesInv F_cur st0.core skip_lit off q p end_v →
                let off' := fullWatchOffCore st_n.core skip_lit
                SplitWatchesInv F_cur st_n.core skip_lit off'
                  (off' + (q - off)) (off' + (p - off)) (off' + (end_v - off))) ∧
            FlushWlpInv F_cur st0 st_n idx0 (idx + 1) dlen skip_lit ∧
            (FullMem c st_n ⋆ R) mn)
          (fun _ ⟨wstk_n, ⟨⟩⟩ mn ⟨st_n, hwvn, hcn, hscn, hln, hlyn, hwn, hswn, hfln, hmn⟩ => by
            c0_hsteps
            exact hJl (j_v + 3#64, wstk_n, ()) mn (by dsimp only; rw [hj_eq, hj3_nat]; omega)
              ⟨st_n, idx + 1, hj3_nat, by omega, hwvn, hcn, hscn, hln, hlyn, hwn, hswn, hfln, hmn⟩)
          ?_
        intro Jnext hJnext
        refine wp_join_group (ts := []) (fun _ m2 => (FullMem c st ⋆ R) m2)
          (fun _ ⟨⟩ m2 hm2 => by
            dsimp only [Blocks.get_here, Blocks.get_there]
            refine wp_join_group (ts := [i64])
              (fun p mn => wp Γ Q X (.jump Jnext (.var p.1, ())) mn)
              (fun _ p mn h => by try dsimp only [Blocks.get_here, Blocks.get_there]; exact h) ?_
            intro Jnext2 hJnext2
            refine wp_join_group (ts := []) (fun _ m3 => (FullMem c st ⋆ R) m3)
              (fun _ ⟨⟩ m3 hm3 => by
                dsimp only [Blocks.get_here, Blocks.get_there]
                refine wp_join_group (ts := [i64])
                  (fun p mn => wp Γ Q X (.jump Jnext2 (.var p.1, ())) mn)
                  (fun _ p mn h => by
                    try dsimp only [Blocks.get_here, Blocks.get_there]; exact h) ?_
                intro Jnext3 hJnext3
                refine wp_join_group (ts := []) (fun _ mc => (FullMem c st ⋆ R) mc)
                  (fun _ ⟨⟩ mc hmc => by
                    dsimp only [Blocks.get_here, Blocks.get_there]
                    c0_hsteps_nogrp
                    refine LeanQbe.T.wp_call_of_spec _ _ (hPush _ _ _ _ ?_)
                    refine ⟨c, st, R, rfl, hlen, hlay, fun h => absurd h (by decide),
                      fun _ => ⟨how_ne, hcr_ne⟩, hmc,
                      fun pok wvec' wstk' wlen' wu' wsort' mp hlen_p hlay_p hpres_o
                        hpok_t hpok_f hmp => ?_⟩
                    obtain ⟨hcore_p, hsc_p, hlen_p', hlay_p', hmp', htrue_p⟩ :=
                      p0_slow_push_fin hcore_eq hsc_eq hwat_pres hsw_pres hlen_p hlay_p hmp
                    let st_p : FullState :=
                      { st0 with
                        core := { st0.core with wvec := wvec', wstk := wstk',
                                                wlen := wlen', wusable := wu' }
                        scratch := { st0.scratch with wsort := wsort' } }
                    c0_hsteps_nogrp
                    · have hpok_eq : pok = true := by assumption
                      have ⟨_, _, hsz_p, hpre_p, hw0_p, hw1_p⟩ := hpok_t hpok_eq
                      obtain ⟨hw_fin, hsw_fin, hfl_fin⟩ := htrue_p hrw_lt hrw_ne how_f hcr_lt_st
                        hcr_ref_st hpres_o hsz_p hpre_p hw0_p (hw1_p rfl)
                      exact hJnext (c.pWstk, ()) mp
                        ⟨st_p, rfl, hcore_p, hsc_p, hlen_p', hlay_p', hw_fin, hsw_fin,
                         hfl_fin hidx_lt hdg.1 hdg.2.1 hdg.2.2.1 hdg.2.2.2 hfl, hmp'⟩
                    · have hpok_eq : pok = false := by
                        cases pok with
                        | false => rfl
                        | true => exact absurd (hc : _) (by decide)
                      refine p0_slow_push_false_ret (st0 := st0) (st := st) (st_p := st_p)
                        (idx0 := idx0) (idx := idx) (dlen := dlen) (skip_lit := skip_lit)
                        (rw_v := rw_v) hcv_eq hcore_eq rfl hlen_p'
                        hlay_p' hwat_pres hsw_pres hfl
                        (fun l hl hne => hpres_o l hl hne)
                        (fun h => (hpok_f hpok_eq).1 h)
                        hmp' hQ) ?_
                intro Jc3 hJc3
                p0_hsplit
                · have hrsz0 : fullWatchSizeCore st.core rw_v.toNat = 0 := by
                    have h := congrArg BitVec.toNat (hc : _)
                    simp only [bv_c0] at h
                    rw [← hrsz_t]; simpa only [hrv_w1] using h
                  p0_hsplit
                  · have hw_pos : 1 ≤ st.core.wlen := by
                      have h := hc
                      rw [Nat.mod_eq_of_lt (by omega : st.core.wlen < 2 ^ 64)] at h; omega
                    p0_hsplit
                    · have hfit2 : st.core.wlen + 2 ≤ c.wcap := by
                        have h := hc
                        rw [Nat.mod_eq_of_lt (by omega : st.core.wlen + 2 < 2 ^ 64),
                          Nat.mod_eq_of_lt (by omega : c.wcap < 2 ^ 64)] at h; exact h
                      have hwv_set_lt : (rw_v.setWidth 64 <<< (1 : Nat) + 1).toNat <
                          (st.core.wvec.set (rw_v.setWidth 64 <<< (1 : Nat)).toNat
                            ((BitVec.ofNat 64 st.core.wlen).setWidth 32)).length := by
                        rw [List.length_set, hwv_len, show (1 : BitVec 64) = 1#64 from rfl,
                          hrw64p1_nat]; omega
                      c0_hsteps_nogrp
                      obtain ⟨hcn, hscn, hln, hlyn, hwn, hswn, hfln⟩ :=
                        p0_slow_case2a_fin hlay hlen hrw_lt hw_pos hrsz0 hfit2 how_f hcr_lt_st
                          hcr_ref_st hrw_ne hcv_eq hcore_eq hsc_eq hwat_pres hsw_pres
                      let st_2a : FullState :=
                        { st with
                          core := { st.core with
                            wstk := (st.core.wstk.set st.core.wlen ow_v).set
                              (st.core.wlen + 1) cr_v
                            wvec := (st.core.wvec.set (2 * rw_v.toNat)
                              (BitVec.ofNat 32 st.core.wlen)).set (2 * rw_v.toNat + 1) 2#32
                            wlen := st.core.wlen + 2 } }
                      exact hJnext (c.pWstk, ()) m
                        ⟨st_2a, rfl, hcn, hscn, hln, hlyn, hwn, hswn,
                          hfln hidx_lt hdg.1 hdg.2.1 hdg.2.2.1 hdg.2.2.2 hfl,
                          Eq.mp (congrArg (fun x => (FullMem c x ⋆ R) m)
                            (p0_full_core_congr (st := st)
                              (by dsimp only [ow_v, cr_v, FullState.core, FullCoreState.wstk]
                                  simp only [bv_c0, p0_bv64_1_toNat, p0_bv64_2_toNat, hmod_wl1,
                                    hwl_nat])
                              (by dsimp only [FullState.core, FullCoreState.wvec]
                                  simp only [bv_c0, hmod_2rw, hmod_2rw1_rv, htr32]; rfl)
                              (by simp only [bv_c0, hwl_nat, hmod_wl2]) rfl)) hm⟩
                    · exact hJc3 () m3 hm3
                  · exact hJc3 () m3 hm3
                · exact hJc3 () m3 hm3) ?_
            intro Jc2 hJc2
            p0_hsplit
            · have hrsz_pos : 0 < fullWatchSizeCore st.core rw_v.toNat := by
                have h := hc; simp only [hrv_w1, hrsz_t] at h; exact h
              p0_hsplit
              · have hend_wlen : fullWatchOffCore st.core rw_v.toNat +
                    fullWatchSizeCore st.core rw_v.toNat = st.core.wlen := by
                  have h := congrArg BitVec.toNat (hc : _)
                  simp only [bv_c0, hmod_2rw, hmod_2rw1] at h
                  simpa only [hrv_w0_raw, hrv_w1_raw, hroff_t, hrsz_t, hwl_nat,
                    Nat.mod_eq_of_lt (by omega :
                      fullWatchOffCore st.core rw_v.toNat +
                        fullWatchSizeCore st.core rw_v.toNat < 2 ^ 64),
                    Nat.mod_eq_of_lt (by omega : st.core.wlen < 2 ^ 64)] using h
                p0_hsplit
                · have hfit2 : st.core.wlen + 2 ≤ c.wcap := by
                    have h := hc
                    rw [Nat.mod_eq_of_lt (by omega : st.core.wlen + 2 < 2 ^ 64),
                      Nat.mod_eq_of_lt (by omega : c.wcap < 2 ^ 64)] at h; exact h
                  c0_hsteps_nogrp
                  let sz0 := fullWatchSizeCore st.core rw_v.toNat
                  have hsz_bv := p0_sz_add2_bv hrsz_eq (by omega : sz0 + 2 < 2 ^ 64)
                  obtain ⟨hcn, hscn, hln, hlyn, hwn, hswn, hfln⟩ :=
                    p0_slow_case2b_fin rfl hlay hlen hrw_lt hrsz_pos hend_wlen hfit2 how_f
                      hcr_lt_st hcr_ref_st hrw_ne hcv_eq hcore_eq hsc_eq hwat_pres hsw_pres
                  let st_2b : FullState :=
                    { st with
                      core := { st.core with
                        wstk := (st.core.wstk.set st.core.wlen ow_v).set (st.core.wlen + 1) cr_v
                        wvec := st.core.wvec.set (2 * rw_v.toNat + 1) (BitVec.ofNat 32 (sz0 + 2))
                        wlen := st.core.wlen + 2 } }
                  exact hJnext (c.pWstk, ()) m
                    ⟨st_2b, rfl, hcn, hscn, hln, hlyn, hwn, hswn,
                      hfln hidx_lt hdg.1 hdg.2.1 hdg.2.2.1 hdg.2.2.2 hfl,
                      Eq.mp (congrArg (fun x => (FullMem c x ⋆ R) m)
                        (p0_full_core_congr (st := st)
                          (by dsimp only [ow_v, cr_v, FullState.core, FullCoreState.wstk]
                              simp only [bv_c0, p0_bv64_1_toNat, p0_bv64_2_toNat, hmod_wl1,
                                hwl_nat])
                          (by dsimp only [sz0, FullState.core, FullCoreState.wvec]
                              simp only [bv_c0, hmod_2rw1, hrv_w1_raw, hsz_bv])
                          (by simp only [bv_c0, hwl_nat, hmod_wl2]) rfl)) hm⟩
                · exact hJc2 () m2 hm2
              · exact hJc2 () m2 hm2
            · exact hJc2 () m2 hm2) ?_
        intro Jc1 hJc1
        p0_hsplit
        · have hrsz_pos : 0 < fullWatchSizeCore st.core rw_v.toNat := by
            have h := hc; simp only [hrv_w1, hrsz_t] at h; exact h
          p0_hsplit
          · have hend2_le : fullWatchOffCore st.core rw_v.toNat +
                fullWatchSizeCore st.core rw_v.toNat + 2 ≤ st.core.wlen := by
              have h := hc
              simp only [bv_c0, hmod_2rw, hmod_2rw1, hrv_w0_raw, hrv_w1_raw,
                hroff_t, hrsz_t] at h
              rw [Nat.mod_eq_of_lt (by omega :
                  fullWatchOffCore st.core rw_v.toNat + fullWatchSizeCore st.core rw_v.toNat + 2 <
                    2 ^ 64),
                Nat.mod_eq_of_lt (by omega : st.core.wlen < 2 ^ 64)] at h; exact h
            have hws_i0 : (roff_w.setWidth 64 + rsz_w.setWidth 64).toNat < st.core.wstk.length := by
              rw [hws_len, hrend_nat]; omega
            have hws_i1 : (roff_w.setWidth 64 + rsz_w.setWidth 64 + 1).toNat <
                st.core.wstk.length := by
              rw [hws_len, show (1 : BitVec 64) = 1#64 from rfl, hrend1_nat]; omega
            p0_hsplit
            · have hsent0 : st.core.wstk[fullWatchOffCore st.core rw_v.toNat +
                  fullWatchSizeCore st.core rw_v.toNat]? = some 0xFFFFFFFF#32 := by
                rw [List.getElem?_eq_getElem (by rw [hws_len]; omega)]
                refine congrArg some (Eq.trans ?_ hc)
                congr 1; simp only [hmod_2rw, hmod_2rw1, hrv_w0_raw, hrv_w1_raw, hroff_t, hrsz_t]
                rw [Nat.mod_eq_of_lt (by omega)]
              p0_hsplit
              · have hsent1 : st.core.wstk[fullWatchOffCore st.core rw_v.toNat +
                    fullWatchSizeCore st.core rw_v.toNat + 1]? = some 0xFFFFFFFF#32 := by
                  rw [List.getElem?_eq_getElem (by rw [hws_len]; omega)]
                  refine congrArg some (Eq.trans ?_ hc)
                  congr 1; simp only [hmod_2rw, hmod_2rw1, hrv_w0_raw, hrv_w1_raw, hroff_t, hrsz_t]
                  rw [Nat.mod_eq_of_lt (by omega)]
                c0_hsteps_nogrp
                refine wp_join_group (ts := []) (fun _ mf =>
                    wp Γ Q X (.jump Jnext (Arg.var c.pWstk, ())) mf)
                  (fun _ ⟨⟩ mf hmf => by
                    dsimp only [Blocks.get_here, Blocks.get_there] at *; exact hmf) ?_
                intro Jwu hJwu
                let sz0 := fullWatchSizeCore st.core rw_v.toNat
                let wend0 := fullWatchOffCore st.core rw_v.toNat + sz0
                have hsz_bv := p0_sz_add2_bv hrsz_eq (by omega : sz0 + 2 < 2 ^ 64)
                have hfin : ∀ (wu_n : BitVec 64) (mn : Mem 64),
                    (FullMem c
                      { st with
                        core :=
                          { st.core with
                            wstk := (st.core.wstk.set wend0 ow_v).set (wend0 + 1) cr_v
                            wvec := st.core.wvec.set (2 * rw_v.toNat + 1)
                              (BitVec.ofNat 32 (sz0 + 2))
                            wusable := wu_n } } ⋆ R) mn →
                    wp Γ Q X (.jump Jnext (Arg.var c.pWstk, ())) mn := by
                  intro wu_n mn hmn
                  let st_n : FullState :=
                    { st with
                      core :=
                        { st.core with
                          wstk := (st.core.wstk.set wend0 ow_v).set (wend0 + 1) cr_v
                          wvec := st.core.wvec.set (2 * rw_v.toNat + 1)
                            (BitVec.ofNat 32 (sz0 + 2))
                          wusable := wu_n } }
                  obtain ⟨hcn, hscn, hln, hlyn, hwn, hswn, hfln⟩ :=
                    p0_slow_case1_fin rfl rfl hlay hlen hrw_lt hrsz_pos hend2_le hsent0 hsent1
                      how_f hcr_lt_st hcr_ref_st hrw_ne hcv_eq hcore_eq hsc_eq hwat_pres hsw_pres
                  exact hJnext (c.pWstk, ()) mn
                    ⟨st_n, rfl, hcn, hscn, hln, hlyn, hwn, hswn,
                      hfln hidx_lt hdg.1 hdg.2.1 hdg.2.2.1 hdg.2.2.2 hfl, hmn⟩
                have hmod_end0 : (fullWatchOffCore st.core rw_v.toNat +
                    fullWatchSizeCore st.core rw_v.toNat) % 2 ^ 64 = wend0 :=
                  Nat.mod_eq_of_lt (by omega)
                have hmod_end1 : (wend0 + 1) % 2 ^ 64 = wend0 + 1 := Nat.mod_eq_of_lt (by omega)
                c0_hstep; p0_hsplit
                · c0_hstep; c0_hstep; c0_hstep
                  exact hJwu () _ (hfin (st.core.wusable - 2#64) _
                    (Eq.mp (congrArg (fun x => (FullMem c x ⋆ R) m)
                      (p0_full_core_congr (st := st)
                        (by dsimp only [ow_v, cr_v, FullState.core, FullCoreState.wstk]
                            simp only [bv_c0, hmod_2rw, hmod_2rw1_rv, hrv_w0_raw, hrv_w1_raw,
                              hroff_t, hrsz_t, hmod_end0, hmod_end1])
                        (by dsimp only [sz0, FullState.core, FullCoreState.wvec]
                            simp only [bv_c0, hmod_2rw, hmod_2rw1_rv, hrv_w1_raw, hsz_bv])
                        rfl rfl)) hm))
                · exact hJwu () _ (hfin st.core.wusable _
                    (Eq.mp (congrArg (fun x => (FullMem c x ⋆ R) m)
                      (p0_full_core_congr (st := st)
                        (by dsimp only [ow_v, cr_v, FullState.core, FullCoreState.wstk]
                            simp only [bv_c0, hmod_2rw, hmod_2rw1_rv, hrv_w0_raw, hrv_w1_raw,
                              hroff_t, hrsz_t, hmod_end0, hmod_end1])
                        (by dsimp only [sz0, FullState.core, FullCoreState.wvec]
                            simp only [bv_c0, hmod_2rw, hmod_2rw1_rv, hrv_w1_raw, hsz_bv])
                        rfl rfl)) hm))
              · exact hJc1 () mj hmj
            · exact hJc1 () mj hmj
          · exact hJc1 () mj hmj
        · exact hJc1 () mj hmj
      · c0_hsteps_nogrp
        have hst_eq : st =
            { st0 with
              core := { st0.core with
                wvec := st.core.wvec, wstk := st.core.wstk,
                wlen := st.core.wlen, wusable := st.core.wusable }
              scratch := { st0.scratch with wsort := st.scratch.wsort } } := by
          cases st; cases st0; simp only [FullState.mk.injEq] at *; exact ⟨hcore_eq, hsc_eq⟩
        have hfw := hst_eq ▸ hfl.finish
        exact hQ true st.core.wvec st.core.wstk st.core.wlen st.core.wusable st.scratch.wsort _
          (hst_eq ▸ hlen) (hcore_eq ▸ hlay) (fun hw0 => hcore_eq ▸ hwat_pres hw0)
          (fun hsk off q p end_v hsw0 =>
            Eq.mp (congrArg (fun k =>
              let off' := fullWatchOffCore k skip_lit
              SplitWatchesInv F_cur k skip_lit off'
                (off' + (q - off)) (off' + (p - off)) (off' + (end_v - off))) hcore_eq)
              (hsw_pres hsk off q p end_v hsw0))
          hfw.1 hfw.2 (hst_eq ▸ hmj)
  · have hpok0_eq : pok0 = false := by
      cases pok0 with
      | false => rfl
      | true => exact absurd (hc : _) (by decide)
    exact p0_slow_push_false_ret (st0 := st0) (st := st0) (st_p := st1)
      (idx0 := idx0) (idx := idx0) (dlen := dlen) (skip_lit := skip_lit) (rw_v := rw0)
      rfl (by cases st0.core; rfl) rfl hlen1 hlay1
      id (fun hsk off q p end_v hsw0 => by
        dsimp only
        have hq := hsw0.q_ge; have hp := hsw0.q_le_p; have he := hsw0.p_le_end
        rw [hsw0.off_eq, Nat.add_sub_cancel' hq, Nat.add_sub_cancel' (Nat.le_trans hq hp),
          Nat.add_sub_cancel' (Nat.le_trans hq (Nat.le_trans hp he))]
        exact hsw0)
      (FlushWlpInv.refl (F_cur := F_cur) (st0 := st0) (idx0 := idx0) (dlen := dlen)
        (skip_lit := skip_lit))
      hpres_o0 (hpok0_f hpok0_eq).1 hmp0 hQ

/-! ## 4. `kissat_flush_delayed_watches_wp` (`fidPropFlushDelSpec`) -/

theorem kissat_flush_delayed_watches_wp (Γ : Env)
    (hSlow : Γ.Has "kissat_flush_delayed_slow" fidPropFlushSlowSpec) :
    ∀ a m Q X, fidPropFlushDelSpec a m Q X →
      Func.wp Γ kissat_flush_delayed_watches_body a m Q X := by
  rintro ⟨h, di, ⟨⟩⟩ m0 Q X hs
  obtain ⟨c, F_cur, st0, R, dlen, skip_lit, rfl, hlen0, hlay0, hdi_eq, hdlen_le, hdel0, hm0, hQ⟩ :=
    hs
  have hdelc : c.delayed_cap < dimacsBound := c.hdel
  have hwc : c.wcap < 2 * dimacsBound := c.hwcap
  have hmaxv : c.max_vars < 2 * dimacsBound := c.hmaxv
  unfold dimacsBound at hdelc hwc hmaxv
  unfold Func.wp kissat_flush_delayed_watches_body
  c0_hsteps_nogrp
  refine wp_loop_inv (ts := [i64, i64, i64])
    (fun (wlen_v, wu_v, j_v, ()) mj => ∃ (st : FullState) (wl_d : Nat) (wu_d : BitVec 64)
      (idx : Nat),
      wlen_v = BitVec.ofNat 64 st.core.wlen ∧ wu_v = st.core.wusable ∧
      j_v.toNat = 3 * idx ∧ idx ≤ dlen ∧
      st.core = { st0.core with
        wvec := st.core.wvec, wstk := st.core.wstk,
        wlen := st.core.wlen, wusable := st.core.wusable } ∧
      st.scratch = { st0.scratch with wsort := st.scratch.wsort } ∧
      st.LengthsOk c ∧ WatchStackLayout st.core ∧
      (WatchesInv F_cur st0.core → WatchesInv F_cur st.core) ∧
      (skip_lit < 2 * st0.core.cur_vars →
        ∀ off q p end_v, SplitWatchesInv F_cur st0.core skip_lit off q p end_v →
          let off' := fullWatchOffCore st.core skip_lit
          SplitWatchesInv F_cur st.core skip_lit off'
            (off' + (q - off)) (off' + (p - off)) (off' + (end_v - off))) ∧
      FlushWlpInv F_cur st0 st 0 idx dlen skip_lit ∧
      (FullMem c (p0FlushDisk wl_d wu_d st) ⋆ R) mj)
    (fun (_, _, j_v, ()) _ => 3 * dlen - j_v.toNat) ?_ ?_
  · intro Jl hJl
    c0_hsteps
    refine hJl (BitVec.ofNat 64 st0.core.wlen, st0.core.wusable, 0#64, ()) m0
      ⟨st0, st0.core.wlen, st0.core.wusable, 0, rfl, rfl, by decide, Nat.zero_le _,
       by cases st0.core; rfl, by cases st0.scratch; rfl, hlen0, hlay0, fun h => h, ?_,
       FlushWlpInv.refl, by simpa [p0FlushDisk] using hm0⟩
    intro _ off q p end_v hsw
    have hoff := hsw.off_eq
    have hq_ge := hsw.q_ge; have hq_le := hsw.q_le_p; have hp_le := hsw.p_le_end
    have h1 : fullWatchOffCore st0.core skip_lit = off := hoff
    simpa [h1, show off + (q - off) = q by omega, show off + (p - off) = p by omega,
      show off + (end_v - off) = end_v by omega] using hsw
  · rintro Jl ⟨wlen_v, wu_v, j_v, ⟨⟩⟩ mj ⟨st, wl_d, wu_d, idx, hwlen_v, hwu_v, hj_eq, hidx_le,
      hcore_eq, hsc_eq, hlen, hlay, hwat_pres, hsw_pres, hfl, hmj⟩ hJl
    subst hwlen_v hwu_v
    have hdel_len := hlen.scratch_ok.delayed_len_arr
    have hcv_le := hlen.core_ok.cur_vars_le
    have hwv_len := hlen.core_ok.wvec_len
    have hws_len := hlen.core_ok.wstk_len_arr
    have hwlen_le := hlen.core_ok.wlen_le
    have hcv_eq : st.core.cur_vars = st0.core.cur_vars := by rw [hcore_eq]
    have har_eq : st.core.arena = st0.core.arena := by rw [hcore_eq]
    have hal_eq : st.core.arena_len = st0.core.arena_len := by rw [hcore_eq]
    have href_eq : fullArenaClauseRefsCore st.core = fullArenaClauseRefsCore st0.core := by
      unfold fullArenaClauseRefsCore; rw [har_eq, hal_eq]
    have hdel_eq : st.scratch.delayed = st0.scratch.delayed := by rw [hsc_eq]
    have hdisk_del : (p0FlushDisk wl_d wu_d st).scratch.delayed = st.scratch.delayed := rfl
    have hdisk_wv : (p0FlushDisk wl_d wu_d st).core.wvec = st.core.wvec := rfl
    have hdisk_ws : (p0FlushDisk wl_d wu_d st).core.wstk = st.core.wstk := rfl
    have hdisk_del_len : (p0FlushDisk wl_d wu_d st).scratch.delayed.length = 3 * c.delayed_cap :=
      hdel_len
    have hdisk_wv_len : (p0FlushDisk wl_d wu_d st).core.wvec.length = 4 * c.max_vars := hwv_len
    have hdisk_ws_len : (p0FlushDisk wl_d wu_d st).core.wstk.length = c.wcap := hws_len
    dsimp only [Blocks.get]
    c0_hsteps_nogrp
    · have hlt_j : j_v.toNat < di.toNat := hc
      have hidx_lt : idx < dlen := by omega
      obtain ⟨h3i_lt, hj1_nat, hj2_nat, hj3_nat, hrw_lt0, hrw_ne, how_f, hcr_lt_st,
        hcr_ref_st, _, _, hrw64_0, hrw64p1_0⟩ :=
        p0_slow_delayed_entry hdelc hdel_len hj_eq hidx_lt hdlen_le hdel_eq hcv_eq href_eq hdel0
      let rw_v := st.scratch.delayed[j_v.toNat]'(by omega)
      let ow_v := st.scratch.delayed[(j_v + 1#64).toNat]'(by rw [hj1_nat]; omega)
      let cr_v := st.scratch.delayed[(j_v + 2#64).toNat]'(by rw [hj2_nat]; omega)
      have hdg := p0_slow_del_get hdel_len hj_eq h3i_lt hj1_nat hj2_nat
        hcv_eq hdel_eq href_eq hdel0
      have hrw_lt : rw_v.toNat < 2 * st.core.cur_vars := hrw_lt0
      have hrw64_nat : (rw_v.setWidth 64 <<< (1 : Nat)).toNat = 2 * rw_v.toNat := hrw64_0
      have hrw64p1_nat :
          ((rw_v.setWidth 64 <<< (1 : Nat)) + 1#64).toNat = 2 * rw_v.toNat + 1 := hrw64p1_0
      have hwv_i0 : (rw_v.setWidth 64 <<< (1 : Nat)).toNat < st.core.wvec.length := by
        rw [hwv_len, hrw64_nat]; omega
      have hwv_i1 : ((rw_v.setWidth 64 <<< (1 : Nat)) + 1#64).toNat < st.core.wvec.length := by
        rw [hwv_len, hrw64p1_nat]; omega
      let roff_w := st.core.wvec[(rw_v.setWidth 64 <<< (1 : Nat)).toNat]'hwv_i0
      let rsz_w := st.core.wvec[((rw_v.setWidth 64 <<< (1 : Nat)) + 1#64).toNat]'hwv_i1
      have hroff_eq : (roff_w.setWidth 64).toNat = fullWatchOffCore st.core rw_v.toNat := by
        rw [zext_toNat _ (by decide)]; unfold fullWatchOffCore
        rw [List.getElem?_eq_getElem (by rw [hwv_len]; omega), Option.getD_some]
        exact congrArg BitVec.toNat (by dsimp only [roff_w]; exact p0_getElem_idx hrw64_nat _ _)
      have hrsz_eq : (rsz_w.setWidth 64).toNat = fullWatchSizeCore st.core rw_v.toNat := by
        rw [zext_toNat _ (by decide)]; unfold fullWatchSizeCore
        rw [List.getElem?_eq_getElem (by rw [hwv_len]; omega), Option.getD_some]
        exact congrArg BitVec.toNat (by dsimp only [rsz_w]; exact p0_getElem_idx hrw64p1_nat _ _)
      have hbd_rw := hlay.bounds rw_v.toNat hrw_lt
      have hrend_nat : (roff_w.setWidth 64 + rsz_w.setWidth 64).toNat =
          fullWatchOffCore st.core rw_v.toNat + fullWatchSizeCore st.core rw_v.toNat := by
        rw [BitVec.toNat_add, hroff_eq, hrsz_eq, Nat.mod_eq_of_lt (by omega)]
      have hrend1_nat : (roff_w.setWidth 64 + rsz_w.setWidth 64 + 1#64).toNat =
          fullWatchOffCore st.core rw_v.toNat + fullWatchSizeCore st.core rw_v.toNat + 1 := by
        rw [BitVec.toNat_add, hrend_nat]; change (_ + 1) % 2 ^ 64 = _
        exact Nat.mod_eq_of_lt (by omega)
      have hwl_nat : (BitVec.ofNat 64 st.core.wlen).toNat = st.core.wlen :=
        p0_bv64_ofNat (by omega)
      have hwl2_nat : (BitVec.ofNat 64 st.core.wlen + 2#64).toNat = st.core.wlen + 2 := by
        rw [BitVec.toNat_add, hwl_nat]; change (_ + 2) % 2 ^ 64 = _
        exact Nat.mod_eq_of_lt (by omega)
      c0_hsteps_nogrp
      refine wp_join_group (ts := [i64, i64])
        (fun (wlen_n, wu_n, ()) mn => ∃ (st_n : FullState) (wl_dn : Nat) (wu_dn : BitVec 64),
          wlen_n = BitVec.ofNat 64 st_n.core.wlen ∧ wu_n = st_n.core.wusable ∧
          st_n.core = { st0.core with
            wvec := st_n.core.wvec, wstk := st_n.core.wstk,
            wlen := st_n.core.wlen, wusable := st_n.core.wusable } ∧
          st_n.scratch = { st0.scratch with wsort := st_n.scratch.wsort } ∧
          st_n.LengthsOk c ∧ WatchStackLayout st_n.core ∧
          (WatchesInv F_cur st0.core → WatchesInv F_cur st_n.core) ∧
          (skip_lit < 2 * st0.core.cur_vars →
            ∀ off q p end_v, SplitWatchesInv F_cur st0.core skip_lit off q p end_v →
              let off' := fullWatchOffCore st_n.core skip_lit
              SplitWatchesInv F_cur st_n.core skip_lit off'
                (off' + (q - off)) (off' + (p - off)) (off' + (end_v - off))) ∧
          FlushWlpInv F_cur st0 st_n 0 (idx + 1) dlen skip_lit ∧
          (FullMem c (p0FlushDisk wl_dn wu_dn st_n) ⋆ R) mn)
        (fun _ ⟨wlen_n, wu_n, ⟨⟩⟩ mn ⟨st_n, wl_dn, wu_dn, hwl_n, hwu_n, hcn, hscn, hln, hlyn,
            hwn, hswn, hfln, hmn⟩ => by
          c0_hsteps
          exact hJl (wlen_n, wu_n, j_v + 3#64, ()) mn (by dsimp only; rw [hj_eq, hj3_nat]; omega)
            ⟨st_n, wl_dn, wu_dn, idx + 1, hwl_n, hwu_n, hj3_nat, by omega, hcn, hscn, hln, hlyn,
              hwn, hswn, hfln, hmn⟩) ?_
      intro Jnext hJnext
      have hrv_w0 : (p0FlushDisk wl_d wu_d st).core.wvec[
          2 * (p0FlushDisk wl_d wu_d st).scratch.delayed[j_v.toNat].toNat % 2 ^ 64]'(by
            dsimp only [p0FlushDisk]
            change 2 * rw_v.toNat % 2 ^ 64 < st.core.wvec.length
            rw [hwv_len, Nat.mod_eq_of_lt (by omega : 2 * rw_v.toNat < 2 ^ 64)]; omega) =
          roff_w := by
        dsimp only [p0FlushDisk, roff_w]
        exact p0_getElem_idx
          ((Nat.mod_eq_of_lt (by omega : 2 * rw_v.toNat < 2 ^ 64)).trans hrw64_nat.symm) _ _
      have hrv_w1 : (p0FlushDisk wl_d wu_d st).core.wvec[
          (2 * (p0FlushDisk wl_d wu_d st).scratch.delayed[j_v.toNat].toNat + 1) % 2 ^ 64]'(by
            dsimp only [p0FlushDisk]
            change (2 * rw_v.toNat + 1) % 2 ^ 64 < st.core.wvec.length
            rw [hwv_len, Nat.mod_eq_of_lt (by omega : 2 * rw_v.toNat + 1 < 2 ^ 64)]; omega) =
          rsz_w := by
        dsimp only [p0FlushDisk, rsz_w]
        exact p0_getElem_idx
          ((Nat.mod_eq_of_lt (by omega : 2 * rw_v.toNat + 1 < 2 ^ 64)).trans hrw64p1_nat.symm) _ _
      have hrv_w0_s : st.core.wvec[2 * st.scratch.delayed[j_v.toNat].toNat % 2 ^ 64]'(by
            change 2 * rw_v.toNat % 2 ^ 64 < st.core.wvec.length
            rw [hwv_len, Nat.mod_eq_of_lt (by omega : 2 * rw_v.toNat < 2 ^ 64)]; omega) =
          roff_w := by simpa only [p0FlushDisk] using hrv_w0
      have hrv_w1_s : st.core.wvec[(2 * st.scratch.delayed[j_v.toNat].toNat + 1) % 2 ^ 64]'(by
            change (2 * rw_v.toNat + 1) % 2 ^ 64 < st.core.wvec.length
            rw [hwv_len, Nat.mod_eq_of_lt (by omega : 2 * rw_v.toNat + 1 < 2 ^ 64)]; omega) =
          rsz_w := by simpa only [p0FlushDisk] using hrv_w1
      have hroff_t : roff_w.toNat = fullWatchOffCore st.core rw_v.toNat := by
        rw [← hroff_eq, zext_toNat _ (by decide)]
      have hrsz_t : rsz_w.toNat = fullWatchSizeCore st.core rw_v.toNat := by
        rw [← hrsz_eq, zext_toNat _ (by decide)]
      have hmod_2rw : 2 * st.scratch.delayed[j_v.toNat].toNat % 2 ^ 64 = 2 * rw_v.toNat :=
        Nat.mod_eq_of_lt (by omega)
      have hmod_2rw1 : (2 * st.scratch.delayed[j_v.toNat].toNat + 1) % 2 ^ 64 =
          2 * rw_v.toNat + 1 := Nat.mod_eq_of_lt (by omega)
      have hmod_2rw1_rv : (2 * rw_v.toNat + 1) % 2 ^ 64 = 2 * rw_v.toNat + 1 :=
        Nat.mod_eq_of_lt (by omega)
      have hrv_w0_raw : st.core.wvec[2 * rw_v.toNat]'(by rw [hwv_len]; omega) = roff_w := by
        simpa only [hmod_2rw] using hrv_w0_s
      have hrv_w1_raw : st.core.wvec[2 * rw_v.toNat + 1]'(by rw [hwv_len]; omega) = rsz_w := by
        simpa only [hmod_2rw1] using hrv_w1_s
      refine wp_join_group (ts := [])
        (fun _ m2 => (FullMem c (p0FlushDisk wl_d wu_d st) ⋆ R) m2)
        (fun _ ⟨⟩ m2 hm2 => by
          dsimp only [Blocks.get_here, Blocks.get_there]
          refine wp_join_group (ts := [i64])
            (fun p mn => wp Γ Q X (.jump Jnext (.var p.1, .var st.core.wusable, ())) mn)
            (fun _ p mn h => by try dsimp only [Blocks.get_here, Blocks.get_there]; exact h) ?_
          intro Jnext2 hJnext2
          refine wp_join_group (ts := [])
            (fun _ m3 => (FullMem c (p0FlushDisk wl_d wu_d st) ⋆ R) m3)
            (fun _ ⟨⟩ m3 hm3 => by
              dsimp only [Blocks.get_here, Blocks.get_there]
              refine wp_join_group (ts := [])
                (fun _ mc => (FullMem c (p0FlushDisk wl_d wu_d st) ⋆ R) mc)
                (fun _ ⟨⟩ mc hmc => by
                  dsimp only [Blocks.get_here, Blocks.get_there]
                  c0_hsteps_nogrp
                  have hmc_sync : (FullMem c st ⋆ R) m := by
                    simpa only [p0FlushDisk, hwl_nat] using hm
                  refine LeanQbe.T.wp_call_of_spec _ _ (hSlow _ _ _ _ ?_)
                  refine ⟨c, F_cur, st, R, idx, dlen, skip_lit, rfl, hlen, hlay, hj_eq,
                    hdi_eq, hidx_lt, hdlen_le, hdg.2.2.2, hmc_sync,
                    fun ok wvec' wstk' wlen' wu' wsort' mp hlen_p hlay_p hwat_p hsw_p
                      hwlp_p hskip_p hmp => ?_⟩
                  · let st_p : FullState :=
                      { st0 with
                        core := { st0.core with wvec := wvec', wstk := wstk',
                                                wlen := wlen', wusable := wu' }
                        scratch := { st0.scratch with wsort := wsort' } }
                    have hst_p_eq :
                        ({ st with
                            core := { st.core with wvec := wvec', wstk := wstk',
                                                   wlen := wlen', wusable := wu' }
                            scratch := { st.scratch with wsort := wsort' } } : FullState) =
                          st_p := by
                      cases st; dsimp only at hcore_eq hsc_eq; rw [hcore_eq, hsc_eq]
                    have hcore_p :
                        ({ st.core with wvec := wvec', wstk := wstk',
                                        wlen := wlen', wusable := wu' } : FullCoreState) =
                          st_p.core := by dsimp only [st_p]; rw [hcore_eq]
                    rw [hst_p_eq] at hlen_p hmp; rw [hcore_p] at hlay_p hwat_p hsw_p
                    have hcomp := hst_p_eq ▸ hfl.comp_slow hcv_eq hwlp_p hskip_p
                    c0_hsteps_nogrp
                    refine hQ ok wvec' wstk' wlen' wu' wsort' mp hlen_p hlay_p
                      (fun hw0 => hwat_p (hwat_pres hw0)) ?_ hcomp.1 hcomp.2 hmp
                    intro hsk off q p end_v hsw0
                    have hsw1 := hsw_pres hsk off q p end_v hsw0
                    have hsw2 := hsw_p (hcv_eq ▸ hsk)
                      (fullWatchOffCore st.core skip_lit)
                      (fullWatchOffCore st.core skip_lit + (q - off))
                      (fullWatchOffCore st.core skip_lit + (p - off))
                      (fullWatchOffCore st.core skip_lit + (end_v - off)) hsw1
                    simpa [Nat.add_sub_cancel_left] using hsw2) ?_
              intro Jc3 hJc3
              p0_hsplit
              · have hrsz0 : fullWatchSizeCore st.core rw_v.toNat = 0 := by
                  have h := congrArg BitVec.toNat (hc : _)
                  simp only [bv_c0, p0FlushDisk] at h
                  rw [← hrsz_t]; simpa only [hrv_w1_s] using h
                p0_hsplit
                · have hw_pos : 1 ≤ st.core.wlen := by
                    have h := hc
                    rw [Nat.mod_eq_of_lt (by omega : st.core.wlen < 2 ^ 64)] at h; omega
                  p0_hsplit
                  · have hfit2 : st.core.wlen + 2 ≤ c.wcap := by
                      have h := hc
                      rw [Nat.mod_eq_of_lt (by omega : st.core.wlen + 2 < 2 ^ 64),
                        Nat.mod_eq_of_lt (by omega : c.wcap < 2 ^ 64)] at h; exact h
                    have hwv_set_lt : (rw_v.setWidth 64 <<< (1 : Nat) + 1).toNat <
                        ((p0FlushDisk wl_d wu_d st).core.wvec.set
                          (rw_v.setWidth 64 <<< (1 : Nat)).toNat
                          ((BitVec.ofNat 64 st.core.wlen).setWidth 32)).length := by
                      rw [List.length_set, hdisk_wv_len, show (1 : BitVec 64) = 1#64 from rfl,
                        hrw64p1_nat]; omega
                    c0_hsteps_nogrp
                    have hwl_bv : BitVec.ofNat 64 st.core.wlen + 2#64 =
                        BitVec.ofNat 64 (st.core.wlen + 2) := by
                      apply BitVec.eq_of_toNat_eq; rw [hwl2_nat, p0_bv64_ofNat (by omega)]
                    have hmod_wl1 : (st.core.wlen + 1) % 2 ^ 64 = st.core.wlen + 1 :=
                      Nat.mod_eq_of_lt (by omega)
                    have htr32 :
                        (BitVec.ofNat 64 st.core.wlen).setWidth 32 =
                          BitVec.ofNat 32 st.core.wlen := by
                      apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_ofNat]
                    let st_n : FullState := { st with core := { st.core with
                      wstk := (st.core.wstk.set st.core.wlen ow_v).set (st.core.wlen + 1) cr_v
                      wvec := (st.core.wvec.set (2 * rw_v.toNat) (BitVec.ofNat 32 st.core.wlen)).set
                        (2 * rw_v.toNat + 1) 2#32
                      wlen := st.core.wlen + 2 } }
                    obtain ⟨hcn, hscn, hln, hlyn, hwn, hswn, hfln⟩ :=
                      p0_slow_case2a_fin hlay hlen hrw_lt hw_pos hrsz0 hfit2 how_f hcr_lt_st
                        hcr_ref_st hrw_ne hcv_eq hcore_eq hsc_eq hwat_pres hsw_pres
                    exact hJnext (BitVec.ofNat 64 st.core.wlen + 2#64, st.core.wusable, ()) m
                      ⟨st_n, wl_d, wu_d, hwl_bv, rfl, hcn, hscn, hln, hlyn, hwn, hswn,
                        hfln hidx_lt hdg.1 hdg.2.1 hdg.2.2.1 hdg.2.2.2 hfl,
                        Eq.mp (congrArg (fun x => (FullMem c x ⋆ R) m) (by
                          unfold p0FlushDisk; dsimp only [st_n, ow_v, cr_v]; congr 1; congr 1 <;>
                            (try simp only [bv_c0, p0_bv64_1_toNat, p0_bv64_2_toNat, hmod_2rw,
                              hmod_2rw1_rv, hmod_wl1, hwl_nat, htr32]) <;> rfl)) hm⟩
                  · exact hJc3 () m3 hm3
                · exact hJc3 () m3 hm3
              · exact hJc3 () m3 hm3) ?_
          intro Jc2 hJc2
          p0_hsplit
          · have hrsz_pos : 0 < fullWatchSizeCore st.core rw_v.toNat := by
              have h := hc
              simp only [bv_c0, p0FlushDisk, hmod_2rw1, hrv_w1_raw, hrsz_t] at h; exact h
            p0_hsplit
            · have hend_wlen : fullWatchOffCore st.core rw_v.toNat +
                  fullWatchSizeCore st.core rw_v.toNat = st.core.wlen := by
                have h := congrArg BitVec.toNat (hc : _)
                simp only [bv_c0, p0FlushDisk, hmod_2rw, hmod_2rw1] at h
                simpa only [hrv_w0_raw, hrv_w1_raw, hroff_t, hrsz_t, hwl_nat,
                  Nat.mod_eq_of_lt (by omega :
                    fullWatchOffCore st.core rw_v.toNat +
                      fullWatchSizeCore st.core rw_v.toNat < 2 ^ 64),
                  Nat.mod_eq_of_lt (by omega : st.core.wlen < 2 ^ 64)] using h
              p0_hsplit
              · have hfit2 : st.core.wlen + 2 ≤ c.wcap := by
                  have h := hc
                  rw [Nat.mod_eq_of_lt (by omega : st.core.wlen + 2 < 2 ^ 64),
                    Nat.mod_eq_of_lt (by omega : c.wcap < 2 ^ 64)] at h; exact h
                c0_hsteps_nogrp
                let sz0 := fullWatchSizeCore st.core rw_v.toNat
                have hwl_bv :
                    BitVec.ofNat 64 st.core.wlen + 2#64 = BitVec.ofNat 64 (st.core.wlen + 2) := by
                  apply BitVec.eq_of_toNat_eq; rw [hwl2_nat, p0_bv64_ofNat (by omega)]
                have hmod_wl1 : (st.core.wlen + 1) % 2 ^ 64 = st.core.wlen + 1 :=
                  Nat.mod_eq_of_lt (by omega)
                have hsz_bv :
                    (rsz_w.setWidth 64 + 2).setWidth 32 = BitVec.ofNat 32 (sz0 + 2) := by
                  apply BitVec.eq_of_toNat_eq
                  rw [show (2 : BitVec 64) = 2#64 from rfl, BitVec.toNat_setWidth,
                    BitVec.toNat_add, hrsz_eq, BitVec.toNat_ofNat]
                  change ((sz0 + 2) % 2 ^ 64) % 2 ^ 32 = (sz0 + 2) % 2 ^ 32
                  rw [Nat.mod_eq_of_lt (by omega : sz0 + 2 < 2 ^ 64)]
                let st_n : FullState := { st with core := { st.core with
                  wstk := (st.core.wstk.set st.core.wlen ow_v).set (st.core.wlen + 1) cr_v
                  wvec := st.core.wvec.set (2 * rw_v.toNat + 1) (BitVec.ofNat 32 (sz0 + 2))
                  wlen := st.core.wlen + 2 } }
                obtain ⟨hcn, hscn, hln, hlyn, hwn, hswn, hfln⟩ :=
                  p0_slow_case2b_fin rfl hlay hlen hrw_lt hrsz_pos hend_wlen hfit2 how_f
                    hcr_lt_st hcr_ref_st hrw_ne hcv_eq hcore_eq hsc_eq hwat_pres hsw_pres
                exact hJnext (BitVec.ofNat 64 st.core.wlen + 2#64, st.core.wusable, ()) m
                  ⟨st_n, wl_d, wu_d, hwl_bv, rfl, hcn, hscn, hln, hlyn, hwn, hswn,
                    hfln hidx_lt hdg.1 hdg.2.1 hdg.2.2.1 hdg.2.2.2 hfl,
                    Eq.mp (congrArg (fun x => (FullMem c x ⋆ R) m) (by
                      unfold p0FlushDisk; dsimp only [st_n, sz0, ow_v, cr_v]; congr 1; congr 1 <;>
                        (try simp only [bv_c0, p0_bv64_1_toNat, p0_bv64_2_toNat, hmod_2rw,
                          hmod_2rw1_rv, hmod_wl1, hrv_w1_raw, hwl_nat, hsz_bv]) <;> rfl)) hm⟩
              · exact hJc2 () m2 hm2
            · exact hJc2 () m2 hm2
          · exact hJc2 () m2 hm2) ?_
      intro Jc1 hJc1
      p0_hsplit
      · have hrsz_pos : 0 < fullWatchSizeCore st.core rw_v.toNat := by
          have h := hc; simp only [bv_c0, p0FlushDisk, hmod_2rw1, hrv_w1_raw, hrsz_t] at h; exact h
        p0_hsplit
        · have hend2_le : fullWatchOffCore st.core rw_v.toNat +
              fullWatchSizeCore st.core rw_v.toNat + 2 ≤ st.core.wlen := by
            have h := hc
            simp only [bv_c0, p0FlushDisk, hmod_2rw, hmod_2rw1, hrv_w0_raw, hrv_w1_raw,
              hroff_t, hrsz_t] at h
            rw [Nat.mod_eq_of_lt (by omega :
                fullWatchOffCore st.core rw_v.toNat + fullWatchSizeCore st.core rw_v.toNat + 2 <
                  2 ^ 64),
              Nat.mod_eq_of_lt (by omega : st.core.wlen < 2 ^ 64)] at h; exact h
          have hws_i0 : (roff_w.setWidth 64 + rsz_w.setWidth 64).toNat <
              (p0FlushDisk wl_d wu_d st).core.wstk.length := by
            rw [hdisk_ws_len, hrend_nat]; omega
          have hws_i1 : (roff_w.setWidth 64 + rsz_w.setWidth 64 + 1).toNat <
              (p0FlushDisk wl_d wu_d st).core.wstk.length := by
            rw [hdisk_ws_len, show (1 : BitVec 64) = 1#64 from rfl, hrend1_nat]; omega
          p0_hsplit
          · have hsent0 : st.core.wstk[fullWatchOffCore st.core rw_v.toNat +
                fullWatchSizeCore st.core rw_v.toNat]? = some 0xFFFFFFFF#32 := by
              rw [List.getElem?_eq_getElem (by rw [hws_len]; omega)]
              refine congrArg some (Eq.trans ?_ hc)
              congr 1; simp only [bv_c0, p0FlushDisk, hmod_2rw, hmod_2rw1, hrv_w0_raw,
                hrv_w1_raw, hroff_t, hrsz_t]
              rw [Nat.mod_eq_of_lt (by omega)]
            p0_hsplit
            · have hsent1 : st.core.wstk[fullWatchOffCore st.core rw_v.toNat +
                  fullWatchSizeCore st.core rw_v.toNat + 1]? = some 0xFFFFFFFF#32 := by
                rw [List.getElem?_eq_getElem (by rw [hws_len]; omega)]
                refine congrArg some (Eq.trans ?_ hc)
                congr 1; simp only [bv_c0, p0FlushDisk, hmod_2rw, hmod_2rw1, hrv_w0_raw,
                  hrv_w1_raw, hroff_t, hrsz_t]
                rw [Nat.mod_eq_of_lt (by omega)]
              let sz0 := fullWatchSizeCore st.core rw_v.toNat
              let wend0 := fullWatchOffCore st.core rw_v.toNat + sz0
              have hsz_bv :
                  (rsz_w.setWidth 64 + 2).setWidth 32 = BitVec.ofNat 32 (sz0 + 2) := by
                apply BitVec.eq_of_toNat_eq
                rw [show (2 : BitVec 64) = 2#64 from rfl, BitVec.toNat_setWidth,
                  BitVec.toNat_add, hrsz_eq, BitVec.toNat_ofNat]
                change ((sz0 + 2) % 2 ^ 64) % 2 ^ 32 = (sz0 + 2) % 2 ^ 32
                rw [Nat.mod_eq_of_lt (by omega : sz0 + 2 < 2 ^ 64)]
              have hfin : ∀ (wu_n : BitVec 64) (mn : Mem 64),
                  (FullMem c (p0FlushDisk wl_d wu_d
                    { st with core :=
                        { st.core with
                          wstk := (st.core.wstk.set wend0 ow_v).set (wend0 + 1) cr_v
                          wvec := st.core.wvec.set (2 * rw_v.toNat + 1)
                            (BitVec.ofNat 32 (sz0 + 2))
                          wusable := wu_n } }) ⋆ R) mn →
                  wp Γ Q X (Expr.jump Jnext (Arg.var (BitVec.ofNat 64 st.core.wlen),
                    Arg.var wu_n, ())) mn := by
                intro wu_n mn hmn
                let st_n : FullState := { st with core := { st.core with
                  wstk := (st.core.wstk.set wend0 ow_v).set (wend0 + 1) cr_v
                  wvec := st.core.wvec.set (2 * rw_v.toNat + 1) (BitVec.ofNat 32 (sz0 + 2))
                  wusable := wu_n } }
                obtain ⟨hcn, hscn, hln, hlyn, hwn, hswn, hfln⟩ :=
                  p0_slow_case1_fin rfl rfl hlay hlen hrw_lt hrsz_pos hend2_le hsent0 hsent1
                    how_f hcr_lt_st hcr_ref_st hrw_ne hcv_eq hcore_eq hsc_eq hwat_pres hsw_pres
                exact hJnext (BitVec.ofNat 64 st.core.wlen, wu_n, ()) mn
                  ⟨st_n, wl_d, wu_d, rfl, rfl, hcn, hscn, hln, hlyn, hwn, hswn,
                    hfln hidx_lt hdg.1 hdg.2.1 hdg.2.2.1 hdg.2.2.2 hfl, hmn⟩
              c0_hsteps_nogrp
              refine wp_join_group (ts := [i64]) (fun p mf =>
                  wp Γ Q X (.jump Jnext
                    (Arg.var (BitVec.ofNat 64 st.core.wlen), Arg.var p.1, ())) mf)
                (fun _ _ mf h => by
                  dsimp only [Blocks.get_here, Blocks.get_there] at *; exact h) ?_
              intro Jwu hJwu; c0_hsteps_nogrp
              · refine hfin (st.core.wusable - 2#64) m ?_
                refine Eq.mp (congrArg (fun x => (FullMem c x ⋆ R) m) ?_) hm
                unfold p0FlushDisk; dsimp only [wend0, sz0, ow_v, cr_v]; congr 1; congr 1 <;>
                  (try simp only [bv_c0, p0_bv64_1_toNat, p0_bv64_2_toNat, hmod_2rw, hmod_2rw1_rv,
                    hrv_w0_raw, hrv_w1_raw, hroff_t, hrsz_t, hsz_bv,
                    Nat.mod_eq_of_lt (by omega :
                      fullWatchOffCore st.core rw_v.toNat +
                        fullWatchSizeCore st.core rw_v.toNat < 2 ^ 64),
                    Nat.mod_eq_of_lt (by omega :
                      fullWatchOffCore st.core rw_v.toNat +
                        fullWatchSizeCore st.core rw_v.toNat + 1 < 2 ^ 64)]) <;> rfl
              · refine hfin st.core.wusable m ?_
                refine Eq.mp (congrArg (fun x => (FullMem c x ⋆ R) m) ?_) hm
                unfold p0FlushDisk; dsimp only [wend0, sz0, ow_v, cr_v]; congr 1; congr 1 <;>
                  (try simp only [bv_c0, p0_bv64_1_toNat, p0_bv64_2_toNat, hmod_2rw, hmod_2rw1_rv,
                    hrv_w0_raw, hrv_w1_raw, hroff_t, hrsz_t, hsz_bv,
                    Nat.mod_eq_of_lt (by omega :
                      fullWatchOffCore st.core rw_v.toNat +
                        fullWatchSizeCore st.core rw_v.toNat < 2 ^ 64),
                    Nat.mod_eq_of_lt (by omega :
                      fullWatchOffCore st.core rw_v.toNat +
                        fullWatchSizeCore st.core rw_v.toNat + 1 < 2 ^ 64)]) <;> rfl
            · exact hJc1 () mj hmj
          · exact hJc1 () mj hmj
        · exact hJc1 () mj hmj
      · exact hJc1 () mj hmj
    · c0_hsteps_nogrp
      have hst_eq : st =
          { st0 with
            core := { st0.core with
              wvec := st.core.wvec, wstk := st.core.wstk,
              wlen := st.core.wlen, wusable := st.core.wusable }
            scratch := { st0.scratch with wsort := st.scratch.wsort } } := by
        cases st; cases st0; simp only [FullState.mk.injEq] at *; exact ⟨hcore_eq, hsc_eq⟩
      have hwl_d_eq : (BitVec.ofNat 64 st.core.wlen).toNat = st.core.wlen :=
        p0_bv64_ofNat (by omega)
      have hm_sync : (FullMem c st ⋆ R) (by assumption : Mem 64) := by
        simpa only [p0FlushDisk, hwl_d_eq] using (by assumption : _)
      have hfw := hst_eq ▸ hfl.finish
      exact hQ true st.core.wvec st.core.wstk st.core.wlen st.core.wusable st.scratch.wsort _
        (hst_eq ▸ hlen) (hcore_eq ▸ hlay) (fun hw0 => hcore_eq ▸ hwat_pres hw0)
        (fun hsk off q p end_v hsw0 => by
          have h1 := hsw_pres hsk off q p end_v hsw0
          simpa only [← hcore_eq] using h1)
        hfw.1 hfw.2 (hst_eq ▸ hm_sync)

/-! ## 5. Inlined Delayed-Watch Flush (`s13InlinedFlushExpr` / `s13_inlined_flush_wp`) -/

/-- Slow-path call helper inside the inlined delayed-watch flush step. -/
@[expose] def s13FlushSlowExpr {Val : Ty → Type} {Cont : List Ty → Type}
    (Jex : Cont [i64, i64, i64, i64, i64])
    (h_p fwlen_v fwu_v fj_v di_b brk_b : Val i64) : Expr Val Cont [i64] :=
  .let_ (Op.mk (.add i64) (.var h_p, (.imm 56, ()))) fun pls =>
  .store (.var fwlen_v) (.var pls.1)
    (.let_ (Op.mk (.add i64) (.var h_p, (.imm 464, ()))) fun pus =>
     .store (.var fwu_v) (.var pus.1)
       (.group (sig := [[i64]])
         (fun _Jsl => .cons (fun brk_sl =>
           .let_ (Op.mk (.add i64) (.var h_p, (.imm 56, ()))) fun pll =>
           .load i64 (.var pll.1) fun fwlen' =>
           .let_ (Op.mk (.add i64) (.var h_p, (.imm 464, ()))) fun pul =>
           .load i64 (.var pul.1) fun fwu' =>
           .let_ (Op.mk (.add i64) (.var h_p, (.imm 120, ()))) fun psl =>
           .load i64 (.var psl.1) fun wstk' =>
           .jump Jex (.var wstk', (.var brk_sl.1,
             (.var fwlen', (.var fwu', (.var fj_v, ())))))) .nil)
         (fun Jsl =>
           @Expr.call _ _ [i64] "kissat_flush_delayed_slow" [i64, i64, i64] [.bool]
             (.var h_p, (.var fj_v, (.var di_b, ()))) fun ok =>
           .jnz (.var ok.1) (.jump Jsl.1 (.var brk_b, ())) (.jump Jsl.1 (.imm 2, ())))))

/-- One iteration of the inlined delayed-watch flush loop (`fj < di`). -/
@[expose] def s13FlushStepExpr {Val : Ty → Type} {Cont : List Ty → Type}
    (Jex : Cont [i64, i64, i64, i64, i64]) (Jlp : Cont [i64, i64, i64])
    (h_p pWstk pWvec pDel fwcap fwlen_v fwu_v fj_v di_b brk_b : Val i64) :
    Expr Val Cont [i64] :=
  .let_ (Op.mk (.mul i64) (.var fj_v, (.imm 4, ()))) fun o0 =>
  .let_ (Op.mk (.add i64) (.var pDel, (.var o0.1, ()))) fun pd0 =>
  .load i32 (.var pd0.1) fun frw =>
  .let_ (Op.mk (.add i64) (.var fj_v, (.imm 1, ()))) fun j1 =>
  .let_ (Op.mk (.mul i64) (.var j1.1, (.imm 4, ()))) fun o1 =>
  .let_ (Op.mk (.add i64) (.var pDel, (.var o1.1, ()))) fun pd1 =>
  .load i32 (.var pd1.1) fun fow =>
  .let_ (Op.mk (.add i64) (.var fj_v, (.imm 2, ()))) fun j2 =>
  .let_ (Op.mk (.mul i64) (.var j2.1, (.imm 4, ()))) fun o2 =>
  .let_ (Op.mk (.add i64) (.var pDel, (.var o2.1, ()))) fun pd2 =>
  .load i32 (.var pd2.1) fun fcr =>
  .let_ (Op.mk (.zext 32 64) (.var frw, ())) fun frw_z =>
  .let_ (Op.mk (.sext 32 64) (.imm 1, ())) fun sh1 =>
  .let_ (Op.mk (.shl i64) (.var frw_z.1, (.var sh1.1, ()))) fun frw64 =>
  .let_ (Op.mk (.mul i64) (.var frw64.1, (.imm 4, ()))) fun owv0 =>
  .let_ (Op.mk (.add i64) (.var pWvec, (.var owv0.1, ()))) fun pwv0 =>
  .load i32 (.var pwv0.1) fun roff32 =>
  .let_ (Op.mk (.zext 32 64) (.var roff32, ())) fun froff =>
  .let_ (Op.mk (.add i64) (.var frw64.1, (.imm 1, ()))) fun frw64_1 =>
  .let_ (Op.mk (.mul i64) (.var frw64_1.1, (.imm 4, ()))) fun owv1 =>
  .let_ (Op.mk (.add i64) (.var pWvec, (.var owv1.1, ()))) fun pwv1 =>
  .load i32 (.var pwv1.1) fun rsz32 =>
  .let_ (Op.mk (.zext 32 64) (.var rsz32, ())) fun frsz =>
  .group (sig := [[i64, i64, i64, i64]])
    (fun _Jn => .cons (fun nx =>
      .let_ (Op.mk (.add i64) (.var fj_v, (.imm 3, ()))) fun fj3 =>
      .jump Jlp (.var nx.2.2.1, (.var nx.2.2.2.1, (.var fj3.1, ())))) .nil)
    (fun Jn =>
      .group (sig := [[]])
        (fun _Jc1 => .cons (fun _ =>
          .group (sig := [[i64, i64, i64, i64]])
            (fun _Jn2 => .cons (fun nx2 =>
              .jump Jn.1 (.var nx2.1, (.var nx2.2.1,
                (.var nx2.2.2.1, (.var nx2.2.2.2.1, ()))))) .nil)
            (fun Jn2 =>
              .group (sig := [[]])
                (fun _Jc2 => .cons (fun _ =>
                  .group (sig := [[]])
                    (fun _Jc3 => .cons (fun _ =>
                      s13FlushSlowExpr Jex h_p fwlen_v fwu_v fj_v di_b brk_b) .nil)
                    (fun Jc3 =>
                      .let_ (Op.mk (.cmp .eq i64) (.var frsz.1, (.imm 0, ()))) fun c0 =>
                      .jnz (.var c0.1)
                        (.let_ (Op.mk (.cmp .ugt i64) (.var fwlen_v, (.imm 0, ()))) fun cp =>
                         .jnz (.var cp.1)
                           (.let_ (Op.mk (.add i64) (.var fwlen_v, (.imm 2, ()))) fun wl2 =>
                            .let_ (Op.mk (.cmp .ule i64) (.var wl2.1, (.var fwcap, ()))) fun cf =>
                            .jnz (.var cf.1)
                              (.let_ (Op.mk (.mul i64) (.var frw64.1, (.imm 4, ()))) fun o_w0 =>
                               .let_ (Op.mk (.add i64) (.var pWvec, (.var o_w0.1, ())))
                                 fun pw_off =>
                               .let_ (Op.mk (.trunc 64 32) (.var fwlen_v, ())) fun wl32 =>
                               .store (.var wl32.1) (.var pw_off.1)
                                 (.let_ (Op.mk (.add i64) (.var frw64.1, (.imm 1, ()))) fun frw1 =>
                                  .let_ (Op.mk (.mul i64) (.var frw1.1, (.imm 4, ()))) fun o_w =>
                                  .let_ (Op.mk (.add i64) (.var pWvec, (.var o_w.1, ())))
                                    fun pw_sz =>
                                  .store (t := i32) (.imm 2) (.var pw_sz.1)
                                   (.let_ (Op.mk (.mul i64) (.var fwlen_v, (.imm 4, ())))
                                     fun os0 =>
                                    .let_ (Op.mk (.add i64) (.var pWstk, (.var os0.1, ())))
                                      fun ps0 =>
                                    .store (.var fow) (.var ps0.1)
                                      (.let_ (Op.mk (.add i64) (.var fwlen_v, (.imm 1, ())))
                                        fun wl1 =>
                                       .let_ (Op.mk (.mul i64) (.var wl1.1, (.imm 4, ())))
                                         fun os1 =>
                                       .let_ (Op.mk (.add i64) (.var pWstk, (.var os1.1, ())))
                                         fun ps1 =>
                                       .store (.var fcr) (.var ps1.1)
                                         (.let_ (Op.mk (.add i64) (.var fwlen_v, (.imm 2, ())))
                                           fun wl2b =>
                                          .jump Jn2.1 (.var pWstk, (.var brk_b,
                                            (.var wl2b.1, (.var fwu_v, ())))))))))
                              (.jump Jc3.1 ()))
                           (.jump Jc3.1 ()))
                        (.jump Jc3.1 ()))) .nil)
                (fun Jc2 =>
                  .let_ (Op.mk (.cmp .ugt i64) (.var frsz.1, (.imm 0, ()))) fun cp =>
                  .jnz (.var cp.1)
                    (.let_ (Op.mk (.add i64) (.var froff.1, (.var frsz.1, ()))) fun end0 =>
                     .let_ (Op.mk (.cmp .eq i64) (.var end0.1, (.var fwlen_v, ()))) fun ce =>
                     .jnz (.var ce.1)
                       (.let_ (Op.mk (.add i64) (.var fwlen_v, (.imm 2, ()))) fun wl2 =>
                        .let_ (Op.mk (.cmp .ule i64) (.var wl2.1, (.var fwcap, ()))) fun cf =>
                        .jnz (.var cf.1)
                          (.let_ (Op.mk (.mul i64) (.var fwlen_v, (.imm 4, ()))) fun os0 =>
                           .let_ (Op.mk (.add i64) (.var pWstk, (.var os0.1, ()))) fun ps0 =>
                           .store (.var fow) (.var ps0.1)
                             (.let_ (Op.mk (.add i64) (.var fwlen_v, (.imm 1, ()))) fun wl1 =>
                              .let_ (Op.mk (.mul i64) (.var wl1.1, (.imm 4, ()))) fun os1 =>
                              .let_ (Op.mk (.add i64) (.var pWstk, (.var os1.1, ()))) fun ps1 =>
                              .store (.var fcr) (.var ps1.1)
                                (.let_ (Op.mk (.add i64) (.var frw64.1, (.imm 1, ()))) fun frw1 =>
                                 .let_ (Op.mk (.mul i64) (.var frw1.1, (.imm 4, ()))) fun owv =>
                                 .let_ (Op.mk (.add i64) (.var pWvec, (.var owv.1, ()))) fun pwv =>
                                 .let_ (Op.mk (.add i64) (.var frsz.1, (.imm 2, ()))) fun sz2 =>
                                 .let_ (Op.mk (.trunc 64 32) (.var sz2.1, ())) fun sz32 =>
                                 .store (.var sz32.1) (.var pwv.1)
                                   (.let_ (Op.mk (.add i64) (.var fwlen_v, (.imm 2, ())))
                                     fun wl2b =>
                                    .jump Jn2.1 (.var pWstk, (.var brk_b,
                                      (.var wl2b.1, (.var fwu_v, ()))))))))
                          (.jump Jc2.1 ()))
                       (.jump Jc2.1 ()))
                    (.jump Jc2.1 ())))) .nil)
        (fun Jc1 =>
          .let_ (Op.mk (.cmp .ugt i64) (.var frsz.1, (.imm 0, ()))) fun cp =>
          .jnz (.var cp.1)
            (.let_ (Op.mk (.add i64) (.var froff.1, (.var frsz.1, ()))) fun end0 =>
             .let_ (Op.mk (.add i64) (.var end0.1, (.imm 2, ()))) fun end2 =>
             .let_ (Op.mk (.cmp .ule i64) (.var end2.1, (.var fwlen_v, ()))) fun c_le =>
             .jnz (.var c_le.1)
               (.let_ (Op.mk (.add i64) (.var froff.1, (.var frsz.1, ()))) fun e0 =>
                .let_ (Op.mk (.mul i64) (.var e0.1, (.imm 4, ()))) fun oe0 =>
                .let_ (Op.mk (.add i64) (.var pWstk, (.var oe0.1, ()))) fun pe0 =>
                .load i32 (.var pe0.1) fun s0 =>
                .let_ (Op.mk (.cmp .eq i32) (.var s0, (.imm 0xFFFFFFFF, ()))) fun cs0 =>
                .jnz (.var cs0.1)
                  (.let_ (Op.mk (.add i64) (.var froff.1, (.var frsz.1, ()))) fun e1a =>
                   .let_ (Op.mk (.add i64) (.var e1a.1, (.imm 1, ()))) fun e1 =>
                   .let_ (Op.mk (.mul i64) (.var e1.1, (.imm 4, ()))) fun oe1 =>
                   .let_ (Op.mk (.add i64) (.var pWstk, (.var oe1.1, ()))) fun pe1 =>
                   .load i32 (.var pe1.1) fun s1 =>
                   .let_ (Op.mk (.cmp .eq i32) (.var s1, (.imm 0xFFFFFFFF, ()))) fun cs1 =>
                   .jnz (.var cs1.1)
                     (.let_ (Op.mk (.add i64) (.var froff.1, (.var frsz.1, ()))) fun w0a =>
                      .let_ (Op.mk (.mul i64) (.var w0a.1, (.imm 4, ()))) fun ow0a =>
                      .let_ (Op.mk (.add i64) (.var pWstk, (.var ow0a.1, ()))) fun pw0a =>
                      .store (.var fow) (.var pw0a.1)
                        (.let_ (Op.mk (.add i64) (.var froff.1, (.var frsz.1, ()))) fun w1a =>
                         .let_ (Op.mk (.add i64) (.var w1a.1, (.imm 1, ()))) fun w1b =>
                         .let_ (Op.mk (.mul i64) (.var w1b.1, (.imm 4, ()))) fun ow1b =>
                         .let_ (Op.mk (.add i64) (.var pWstk, (.var ow1b.1, ()))) fun pw1b =>
                         .store (.var fcr) (.var pw1b.1)
                           (.let_ (Op.mk (.add i64) (.var frw64.1, (.imm 1, ()))) fun frw1 =>
                            .let_ (Op.mk (.mul i64) (.var frw1.1, (.imm 4, ()))) fun owv =>
                            .let_ (Op.mk (.add i64) (.var pWvec, (.var owv.1, ()))) fun pwv =>
                            .let_ (Op.mk (.add i64) (.var frsz.1, (.imm 2, ()))) fun sz2 =>
                            .let_ (Op.mk (.trunc 64 32) (.var sz2.1, ())) fun sz32 =>
                            .store (.var sz32.1) (.var pwv.1)
                              (.group (sig := [[i64]])
                                (fun _Jwu => .cons (fun fwu' =>
                                  .jump Jn.1 (.var pWstk, (.var brk_b,
                                    (.var fwlen_v, (.var fwu'.1, ()))))) .nil)
                                (fun Jwu =>
                                  .let_ (Op.mk (.cmp .uge i64) (.var fwu_v, (.imm 2, ())))
                                    fun cwu =>
                                  .jnz (.var cwu.1)
                                    (.let_ (Op.mk (.sub i64) (.var fwu_v, (.imm 2, ()))) fun wu2 =>
                                     .jump Jwu.1 (.var wu2.1, ()))
                                    (.jump Jwu.1 (.var fwu_v, ())))))))
                     (.jump Jc1.1 ()))
                  (.jump Jc1.1 ()))
               (.jump Jc1.1 ()))
            (.jump Jc1.1 ())))

/-- Inlined delayed-watch flush (`if (di > 0) { ... }`), joining `Jfl (wstk_f, brk_f)`. -/
@[expose] def s13InlinedFlushExpr {Val : Ty → Type} {Cont : List Ty → Type}
    (Jfl : Cont [i64, i64])
    (h_p pWstk pWvec pDel di_b brk_b : Val i64) : Expr Val Cont [i64] :=
  .let_ (Op.mk (.cmp .ugt i64) (.var di_b, (.imm 0, ()))) fun cd =>
  .jnz (.var cd.1)
    (.let_ (Op.mk (.add i64) (.var h_p, (.imm 40, ()))) fun pwcap =>
     .load i64 (.var pwcap.1) fun fwcap =>
     .let_ (Op.mk (.add i64) (.var h_p, (.imm 56, ()))) fun pwlen =>
     .load i64 (.var pwlen.1) fun fwlen0 =>
     .let_ (Op.mk (.add i64) (.var h_p, (.imm 464, ()))) fun pwu =>
     .load i64 (.var pwu.1) fun fwu0 =>
     .group (sig := [[i64, i64, i64, i64, i64]])
       (fun _Jex => .cons (fun ex =>
         .group (sig := [[]])
           (fun _Jwb => .cons (fun _ =>
             .jump Jfl (.var ex.1, (.var ex.2.1, ()))) .nil)
           (fun Jwb =>
             .let_ (Op.mk (.cmp .uge i64) (.var ex.2.2.2.2.1, (.var di_b, ()))) fun ce =>
             .jnz (.var ce.1)
               (.let_ (Op.mk (.add i64) (.var h_p, (.imm 56, ()))) fun pwl_s =>
                .store (.var ex.2.2.1) (.var pwl_s.1)
                  (.let_ (Op.mk (.add i64) (.var h_p, (.imm 464, ()))) fun pwu_s =>
                   .store (.var ex.2.2.2.1) (.var pwu_s.1) (.jump Jwb.1 ())))
               (.jump Jwb.1 ()))) .nil)
       (fun Jex =>
         .group (sig := [[i64, i64, i64]])
           (fun Jlp => .cons (fun lp =>
             .let_ (Op.mk (.cmp .ult i64) (.var lp.2.2.1, (.var di_b, ()))) fun c_lt =>
             .jnz (.var c_lt.1)
               (s13FlushStepExpr Jex.1 Jlp.1 h_p pWstk pWvec pDel fwcap
                  lp.1 lp.2.1 lp.2.2.1 di_b brk_b)
               (.jump Jex.1 (.var pWstk, (.var brk_b,
                 (.var lp.1, (.var lp.2.1, (.var lp.2.2.1, ()))))))) .nil)
           (fun Jlp => .jump Jlp.1 (.var fwlen0, (.var fwu0, (.imm 0, ()))))))
    (.jump Jfl (.var pWstk, (.var brk_b, ())))

private theorem s13_inlined_flush_slow_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    (hSlow : Γ.Has "kissat_flush_delayed_slow" fidPropFlushSlowSpec)
    {c : FullCfg} {F_cur : List (List Nat)} {st0 st : FullState}
    {wl_d : Nat} {wu_d di_b brk_b fwlen_v fwu_v fj_v : BitVec 64}
    {dlen idx skip_lit : Nat}
    {Jex : Cont [i64, i64, i64, i64, i64]}
    {R : Mem 64 → Prop} {mc : Mem 64}
    (hlen : st.LengthsOk c) (hlay : WatchStackLayout st.core)
    (hcore_eq : st.core =
      { st0.core with
        wvec := st.core.wvec, wstk := st.core.wstk,
        wlen := st.core.wlen, wusable := st.core.wusable })
    (hsc_eq : st.scratch = { st0.scratch with wsort := st.scratch.wsort })
    (hwat_pres : WatchesInv F_cur st0.core → WatchesInv F_cur st.core)
    (hcv_eq : st.core.cur_vars = st0.core.cur_vars)
    (href_eq : fullArenaClauseRefsCore st.core = fullArenaClauseRefsCore st0.core)
    (hdel_eq : st.scratch.delayed = st0.scratch.delayed)
    (hdi_eq : di_b.toNat = 3 * dlen) (hdlen_le : dlen ≤ c.delayed_cap)
    (hdel0 : DelayedWatchesOk st0.core st0.scratch.delayed dlen skip_lit)
    (hwlen_v : fwlen_v = BitVec.ofNat 64 st.core.wlen) (hwu_v : fwu_v = st.core.wusable)
    (hwl_nat : (BitVec.ofNat 64 st.core.wlen).toNat = st.core.wlen)
    (hj_eq : fj_v.toNat = 3 * idx) (hidx_lt : idx < dlen) (hlt_j : fj_v.toNat < di_b.toNat)
    (hfl : FlushWlpInv F_cur st0 st 0 idx dlen skip_lit)
    (hmc : (FullMem c (p0FlushDisk wl_d wu_d st) ⋆ R) mc)
    (hJex : ∀ (brk_e fj_e : BitVec 64) (st_e : FullState) (me : Mem 64),
      fj_e.toNat < di_b.toNat →
      st_e.core =
        { st0.core with
          wvec := st_e.core.wvec, wstk := st_e.core.wstk,
          wlen := st_e.core.wlen, wusable := st_e.core.wusable } →
      st_e.scratch = { st0.scratch with wsort := st_e.scratch.wsort } →
      st_e.LengthsOk c → WatchStackLayout st_e.core →
      (WatchesInv F_cur st0.core → WatchesInv F_cur st_e.core) →
      (DelayedWatchesPairsOk st0.core st0.scratch.delayed 0 dlen skip_lit →
        (∀ l < 2 * st0.core.cur_vars, l ≠ skip_lit →
          WatchSliceOk F_cur st0.core l (fullWatchOffCore st0.core l)
            (fullWatchSizeCore st0.core l)) →
        (∀ l < 2 * st0.core.cur_vars, l ≠ skip_lit →
          WatchLargePairsOk { st0.core with oom := 0#64 } l
            (watchLargePairs st0.core.wstk (fullWatchOffCore st0.core l)
              (fullWatchSizeCore st0.core l))) →
        ∀ l < 2 * st_e.core.cur_vars, l ≠ skip_lit →
          WatchLargePairsOk { st_e.core with oom := 0#64 } l
            (watchLargePairs st_e.core.wstk (fullWatchOffCore st_e.core l)
              (fullWatchSizeCore st_e.core l))) →
      (skip_lit < 2 * st0.core.cur_vars →
        fullWatchSizeCore st_e.core skip_lit = fullWatchSizeCore st0.core skip_lit ∧
        ∀ j < fullWatchSizeCore st0.core skip_lit,
          st_e.core.wstk[fullWatchOffCore st_e.core skip_lit + j]? =
            st0.core.wstk[fullWatchOffCore st0.core skip_lit + j]?) →
      (brk_e = 0#64 → brk_b = 0#64) → (brk_e = 1#64 → brk_b = 1#64) →
      (brk_e = brk_b ∨ brk_e = 2#64) → (FullMem c st_e ⋆ R) me →
      wp Γ Q X (Expr.jump Jex (Arg.var c.pWstk, Arg.var brk_e,
        Arg.var (BitVec.ofNat 64 st_e.core.wlen), Arg.var st_e.core.wusable,
        Arg.var fj_e, ())) me) :
    wp Γ Q X (s13FlushSlowExpr Jex c.hdr fwlen_v fwu_v fj_v di_b brk_b) mc := by
  subst hwlen_v hwu_v
  unfold s13FlushSlowExpr
  c0_hsteps_nogrp
  have hmc_sync : (FullMem c st ⋆ R) m := by
    simpa only [p0FlushDisk, hwl_nat] using hm
  refine wp_join_group (ts := [i64])
    (fun (brk_sl, ()) msl => ∃ st_p : FullState,
      st_p.LengthsOk c ∧ WatchStackLayout st_p.core ∧
      (WatchesInv F_cur st0.core → WatchesInv F_cur st_p.core) ∧
      (DelayedWatchesPairsOk st0.core st0.scratch.delayed 0 dlen skip_lit →
        (∀ l < 2 * st0.core.cur_vars, l ≠ skip_lit →
          WatchSliceOk F_cur st0.core l (fullWatchOffCore st0.core l)
            (fullWatchSizeCore st0.core l)) →
        (∀ l < 2 * st0.core.cur_vars, l ≠ skip_lit →
          WatchLargePairsOk { st0.core with oom := 0#64 } l
            (watchLargePairs st0.core.wstk (fullWatchOffCore st0.core l)
              (fullWatchSizeCore st0.core l))) →
        ∀ l < 2 * st_p.core.cur_vars, l ≠ skip_lit →
          WatchLargePairsOk { st_p.core with oom := 0#64 } l
            (watchLargePairs st_p.core.wstk (fullWatchOffCore st_p.core l)
              (fullWatchSizeCore st_p.core l))) ∧
      (skip_lit < 2 * st0.core.cur_vars →
        fullWatchSizeCore st_p.core skip_lit = fullWatchSizeCore st0.core skip_lit ∧
        ∀ j < fullWatchSizeCore st0.core skip_lit,
          st_p.core.wstk[fullWatchOffCore st_p.core skip_lit + j]? =
            st0.core.wstk[fullWatchOffCore st0.core skip_lit + j]?) ∧
      st_p.core =
        { st0.core with
          wvec := st_p.core.wvec, wstk := st_p.core.wstk,
          wlen := st_p.core.wlen, wusable := st_p.core.wusable } ∧
      st_p.scratch = { st0.scratch with wsort := st_p.scratch.wsort } ∧
      (brk_sl = 0#64 → brk_b = 0#64) ∧ (brk_sl = 1#64 → brk_b = 1#64) ∧
      (brk_sl = brk_b ∨ brk_sl = 2#64) ∧ (FullMem c st_p ⋆ R) msl)
    (fun _ ⟨brk_sl, ⟨⟩⟩ msl
        ⟨st_p, hln_p, hly_p, hwt_p, hwlp_p, hsk_p, hco_p, hsc_p, hb0, hb1, hbc, hmsl⟩ => by
      c0_hsteps_nogrp
      exact hJex brk_sl fj_v st_p msl hlt_j hco_p hsc_p hln_p hly_p hwt_p hwlp_p hsk_p
        hb0 hb1 hbc hmsl) ?_
  intro Jsl hJsl
  refine LeanQbe.T.wp_call_of_spec _ _ (hSlow _ _ _ _ ?_)
  refine ⟨c, F_cur, st, R, idx, dlen, skip_lit, rfl, hlen, hlay, hj_eq, hdi_eq, hidx_lt,
    hdlen_le, ?_, hmc_sync,
    fun ok wvec' wstk' wlen' wu' wsort' mp hlen_p hlay_p hwat_p _hsw_p
      hwlp_p hskip_p hmp => ?_⟩
  · unfold DelayedWatchesOk at hdel0 ⊢
    intro k hk; simpa only [hcv_eq, hdel_eq, href_eq] using hdel0 k hk
  · let st_p : FullState :=
      { st0 with
        core := { st0.core with wvec := wvec', wstk := wstk', wlen := wlen', wusable := wu' }
        scratch := { st0.scratch with wsort := wsort' } }
    have hst_p_eq :
        ({ st with
            core := { st.core with wvec := wvec', wstk := wstk', wlen := wlen', wusable := wu' }
            scratch := { st.scratch with wsort := wsort' } } : FullState) = st_p := by
      cases st; dsimp only at hcore_eq hsc_eq; rw [hcore_eq, hsc_eq]
    have hcore_p :
        ({ st.core with wvec := wvec', wstk := wstk', wlen := wlen', wusable := wu' } :
          FullCoreState) = st_p.core := by
      dsimp only [st_p]; rw [hcore_eq]
    rw [hst_p_eq] at hlen_p hmp; rw [hcore_p] at hlay_p hwat_p
    have hcomp := hst_p_eq ▸ hfl.comp_slow hcv_eq hwlp_p hskip_p
    have hco_p : st_p.core =
        { st0.core with
          wvec := wvec', wstk := wstk', wlen := wlen', wusable := wu' } := rfl
    have hsc_p : st_p.scratch = { st0.scratch with wsort := wsort' } := rfl
    c0_hsplit
    · c0_hsteps
      exact hJsl (brk_b, ()) mp ⟨st_p, hlen_p, hlay_p, fun hw0 => hwat_p (hwat_pres hw0),
        hcomp.1, hcomp.2, hco_p, hsc_p, id, id, Or.inl rfl, hmp⟩
    · c0_hsteps
      exact hJsl (2#64, ()) mp ⟨st_p, hlen_p, hlay_p, fun hw0 => hwat_p (hwat_pres hw0),
        hcomp.1, hcomp.2, hco_p, hsc_p, fun h => absurd h (by decide),
        fun h => absurd h (by decide), Or.inr rfl, hmp⟩

private theorem s13_inlined_flush_step_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    (hSlow : Γ.Has "kissat_flush_delayed_slow" fidPropFlushSlowSpec)
    {c : FullCfg} {F_cur : List (List Nat)} {st0 st : FullState}
    {wl_d : Nat} {wu_d di_b brk_b fwlen_v fwu_v fj_v : BitVec 64}
    {dlen idx skip_lit : Nat}
    {Jex : Cont [i64, i64, i64, i64, i64]} {Jlp : Cont [i64, i64, i64]}
    {R : Mem 64 → Prop} {mj : Mem 64}
    (hdelc : c.delayed_cap < dimacsBound) (hwc : c.wcap < 2 * dimacsBound)
    (_hmaxv : c.max_vars < 2 * dimacsBound)
    (hlen : st.LengthsOk c) (hlay : WatchStackLayout st.core)
    (hcore_eq : st.core =
      { st0.core with
        wvec := st.core.wvec, wstk := st.core.wstk,
        wlen := st.core.wlen, wusable := st.core.wusable })
    (hsc_eq : st.scratch = { st0.scratch with wsort := st.scratch.wsort })
    (hwat_pres : WatchesInv F_cur st0.core → WatchesInv F_cur st.core)
    (hsw_pres : skip_lit < 2 * st0.core.cur_vars →
      ∀ off q p end_v, SplitWatchesInv F_cur st0.core skip_lit off q p end_v →
        let off' := fullWatchOffCore st.core skip_lit
        SplitWatchesInv F_cur st.core skip_lit off'
          (off' + (q - off)) (off' + (p - off)) (off' + (end_v - off)))
    (hdi_eq : di_b.toNat = 3 * dlen) (hdlen_le : dlen ≤ c.delayed_cap)
    (hdel0 : DelayedWatchesOk st0.core st0.scratch.delayed dlen skip_lit)
    (hwlen_v : fwlen_v = BitVec.ofNat 64 st.core.wlen) (hwu_v : fwu_v = st.core.wusable)
    (hj_eq : fj_v.toNat = 3 * idx) (_hidx_le : idx ≤ dlen) (hlt_j : fj_v.toNat < di_b.toNat)
    (hfl : FlushWlpInv F_cur st0 st 0 idx dlen skip_lit)
    (hmj : (FullMem c (p0FlushDisk wl_d wu_d st) ⋆ R) mj)
    (hJex : ∀ (brk_e fj_e : BitVec 64) (st_e : FullState) (me : Mem 64),
      fj_e.toNat < di_b.toNat →
      st_e.core =
        { st0.core with
          wvec := st_e.core.wvec, wstk := st_e.core.wstk,
          wlen := st_e.core.wlen, wusable := st_e.core.wusable } →
      st_e.scratch = { st0.scratch with wsort := st_e.scratch.wsort } →
      st_e.LengthsOk c → WatchStackLayout st_e.core →
      (WatchesInv F_cur st0.core → WatchesInv F_cur st_e.core) →
      (DelayedWatchesPairsOk st0.core st0.scratch.delayed 0 dlen skip_lit →
        (∀ l < 2 * st0.core.cur_vars, l ≠ skip_lit →
          WatchSliceOk F_cur st0.core l (fullWatchOffCore st0.core l)
            (fullWatchSizeCore st0.core l)) →
        (∀ l < 2 * st0.core.cur_vars, l ≠ skip_lit →
          WatchLargePairsOk { st0.core with oom := 0#64 } l
            (watchLargePairs st0.core.wstk (fullWatchOffCore st0.core l)
              (fullWatchSizeCore st0.core l))) →
        ∀ l < 2 * st_e.core.cur_vars, l ≠ skip_lit →
          WatchLargePairsOk { st_e.core with oom := 0#64 } l
            (watchLargePairs st_e.core.wstk (fullWatchOffCore st_e.core l)
              (fullWatchSizeCore st_e.core l))) →
      (skip_lit < 2 * st0.core.cur_vars →
        fullWatchSizeCore st_e.core skip_lit = fullWatchSizeCore st0.core skip_lit ∧
        ∀ j < fullWatchSizeCore st0.core skip_lit,
          st_e.core.wstk[fullWatchOffCore st_e.core skip_lit + j]? =
            st0.core.wstk[fullWatchOffCore st0.core skip_lit + j]?) →
      (brk_e = 0#64 → brk_b = 0#64) → (brk_e = 1#64 → brk_b = 1#64) →
      (brk_e = brk_b ∨ brk_e = 2#64) → (FullMem c st_e ⋆ R) me →
      wp Γ Q X (Expr.jump Jex (Arg.var c.pWstk, Arg.var brk_e,
        Arg.var (BitVec.ofNat 64 st_e.core.wlen), Arg.var st_e.core.wusable,
        Arg.var fj_e, ())) me)
    (hJlp : ∀ (wlen_n wu_n : BitVec 64) (st_n : FullState) (wl_dn : Nat) (wu_dn : BitVec 64)
      (mn : Mem 64),
      wlen_n = BitVec.ofNat 64 st_n.core.wlen → wu_n = st_n.core.wusable →
      st_n.core =
        { st0.core with
          wvec := st_n.core.wvec, wstk := st_n.core.wstk,
          wlen := st_n.core.wlen, wusable := st_n.core.wusable } →
      st_n.scratch = { st0.scratch with wsort := st_n.scratch.wsort } →
      st_n.LengthsOk c → WatchStackLayout st_n.core →
      (WatchesInv F_cur st0.core → WatchesInv F_cur st_n.core) →
      (skip_lit < 2 * st0.core.cur_vars →
        ∀ off q p end_v, SplitWatchesInv F_cur st0.core skip_lit off q p end_v →
          let off' := fullWatchOffCore st_n.core skip_lit
          SplitWatchesInv F_cur st_n.core skip_lit off'
            (off' + (q - off)) (off' + (p - off)) (off' + (end_v - off))) →
      FlushWlpInv F_cur st0 st_n 0 (idx + 1) dlen skip_lit →
      idx + 1 ≤ dlen → (fj_v + 3#64).toNat = 3 * (idx + 1) →
      (fj_v + 3#64).toNat < 2 ^ 64 →
      (FullMem c (p0FlushDisk wl_dn wu_dn st_n) ⋆ R) mn →
      wp Γ Q X (Expr.jump Jlp (Arg.var wlen_n, Arg.var wu_n, Arg.var (fj_v + 3#64), ())) mn) :
    wp Γ Q X (s13FlushStepExpr Jex Jlp c.hdr c.pWstk c.pWvec c.pDelayed
      (BitVec.ofNat 64 c.wcap) fwlen_v fwu_v fj_v di_b brk_b) mj := by
  unfold s13FlushStepExpr
  have hwlen_v' : fwlen_v = BitVec.ofNat 64 st.core.wlen := hwlen_v
  have hwu_v' : fwu_v = st.core.wusable := hwu_v
  subst hwlen_v hwu_v
  have hdel_len := hlen.scratch_ok.delayed_len_arr
  have hcv_le := hlen.core_ok.cur_vars_le
  have hwv_len := hlen.core_ok.wvec_len
  have hws_len := hlen.core_ok.wstk_len_arr
  have hwlen_le := hlen.core_ok.wlen_le
  have hcv_eq : st.core.cur_vars = st0.core.cur_vars := by rw [hcore_eq]
  have har_eq : st.core.arena = st0.core.arena := by rw [hcore_eq]
  have hal_eq : st.core.arena_len = st0.core.arena_len := by rw [hcore_eq]
  have href_eq : fullArenaClauseRefsCore st.core = fullArenaClauseRefsCore st0.core := by
    unfold fullArenaClauseRefsCore; rw [har_eq, hal_eq]
  have hdel_eq : st.scratch.delayed = st0.scratch.delayed := by rw [hsc_eq]
  have hdisk_del : (p0FlushDisk wl_d wu_d st).scratch.delayed = st.scratch.delayed := rfl
  have hdisk_wv : (p0FlushDisk wl_d wu_d st).core.wvec = st.core.wvec := rfl
  have hdisk_ws : (p0FlushDisk wl_d wu_d st).core.wstk = st.core.wstk := rfl
  have hdisk_del_len : (p0FlushDisk wl_d wu_d st).scratch.delayed.length = 3 * c.delayed_cap :=
    hdel_len
  have hdisk_wv_len : (p0FlushDisk wl_d wu_d st).core.wvec.length = 4 * c.max_vars := hwv_len
  have hdisk_ws_len : (p0FlushDisk wl_d wu_d st).core.wstk.length = c.wcap := hws_len
  have hidx_lt : idx < dlen := by omega
  obtain ⟨h3i_lt, hj1_nat, hj2_nat, hj3_nat, hrw_lt0, hrw_ne, how_f, hcr_lt_st,
    hcr_ref_st, _, _, hrw64_0, hrw64p1_0⟩ :=
    p0_slow_delayed_entry hdelc hdel_len hj_eq hidx_lt hdlen_le hdel_eq hcv_eq href_eq hdel0
  unfold dimacsBound at hdelc hwc _hmaxv
  let rw_v := st.scratch.delayed[fj_v.toNat]'(by omega)
  let ow_v := st.scratch.delayed[(fj_v + 1#64).toNat]'(by rw [hj1_nat]; omega)
  let cr_v := st.scratch.delayed[(fj_v + 2#64).toNat]'(by rw [hj2_nat]; omega)
  have hdg := p0_slow_del_get hdel_len hj_eq h3i_lt hj1_nat hj2_nat
    hcv_eq hdel_eq href_eq hdel0
  have hrw_lt : rw_v.toNat < 2 * st.core.cur_vars := hrw_lt0
  have hrw64_nat : (rw_v.setWidth 64 <<< (1 : Nat)).toNat = 2 * rw_v.toNat := hrw64_0
  have hrw64p1_nat :
      ((rw_v.setWidth 64 <<< (1 : Nat)) + 1#64).toNat = 2 * rw_v.toNat + 1 := hrw64p1_0
  have hwv_i0 : (rw_v.setWidth 64 <<< (1 : Nat)).toNat < st.core.wvec.length := by
    rw [hwv_len, hrw64_nat]; omega
  have hwv_i1 : ((rw_v.setWidth 64 <<< (1 : Nat)) + 1#64).toNat < st.core.wvec.length := by
    rw [hwv_len, hrw64p1_nat]; omega
  let roff_w := st.core.wvec[(rw_v.setWidth 64 <<< (1 : Nat)).toNat]'hwv_i0
  let rsz_w := st.core.wvec[((rw_v.setWidth 64 <<< (1 : Nat)) + 1#64).toNat]'hwv_i1
  have hroff_eq : (roff_w.setWidth 64).toNat = fullWatchOffCore st.core rw_v.toNat := by
    rw [zext_toNat _ (by decide)]; unfold fullWatchOffCore
    rw [List.getElem?_eq_getElem (by rw [hwv_len]; omega), Option.getD_some]
    exact congrArg BitVec.toNat (by dsimp only [roff_w]; exact p0_getElem_idx hrw64_nat _ _)
  have hrsz_eq : (rsz_w.setWidth 64).toNat = fullWatchSizeCore st.core rw_v.toNat := by
    rw [zext_toNat _ (by decide)]; unfold fullWatchSizeCore
    rw [List.getElem?_eq_getElem (by rw [hwv_len]; omega), Option.getD_some]
    exact congrArg BitVec.toNat (by dsimp only [rsz_w]; exact p0_getElem_idx hrw64p1_nat _ _)
  have hbd_rw := hlay.bounds rw_v.toNat hrw_lt
  have hrend_nat : (roff_w.setWidth 64 + rsz_w.setWidth 64).toNat =
      fullWatchOffCore st.core rw_v.toNat + fullWatchSizeCore st.core rw_v.toNat := by
    rw [BitVec.toNat_add, hroff_eq, hrsz_eq, Nat.mod_eq_of_lt (by omega)]
  have hrend1_nat : (roff_w.setWidth 64 + rsz_w.setWidth 64 + 1#64).toNat =
      fullWatchOffCore st.core rw_v.toNat + fullWatchSizeCore st.core rw_v.toNat + 1 := by
    rw [BitVec.toNat_add, hrend_nat]; change (_ + 1) % 2 ^ 64 = _; exact Nat.mod_eq_of_lt (by omega)
  have hwl_nat : (BitVec.ofNat 64 st.core.wlen).toNat = st.core.wlen := p0_bv64_ofNat (by omega)
  have hwl2_nat : (BitVec.ofNat 64 st.core.wlen + 2#64).toNat = st.core.wlen + 2 := by
    rw [BitVec.toNat_add, hwl_nat]; change (_ + 2) % 2 ^ 64 = _; exact Nat.mod_eq_of_lt (by omega)
  c0_hsteps_nogrp
  refine wp_join_group (ts := [i64, i64, i64, i64])
    (fun (_, _, wlen_n, wu_n, ()) mn => ∃ (st_n : FullState) (wl_dn : Nat)
      (wu_dn : BitVec 64),
      wlen_n = BitVec.ofNat 64 st_n.core.wlen ∧ wu_n = st_n.core.wusable ∧
      st_n.core =
        { st0.core with
          wvec := st_n.core.wvec, wstk := st_n.core.wstk,
          wlen := st_n.core.wlen, wusable := st_n.core.wusable } ∧
      st_n.scratch = { st0.scratch with wsort := st_n.scratch.wsort } ∧
      st_n.LengthsOk c ∧ WatchStackLayout st_n.core ∧
      (WatchesInv F_cur st0.core → WatchesInv F_cur st_n.core) ∧
      (skip_lit < 2 * st0.core.cur_vars →
        ∀ off q p end_v, SplitWatchesInv F_cur st0.core skip_lit off q p end_v →
          let off' := fullWatchOffCore st_n.core skip_lit
          SplitWatchesInv F_cur st_n.core skip_lit off'
            (off' + (q - off)) (off' + (p - off)) (off' + (end_v - off))) ∧
      FlushWlpInv F_cur st0 st_n 0 (idx + 1) dlen skip_lit ∧
      (FullMem c (p0FlushDisk wl_dn wu_dn st_n) ⋆ R) mn)
    (fun _ ⟨_, _, wlen_n, wu_n, ⟨⟩⟩ mn ⟨st_n, wl_dn, wu_dn, hwl_n, hwu_n,
        hcn, hscn, hln, hlyn, hwn, hswn, hfln, hmn⟩ => by
      c0_hsteps
      exact hJlp wlen_n wu_n st_n wl_dn wu_dn mn hwl_n hwu_n hcn hscn hln hlyn hwn hswn hfln
        (by omega) hj3_nat (by omega) hmn) ?_
  intro Jnext hJnext
  have hrv_w0 : (p0FlushDisk wl_d wu_d st).core.wvec[
      2 * (p0FlushDisk wl_d wu_d st).scratch.delayed[fj_v.toNat].toNat % 2 ^ 64]'(by
        dsimp only [p0FlushDisk]; change 2 * rw_v.toNat % 2 ^ 64 < st.core.wvec.length
        rw [hwv_len, Nat.mod_eq_of_lt (by omega : 2 * rw_v.toNat < 2 ^ 64)]; omega) = roff_w := by
    dsimp only [p0FlushDisk, roff_w]
    exact p0_getElem_idx
      ((Nat.mod_eq_of_lt (by omega : 2 * rw_v.toNat < 2 ^ 64)).trans hrw64_nat.symm) _ _
  have hrv_w1 : (p0FlushDisk wl_d wu_d st).core.wvec[
      (2 * (p0FlushDisk wl_d wu_d st).scratch.delayed[fj_v.toNat].toNat + 1) % 2 ^ 64]'(by
        dsimp only [p0FlushDisk]
        change (2 * rw_v.toNat + 1) % 2 ^ 64 < st.core.wvec.length
        rw [hwv_len, Nat.mod_eq_of_lt (by omega : 2 * rw_v.toNat + 1 < 2 ^ 64)]
        omega) = rsz_w := by
    dsimp only [p0FlushDisk, rsz_w]
    exact p0_getElem_idx
      ((Nat.mod_eq_of_lt (by omega : 2 * rw_v.toNat + 1 < 2 ^ 64)).trans hrw64p1_nat.symm) _ _
  have hrv_w0_s : st.core.wvec[2 * st.scratch.delayed[fj_v.toNat].toNat % 2 ^ 64]'(by
        change 2 * rw_v.toNat % 2 ^ 64 < st.core.wvec.length
        rw [hwv_len, Nat.mod_eq_of_lt (by omega : 2 * rw_v.toNat < 2 ^ 64)]; omega) = roff_w := by
    simpa only [p0FlushDisk] using hrv_w0
  have hrv_w1_s : st.core.wvec[(2 * st.scratch.delayed[fj_v.toNat].toNat + 1) % 2 ^ 64]'(by
        change (2 * rw_v.toNat + 1) % 2 ^ 64 < st.core.wvec.length
        rw [hwv_len, Nat.mod_eq_of_lt (by omega : 2 * rw_v.toNat + 1 < 2 ^ 64)]; omega) =
      rsz_w := by simpa only [p0FlushDisk] using hrv_w1
  have hroff_t : roff_w.toNat = fullWatchOffCore st.core rw_v.toNat := by
    rw [← hroff_eq, zext_toNat _ (by decide)]
  have hrsz_t : rsz_w.toNat = fullWatchSizeCore st.core rw_v.toNat := by
    rw [← hrsz_eq, zext_toNat _ (by decide)]
  have hmod_2rw : 2 * st.scratch.delayed[fj_v.toNat].toNat % 2 ^ 64 = 2 * rw_v.toNat :=
    Nat.mod_eq_of_lt (by omega)
  have hmod_2rw1 : (2 * st.scratch.delayed[fj_v.toNat].toNat + 1) % 2 ^ 64 =
      2 * rw_v.toNat + 1 := Nat.mod_eq_of_lt (by omega)
  have hmod_2rw1_rv : (2 * rw_v.toNat + 1) % 2 ^ 64 = 2 * rw_v.toNat + 1 :=
    Nat.mod_eq_of_lt (by omega)
  have hrv_w0_raw : st.core.wvec[2 * rw_v.toNat]'(by rw [hwv_len]; omega) = roff_w := by
    simpa only [hmod_2rw] using hrv_w0_s
  have hrv_w1_raw : st.core.wvec[2 * rw_v.toNat + 1]'(by rw [hwv_len]; omega) = rsz_w := by
    simpa only [hmod_2rw1] using hrv_w1_s
  refine wp_join_group (ts := [])
    (fun _ m2 => (FullMem c (p0FlushDisk wl_d wu_d st) ⋆ R) m2)
    (fun _ ⟨⟩ m2 hm2 => by
      dsimp only [Blocks.get_here, Blocks.get_there]
      refine wp_join_group (ts := [i64, i64, i64, i64])
        (fun p mn =>
          wp Γ Q X (.jump Jnext (Arg.var p.1, Arg.var p.2.1,
            Arg.var p.2.2.1, Arg.var p.2.2.2.1, ())) mn)
        (fun _ p mn h => by
          dsimp only [Blocks.get_here, Blocks.get_there] at h ⊢; exact h) ?_
      intro Jnext2 hJnext2
      refine wp_join_group (ts := [])
        (fun _ m3 => (FullMem c (p0FlushDisk wl_d wu_d st) ⋆ R) m3)
        (fun _ ⟨⟩ m3 hm3 => by
          dsimp only [Blocks.get_here, Blocks.get_there]
          refine wp_join_group (ts := [])
            (fun _ mc => (FullMem c (p0FlushDisk wl_d wu_d st) ⋆ R) mc)
            (fun _ ⟨⟩ mc hmc =>
              s13_inlined_flush_slow_wp hSlow hlen hlay hcore_eq hsc_eq hwat_pres hcv_eq href_eq
                hdel_eq hdi_eq hdlen_le hdel0 hwlen_v' hwu_v' hwl_nat hj_eq hidx_lt hlt_j hfl hmc
                hJex) ?_
          intro Jc3 hJc3
          p0_hsplit
          · have hrsz0 : fullWatchSizeCore st.core rw_v.toNat = 0 := by
              have h := congrArg BitVec.toNat (hc : _); simp only [bv_c0, p0FlushDisk] at h
              rw [← hrsz_t]; simpa only [hrv_w1_s] using h
            p0_hsplit
            · have hw_pos : 1 ≤ st.core.wlen := by
                have h := hc; rw [Nat.mod_eq_of_lt (by omega : st.core.wlen < 2 ^ 64)] at h; omega
              p0_hsplit
              · have hfit2 : st.core.wlen + 2 ≤ c.wcap := by
                  have h := hc
                  rw [Nat.mod_eq_of_lt (by omega : st.core.wlen + 2 < 2 ^ 64),
                    Nat.mod_eq_of_lt (by omega : c.wcap < 2 ^ 64)] at h; exact h
                have hwv_set_lt : (rw_v.setWidth 64 <<< (1 : Nat) + 1).toNat <
                    ((p0FlushDisk wl_d wu_d st).core.wvec.set
                      (rw_v.setWidth 64 <<< (1 : Nat)).toNat
                      ((BitVec.ofNat 64 st.core.wlen).setWidth 32)).length := by
                  rw [List.length_set, hdisk_wv_len, show (1 : BitVec 64) = 1#64 from rfl,
                    hrw64p1_nat]; omega
                c0_hsteps_nogrp
                have hwl_bv : BitVec.ofNat 64 st.core.wlen + 2#64 =
                    BitVec.ofNat 64 (st.core.wlen + 2) := by
                  apply BitVec.eq_of_toNat_eq; rw [hwl2_nat, p0_bv64_ofNat (by omega)]
                have hmod_wl1 : (st.core.wlen + 1) % 2 ^ 64 = st.core.wlen + 1 :=
                  Nat.mod_eq_of_lt (by omega)
                have htr32 : (BitVec.ofNat 64 st.core.wlen).setWidth 32 =
                    BitVec.ofNat 32 st.core.wlen := by
                  apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_ofNat]
                let st_n : FullState :=
                  { st with
                    core :=
                      { st.core with
                        wstk := (st.core.wstk.set st.core.wlen ow_v).set (st.core.wlen + 1) cr_v
                        wvec :=
                          (st.core.wvec.set (2 * rw_v.toNat) (BitVec.ofNat 32 st.core.wlen)).set
                            (2 * rw_v.toNat + 1) 2#32
                        wlen := st.core.wlen + 2 } }
                obtain ⟨hcn, hscn, hln, hlyn, hwn, hswn, hfln⟩ :=
                  p0_slow_case2a_fin (skip_lit := skip_lit) hlay hlen hrw_lt hw_pos hrsz0 hfit2
                    how_f hcr_lt_st hcr_ref_st hrw_ne hcv_eq hcore_eq hsc_eq hwat_pres hsw_pres
                exact hJnext (c.pWstk, brk_b,
                  BitVec.ofNat 64 st.core.wlen + 2#64, st.core.wusable, ()) m
                  ⟨st_n, wl_d, wu_d, hwl_bv, rfl, hcn, hscn, hln, hlyn, hwn, hswn,
                    hfln hidx_lt hdg.1 hdg.2.1 hdg.2.2.1 hdg.2.2.2 hfl,
                    Eq.mp (congrArg (fun x => (FullMem c x ⋆ R) m) (by
                      unfold p0FlushDisk; dsimp only [st_n, ow_v, cr_v]; congr 1; congr 1 <;>
                        (try simp only [bv_c0, p0_bv64_1_toNat, p0_bv64_2_toNat, hmod_2rw,
                          hmod_2rw1_rv, hmod_wl1, hwl_nat, htr32]) <;> rfl)) hm⟩
              · exact hJc3 () m3 hm3
            · exact hJc3 () m3 hm3
          · exact hJc3 () m3 hm3) ?_
      intro Jc2 hJc2
      p0_hsplit
      · have hrsz_pos : 0 < fullWatchSizeCore st.core rw_v.toNat := by
          have h := hc; simp only [bv_c0, p0FlushDisk, hmod_2rw1, hrv_w1_raw, hrsz_t] at h; exact h
        p0_hsplit
        · have hend_wlen : fullWatchOffCore st.core rw_v.toNat +
              fullWatchSizeCore st.core rw_v.toNat = st.core.wlen := by
            have h := congrArg BitVec.toNat (hc : _)
            simp only [bv_c0, p0FlushDisk, hmod_2rw, hmod_2rw1] at h
            simpa only [hrv_w0_raw, hrv_w1_raw, hroff_t, hrsz_t, hwl_nat,
              Nat.mod_eq_of_lt (by omega :
                fullWatchOffCore st.core rw_v.toNat +
                  fullWatchSizeCore st.core rw_v.toNat < 2 ^ 64),
              Nat.mod_eq_of_lt (by omega : st.core.wlen < 2 ^ 64)] using h
          p0_hsplit
          · have hfit2 : st.core.wlen + 2 ≤ c.wcap := by
              have h := hc
              rw [Nat.mod_eq_of_lt (by omega : st.core.wlen + 2 < 2 ^ 64),
                Nat.mod_eq_of_lt (by omega : c.wcap < 2 ^ 64)] at h; exact h
            c0_hsteps_nogrp
            let sz0 := fullWatchSizeCore st.core rw_v.toNat
            have hwl_bv : BitVec.ofNat 64 st.core.wlen + 2#64 =
                BitVec.ofNat 64 (st.core.wlen + 2) := by
              apply BitVec.eq_of_toNat_eq; rw [hwl2_nat, p0_bv64_ofNat (by omega)]
            have hmod_wl1 : (st.core.wlen + 1) % 2 ^ 64 = st.core.wlen + 1 :=
              Nat.mod_eq_of_lt (by omega)
            have hsz_bv : (rsz_w.setWidth 64 + 2).setWidth 32 = BitVec.ofNat 32 (sz0 + 2) := by
              apply BitVec.eq_of_toNat_eq
              rw [show (2 : BitVec 64) = 2#64 from rfl, BitVec.toNat_setWidth, BitVec.toNat_add,
                hrsz_eq, BitVec.toNat_ofNat]
              change ((sz0 + 2) % 2 ^ 64) % 2 ^ 32 = (sz0 + 2) % 2 ^ 32
              rw [Nat.mod_eq_of_lt (by omega : sz0 + 2 < 2 ^ 64)]
            let st_n : FullState :=
              { st with
                core :=
                  { st.core with
                    wstk := (st.core.wstk.set st.core.wlen ow_v).set (st.core.wlen + 1) cr_v
                    wvec := st.core.wvec.set (2 * rw_v.toNat + 1) (BitVec.ofNat 32 (sz0 + 2))
                    wlen := st.core.wlen + 2 } }
            obtain ⟨hcn, hscn, hln, hlyn, hwn, hswn, hfln⟩ :=
              p0_slow_case2b_fin (skip_lit := skip_lit) rfl hlay hlen hrw_lt hrsz_pos hend_wlen
                hfit2 how_f hcr_lt_st hcr_ref_st hrw_ne hcv_eq hcore_eq hsc_eq hwat_pres hsw_pres
            exact hJnext (c.pWstk, brk_b,
              BitVec.ofNat 64 st.core.wlen + 2#64, st.core.wusable, ()) m
              ⟨st_n, wl_d, wu_d, hwl_bv, rfl, hcn, hscn, hln, hlyn, hwn, hswn,
                hfln hidx_lt hdg.1 hdg.2.1 hdg.2.2.1 hdg.2.2.2 hfl,
                Eq.mp (congrArg (fun x => (FullMem c x ⋆ R) m) (by
                  unfold p0FlushDisk; dsimp only [st_n, sz0, ow_v, cr_v]; congr 1; congr 1 <;>
                    (try simp only [bv_c0, p0_bv64_1_toNat, p0_bv64_2_toNat, hmod_2rw,
                      hmod_2rw1_rv, hmod_wl1, hrv_w1_raw, hwl_nat, hsz_bv]) <;> rfl)) hm⟩
          · exact hJc2 () m2 hm2
        · exact hJc2 () m2 hm2
      · exact hJc2 () m2 hm2) ?_
  intro Jc1 hJc1
  p0_hsplit
  · have hrsz_pos : 0 < fullWatchSizeCore st.core rw_v.toNat := by
      have h := hc; simp only [bv_c0, p0FlushDisk, hmod_2rw1, hrv_w1_raw, hrsz_t] at h; exact h
    p0_hsplit
    · have hend2_le : fullWatchOffCore st.core rw_v.toNat +
          fullWatchSizeCore st.core rw_v.toNat + 2 ≤ st.core.wlen := by
        have h := hc
        simp only [bv_c0, p0FlushDisk, hmod_2rw, hmod_2rw1, hrv_w0_raw, hrv_w1_raw,
          hroff_t, hrsz_t] at h
        rw [Nat.mod_eq_of_lt (by omega :
            fullWatchOffCore st.core rw_v.toNat +
              fullWatchSizeCore st.core rw_v.toNat + 2 < 2 ^ 64),
          Nat.mod_eq_of_lt (by omega : st.core.wlen < 2 ^ 64)] at h; exact h
      have hws_i0 : (roff_w.setWidth 64 + rsz_w.setWidth 64).toNat <
          (p0FlushDisk wl_d wu_d st).core.wstk.length := by rw [hdisk_ws_len, hrend_nat]; omega
      have hws_i1 : (roff_w.setWidth 64 + rsz_w.setWidth 64 + 1).toNat <
          (p0FlushDisk wl_d wu_d st).core.wstk.length := by
        rw [hdisk_ws_len, show (1 : BitVec 64) = 1#64 from rfl, hrend1_nat]; omega
      p0_hsplit
      · have hsent0 : st.core.wstk[fullWatchOffCore st.core rw_v.toNat +
            fullWatchSizeCore st.core rw_v.toNat]? = some 0xFFFFFFFF#32 := by
          rw [List.getElem?_eq_getElem (by rw [hws_len]; omega)]
          refine congrArg some (Eq.trans ?_ hc)
          congr 1; simp only [bv_c0, p0FlushDisk, hmod_2rw, hmod_2rw1, hrv_w0_raw,
            hrv_w1_raw, hroff_t, hrsz_t]; rw [Nat.mod_eq_of_lt (by omega)]
        p0_hsplit
        · have hsent1 : st.core.wstk[fullWatchOffCore st.core rw_v.toNat +
              fullWatchSizeCore st.core rw_v.toNat + 1]? = some 0xFFFFFFFF#32 := by
            rw [List.getElem?_eq_getElem (by rw [hws_len]; omega)]
            refine congrArg some (Eq.trans ?_ hc)
            congr 1; simp only [bv_c0, p0FlushDisk, hmod_2rw, hmod_2rw1, hrv_w0_raw,
              hrv_w1_raw, hroff_t, hrsz_t]; rw [Nat.mod_eq_of_lt (by omega)]
          let sz0 := fullWatchSizeCore st.core rw_v.toNat
          let wend0 := fullWatchOffCore st.core rw_v.toNat + sz0
          have hsz_bv : (rsz_w.setWidth 64 + 2).setWidth 32 = BitVec.ofNat 32 (sz0 + 2) := by
            apply BitVec.eq_of_toNat_eq
            rw [show (2 : BitVec 64) = 2#64 from rfl, BitVec.toNat_setWidth, BitVec.toNat_add,
              hrsz_eq, BitVec.toNat_ofNat]
            change ((sz0 + 2) % 2 ^ 64) % 2 ^ 32 = (sz0 + 2) % 2 ^ 32
            rw [Nat.mod_eq_of_lt (by omega : sz0 + 2 < 2 ^ 64)]
          have hfin : ∀ (wu_n : BitVec 64) (mn : Mem 64),
              (FullMem c (p0FlushDisk wl_d wu_d
                { st with
                  core :=
                    { st.core with
                      wstk := (st.core.wstk.set wend0 ow_v).set (wend0 + 1) cr_v
                      wvec := st.core.wvec.set (2 * rw_v.toNat + 1) (BitVec.ofNat 32 (sz0 + 2))
                      wusable := wu_n } }) ⋆ R) mn →
              wp Γ Q X (Expr.jump Jnext (Arg.var c.pWstk, Arg.var brk_b,
                Arg.var (BitVec.ofNat 64 st.core.wlen), Arg.var wu_n, ())) mn := by
            intro wu_n mn hmn
            let st_n : FullState :=
              { st with
                core :=
                  { st.core with
                    wstk := (st.core.wstk.set wend0 ow_v).set (wend0 + 1) cr_v
                    wvec := st.core.wvec.set (2 * rw_v.toNat + 1) (BitVec.ofNat 32 (sz0 + 2))
                    wusable := wu_n } }
            obtain ⟨hcn, hscn, hln, hlyn, hwn, hswn, hfln⟩ :=
              p0_slow_case1_fin (skip_lit := skip_lit) rfl rfl hlay hlen hrw_lt hrsz_pos hend2_le
                hsent0 hsent1 how_f hcr_lt_st hcr_ref_st hrw_ne hcv_eq hcore_eq hsc_eq hwat_pres
                hsw_pres
            exact hJnext (c.pWstk, brk_b, BitVec.ofNat 64 st.core.wlen, wu_n, ()) mn
              ⟨st_n, wl_d, wu_d, rfl, rfl, hcn, hscn, hln, hlyn, hwn, hswn,
                hfln hidx_lt hdg.1 hdg.2.1 hdg.2.2.1 hdg.2.2.2 hfl, hmn⟩
          c0_hsteps_nogrp
          refine wp_join_group (ts := [i64]) (fun p mf =>
              wp Γ Q X (.jump Jnext (Arg.var c.pWstk, Arg.var brk_b,
                Arg.var (BitVec.ofNat 64 st.core.wlen), Arg.var p.1, ())) mf)
            (fun _ _ mf h => by dsimp only [Blocks.get_here, Blocks.get_there] at *; exact h) ?_
          intro Jwu hJwu; c0_hsteps_nogrp
          · refine hfin (st.core.wusable - 2#64) m ?_
            refine Eq.mp (congrArg (fun x => (FullMem c x ⋆ R) m) ?_) hm
            unfold p0FlushDisk; dsimp only [wend0, sz0, ow_v, cr_v]; congr 1; congr 1 <;>
              (try simp only [bv_c0, p0_bv64_1_toNat, p0_bv64_2_toNat, hmod_2rw, hmod_2rw1_rv,
                hrv_w0_raw, hrv_w1_raw, hroff_t, hrsz_t, hsz_bv,
                Nat.mod_eq_of_lt (by omega :
                  fullWatchOffCore st.core rw_v.toNat +
                    fullWatchSizeCore st.core rw_v.toNat < 2 ^ 64),
                Nat.mod_eq_of_lt (by omega :
                  fullWatchOffCore st.core rw_v.toNat +
                    fullWatchSizeCore st.core rw_v.toNat + 1 < 2 ^ 64)]) <;> rfl
          · refine hfin st.core.wusable m ?_
            refine Eq.mp (congrArg (fun x => (FullMem c x ⋆ R) m) ?_) hm
            unfold p0FlushDisk; dsimp only [wend0, sz0, ow_v, cr_v]; congr 1; congr 1 <;>
              (try simp only [bv_c0, p0_bv64_1_toNat, p0_bv64_2_toNat, hmod_2rw, hmod_2rw1_rv,
                hrv_w0_raw, hrv_w1_raw, hroff_t, hrsz_t, hsz_bv,
                Nat.mod_eq_of_lt (by omega :
                  fullWatchOffCore st.core rw_v.toNat +
                    fullWatchSizeCore st.core rw_v.toNat < 2 ^ 64),
                Nat.mod_eq_of_lt (by omega :
                  fullWatchOffCore st.core rw_v.toNat +
                    fullWatchSizeCore st.core rw_v.toNat + 1 < 2 ^ 64)]) <;> rfl
        · exact hJc1 () mj hmj
      · exact hJc1 () mj hmj
    · exact hJc1 () mj hmj
  · exact hJc1 () mj hmj

theorem s13_inlined_flush_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    (hSlow : Γ.Has "kissat_flush_delayed_slow" fidPropFlushSlowSpec)
    {c : FullCfg} {F_cur : List (List Nat)} {st0 : FullState}
    {di_b brk_b : BitVec 64} {dlen skip_lit : Nat}
    {Jfl : Cont [i64, i64]} {R : Mem 64 → Prop} {m0 : Mem 64}
    (hdelc : c.delayed_cap < dimacsBound) (hwc : c.wcap < 2 * dimacsBound)
    (hmaxv : c.max_vars < 2 * dimacsBound)
    (hlen0 : st0.LengthsOk c) (hlay0 : WatchStackLayout st0.core)
    (hdi_eq : di_b.toNat = 3 * dlen) (hdlen_le : dlen ≤ c.delayed_cap)
    (hdel0 : DelayedWatchesOk st0.core st0.scratch.delayed dlen skip_lit)
    (hm0 : (FullMem c st0 ⋆ R) m0)
    (hJfl : ∀ (brk_f : BitVec 64) (st_f : FullState) (mf : Mem 64),
      st_f.LengthsOk c → WatchStackLayout st_f.core →
      (WatchesInv F_cur st0.core → WatchesInv F_cur st_f.core) →
      (DelayedWatchesPairsOk st0.core st0.scratch.delayed 0 dlen skip_lit →
        (∀ l < 2 * st0.core.cur_vars, l ≠ skip_lit →
          WatchSliceOk F_cur st0.core l (fullWatchOffCore st0.core l)
            (fullWatchSizeCore st0.core l)) →
        (∀ l < 2 * st0.core.cur_vars, l ≠ skip_lit →
          WatchLargePairsOk { st0.core with oom := 0#64 } l
            (watchLargePairs st0.core.wstk (fullWatchOffCore st0.core l)
              (fullWatchSizeCore st0.core l))) →
        ∀ l < 2 * st_f.core.cur_vars, l ≠ skip_lit →
          WatchLargePairsOk { st_f.core with oom := 0#64 } l
            (watchLargePairs st_f.core.wstk (fullWatchOffCore st_f.core l)
              (fullWatchSizeCore st_f.core l))) →
      (skip_lit < 2 * st0.core.cur_vars →
        fullWatchSizeCore st_f.core skip_lit = fullWatchSizeCore st0.core skip_lit ∧
        ∀ j < fullWatchSizeCore st0.core skip_lit,
          st_f.core.wstk[fullWatchOffCore st_f.core skip_lit + j]? =
            st0.core.wstk[fullWatchOffCore st0.core skip_lit + j]?) →
      st_f.core =
        { st0.core with
          wvec := st_f.core.wvec, wstk := st_f.core.wstk,
          wlen := st_f.core.wlen, wusable := st_f.core.wusable } →
      st_f.scratch = { st0.scratch with wsort := st_f.scratch.wsort } →
      (brk_f = 0#64 → brk_b = 0#64) → (brk_f = 1#64 → brk_b = 1#64) →
      (brk_f = brk_b ∨ brk_f = 2#64) → (FullMem c st_f ⋆ R) mf →
      wp Γ Q X (Expr.jump Jfl (Arg.var c.pWstk, Arg.var brk_f, ())) mf) :
    wp Γ Q X (s13InlinedFlushExpr Jfl c.hdr c.pWstk c.pWvec c.pDelayed di_b brk_b) m0 := by
  unfold s13InlinedFlushExpr
  c0_hsteps_nogrp; c0_hsplit
  · refine wp_join_group (ts := [i64, i64, i64, i64, i64])
      (fun (wstk_e, brk_e, fwlen_e, fwu_e, fj_e, ()) me =>
        ∃ (st_e : FullState) (wl_de : Nat) (wu_de : BitVec 64),
          wstk_e = c.pWstk ∧ st_e.LengthsOk c ∧ WatchStackLayout st_e.core ∧
          (WatchesInv F_cur st0.core → WatchesInv F_cur st_e.core) ∧
          (DelayedWatchesPairsOk st0.core st0.scratch.delayed 0 dlen skip_lit →
            (∀ l < 2 * st0.core.cur_vars, l ≠ skip_lit →
              WatchSliceOk F_cur st0.core l (fullWatchOffCore st0.core l)
                (fullWatchSizeCore st0.core l)) →
            (∀ l < 2 * st0.core.cur_vars, l ≠ skip_lit →
              WatchLargePairsOk { st0.core with oom := 0#64 } l
                (watchLargePairs st0.core.wstk (fullWatchOffCore st0.core l)
                  (fullWatchSizeCore st0.core l))) →
            ∀ l < 2 * st_e.core.cur_vars, l ≠ skip_lit →
              WatchLargePairsOk { st_e.core with oom := 0#64 } l
                (watchLargePairs st_e.core.wstk (fullWatchOffCore st_e.core l)
                  (fullWatchSizeCore st_e.core l))) ∧
          (skip_lit < 2 * st0.core.cur_vars →
            fullWatchSizeCore st_e.core skip_lit = fullWatchSizeCore st0.core skip_lit ∧
            ∀ j < fullWatchSizeCore st0.core skip_lit,
              st_e.core.wstk[fullWatchOffCore st_e.core skip_lit + j]? =
                st0.core.wstk[fullWatchOffCore st0.core skip_lit + j]?) ∧
          st_e.core =
            { st0.core with
              wvec := st_e.core.wvec, wstk := st_e.core.wstk,
              wlen := st_e.core.wlen, wusable := st_e.core.wusable } ∧
          st_e.scratch = { st0.scratch with wsort := st_e.scratch.wsort } ∧
          (brk_e = 0#64 → brk_b = 0#64) ∧ (brk_e = 1#64 → brk_b = 1#64) ∧
          (brk_e = brk_b ∨ brk_e = 2#64) ∧
          (fj_e.toNat < di_b.toNat → (FullMem c st_e ⋆ R) me) ∧
          (di_b.toNat ≤ fj_e.toNat → fwlen_e = BitVec.ofNat 64 st_e.core.wlen ∧
            wu_de = wu_de ∧ fwu_e = st_e.core.wusable ∧
            (FullMem c (p0FlushDisk wl_de wu_de st_e) ⋆ R) me)) ?_ ?_
    · rintro _ ⟨wstk_e, brk_e, fwlen_e, fwu_e, fj_e, ⟨⟩⟩ me
        ⟨st_e, wl_de, wu_de, rfl, hln_e, hly_e, hwt_e, hwlp_e, hsk_e, hco_e, hsc_e,
          hb0, hb1, hbc, h_lt, h_ge⟩
      refine wp_join0 (fun m => (FullMem c st_e ⋆ R) m)
        (fun _ m hm => by
          c0_hsteps
          exact hJfl brk_e st_e m hln_e hly_e hwt_e hwlp_e hsk_e hco_e hsc_e hb0 hb1 hbc hm)
        (fun Jwb hJwb => by
          c0_hstep; c0_hsplit
          · obtain ⟨hwl_e, _, hwu_e, hme⟩ := h_ge hc
            subst hwl_e hwu_e
            have hwc' := hwc; unfold dimacsBound at hwc'
            have hwl_e_nat : (BitVec.ofNat 64 st_e.core.wlen).toNat = st_e.core.wlen :=
              p0_bv64_ofNat (by have := hln_e.core_ok.wlen_le; omega)
            c0_hsteps
            exact hJwb _ (by simpa only [p0FlushDisk, hwl_e_nat] using hm)
          · exact hJwb me (h_lt (by omega)))
    · intro Jex hJex
      refine wp_loop_inv (ts := [i64, i64, i64])
        (fun (wlen_v, wu_v, j_v, ()) mj => ∃ (st : FullState) (wl_d : Nat) (wu_d : BitVec 64)
          (idx : Nat),
          wlen_v = BitVec.ofNat 64 st.core.wlen ∧ wu_v = st.core.wusable ∧
          j_v.toNat = 3 * idx ∧ idx ≤ dlen ∧
          st.core =
            { st0.core with
              wvec := st.core.wvec, wstk := st.core.wstk,
              wlen := st.core.wlen, wusable := st.core.wusable } ∧
          st.scratch = { st0.scratch with wsort := st.scratch.wsort } ∧
          st.LengthsOk c ∧ WatchStackLayout st.core ∧
          (WatchesInv F_cur st0.core → WatchesInv F_cur st.core) ∧
          (skip_lit < 2 * st0.core.cur_vars →
            ∀ off q p end_v, SplitWatchesInv F_cur st0.core skip_lit off q p end_v →
              let off' := fullWatchOffCore st.core skip_lit
              SplitWatchesInv F_cur st.core skip_lit off'
                (off' + (q - off)) (off' + (p - off)) (off' + (end_v - off))) ∧
          FlushWlpInv F_cur st0 st 0 idx dlen skip_lit ∧
          (FullMem c (p0FlushDisk wl_d wu_d st) ⋆ R) mj)
        (fun (_, _, j_v, ()) _ => 3 * dlen - j_v.toNat) ?_ ?_
      · intro Jlp hJlp; c0_hsteps
        refine hJlp (BitVec.ofNat 64 st0.core.wlen, st0.core.wusable, 0#64, ()) m0
          ⟨st0, st0.core.wlen, st0.core.wusable, 0, rfl, rfl, by decide, Nat.zero_le _,
           by cases st0.core; rfl, by cases st0.scratch; rfl, hlen0, hlay0, id,
           fun _ off q p end_v hsw => by
             dsimp only
             have hq := hsw.q_ge; have hp := hsw.q_le_p; have he := hsw.p_le_end
             rw [hsw.off_eq, Nat.add_sub_cancel' hq, Nat.add_sub_cancel' (Nat.le_trans hq hp),
               Nat.add_sub_cancel' (Nat.le_trans hq (Nat.le_trans hp he))]
             exact hsw,
           FlushWlpInv.refl, by simpa [p0FlushDisk] using hm0⟩
      · rintro Jlp ⟨wlen_v, wu_v, j_v, ⟨⟩⟩ mj ⟨st, wl_d, wu_d, idx, hwlen_v, hwu_v, hj_eq,
          hidx_le, hcore_eq, hsc_eq, hlen, hlay, hwat_pres, hsw_pres, hfl, hmj⟩ hJlp
        dsimp only [Blocks.get]
        c0_hsteps_nogrp; c0_hsplit
        · exact s13_inlined_flush_step_wp hSlow hdelc hwc hmaxv hlen hlay hcore_eq hsc_eq hwat_pres
            hsw_pres hdi_eq hdlen_le hdel0 hwlen_v hwu_v hj_eq hidx_le hc hfl hmj
            (fun brk_e fj_e st_e me hlt hco_e hsc_e hln_e hly_e hwt_e hwlp_e hsk_e
                hb0 hb1 hbc hme =>
              hJex (c.pWstk, brk_e, BitVec.ofNat 64 st_e.core.wlen, st_e.core.wusable, fj_e, ())
                me ⟨st_e, st_e.core.wlen, st_e.core.wusable, rfl, hln_e, hly_e, hwt_e,
                  hwlp_e, hsk_e, hco_e, hsc_e, hb0, hb1, hbc, fun _ => hme,
                  fun h => absurd h (by omega)⟩)
            (fun wlen_n wu_n st_n wl_dn wu_dn mn hwl_n hwu_n hcn hscn hln hlyn hwn hswn hfln
                hidx1 hj3 _ hmn =>
              hJlp (wlen_n, wu_n, j_v + 3#64, ()) mn (by dsimp only; rw [hj_eq, hj3]; omega)
                ⟨st_n, wl_dn, wu_dn, idx + 1, hwl_n, hwu_n, hj3, hidx1, hcn, hscn, hln, hlyn,
                  hwn, hswn, hfln, hmn⟩)
        · c0_hsteps
          exact hJex (c.pWstk, brk_b, wlen_v, wu_v, j_v, ()) mj
            ⟨st, wl_d, wu_d, rfl, hlen, hlay, hwat_pres, hfl.finish.1, hfl.finish.2,
              hcore_eq, hsc_eq, id, id, Or.inl rfl,
              fun h => absurd h (by omega), fun _ => ⟨hwlen_v, rfl, hwu_v, hmj⟩⟩
  · c0_hsteps
    have hfl0 := (FlushWlpInv.refl (F_cur := F_cur) (st0 := st0) (idx0 := 0) (dlen := dlen)
      (skip_lit := skip_lit)).finish
    exact hJfl brk_b st0 m0 hlen0 hlay0 id hfl0.1 hfl0.2
      (by cases st0.core; rfl) (by cases st0.scratch; rfl) id id (Or.inl rfl) hm0

end LeanQbe.T.Examples.Kissat.Proof.PropSearch
