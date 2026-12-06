/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.PropSearch.Base
public import LeanQbe.T.Examples.Kissat.Spec.PropSearch.kissat_flush_delayed_slow
public import LeanQbe.T.Examples.Kissat.Spec.PropSearch.kissat_flush_delayed_watches
public import LeanQbe.T.Examples.Kissat.Spec.Watch.kissat_push_watch
public import LeanQbe.T.Examples.Kissat.Src.PropSearch
public import LeanQbe.T.Examples.Kissat.Proofs.PropSearch.Basic
public import LeanQbe.T.Examples.Kissat.Proofs.PropSearch.WatchFlushHelpers
public import LeanQbe.T.Examples.Kissat.Proofs.PropSearch.kissat_flush_delayed_slow
public import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.ControlComb
import LeanQbe.T.Examples.Kissat.Proofs.Common.BitVec

/-!
# FrameCalc WP Soundness Proof for `kissat_flush_delayed_watches`
(`Proofs.PropSearch.kissat_flush_delayed_watches`)

Verifies `Src.PropSearch.kissat_flush_delayed_watches_body` against
`Spec.PropSearch.flushDelayedWatchesSpec`, reusing the shared fast-branch `FlushLoopInv` steps
from `Proofs.PropSearch.kissat_flush_delayed_slow` and delegating the overflow fallback to
`kissat_flush_delayed_slow`.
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

private structure WatchesCtx (Γ : Env) (hp : BitVec 64) (F_cur : List (List Nat))
    (h0 : FullHdr) (vs0 : ArrVals) (dlen skip_lit : Nat)
    (R : Mem 64 → Prop) (Q : Post [.bool]) : Prop where
  slow : Γ.Has "kissat_flush_delayed_slow" flushDelayedSlowSpec
  bounds0 : PropSearchHdrBounds h0
  lens0 : ArrLensOk h0 delayedFlushArrs vs0
  dok : DelayedWatchesOk h0.cur_vars.toNat h0.arena_len.toNat vs0.arena vs0.delayed dlen
    skip_lit
  post : ∀ (ok : Bool) (wlen' wu' : BitVec 64)
    (wvec' wstk' wsort' : List (BitVec 32)) (m' : Mem 64),
    let h' := (h0.set_wlen wlen').set_wusable wu'
    let vs' := ((vs0.set .watch_vec wvec').set .watch_stk wstk').set .wsort wsort'
    FlushWatchesPost F_cur h0 h' vs0 vs' 0 dlen skip_lit →
    (DelayedFlushMem hp h' vs' ⋆ R) m' → Q (ok, ()) m'

private theorem watches_compose_post {F_cur : List (List Nat)} {h0 hL h' : FullHdr}
    {vs0 vs' : ArrVals} {wvec wstk : List (BitVec 32)}
    {idx dlen skip_lit : Nat}
    (heqL : hL = flushHdr h0 hL.wlen hL.wusable)
    (hfl : FlushLoopInv F_cur h0 hL vs0
      (flushVals vs0 wvec wstk vs0.wsort) 0 idx dlen skip_lit)
    (hp1 : FlushWatchesPost F_cur hL h'
      (flushVals vs0 wvec wstk vs0.wsort) vs' idx dlen skip_lit) :
    FlushWatchesPost F_cur h0 h' vs0 vs' 0 dlen skip_lit where
  bounds := hp1.bounds
  lens := hp1.lens
  layout := hp1.layout
  watches_pres := fun hw => hp1.watches_pres (hfl.watches_pres hw)
  split_pres := fun hsk off q p end_v hsw0 => by
    dsimp only
    have hcv : hL.cur_vars = h0.cur_vars := by rw [heqL]; rfl
    have hsw1 := hfl.split_pres hsk off q p end_v hsw0
    have hsw2 := hp1.split_pres (by rwa [hcv]) _ _ _ _ hsw1
    simp only [Nat.add_sub_cancel_left] at hsw2
    exact hsw2
  pairs_pres := fun hdp0 hsl0 hwlp0 =>
    have ⟨hdp1, hwlp1⟩ := hfl.pairs_pres hdp0 hsl0 hwlp0
    hp1.pairs_pres hdp1 (hfl.other_slices_pres hsl0) hwlp1
  skip_pres := fun hsk =>
    have hcv : hL.cur_vars = h0.cur_vars := by rw [heqL]; rfl
    have ⟨hs1, hk1⟩ := hfl.skip_pres hsk
    have ⟨hs2, hk2⟩ := hp1.skip_pres (by rwa [hcv])
    ⟨hs2.trans hs1, fun k hk =>
      (hk2 k (by rwa [hs1])).trans (hk1 k hk)⟩

private theorem watches_exit {hp : BitVec 64} {F_cur : List (List Nat)} {h0 hL : FullHdr}
    {vs0 : ArrVals} {idx dlen skip_lit : Nat} {R : Mem 64 → Prop} {Q : Post [.bool]}
    {wvec wstk : List (BitVec 32)} {m : Mem 64}
    (hpost : ∀ (ok : Bool) (wlen' wu' : BitVec 64)
      (wvec' wstk' wsort' : List (BitVec 32)) (m' : Mem 64),
      let h' := (h0.set_wlen wlen').set_wusable wu'
      let vs' := ((vs0.set .watch_vec wvec').set .watch_stk wstk').set .wsort wsort'
      FlushWatchesPost F_cur h0 h' vs0 vs' 0 dlen skip_lit →
      (DelayedFlushMem hp h' vs' ⋆ R) m' → Q (ok, ()) m')
    (heqL : hL = flushHdr h0 hL.wlen hL.wusable)
    (hfl : FlushLoopInv F_cur h0 hL vs0
      (flushVals vs0 wvec wstk vs0.wsort) 0 idx dlen skip_lit)
    (hm : FlushMem hp hL wvec wstk vs0.wsort vs0.delayed R m) :
    Q (true, ()) m :=
  have hp' := hfl.toPost
  have hm' := flushMem_to_delayed hfl.cfg heqL hm
  have heq' : (h0.set_wlen hL.wlen).set_wusable hL.wusable = hL := heqL.symm
  hpost true hL.wlen hL.wusable wvec wstk vs0.wsort m
    (by rw [heq']; exact hp') hm'

private theorem watches_slow_call {hp di : BitVec 64} {F_cur : List (List Nat)}
    {h0 hL : FullHdr} {vs0 : ArrVals} {idx dlen skip_lit : Nat}
    {R : Mem 64 → Prop} {Q : Post [.bool]} {X : XPost}
    {wvec wstk : List (BitVec 32)} {m : Mem 64}
    (hpost : ∀ (ok : Bool) (wlen' wu' : BitVec 64)
      (wvec' wstk' wsort' : List (BitVec 32)) (m' : Mem 64),
      let h' := (h0.set_wlen wlen').set_wusable wu'
      let vs' := ((vs0.set .watch_vec wvec').set .watch_stk wstk').set .wsort wsort'
      FlushWatchesPost F_cur h0 h' vs0 vs' 0 dlen skip_lit →
      (DelayedFlushMem hp h' vs' ⋆ R) m' → Q (ok, ()) m')
    (hdc_lt32 : h0.delayed_cap.toNat < 2 ^ 31)
    (hdlen_cap : dlen ≤ h0.delayed_cap.toNat) (hdi : di.toNat = 3 * dlen)
    (hidx_lt : idx < dlen)
    (hdok : DelayedWatchesOk h0.cur_vars.toNat h0.arena_len.toNat vs0.arena vs0.delayed dlen
      skip_lit)
    (heqL : hL = flushHdr h0 hL.wlen hL.wusable)
    (hfl : FlushLoopInv F_cur h0 hL vs0
      (flushVals vs0 wvec wstk vs0.wsort) 0 idx dlen skip_lit)
    (hm : FlushMem hp hL wvec wstk vs0.wsort vs0.delayed R m) :
    flushDelayedSlowSpec (hp, BitVec.ofNat 64 (3 * idx), di, ()) m
      (fun r m' => Q (r.fst, ()) m') X := by
  let vsL := flushVals vs0 wvec wstk vs0.wsort
  have hdl_cap : hL.delayed_cap = h0.delayed_cap := by rw [heqL]; rfl
  have hcv_L : hL.cur_vars = h0.cur_vars := by rw [heqL]; rfl
  have hal_L : hL.arena_len = h0.arena_len := by rw [heqL]; rfl
  have har_L : vsL.arena = vs0.arena := rfl
  have hdok_L : DelayedWatchesOk hL.cur_vars.toNat hL.arena_len.toNat vsL.arena vsL.delayed dlen
      skip_lit := by
    rw [hcv_L, hal_L, har_L]; exact hdok
  have hm_d := flushMem_to_delayed hfl.cfg heqL hm
  rw [← heqL] at hm_d
  refine ⟨F_cur, hL, vsL, idx, dlen, skip_lit, R, hfl.bounds, hfl.lens, hfl.layout,
    bv64_ofNat_toNat (by omega), hdi, hidx_lt, by rw [hdl_cap]; exact hdlen_cap, hdok_L,
    hm_d, fun ok wlen' wu' wvec' wstk' wsort' m' hp1 hm1 => ?_⟩
  have hL_comp : (hL.set_wlen wlen').set_wusable wu' = flushHdr h0 wlen' wu' := by
    rw [heqL]; exact flushHdr_comp h0 hL.wlen hL.wusable wlen' wu'
  have hvs_comp : ((vsL.set .watch_vec wvec').set .watch_stk wstk').set .wsort wsort' =
      flushVals vs0 wvec' wstk' wsort' := by
    dsimp only [vsL]; exact flushVals_comp vs0 wvec wstk vs0.wsort wvec' wstk' wsort'
  rw [hL_comp, hvs_comp] at hp1 hm1
  exact hpost ok wlen' wu' wvec' wstk' wsort' m' (watches_compose_post heqL hfl hp1) hm1

private theorem watches_store_hdr {hp : BitVec 64} {h0 hL : FullHdr}
    (heqL : hL = flushHdr h0 hL.wlen hL.wusable) (hc : h0.CfgEq hL)
    {wvec wstk wsort del : List (BitVec 32)} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : FlushMemCfg hp ((h0.set_wlen hL.wlen).set_wusable hL.wusable) h0
      wvec wstk wsort del R m) :
    FlushMem hp hL wvec wstk wsort del R m := by
  have hm' : FlushMemCfg hp hL h0 wvec wstk wsort del R m := by
    rw [heqL]; exact hm
  exact flushMem_of_cfg hc hm'

/-- FrameCalc WP soundness proof for `kissat_flush_delayed_watches`. -/
public theorem kissat_flush_delayed_watches_wp (Γ : Env)
    (hPush : Γ.Has "kissat_push_watch" pushWatchSpec)
    (hSlow : Γ.Has "kissat_flush_delayed_slow" flushDelayedSlowSpec) :
    ∀ a m Q X, flushDelayedWatchesSpec a m Q X →
      Func.wp Γ kissat_flush_delayed_watches_body a m Q X := by
  rintro ⟨hp, di, ⟨⟩⟩ m Q X
    ⟨F_cur, h0, vs0, dlen, skip_lit, R, hb0, hl0, hlay0, hdi, hdlen_cap, hdok, hm0, hQ⟩
  have hctx : WatchesCtx Γ hp F_cur h0 vs0 dlen skip_lit R Q :=
    ⟨hSlow, hb0, hl0, hdok, hQ⟩
  have hdl_len : vs0.delayed.length = 3 * h0.delayed_cap.toNat := hl0 .delayed (by decide)
  have hdc_lt32 := propSearchHdrBounds_delayed_cap_lt32 hb0
  have hmv_lt32 := propSearchHdrBounds_max_vars_lt32 hb0
  have hwc_lt32 := propSearchHdrBounds_wcap_lt32 hb0
  have hm_f0 := flushMem_of_delayed hm0
  have hfl0 : FlushLoopInv F_cur h0 h0 vs0
      (flushVals vs0 vs0.watch_vec vs0.watch_stk vs0.wsort) 0 0 dlen skip_lit := by
    rw [flushVals_self]; exact FlushLoopInv.refl F_cur hb0 hl0 hlay0 0 dlen skip_lit
  have _ := hPush
  clear hPush hSlow hb0 hl0 hdok hm0 hQ hlay0
  unfold Func.wp kissat_flush_delayed_watches_body
  sym =>
    fsteps_nogrp
    · ftactic =>
        let St := Nat × FullHdr × List (BitVec 32) × List (BitVec 32)
        refine wp_while_state (ts := [i64, i64, i64]) (α := St)
          (fun st => (st.2.1.wlen, st.2.1.wusable, BitVec.ofNat 64 (3 * st.1), ()))
          (fun st => dlen - st.1)
          (fun (idx, hL, wvec, wstk) ml =>
            idx ≤ dlen ∧
            hL = flushHdr h0 hL.wlen hL.wusable ∧
            FlushLoopInv F_cur h0 hL vs0 (flushVals vs0 wvec wstk vs0.wsort)
              0 idx dlen skip_lit ∧
            FlushMem hp h0 wvec wstk vs0.wsort vs0.delayed R ml)
          ?_ ?_
        · intro J hJ
          exact hJ (0, h0, vs0.watch_vec, vs0.watch_stk) m
            ⟨Nat.zero_le _, (flushHdr_self h0).symm, hfl0, hm_f0⟩
        · intro J ⟨idx, hL, wvec, wstk⟩ ml ⟨hidx_le, heqL, hfl, hm_l⟩ hRec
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
          have hwso_len : vs0.wsort.length = 2 * h0.max_vars.toNat := by
            have h1' := hfl.lens .wsort (by decide)
            dsimp only [ArrVals.get, ArrVals.set, flushVals, expectedArrLen] at h1'
            rwa [hmv] at h1'
          clear hm_f0 hfl0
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
                sym =>
                  fsteps_nogrp
                  · ftactic =>
                      let StepSt := FullHdr × List (BitVec 32) × List (BitVec 32)
                      let StepInv : StepSt → Mem 64 → Prop := fun (h', wvec', wstk') m' =>
                        h' = flushHdr h0 h'.wlen h'.wusable ∧
                        FlushLoopInv F_cur h0 h' vs0 (flushVals vs0 wvec' wstk' vs0.wsort)
                          0 (idx + 1) dlen skip_lit ∧
                        FlushMem hp h0 wvec' wstk' vs0.wsort vs0.delayed R m'
                      refine wp_join_state (ts := [i64, i64]) (α := StepSt)
                        (fun (h', _, _) => (h'.wlen, h'.wusable, ())) StepInv ?_ ?_
                      · intro Js ⟨h', wvec', wstk'⟩ m' ⟨heq', hfl', hm'⟩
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
                              exact hRec (idx + 1, h', wvec', wstk') m' (by omega)
                                ⟨by omega, heq', hfl', hm'⟩
                      · intro Js hJs
                        refine wp_join0 (fun m'' => m'' = ml) ?_ ?_
                        · intro Js1 m'' hm''
                          subst m''
                          rw [Blocks.get_here]
                          refine wp_join_state1 (t := i64) (α := StepSt)
                            (fun (h', _, _) => h'.wlen)
                            (fun st m' => StepInv st m' ∧ st.1.wusable = hL.wusable)
                            (fun _ st m' ⟨hst, hwu⟩ => by
                              rw [Blocks.get_here, ← hwu]; exact hJs st m' hst) ?_
                          intro Js2_out hJs2_out
                          refine wp_join0 (fun m'' => m'' = ml) ?_ ?_
                          · intro Js2 m'' hm''
                            subst m''
                            rw [Blocks.get_here]
                            refine wp_join0 (fun m'' => m'' = ml) ?_ ?_
                            · intro Js3 m'' hm''
                              subst m''
                              rw [Blocks.get_here]
                              sym =>
                                fsteps_nogrp
                                · ftactic =>
                                    c0_hcall hctx.slow
                                    exact watches_slow_call hctx.post hdc_lt32 hdlen_cap hdi
                                      hidx_lt hctx.dok heqL hfl
                                      (watches_store_hdr heqL hfl.cfg (by assumption))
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
                                      (u64_add2_mod_le hwv_L hwc_lt32 (by assumption))
                                    exact hJs2_out
                                      (flushHdr h0 (hL.wlen + 2#64) hL.wusable, _, _) _
                                      ⟨⟨flushHdr_eq_self _ _ _, hfl',
                                        flushMem_unchanged rfl
                                          (list_set2_eq (by assumption) (by assumption))
                                          (list_set2_eq (by assumption) (by assumption))
                                          (by assumption)⟩, rfl⟩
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
                                    (u64_add2_mod_le hwv_L hwc_lt32 (by assumption))
                                  exact hJs2_out
                                    (flushHdr h0 (hL.wlen + 2#64) hL.wusable, _, _) _
                                    ⟨⟨flushHdr_eq_self _ _ _, hfl',
                                      flushMem_unchanged rfl (by assumption)
                                        (list_set2_eq (by assumption) (by assumption))
                                        (by assumption)⟩, rfl⟩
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
                                refine wp_join_state1 (t := i64) (α := StepSt)
                                  (fun (h', _, _) => h'.wusable)
                                  (fun st m' => StepInv st m' ∧ st.1.wlen = hL.wlen)
                                  (fun _ st m' ⟨hst, hwl⟩ => by
                                    rw [Blocks.get_here, ← hwl]; exact hJs st m' hst) ?_
                                intro Js_wu hJs_wu
                                sym =>
                                  fsteps_nogrp
                                  · ftactic =>
                                      exact hJs_wu (flushHdr h0 hL.wlen (hL.wusable - 2#64),
                                          _, _) _
                                        ⟨⟨flushHdr_eq_self _ _ _, hfl_wu _,
                                          flushMem_unchanged rfl (by assumption)
                                            (list_set2_eq (by assumption) (by assumption))
                                            (by assumption)⟩, rfl⟩
                                  · ftactic =>
                                      exact hJs_wu (hL, _, _) _
                                        ⟨⟨heqL, heqL.symm ▸ hfl_wu hL.wusable,
                                          flushMem_unchanged rfl (by assumption)
                                            (list_set2_eq (by assumption) (by assumption))
                                            (by assumption)⟩, rfl⟩
                            · ftactic => rfl
                            · ftactic => rfl
                            · ftactic => rfl
                            · ftactic => rfl
            · ftactic =>
                exact watches_exit hctx.post heqL hfl
                  (watches_store_hdr heqL hfl.cfg (by assumption))

end LeanQbe.T.Examples.Kissat.Proofs.PropSearch
