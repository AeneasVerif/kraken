/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Walk.kissat_walk_enter_dense
public import LeanQbe.T.Examples.Kissat.Proofs.Walk.Deps
public import LeanQbe.T.Examples.Kissat.Proofs.Walk.EnterDenseHelpers
public import LeanQbe.T.Examples.Kissat.Src.Walk
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.Std.Array
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.ControlComb

/-!
# WP Soundness Proof for `kissat_walk_enter_dense` (`Proofs.Walk.kissat_walk_enter_dense`)

`framecalc.check = true`, `0` `public section`, `0` `Proof.*` imports.
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.canonAddr true
set_option framecalc.normIdx true
set_option framecalc.foldPk true

namespace LeanQbe.T.Examples.Kissat.Proofs.Walk

open Std.Sat
open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.FC
open scoped LeanQbe.T.FC
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Arena
open LeanQbe.T.Examples.Kissat.Spec.Collect
open LeanQbe.T.Examples.Kissat.Spec.Dense
open LeanQbe.T.Examples.Kissat.Spec.Forward
open LeanQbe.T.Examples.Kissat.Spec.Walk
open LeanQbe.T.Examples.Kissat.Spec.Watch
open LeanQbe.T.Examples.Kissat.Proofs.Clause
open LeanQbe.T.Examples.Kissat.Proofs.Dense
open LeanQbe.T.Examples.Kissat.Src.Walk

private abbrev WalkEnterDensePost (F_cur : List (List Nat)) (h : FullHdr) (hp : BitVec 64)
    (vs : ArrVals) (R : Mem 64 → Prop) (Q : Post []) : Prop :=
  ∀ (wlen' wu' nb' oom' : BitVec 64) (vs' : ArrVals) (m' : Mem 64),
    let h' := walkEnterDenseHdr h wlen' wu' nb' oom'
    WalkHdrBounds h' →
    ArrLensOk h' walkEnterDenseArrs vs' →
    (∀ a, a ∉ walkEnterDenseArrs → vs' a = vs a) →
    vs'.values = vs.values →
    vs'.level = vs.level →
    LitMarksClear h'.max_vars.toNat vs'.lit_mark →
    BinOnlyWatchesInv F_cur h'.cur_vars.toNat h'.wlen.toNat vs'.watch_vec vs'.watch_stk →
    (Eq (h'.At hp) ⋆ ArrSet h' walkEnterDenseArrs vs' ⋆ R) m' →
    Q () m'

private theorem walk_enter_dense_ovf_flush {Γ : Env} {Q : Post []} {X : XPost}
    {h h1 : FullHdr} {F_cur : List (List Nat)} {hp wlen1 wu1 : BitVec 64}
    {vs vs1 : ArrVals} {lmE : List (BitVec 8)} {scrE : List (BitVec 32)}
    {R : Mem 64 → Prop} {mE : Mem 64}
    (hFlush' : ∀ xs m Q X, flushBinaryWatchesEnterDenseSpec xs m Q X →
      Γ "kissat_flush_binary_watches" [i64] [] xs m Q X)
    (h1_eq : h1 = (h.set_wlen wlen1).set_wusable wu1)
    (h1_arr : h1.values = h.values ∧ h1.lit_mark = h.lit_mark ∧ h1.level = h.level ∧
      h1.watch_vec = h.watch_vec ∧ h1.watch_stk = h.watch_stk ∧
      h1.wsort = h.wsort ∧ h1.scratch_buf = h.scratch_buf ∧ h1.flags = h.flags)
    (h1_dm : h1.dense_mode = 0#64) (h1_cv : h1.cur_vars = h.cur_vars)
    (h1_al : h1.arena_len = h.arena_len) (h1_wl : h1.wlen = wlen1)
    (hmw1_w : WatchesInv F_cur h.cur_vars.toNat h.arena_len.toNat wlen1.toNat
      vs1.arena vs1.watch_vec vs1.watch_stk)
    (hbd1 : WalkHdrBounds h1) (hlen1 : ArrLensOk h1 walkEnterDenseArrs vs1)
    (hun1 : ∀ a, a ∉ watchPushArrs → vs1 a = vs a)
    (hlm_len : vs1.lit_mark.length = 2 * h1.max_vars.toNat)
    (hscr_len : vs1.scratch_buf.length = h1.scratch_cap.toNat)
    (hlmE : lmE.length = 2 * h1.max_vars.toNat)
    (hscrE : scrE.length = h1.scratch_cap.toNat)
    (hlm_E : LitMarksClear h1.max_vars.toNat lmE)
    (hmE : EnterDenseUnfMem h1 h hp vs1 lmE vs1.watch_vec vs1.watch_stk scrE R mE)
    (hQ : WalkEnterDensePost F_cur h hp vs R Q) :
    wp Γ Q X (Expr.call (as := [i64]) (bs := []) "kissat_flush_binary_watches"
      (Arg.var hp, ()) fun _ => .ret ()) mE := by
  let vsE := ((vs1.set .lit_mark lmE).set .watch_vec vs1.watch_vec).set
    .watch_stk vs1.watch_stk |>.set .scratch_buf scrE
  have hunE : ∀ a, a ∉ walkEnterDenseArrs → vsE a = vs a := by
    intro a ha
    have h1a : vsE a = vs1 a := by
      cases a <;> first | rfl | exact absurd (by decide) ha
    exact h1a.trans (hun1 a (fun hp' => ha (watchPushArrs_sub_enterDense hp')))
  have hmEf := enterDenseMem_fold h1_arr hmE
  have hmwE : ModeWatchesInv F_cur h1.cur_vars.toNat h1.arena_len.toNat
      h1.wlen.toNat h1.dense_mode vs1.arena vs1.watch_vec vs1.watch_stk := by
    rw [h1_cv, h1_al, h1_wl, h1_dm]; exact hmw1_w
  have hlenEf : ArrLensOk h1 walkEnterDenseArrs vsE := by
    intro a ha
    cases a with
    | lit_mark =>
      change lmE.length = expectedArrLen h1 .lit_mark
      rw [hlmE, ← hlm_len]; exact hlen1 .lit_mark ha
    | scratch_buf =>
      change scrE.length = expectedArrLen h1 .scratch_buf
      rw [hscrE, ← hscr_len]; exact hlen1 .scratch_buf ha
    | _ => exact hlen1 _ ha
  refine wp_call_of_spec _ _ (hFlush' (hp, ()) mE _ X
    ⟨h1, F_cur, _, R, hbd1, hlenEf, hmwE, hmEf, ?_⟩)
  intro wlen2 wu2 nb2 vs2 m2
  dsimp only
  intro hbd2 hlen2 hun2 hbin2 hm2
  have hspec_eq : collectFlushHdr h1 wlen2 wu2 nb2 =
      walkEnterDenseHdr h wlen2 wu2 nb2 h.oom := by subst h1_eq; cases h; rfl
  have hun2' : ∀ a, a ∉ walkEnterDenseArrs → vs2 a = vs a := fun a ha =>
    (hun2 a (fun hwp => ha (by
      rcases List.mem_cons.mp hwp with rfl | hwp'
      · decide
      · exact watchPushArrs_sub_enterDense hwp'))).trans (hunE a ha)
  have hva2 : vs2.values = vs.values := by
    change vs2.get .values = vs.get .values
    rw [hun2 .values (by decide)]; exact hun1 .values (by decide)
  have hlv2 : vs2.level = vs.level := by
    change vs2.get .level = vs.get .level
    rw [hun2 .level (by decide)]; exact hun1 .level (by decide)
  have hlm2 : LitMarksClear
      (walkEnterDenseHdr h wlen2 wu2 nb2 h.oom).max_vars.toNat vs2.lit_mark := by
    rw [show (walkEnterDenseHdr h wlen2 wu2 nb2 h.oom).max_vars = h1.max_vars from by
        subst h1_eq; cases h; rfl,
      show vs2.lit_mark = lmE from hun2 .lit_mark (by decide)]
    exact hlm_E
  rw [hspec_eq] at hbd2 hlen2 hbin2 hm2
  exact hQ wlen2 wu2 nb2 h.oom vs2 m2 hbd2 hlen2 hun2' hva2 hlv2 hlm2 hbin2 hm2

private theorem walk_enter_dense_finish_push {Γ : Env} {Q : Post []} {X : XPost}
    {h h1 : FullHdr} {F_cur : List (List Nat)} {hp wlen1 wu1 nb : BitVec 64}
    {vs vs1 : ArrVals} {lmE : List (BitVec 8)} {wvecZ wstkZ scrE : List (BitVec 32)}
    {R : Mem 64 → Prop} {mZ2 : Mem 64}
    (hPush' : ∀ xs m Q X, pushWatchEnterDenseSpec xs m Q X →
      Γ "kissat_push_watch" [i64, i32, i32, i32, i32] [.bool] xs m Q X)
    (h1_eq : h1 = (h.set_wlen wlen1).set_wusable wu1)
    (h1_cv : h1.cur_vars = h.cur_vars) (h1_mx : h1.max_vars = h.max_vars)
    (hmx : h1.max_vars.toNat < 2 * dimacsBound) (hcv : h1.cur_vars.toNat ≤ h1.max_vars.toNat)
    (hbd1 : WalkHdrBounds h1) (hlen1 : ArrLensOk h1 walkEnterDenseArrs vs1)
    (hun1 : ∀ a, a ∉ watchPushArrs → vs1 a = vs a)
    (hlm_len : vs1.lit_mark.length = 2 * h1.max_vars.toNat)
    (hwv_len : vs1.watch_vec.length = 4 * h1.max_vars.toNat)
    (hscr_len : vs1.scratch_buf.length = h1.scratch_cap.toNat)
    (hwcap_pos : 0 < h1.wcap.toNat) (hwstkZ_len : wstkZ.length = vs1.watch_stk.length)
    (hlmE : lmE.length = 2 * h1.max_vars.toNat) (hwvecZ : wvecZ.length = 4 * h1.max_vars.toNat)
    (hscrE : scrE.length = h1.scratch_cap.toNat) (hnbE : nb.toNat ≤ h1.scratch_cap.toNat / 2)
    (hlm_E : LitMarksClear h1.max_vars.toNat lmE)
    (hpairsE : PairsOk F_cur h1.cur_vars.toNat scrE nb.toNat)
    (hz_all : ∀ j < 4 * h1.cur_vars.toNat, wvecZ[j]?.getD 0#32 = 0#32)
    (hmZ2w : EnterDenseUnfMem (((h1.set_wlen 1#64).set_wusable 0#64).set_num_binary nb)
      h hp vs1 lmE wvecZ wstkZ scrE R mZ2)
    (hQ : WalkEnterDensePost F_cur h hp vs R Q) :
    wp Γ Q X (enterDensePushExpr hp h.scratch_buf nb) mZ2 := by
  subst h1_eq
  let h1 := (h.set_wlen wlen1).set_wusable wu1
  let h1w := ((h1.set_wlen 1#64).set_wusable 0#64).set_num_binary nb
  let h2 := walkEnterDenseHdr h 1#64 0#64 nb h.oom
  have h2_eq : h1w = h2 := by cases h; rfl
  let vs2 := ((vs1.set .lit_mark lmE).set .watch_vec wvecZ).set
    .watch_stk wstkZ |>.set .scratch_buf scrE
  have hmZ2' : EnterDenseMem h2 hp vs2 R mZ2 := by
    have h2_arr : h1w.values = h.values ∧ h1w.lit_mark = h.lit_mark ∧
        h1w.level = h.level ∧ h1w.watch_vec = h.watch_vec ∧
        h1w.watch_stk = h.watch_stk ∧ h1w.wsort = h.wsort ∧
        h1w.scratch_buf = h.scratch_buf ∧ h1w.flags = h.flags := by
      cases h; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    rw [← h2_eq]; exact enterDenseMem_fold h2_arr hmZ2w
  have hbd2 : WalkHdrBounds h2 :=
    { dense :=
        { max_vars_lt := by cases h; exact hbd1.dense.max_vars_lt
          arena_cap_lt := by cases h; exact hbd1.dense.arena_cap_lt
          wcap_lt := by cases h; exact hbd1.dense.wcap_lt
          cur_vars_le := by cases h; exact hbd1.dense.cur_vars_le
          arena_len_le := by cases h; exact hbd1.dense.arena_len_le
          wlen_le := by cases h; exact Nat.succ_le_of_lt hwcap_pos
          trail_end_le := by cases h; exact hbd1.dense.trail_end_le
          propagated_le := by cases h; exact hbd1.dense.propagated_le }
      scratch_cap_lt := by cases h; exact hbd1.scratch_cap_lt }
  have hlen2 : ArrLensOk h2 walkEnterDenseArrs vs2 := by
    have hcfg12 : h1.CfgEq h2 := by cases h; rfl
    intro a ha
    cases a with
    | lit_mark =>
      change lmE.length = expectedArrLen h2 .lit_mark
      rw [hlmE, ← hlm_len]; exact arrLensOk_congr_hdr hcfg12 hlen1 .lit_mark ha
    | watch_vec =>
      change wvecZ.length = expectedArrLen h2 .watch_vec
      rw [hwvecZ, ← hwv_len]; exact arrLensOk_congr_hdr hcfg12 hlen1 .watch_vec ha
    | watch_stk =>
      change wstkZ.length = expectedArrLen h2 .watch_stk
      rw [hwstkZ_len]; exact arrLensOk_congr_hdr hcfg12 hlen1 .watch_stk ha
    | scratch_buf =>
      change scrE.length = expectedArrLen h2 .scratch_buf
      rw [hscrE, ← hscr_len]; exact arrLensOk_congr_hdr hcfg12 hlen1 .scratch_buf ha
    | _ => exact arrLensOk_congr_hdr hcfg12 hlen1 _ ha
  have hbin2 : BinOnlyWatchesInv F_cur h2.cur_vars.toNat h2.wlen.toNat wvecZ wstkZ := by
    rw [show h2.cur_vars = h1.cur_vars from by cases h; rfl,
      show h2.wlen = 1#64 from by cases h; rfl]
    exact binOnlyWatchesInv_of_zero (Nat.le_refl 1) hz_all
  have hun2 : ∀ a, a ∉ walkEnterDenseArrs → vs2 a = vs a := by
    intro a ha
    have h1a : vs2 a = vs1 a := by
      cases a <;> first | rfl | exact absurd (by decide) ha
    exact h1a.trans (hun1 a (fun hwp => ha (watchPushArrs_sub_enterDense hwp)))
  have hlm_E' : LitMarksClear h.max_vars.toNat lmE := by
    rw [← h1_mx]; exact hlm_E
  have hbin2' : BinOnlyWatchesInv F_cur h.cur_vars.toNat 1 wvecZ wstkZ := by
    rw [← h1_cv]; exact hbin2
  have hscrE' : scrE.length = h.scratch_cap.toNat := by
    rw [show h.scratch_cap = h1.scratch_cap from by cases h; rfl]; exact hscrE
  exact walk_enter_dense_push_wp hPush' hbd2 hlen2 hun2
    (hun1 .values (by decide)) (hun1 .level (by decide))
    rfl rfl hlm_E' hbin2' hscrE'
    (by rw [show h.scratch_cap = h1.scratch_cap from by cases h; rfl]; exact hnbE)
    (by rw [show h.cur_vars = h1.cur_vars from by cases h; rfl]; exact hpairsE)
    (by rw [show h.max_vars = h1.max_vars from by cases h; rfl]; exact hmx)
    (by rw [show h.cur_vars = h1.cur_vars from by cases h; rfl,
      show h.max_vars = h1.max_vars from by cases h; rfl]; exact hcv)
    hmZ2' hQ

public theorem kissat_walk_enter_dense_wp (Γ : Env)
    (hFwd : Γ.Has "kissat_forward_flush_large" forwardFlushLargeSpec)
    (hFlush : Γ.Has "kissat_flush_binary_watches" Spec.Collect.flushBinaryWatchesSpec)
    (hPush : Γ.Has "kissat_push_watch" Spec.Watch.pushWatchSpec) :
    ∀ a m Q X, walkEnterDenseSpec a m Q X →
      Func.wp Γ kissat_walk_enter_dense_body a m Q X := by
  rintro ⟨hp, ⟨⟩⟩ m Q X ⟨h, F_cur, vs, R, hb, hlen, hdm, hmw, hlm, hm, hQ⟩
  have hFwd' := forwardFlushLargeEnterDenseSpec_of_spec hFwd
  have hFlush' := flushBinaryWatchesEnterDenseSpec_of_spec hFlush
  have hPush' := pushWatchEnterDenseSpec_of_spec hPush
  have hmx := hb.dense.max_vars_lt; unfold dimacsBound at hmx
  have hcv := hb.dense.cur_vars_le
  have hwc := hb.dense.wcap_lt; unfold dimacsBound at hwc
  have hsc := hb.scratch_cap_lt; unfold dimacsBound at hsc
  sym =>
    fsteps_nogrp
    · ftactic =>
        have hnl0 : (h.cur_vars <<< (1#64 : BitVec 64)).toNat = 2 * h.cur_vars.toNat := by
          change (h.cur_vars <<< (1#64 : BitVec 64).toNat).toNat = _
          rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq,
            show (1#64 : BitVec 64).toNat = 1 from rfl, Nat.mod_eq_of_lt (by omega)]; omega
        have hcv0_eq : h.cur_vars.toNat = 0 := by
          have h0 : h.cur_vars <<< BitVec.signExtend 64 1#32 = 0#64 := by assumption
          have h0n := congrArg BitVec.toNat h0
          change (h.cur_vars <<< (1#64 : BitVec 64)).toNat = 0 at h0n
          rw [hnl0] at h0n; omega
        have hmw_w : WatchesInv F_cur h.cur_vars.toNat h.arena_len.toNat h.wlen.toNat
            vs.arena vs.watch_vec vs.watch_stk := by
          simpa only [ModeWatchesInv, hdm, ↓reduceIte] using hmw
        have hbin : BinOnlyWatchesInv F_cur h.cur_vars.toNat h.wlen.toNat
            vs.watch_vec vs.watch_stk :=
          ⟨hmw_w.layout, fun l hl => by omega⟩
        have hm' : (Eq ((walkEnterDenseHdr h h.wlen h.wusable h.num_binary h.oom).At hp) ⋆
            ArrSet (walkEnterDenseHdr h h.wlen h.wusable h.num_binary h.oom)
              walkEnterDenseArrs vs ⋆ R) m := by
          rwa [show walkEnterDenseHdr h h.wlen h.wusable h.num_binary h.oom = h from by
            cases h; rfl]
        exact hQ h.wlen h.wusable h.num_binary h.oom vs m hb hlen (fun _ _ => rfl) rfl rfl
          hlm hbin hm'
    · ftactic =>
        have hmw_w : WatchesInv F_cur h.cur_vars.toNat h.arena_len.toNat h.wlen.toNat
            vs.arena vs.watch_vec vs.watch_stk := by
          simpa only [ModeWatchesInv, hdm, ↓reduceIte] using hmw
        refine wp_call_of_spec _ _ (hFwd' (hp, ()) m _ X ⟨h, vs, R, hb, hlen, hmw_w.layout, hm, ?_⟩)
        intro wlen1 wu1 vs1 m1
        dsimp only
        intro hbd1 hlen1 hun1 hlay1 hnil1 hmw1 hm1
        let h1 := (h.set_wlen wlen1).set_wusable wu1
        have h1_dm : h1.dense_mode = 0#64 := by cases h; exact hdm
        have h1_cv : h1.cur_vars = h.cur_vars := by cases h; rfl
        have h1_mx : h1.max_vars = h.max_vars := by cases h; rfl
        have h1_al : h1.arena_len = h.arena_len := by cases h; rfl
        have h1_wl : h1.wlen = wlen1 := by cases h; rfl
        rw [← h1_cv] at hcv
        rw [← h1_mx] at hmx hcv
        have hmw1_w : WatchesInv F_cur h.cur_vars.toNat h.arena_len.toNat wlen1.toNat
            vs1.arena vs1.watch_vec vs1.watch_stk := by
          have := hmw1 F_cur h.arena_len.toNat vs1.arena (by
            rw [show vs1.arena = vs.arena from hun1 .arena (by decide)]; exact hmw)
          simpa only [ModeWatchesInv, hdm, ↓reduceIte] using this
        have hbin1 : BinOnlyWatchesInv F_cur h.cur_vars.toNat wlen1.toNat
            vs1.watch_vec vs1.watch_stk :=
          ⟨hlay1, fun l hl => binOnlyWatchSliceOk_of_watchSliceOk (hmw1_w.slices l hl) (hnil1 l hl)⟩
        clear hm
        sym =>
          fsteps_nogrp
          · ftactic =>
              have hun1' : ∀ a, a ∉ walkEnterDenseArrs → vs1 a = vs a :=
                fun a ha => hun1 a (fun hp' => ha (watchPushArrs_sub_enterDense hp'))
              have hva1 : vs1.values = vs.values := hun1 .values (by decide)
              have hlv1 : vs1.level = vs.level := hun1 .level (by decide)
              have hlm1 : LitMarksClear h1.max_vars.toNat vs1.lit_mark := by
                rw [h1_mx, show vs1.lit_mark = vs.lit_mark from hun1 .lit_mark (by decide)]
                exact hlm
              have hbin1' : BinOnlyWatchesInv F_cur h1.cur_vars.toNat h1.wlen.toNat
                  vs1.watch_vec vs1.watch_stk := by
                rw [h1_cv, h1_wl]; exact hbin1
              have hspec_eq : (h.set_wlen wlen1).set_wusable wu1 =
                  walkEnterDenseHdr h wlen1 wu1 h.num_binary h.oom := by cases h; rfl
              rw [hspec_eq] at hbd1 hlen1 hm1
              have hhlm : LitMarksClear
                  (walkEnterDenseHdr h wlen1 wu1 h.num_binary h.oom).max_vars.toNat
                  vs1.lit_mark := by rw [← hspec_eq]; exact hlm1
              have hhbin : BinOnlyWatchesInv F_cur
                  (walkEnterDenseHdr h wlen1 wu1 h.num_binary h.oom).cur_vars.toNat
                  (walkEnterDenseHdr h wlen1 wu1 h.num_binary h.oom).wlen.toNat
                  vs1.watch_vec vs1.watch_stk := by rw [← hspec_eq]; exact hbin1'
              exact hQ wlen1 wu1 h.num_binary h.oom vs1 m1 hbd1 hlen1 hun1' hva1 hlv1 hhlm
                hhbin hm1
          · ftactic =>
              have h1_arr : h1.values = h.values ∧ h1.lit_mark = h.lit_mark ∧ h1.level = h.level ∧
                  h1.watch_vec = h.watch_vec ∧ h1.watch_stk = h.watch_stk ∧
                  h1.wsort = h.wsort ∧ h1.scratch_buf = h.scratch_buf ∧ h1.flags = h.flags := by
                cases h; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
              have hm1u := enterDenseMem_unfold h1_arr hm1
              have hvals_len : vs1.values.length = 2 * h1.max_vars.toNat :=
                hlen1 .values (by decide)
              have hlm_len : vs1.lit_mark.length = 2 * h1.max_vars.toNat :=
                hlen1 .lit_mark (by decide)
              have hwv_len : vs1.watch_vec.length = 4 * h1.max_vars.toNat :=
                hlen1 .watch_vec (by decide)
              have hws_len : vs1.watch_stk.length = h1.wcap.toNat := hlen1 .watch_stk (by decide)
              have hscr_len : vs1.scratch_buf.length = h1.scratch_cap.toNat :=
                hlen1 .scratch_buf (by decide)
              have hwcap_pos : 0 < h1.wcap.toNat := by
                have hne : h1.wcap ≠ 0#64 := by assumption
                exact Nat.pos_of_ne_zero fun h0 => hne (BitVec.eq_of_toNat_eq (by simpa using h0))
              have hlm1_clr : LitMarksClear h1.max_vars.toNat vs1.lit_mark := by
                rw [h1_mx, show vs1.lit_mark = vs.lit_mark from hun1 .lit_mark (by decide)]
                exact hlm
              have hscap_pairs : (h1.scratch_cap >>> (1 : Nat)).toNat =
                  h1.scratch_cap.toNat / 2 := by
                rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
              have h2cv1 : (h1.cur_vars <<< (1 : Nat)).toNat = 2 * h1.cur_vars.toNat := by
                rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by omega)]; omega
              sym =>
                fsteps_nogrp
                ftactic =>
                  refine wp_loop_inv
                    (Inv := fun (nb, ovf, l, ()) mL =>
                      ∃ lmL scrL, lmL.length = 2 * h1.max_vars.toNat ∧
                        scrL.length = h1.scratch_cap.toNat ∧
                        l.toNat ≤ 2 * h1.cur_vars.toNat ∧
                        nb.toNat ≤ h1.scratch_cap.toNat / 2 ∧
                        LitMarksClear h1.max_vars.toNat lmL ∧
                        PairsOk F_cur h1.cur_vars.toNat scrL nb.toNat ∧
                        EnterDenseUnfMem h1 h hp vs1 lmL vs1.watch_vec vs1.watch_stk scrL R mL)
                    (μ := fun (_, ovf, l, ()) _ =>
                      (if ovf then 0 else 1) + (2 * h1.cur_vars.toNat - l.toNat))
                    (fun _ _ => by
                      sym =>
                        fsteps_nogrp
                        ftactic =>
                          exact ⟨vs1.lit_mark, vs1.scratch_buf, hlm_len, hscr_len, Nat.zero_le _,
                            Nat.zero_le _, hlm1_clr,
                            (fun k hk => by change k < 0 at hk; omega), hm1u⟩)
                    (fun _ ⟨nb, ovf, l, ⟨⟩⟩ mL
                        ⟨lmL, scrL, hlmL, hscrL, hl_le, hnb_le, hlm_L, hpairs, hmL⟩ ih => by
                      rw [Blocks.get_here]
                      refine wp_join_group
                        (ts := [])
                        (fun _ mE =>
                          ∃ lmE scrE, lmE.length = 2 * h1.max_vars.toNat ∧
                            scrE.length = h1.scratch_cap.toNat ∧
                            nb.toNat ≤ h1.scratch_cap.toNat / 2 ∧
                            LitMarksClear h1.max_vars.toNat lmE ∧
                            PairsOk F_cur h1.cur_vars.toNat scrE nb.toNat ∧
                            EnterDenseUnfMem h1 h hp vs1 lmE vs1.watch_vec vs1.watch_stk scrE R mE)
                        (fun _ ⟨⟩ mE ⟨lmE, scrE, hlmE, hscrE, hnbE, hlm_E, hpairsE, hmE⟩ => by
                          sym =>
                            fsteps_nogrp
                            · ftactic =>
                                exact walk_enter_dense_ovf_flush hFlush' rfl h1_arr h1_dm h1_cv
                                  h1_al h1_wl hmw1_w hbd1 hlen1 hun1 hlm_len hscr_len hlmE hscrE
                                  hlm_E hmE hQ
                            · ftactic =>
                                refine wp_loop_inv
                                  (Inv := fun (lZ, ()) mZ =>
                                    ∃ wvecZ, wvecZ.length = 4 * h1.max_vars.toNat ∧
                                      lZ.toNat ≤ 2 * h1.cur_vars.toNat ∧
                                      (∀ j < 2 * lZ.toNat, wvecZ[j]?.getD 0#32 = 0#32) ∧
                                      EnterDenseUnfMem h1 h hp vs1 lmE wvecZ vs1.watch_stk
                                        scrE R mZ)
                                  (μ := fun (lZ, ()) _ => 2 * h1.cur_vars.toNat - lZ.toNat)
                                  (fun _ _ => by
                                    sym =>
                                      fsteps_nogrp
                                      ftactic =>
                                        exact ⟨vs1.watch_vec, hwv_len, Nat.zero_le _,
                                          (fun j hj => by change j < 0 at hj; omega), hmE⟩)
                                  (fun _ ⟨lZ, ⟨⟩⟩ mZ ⟨wvecZ, hwvecZ, hlZ_le, hzZ, hmZ⟩ ihZ => by
                                    rw [Blocks.get_here]
                                    sym =>
                                      fsteps_nogrp
                                      · ftactic =>
                                          have hne_l : lZ.toNat < 2 * h1.cur_vars.toNat := by
                                            have hc : lZ.toNat < 2 * h.cur_vars.toNat := by
                                              assumption
                                            rw [← h1_cv] at hc; exact hc
                                          have hsh : (lZ <<< (1 : Nat)).toNat = 2 * lZ.toNat := by
                                            rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq,
                                              Nat.mod_eq_of_lt (by omega)]; omega
                                          have hsh_bv :
                                              lZ <<< (1 : Nat) = BitVec.ofNat 64 (2 * lZ.toNat) :=
                                            BitVec.eq_of_toNat_eq (by
                                              rw [hsh, BitVec.toNat_ofNat,
                                                Nat.mod_eq_of_lt (by omega)])
                                          have hl0 : 2 * lZ.toNat < wvecZ.length := by
                                            rw [hwvecZ]; omega
                                          have hl1 : 2 * lZ.toNat + 1 < wvecZ.length := by
                                            rw [hwvecZ]; omega
                                          rw [hsh_bv]
                                          sym =>
                                            fsteps_nogrp
                                            ftactic =>
                                              rw [hsh_bv]
                                              sym =>
                                                fsteps_nogrp
                                                · ftactic =>
                                                    have hcv1' : (lZ + 1).toNat = lZ.toNat + 1 :=
                                                      bv64_add1_lt hne_l (by omega)
                                                    rw [hcv1']; omega
                                                · ftactic =>
                                                    rename_i pk1 hw1_eq hw1_len hm1 mZ1
                                                      wvec2 hw2_eq hw2_len hmZ1
                                                    have hcv1' : (lZ + 1).toNat = lZ.toNat + 1 :=
                                                      bv64_add1_lt hne_l (by omega)
                                                    have hwv2_len :
                                                        wvec2.length = 4 * h1.max_vars.toNat := by
                                                      rw [hw2_len, hw1_len, hwvecZ]
                                                    have hw2_set :
                                                        wvec2 = (wvecZ.set (2 * lZ.toNat) 0#32).set
                                                          (2 * lZ.toNat + 1) 0#32 := by
                                                      rw [hw2_eq, hw1_eq]
                                                    have hz1 : ∀ j < 2 * (lZ + 1).toNat,
                                                        wvec2[j]?.getD 0#32 = 0#32 := by
                                                      intro j hj
                                                      rw [hcv1'] at hj
                                                      rw [hw2_set]
                                                      by_cases hj1 : j = 2 * lZ.toNat + 1
                                                      · subst hj1
                                                        rw [List.getElem?_set_self
                                                          (by simp [hwvecZ]; omega)]
                                                        rfl
                                                      · rw [List.getElem?_set_ne (by omega)]
                                                        by_cases hj0 : j = 2 * lZ.toNat
                                                        · subst hj0
                                                          rw [List.getElem?_set_self (by omega)]
                                                          rfl
                                                        · rw [List.getElem?_set_ne (by omega)]
                                                          exact hzZ j (by omega)
                                                    exact ⟨wvec2, hwv2_len, by rw [hcv1']; omega,
                                                      hz1, enterDenseUnfMem_of_right hmZ1⟩
                                      · ftactic =>
                                          have hlZ_ge : 2 * h1.cur_vars.toNat ≤ lZ.toNat := by
                                            have h2cv0 : (h.cur_vars <<< (1 : Nat)).toNat =
                                                2 * h.cur_vars.toNat := by
                                              rw [← h1_cv]; exact h2cv1
                                            rw [h1_cv]; simp only [h2cv0] at *; omega
                                          have hz_all :
                                              ∀ j < 4 * h1.cur_vars.toNat,
                                                wvecZ[j]?.getD 0#32 = 0#32 := fun j hj =>
                                            hzZ j (by omega)
                                          have hws_pos : 0 < vs1.watch_stk.length := by
                                            rw [hws_len]; exact hwcap_pos
                                          sym =>
                                            fsteps_nogrp
                                            ftactic =>
                                              rename_i wstkZ hwstkZ_eq hwstkZ_len _ _ _ _ _ mZ2
                                                hmZ2
                                              exact walk_enter_dense_finish_push hPush' rfl h1_cv
                                                h1_mx hmx hcv hbd1 hlen1 hun1 hlm_len hwv_len
                                                hscr_len hwcap_pos hwstkZ_len hlmE hwvecZ hscrE
                                                hnbE hlm_E hpairsE hz_all
                                                (by unfold EnterDenseUnfMem
                                                    simpa only [FullHdr.At, sep_assoc] using hmZ2)
                                                hQ))
                        (fun _ _ => by
                          sym =>
                            fsteps_nogrp
                            · ftactic => exact ⟨lmL, scrL, hlmL, hscrL, hnb_le, hlm_L, hpairs, hmL⟩
                            · ftactic =>
                                have hl_lt : l.toNat < 2 * h1.cur_vars.toNat := by
                                  have hc : l.toNat < 2 * h.cur_vars.toNat := by assumption
                                  rw [← h1_cv] at hc; exact hc
                                have hsh_l : (l <<< (1 : Nat)).toNat = 2 * l.toNat := by
                                  rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq,
                                    Nat.mod_eq_of_lt (by omega)]; omega
                                have hsh_l_bv : l <<< (1 : Nat) = BitVec.ofNat 64 (2 * l.toNat) :=
                                  BitVec.eq_of_toNat_eq (by
                                    rw [hsh_l, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)])
                                have hl2_0 : 2 * l.toNat < vs1.watch_vec.length := by
                                  rw [hwv_len]; omega
                                have hl2_1 : 2 * l.toNat + 1 < vs1.watch_vec.length := by
                                  rw [hwv_len]; omega
                                rw [hsh_l_bv]
                                sym =>
                                  fsteps_nogrp
                                  ftactic =>
                                    rw [hsh_l_bv]
                                    sym =>
                                      fsteps_nogrp
                                      ftactic =>
                                        refine wp_join_group
                                          (ts := [i64, .bool])
                                          (fun (nb', ovf', ()) mJ =>
                                            ∃ lmJ scrJ, lmJ.length = 2 * h1.max_vars.toNat ∧
                                              scrJ.length = h1.scratch_cap.toNat ∧
                                              nb'.toNat ≤ h1.scratch_cap.toNat / 2 ∧
                                              LitMarksClear h1.max_vars.toNat lmJ ∧
                                              PairsOk F_cur h1.cur_vars.toNat scrJ nb'.toNat ∧
                                              EnterDenseUnfMem h1 h hp vs1 lmJ vs1.watch_vec
                                                vs1.watch_stk scrJ R mJ)
                                          ?_ ?_
                                        · intro _ ⟨nb', ovf', ⟨⟩⟩ mJ
                                              ⟨lmJ, scrJ, hlmJ, hscrJ, hnbJ, hlm_J, hpairsJ, hmJ⟩
                                          rw [Blocks.get_here]
                                          sym =>
                                            fsteps_nogrp
                                            · ftactic =>
                                                have hl1_eq : (l + 1).toNat = l.toNat + 1 :=
                                                  bv64_add1_lt hl_lt (by omega)
                                                have hovf_f : ovf = false := by assumption
                                                rw [hl1_eq, hovf_f]
                                                cases ovf' <;> simp <;> omega
                                            · ftactic =>
                                                have hl1_eq : (l + 1).toNat = l.toNat + 1 :=
                                                  bv64_add1_lt hl_lt (by omega)
                                                exact ⟨lmJ, scrJ, hlmJ, hscrJ,
                                                  by rw [hl1_eq]; omega, hnbJ, hlm_J, hpairsJ, hmJ⟩
                                        · intro _ hJif
                                          sym =>
                                            fsteps_nogrp
                                            · ftactic =>
                                                have hlay_b := hbin1.layout.bounds l.toNat hl_lt
                                                have hoff_eq : watchOff vs1.watch_vec l.toNat =
                                                    (vs1.watch_vec[2 * l.toNat]'hl2_0).toNat := by
                                                  simp only [watchOff,
                                                    List.getElem?_eq_getElem hl2_0,
                                                    Option.getD_some]
                                                have hsz_eq : watchSize vs1.watch_vec l.toNat =
                                                    (vs1.watch_vec[2 * l.toNat + 1]'hl2_1).toNat :=
                                                  by simp only [watchSize,
                                                    List.getElem?_eq_getElem hl2_1,
                                                    Option.getD_some]
                                                have hend_le :
                                                    (vs1.watch_vec[2 * l.toNat]'hl2_0).toNat +
                                                      (vs1.watch_vec[2 * l.toNat + 1]'hl2_1).toNat ≤
                                                      wlen1.toNat := by
                                                  rw [← hoff_eq, ← hsz_eq]; exact hlay_b
                                                have hwlen_le : wlen1.toNat ≤ h1.wcap.toNat := by
                                                  rw [← h1_wl]; exact hbd1.dense.wlen_le
                                                have hwcap_lt : h1.wcap.toNat < 2 * 2 ^ 28 := by
                                                  rw [show h1.wcap = h.wcap from by cases h; rfl]
                                                  exact hwc
                                                have hoff_64 :
                                                    ((vs1.watch_vec[2 * l.toNat]'hl2_0).setWidth
                                                        64).toNat =
                                                      (vs1.watch_vec[2 * l.toNat]'hl2_0).toNat := by
                                                  rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt
                                                    (by have :=
                                                          (vs1.watch_vec[2 * l.toNat]'hl2_0).isLt
                                                        omega)]
                                                have hsz_64 :
                                                    ((vs1.watch_vec[2 * l.toNat + 1]'hl2_1).setWidth
                                                        64).toNat =
                                                      (vs1.watch_vec[2 * l.toNat +
                                                        1]'hl2_1).toNat := by
                                                  rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt
                                                    (by have := (vs1.watch_vec[2 * l.toNat +
                                                          1]'hl2_1).isLt
                                                        omega)]
                                                have hslice_l :
                                                    BinOnlyWatchSliceOk F_cur h1.cur_vars.toNat
                                                      vs1.watch_stk l.toNat
                                                      ((vs1.watch_vec[2 * l.toNat]'hl2_0).setWidth
                                                        64).toNat
                                                      ((vs1.watch_vec[2 * l.toNat +
                                                        1]'hl2_1).setWidth 64).toNat := by
                                                  rw [hoff_64, hsz_64, ← hoff_eq, ← hsz_eq, h1_cv]
                                                  exact hbin1.slices l.toNat hl_lt
                                                exact walk_enter_dense_scan_slice_wp hJif
                                                  (by rw [← h1_cv]; exact h2cv1) hscap_pairs
                                                  hcv hmx hwcap_lt
                                                  (by rw [show h1.scratch_cap = h.scratch_cap from
                                                        by cases h; rfl]
                                                      omega)
                                                  hvals_len hws_len
                                                  (by rw [hoff_64, hsz_64]; omega) rfl
                                                  hlmL hscrL hl_lt hnb_le hlm_L hpairs hslice_l hmL
                                            · ftactic =>
                                                exact ⟨lmL, scrL, hlmL, hscrL, hnb_le, hlm_L,
                                                  hpairs, hmL⟩
                            · ftactic =>
                                exact ⟨lmL, scrL, hlmL, hscrL, hnb_le, hlm_L, hpairs, hmL⟩))

end LeanQbe.T.Examples.Kissat.Proofs.Walk
