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
import LeanQbe.T.Logic.FrameCalcExt.SubExpr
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

private abbrev WatchesPost (hp : BitVec 64) (F_cur : List (List Nat))
    (h0 : FullHdr) (vs0 : ArrVals) (dlen skip_lit : Nat)
    (R : Mem 64 → Prop) (Q : Post [.bool]) : Prop :=
  ∀ (ok : Bool) (wlen' wu' : BitVec 64)
    (wvec' wstk' wsort' : List (BitVec 32)) (m' : Mem 64),
    let h' := (h0.set_wlen wlen').set_wusable wu'
    let vs' := ((vs0.set .watch_vec wvec').set .watch_stk wstk').set .wsort wsort'
    FlushWatchesPost F_cur h0 h' vs0 vs' 0 dlen skip_lit →
    (DelayedFlushMem hp h' vs' ⋆ R) m' → Q (ok, ()) m'

private def WatchesCtx (Γ : Env) (hp : BitVec 64) (F_cur : List (List Nat))
    (h0 : FullHdr) (vs0 : ArrVals) (dlen skip_lit : Nat)
    (R : Mem 64 → Prop) (Q : Post [.bool]) : Prop :=
  Γ.Has "kissat_flush_delayed_slow" flushDelayedSlowSpec ∧
  PropSearchHdrBounds h0 ∧
  ArrLensOk h0 delayedFlushArrs vs0 ∧
  DelayedWatchesOk h0.cur_vars.toNat h0.arena_len.toNat vs0.arena vs0.delayed dlen skip_lit ∧
  WatchesPost hp F_cur h0 vs0 dlen skip_lit R Q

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
    (hpost : WatchesPost hp F_cur h0 vs0 dlen skip_lit R Q)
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

private theorem mul3_lt_pow64 {idx dcap : Nat} (hi : idx ≤ dcap) (hc : dcap < 2 ^ 31) :
    3 * idx < 2 ^ 64 :=
  Nat.lt_of_le_of_lt (Nat.mul_le_mul_left 3 hi)
    (Nat.lt_trans (Nat.mul_lt_mul_of_pos_left hc (by decide : 0 < 3)) (by decide))

private theorem watches_slow_call {hp di : BitVec 64} {F_cur : List (List Nat)}
    {h0 hL : FullHdr} {vs0 : ArrVals} {idx dlen skip_lit : Nat}
    {R : Mem 64 → Prop} {Q : Post [.bool]} {X : XPost}
    {wvec wstk : List (BitVec 32)} {m : Mem 64}
    (hpost : WatchesPost hp F_cur h0 vs0 dlen skip_lit R Q)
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
  have hidx_64 : 3 * idx < 2 ^ 64 :=
    mul3_lt_pow64 (Nat.le_of_lt (Nat.lt_of_lt_of_le hidx_lt hdlen_cap)) hdc_lt32
  refine ⟨F_cur, hL, vsL, idx, dlen, skip_lit, R, hfl.bounds, hfl.lens, hfl.layout,
    bv64_ofNat_toNat hidx_64, hdi, hidx_lt, by rw [hdl_cap]; exact hdlen_cap, hdok_L,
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

/-! ## Boxed Loop Footprint, Pure Arithmetic Bounds & Subexpression Slices -/

private def WatchesHdrBox (hp : BitVec 64) (h0 : FullHdr)
    (wsort : List (BitVec 32)) (R : Mem 64 → Prop) : Mem 64 → Prop :=
  Eq (h0.At hp) ⋆ (array (t := i32) h0.wsort wsort ⋆ R)

private abbrev WatchesFastMem (hp : BitVec 64) (h0 : FullHdr)
    (wvec wstk wsort del : List (BitVec 32)) (R : Mem 64 → Prop) : Mem 64 → Prop :=
  array (t := i32) h0.watch_vec wvec ⋆
    (array (t := i32) h0.watch_stk wstk ⋆
      (array (t := i32) h0.delayed del ⋆ WatchesHdrBox hp h0 wsort R))

fc_unfold WatchesFastMem

private theorem perm_flush_to_fast {A B C D E F : Mem 64 → Prop} {m : Mem 64}
    (hm : (A ⋆ (B ⋆ (C ⋆ (D ⋆ (E ⋆ F))))) m) :
    (B ⋆ (C ⋆ (E ⋆ (A ⋆ (D ⋆ F))))) m := by
  framecalc

private theorem perm3_21 {A B C : Mem 64 → Prop} {m : Mem 64}
    (hm : (A ⋆ (B ⋆ C)) m) : (B ⋆ (A ⋆ C)) m := by
  framecalc

private theorem perm4_3 {A B C D : Mem 64 → Prop} {m : Mem 64}
    (hm : (A ⋆ (B ⋆ (C ⋆ D))) m) : (C ⋆ (A ⋆ (B ⋆ D))) m := by
  framecalc

private theorem bv64_add1_eq_lt {w : BitVec 64} {n : Nat}
    (h1 : w.toNat + 1 < n) (hn : n < 2 ^ 61) :
    (w + 1#64).toNat = w.toNat + 1 ∧ (w + 1#64).toNat < n := by
  have heq : (w + 1#64).toNat = w.toNat + 1 :=
    bv64_add1_toNat (Nat.lt_trans h1 (Nat.lt_trans hn (by decide)))
  exact ⟨heq, heq.symm ▸ h1⟩

private theorem bv64_u32_add_eq {a b : BitVec 32} :
    (BitVec.setWidth 64 a + BitVec.setWidth 64 b).toNat = a.toNat + b.toNat := by
  have ha : a.toNat < 2 ^ 64 := Nat.lt_trans a.isLt (by decide)
  have hb : b.toNat < 2 ^ 64 := Nat.lt_trans b.isLt (by decide)
  have hab : a.toNat + b.toNat < 2 ^ 64 :=
    Nat.lt_trans (Nat.add_lt_add a.isLt b.isLt) (by decide)
  simp only [BitVec.toNat_add, BitVec.toNat_setWidth,
    Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb, Nat.mod_eq_of_lt hab]

private theorem del_idx3_bounds {idx dcap len : Nat}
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
  have h3i : (BitVec.ofNat 64 (3 * idx)).toNat = 3 * idx :=
    bv64_ofNat_toNat (Nat.lt_trans h0 (Nat.lt_trans hlt61 (by decide)))
  have h3i_1 : (BitVec.ofNat 64 (3 * idx) + 1#64).toNat = 3 * idx + 1 := by
    rw [(bv64_add1_eq_lt (w := BitVec.ofNat 64 (3 * idx)) (h3i.symm ▸ h1) hlt61).1, h3i]
  have h3i_2 : (BitVec.ofNat 64 (3 * idx) + 2#64).toNat = 3 * idx + 2 := by
    rw [BitVec.toNat_add, h3i]
    exact Nat.mod_eq_of_lt (Nat.lt_trans h2 (Nat.lt_trans hlt61 (by decide)))
  exact ⟨h0, h1, h2, hlt61, h3i, h3i_1, h3i_2⟩

private theorem wvec_idx2_bounds {rw mv len : Nat}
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

private theorem wstk_len_lt61 {len wcap : Nat} (hlen : len = wcap) (hwc : wcap < 2 ^ 31) :
    len < 2 ^ 61 :=
  Nat.lt_trans (hlen ▸ hwc) (by decide)

private c0_subexpr_slice! wEntry from kissat_flush_delayed_watches_body at []
  cut [kBody at [to_group]]
private c0_subexpr wBody from kissat_flush_delayed_watches_body at [to_group]
private c0_subexpr! wLoop from wBody at [body 0]
private c0_subexpr_slice! wLoopHead from wLoop at []
  cut [kIn at [to_jnz, jnzT], kOut at [to_jnz, jnzF]]
private c0_subexpr wInLoop from wLoop at [to_jnz, jnzT]
private c0_subexpr wExit from wLoop at [to_jnz, jnzF]
private c0_subexpr_slice! wLoadEntry from wInLoop at []
  cut [kDisp at [to_group]]
private c0_subexpr_slice! wLoadDel from wLoadEntry at []
  cut [kWv at [to_load 3, loadSkip]]
private c0_subexpr wLoadWvec from wLoadEntry at [to_load 3, loadSkip]
private c0_subexpr wDisp from wInLoop at [to_group]
private c0_subexpr_slice! wStoreHdr from wExit at []
  cut [kAfter at [to_store 2, storeSkip]]

private c0_subexpr_slice! wSentinelChk from wDisp at [entry, entry]
  cut [kStore at [to_jnz, jnzT, to_jnz, jnzT, to_jnz, jnzT, to_jnz, jnzT]]
private c0_subexpr_slice! wSentinelPre from wSentinelChk at []
  cut [kLoads at [to_jnz, jnzT, to_jnz, jnzT]]
private c0_subexpr wSentinelLds from wSentinelChk at [to_jnz, jnzT, to_jnz, jnzT]
private c0_subexpr wSentinelSt from wDisp
  at [entry, entry, to_jnz, jnzT, to_jnz, jnzT, to_jnz, jnzT, to_jnz, jnzT]
private c0_subexpr_slice! wSentinelSt1 from wSentinelSt at []
  cut [kSt2 at [to_store 2, storeSkip]]
private c0_subexpr wSentinelWu from wSentinelSt at [to_store 3, storeSkip]

private c0_subexpr_slice! wEndChk from wDisp at [entry, body 0, entry, entry]
  cut [kStore at [to_jnz, jnzT, to_jnz, jnzT, to_jnz, jnzT]]
private c0_subexpr wEndSt from wDisp
  at [entry, body 0, entry, entry, to_jnz, jnzT, to_jnz, jnzT, to_jnz, jnzT]
private c0_subexpr_slice! wEndSt1 from wEndSt at []
  cut [kSt2 at [to_store 2, storeSkip]]
private c0_subexpr wEndSt2 from wEndSt at [to_store 2, storeSkip]
private c0_subexpr_slice! wWvecBump from wEndSt2 at []
  cut [kBump at [to_store, storeSkip]]
private c0_subexpr wAdd2Jump from wEndSt2 at [to_store, storeSkip]

private c0_subexpr_slice! wEmptyChk from wDisp at [entry, body 0, entry, body 0, entry]
  cut [kStore at [to_jnz, jnzT, to_jnz, jnzT, to_jnz, jnzT]]
private c0_subexpr wEmptySt from wDisp
  at [entry, body 0, entry, body 0, entry, to_jnz, jnzT, to_jnz, jnzT, to_jnz, jnzT]
private c0_subexpr_slice! wEmptySt1 from wEmptySt at []
  cut [kSt2 at [to_store 2, storeSkip]]

private c0_subexpr wSlow from wDisp at [entry, body 0, entry, body 0, body 0]
private c0_subexpr wSlowCall from wSlow at [to_store 2, storeSkip]

/-! ## Pure 2-Atom Building-Block Lemmas (Zero `FullHdr` / `ArrVals`) -/

private theorem wWvecBump_wp {Γ : Env} {Q : Post [.bool]} {X : XPost} {ml : Mem 64}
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
    wp Γ Q X (wWvecBump wvecPtr (BitVec.setWidth 64 rw <<< 1#64)
      (BitVec.setWidth 64 sz_bv) kBump) ml := by
  have hrw64_1 := bv64_shl1_u32_add1 rw
  have hrw64_1_bd : (BitVec.setWidth 64 rw <<< 1#64 + 1#64).toNat < wvec.length :=
    hrw64_1.symm ▸ hwv_b1
  have _ := hwv_lt61; have _ := hrw64_1_bd
  unfold wWvecBump
  sym =>
    fsteps_nogrp
    · ftactic =>
        exact hOk _ (by rw [← (by assumption : _ = wvec.set _ _)]; assumption)

private theorem wEndSt1_wp {Γ : Env} {Q : Post [.bool]} {X : XPost} {ml : Mem 64}
    {wstkPtr wlen : BitVec 64} {ow cr : BitVec 32}
    {wstk : List (BitVec 32)} {R_ws : Mem 64 → Prop}
    {kSt2 : Expr Val Cont [.bool]}
    (hws_lt61 : wstk.length < 2 ^ 61) (hwl2_ws : wlen.toNat + 2 ≤ wstk.length)
    (hm : (array (t := i32) wstkPtr wstk ⋆ R_ws) ml)
    (hOk : ∀ (m' : Mem 64),
      let wstk' := (wstk.set wlen.toNat ow).set (wlen.toNat + 1) cr
      (array (t := i32) wstkPtr wstk' ⋆ R_ws) m' →
      wp Γ Q X kSt2 m') :
    wp Γ Q X (wEndSt1 wstkPtr wlen ow cr kSt2) ml := by
  have hwl1_ws : wlen.toNat + 1 < wstk.length := hwl2_ws
  have hwl0_ws : wlen.toNat < wstk.length := Nat.lt_trans (Nat.lt_succ_self _) hwl1_ws
  obtain ⟨hwl1_eq, hwl1_bd⟩ := bv64_add1_eq_lt hwl1_ws hws_lt61
  have _ := hwl0_ws; have _ := hwl1_eq; have _ := hwl1_bd
  unfold wEndSt1
  sym =>
    fsteps_nogrp
    · ftactic =>
        have hws_eq2 : _ = (wstk.set wlen.toNat ow).set (wlen.toNat + 1) cr :=
          list_set2_eq (by assumption) (by assumption)
        exact hOk _ (by rw [← hws_eq2]; assumption)

private theorem wSentinelPre_wp {Γ : Env} {Q : Post [.bool]} {X : XPost} {ml : Mem 64}
    {wlen : BitVec 64} {off_bv sz_bv : BitVec 32}
    {kFail : Cont []} {kLoads : Expr Val Cont [.bool]}
    (hwl_le : wlen.toNat ≤ 2 ^ 61)
    (hOk : 0 < sz_bv.toNat → off_bv.toNat + sz_bv.toNat + 2 ≤ wlen.toNat → wp Γ Q X kLoads ml)
    (hFail : kFail () ml) :
    wp Γ Q X (wSentinelPre wlen (BitVec.setWidth 64 off_bv)
      (BitVec.setWidth 64 sz_bv) (kFail, ()) kLoads) ml := by
  have _ := hwl_le
  unfold wSentinelPre
  sym =>
    fsteps_nogrp
    · ftactic => exact hOk (by assumption) (by assumption)

private theorem wSentinelLds_wp {Γ : Env} {Q : Post [.bool]} {X : XPost} {ml : Mem 64}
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
    wp Γ Q X (wSentinelLds wstkPtr (BitVec.setWidth 64 off_bv)
      (BitVec.setWidth 64 sz_bv) (kFail, ()) kStore) ml := by
  have hsum := bv64_u32_add_eq (a := off_bv) (b := sz_bv)
  have hsum0_bd : (BitVec.setWidth 64 off_bv + BitVec.setWidth 64 sz_bv).toNat < wstk.length :=
    hsum.symm ▸ h0_bd
  obtain ⟨hsum1, hsum1_bd⟩ :=
    bv64_add1_eq_lt (w := BitVec.setWidth 64 off_bv + BitVec.setWidth 64 sz_bv)
      (hsum.symm ▸ h1_bd) hws_lt61
  have _ := hsum; have _ := hsum0_bd; have _ := hsum1; have _ := hsum1_bd
  unfold wSentinelLds
  sym =>
    fsteps_nogrp
    · ftactic =>
        have hs0 : wstk[off_bv.toNat + sz_bv.toNat]? = some 0xFFFFFFFF#32 := by
          rw [List.getElem?_eq_getElem h0_bd]; exact congrArg some (by assumption)
        have hs1 : wstk[off_bv.toNat + sz_bv.toNat + 1]? = some 0xFFFFFFFF#32 := by
          rw [List.getElem?_eq_getElem h1_bd]; exact congrArg some (by assumption)
        exact hOk hs0 hs1

private theorem wSentinelChk_wp {Γ : Env} {Q : Post [.bool]} {X : XPost} {ml : Mem 64}
    {wstkPtr wlen : BitVec 64} {off_bv sz_bv : BitVec 32}
    {wstk : List (BitVec 32)} {R_stk : Mem 64 → Prop}
    {kFail : Cont []} {kStore : Expr Val Cont [.bool]}
    (hws_lt61 : wstk.length < 2 ^ 61) (hwl_le : wlen.toNat ≤ wstk.length)
    (hm : (array (t := i32) wstkPtr wstk ⋆ R_stk) ml)
    (hOk :
      0 < sz_bv.toNat →
      off_bv.toNat + sz_bv.toNat + 2 ≤ wlen.toNat →
      (h0_bd : off_bv.toNat + sz_bv.toNat < wstk.length) →
      (h1_bd : off_bv.toNat + sz_bv.toNat + 1 < wstk.length) →
      wstk[off_bv.toNat + sz_bv.toNat]? = some 0xFFFFFFFF#32 →
      wstk[off_bv.toNat + sz_bv.toNat + 1]? = some 0xFFFFFFFF#32 →
      wp Γ Q X kStore ml)
    (hFail : kFail () ml) :
    wp Γ Q X (wSentinelChk wstkPtr wlen (BitVec.setWidth 64 off_bv)
      (BitVec.setWidth 64 sz_bv) (kFail, ()) kStore) ml :=
  wSentinelPre_wp
    (kLoads := wSentinelLds wstkPtr (BitVec.setWidth 64 off_bv) (BitVec.setWidth 64 sz_bv)
      (kFail, ()) kStore)
    (Nat.le_of_lt (Nat.lt_of_le_of_lt hwl_le hws_lt61))
    (fun hsz_pos hend2_le =>
      have h1_bd : off_bv.toNat + sz_bv.toNat + 1 < wstk.length :=
        Nat.le_trans hend2_le hwl_le
      have h0_bd : off_bv.toNat + sz_bv.toNat < wstk.length :=
        Nat.lt_trans (Nat.lt_succ_self _) h1_bd
      wSentinelLds_wp hws_lt61 h0_bd h1_bd hm
        (fun hs0 hs1 => hOk hsz_pos hend2_le h0_bd h1_bd hs0 hs1) hFail)
    hFail

private theorem wSentinelSt1_wp {Γ : Env} {Q : Post [.bool]} {X : XPost} {ml : Mem 64}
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
    wp Γ Q X (wSentinelSt1 wstkPtr ow cr (BitVec.setWidth 64 off_bv)
      (BitVec.setWidth 64 sz_bv) kSt2) ml := by
  have hsum := bv64_u32_add_eq (a := off_bv) (b := sz_bv)
  have hsum0_bd : (BitVec.setWidth 64 off_bv + BitVec.setWidth 64 sz_bv).toNat < wstk.length :=
    hsum.symm ▸ h0_bd
  obtain ⟨hsum1, hsum1_bd⟩ :=
    bv64_add1_eq_lt (w := BitVec.setWidth 64 off_bv + BitVec.setWidth 64 sz_bv)
      (hsum.symm ▸ h1_bd) hws_lt61
  have _ := hsum0_bd; have _ := hsum1; have _ := hsum1_bd
  unfold wSentinelSt1
  sym =>
    fsteps_nogrp
    · ftactic =>
        have hws_eq2 : _ =
            (wstk.set (off_bv.toNat + sz_bv.toNat) ow).set
              (off_bv.toNat + sz_bv.toNat + 1) cr :=
          list_set2_eq (by assumption) (by assumption)
        exact hOk _ (by rw [← hws_eq2]; assumption)

private theorem wSentinelWu_wp {Γ : Env} {Q : Post [.bool]} {X : XPost} {m : Mem 64}
    {wlen wu : BitVec 64} {kOk : Cont [i64, i64]}
    (hOk : ∀ wu' : BitVec 64, kOk (wlen, wu', ()) m) :
    wp Γ Q X (wSentinelWu wlen wu (kOk, ())) m := by
  unfold wSentinelWu
  refine wp_join_state1 (t := i64) (α := BitVec 64) (fun x => x)
    (fun _ m'' => m'' = m)
    (fun _ wu' m'' hm'' => by subst hm''; rw [Blocks.get_here]; exact hOk wu') ?_
  intro _ _
  sym =>
    fsteps_nogrp
    · ftactic => rfl
    · ftactic => rfl

private theorem wEndChk_wp {Γ : Env} {Q : Post [.bool]} {X : XPost} {ml : Mem 64}
    {wcap wlen : BitVec 64} {off_bv sz_bv : BitVec 32}
    {kFail : Cont []} {kStore : Expr Val Cont [.bool]}
    (hwc_lt32 : wcap.toNat < 2 ^ 31) (hwl_le : wlen.toNat ≤ wcap.toNat)
    (hOk : 0 < sz_bv.toNat → off_bv.toNat + sz_bv.toNat = wlen.toNat →
      wlen.toNat + 2 ≤ wcap.toNat → wp Γ Q X kStore ml)
    (hFail : kFail () ml) :
    wp Γ Q X (wEndChk wcap wlen (BitVec.setWidth 64 off_bv)
      (BitVec.setWidth 64 sz_bv) (kFail, ()) kStore) ml := by
  have _ := hwc_lt32; have _ := hwl_le
  unfold wEndChk
  sym =>
    fsteps_nogrp
    · ftactic =>
        exact hOk (by assumption) (bv32_sum_eq_u64_toNat (by assumption)) (by assumption)

private theorem wEmptyChk_wp {Γ : Env} {Q : Post [.bool]} {X : XPost} {ml : Mem 64}
    {wcap wlen : BitVec 64} {sz_bv : BitVec 32}
    {kFail : Cont []} {kStore : Expr Val Cont [.bool]}
    (hwc_lt32 : wcap.toNat < 2 ^ 31) (hwl_le : wlen.toNat ≤ wcap.toNat)
    (hOk : sz_bv.toNat = 0 → 0 < wlen.toNat → wlen.toNat + 2 ≤ wcap.toNat → wp Γ Q X kStore ml)
    (hFail : kFail () ml) :
    wp Γ Q X (wEmptyChk wcap wlen (BitVec.setWidth 64 sz_bv) (kFail, ()) kStore) ml := by
  have _ := hwc_lt32; have _ := hwl_le
  unfold wEmptyChk
  sym =>
    fsteps_nogrp
    · ftactic =>
        exact hOk (bv32_toNat_eq_zero_of_setWidth64 (by assumption))
          (by assumption : BitVec.toNat (0 : BitVec 64) < wlen.toNat)
          (by assumption)

private theorem wEmptySt1_wp {Γ : Env} {Q : Post [.bool]} {X : XPost} {ml : Mem 64}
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
    wp Γ Q X (wEmptySt1 wvecPtr wlen (BitVec.setWidth 64 rw <<< 1#64) kSt2) ml := by
  have hrw64 := bv64_shl1_u32 rw
  have hrw64_1 := bv64_shl1_u32_add1 rw
  have hrw64_bd : (BitVec.setWidth 64 rw <<< 1#64).toNat < wvec.length := hrw64.symm ▸ hwv_b0
  have hrw64_1_bd : (BitVec.setWidth 64 rw <<< 1#64 + 1#64).toNat < wvec.length :=
    hrw64_1.symm ▸ hwv_b1
  have _ := hwv_lt61; have _ := hrw64_bd; have _ := hrw64_1_bd
  unfold wEmptySt1
  sym =>
    fsteps_nogrp
    · ftactic =>
        have hwv_eq2 : _ =
            (wvec.set (2 * rw.toNat) (BitVec.setWidth 32 wlen)).set (2 * rw.toNat + 1) 2#32 :=
          list_set2_eq (by assumption) (by assumption)
        exact hOk _ (by rw [← hwv_eq2]; assumption)

private theorem wLoadDel_wp {Γ : Env} {Q : Post [.bool]} {X : XPost} {ml : Mem 64}
    {delPtr : BitVec 64} {del : List (BitVec 32)} {R_del : Mem 64 → Prop}
    {idx dcap : Nat}
    {kWv : BitVec 32 → BitVec 32 → BitVec 32 → Expr Val Cont [.bool]}
    (hdl_len : del.length = 3 * dcap) (hdcap_lt : dcap < 2 ^ 31) (hidx_lt : idx < dcap)
    (hm : (array (t := i32) delPtr del ⋆ R_del) ml)
    (hk : ∀ (h3i0 : 3 * idx < del.length) (h3i1 : 3 * idx + 1 < del.length)
      (h3i2 : 3 * idx + 2 < del.length),
      wp Γ Q X (kWv (del[3 * idx]'h3i0) (del[3 * idx + 1]'h3i1) (del[3 * idx + 2]'h3i2)) ml) :
    wp Γ Q X (wLoadDel delPtr (BitVec.ofNat 64 (3 * idx)) kWv) ml := by
  obtain ⟨h3i0, h3i1, h3i2, hdl_lt61, h3i, h3i_1, h3i_2⟩ :=
    del_idx3_bounds hdl_len hdcap_lt hidx_lt
  have h3i_bd0 : (BitVec.ofNat 64 (3 * idx)).toNat < del.length := h3i.symm ▸ h3i0
  have h3i_bd1 : (BitVec.ofNat 64 (3 * idx) + 1#64).toNat < del.length := h3i_1.symm ▸ h3i1
  have h3i_bd2 : (BitVec.ofNat 64 (3 * idx) + 2#64).toNat < del.length := h3i_2.symm ▸ h3i2
  have _ := hdl_lt61; have _ := h3i_bd0; have _ := h3i_bd1; have _ := h3i_bd2
  unfold wLoadDel
  sym =>
    fsteps_nogrp
    · ftactic => exact hk h3i0 h3i1 h3i2

private theorem wLoadWvec_wp {Γ : Env} {Q : Post [.bool]} {X : XPost} {ml : Mem 64}
    {wvecPtr : BitVec 64} {wvec : List (BitVec 32)} {R_wv : Mem 64 → Prop}
    {rw ow cr : BitVec 32} {mv : Nat}
    {kDisp : BitVec 32 → BitVec 32 → BitVec 64 → BitVec 64 → BitVec 64 → Expr Val Cont [.bool]}
    (hwv_len : wvec.length = 4 * mv) (hmv_lt : 2 * mv < 2 ^ 32) (hrw_lt : rw.toNat < 2 * mv)
    (hm : (array (t := i32) wvecPtr wvec ⋆ R_wv) ml)
    (hk : ∀ (hwv_b0 : 2 * rw.toNat < wvec.length) (hwv_b1 : 2 * rw.toNat + 1 < wvec.length),
      wvec.length < 2 ^ 61 →
      wp Γ Q X (kDisp ow cr (BitVec.setWidth 64 rw <<< 1#64)
        (BitVec.setWidth 64 (wvec[2 * rw.toNat]'hwv_b0))
        (BitVec.setWidth 64 (wvec[2 * rw.toNat + 1]'hwv_b1))) ml) :
    wp Γ Q X (wLoadWvec wvecPtr kDisp rw ow cr) ml := by
  obtain ⟨hwv_b0, hwv_b1, hwv_lt61⟩ := wvec_idx2_bounds hwv_len hmv_lt hrw_lt
  have hrw64 := bv64_shl1_u32 rw
  have hrw64_1 := bv64_shl1_u32_add1 rw
  have hrw64_bd : (BitVec.setWidth 64 rw <<< 1#64).toNat < wvec.length := hrw64.symm ▸ hwv_b0
  have hrw64_1_bd : (BitVec.setWidth 64 rw <<< 1#64 + 1#64).toNat < wvec.length :=
    hrw64_1.symm ▸ hwv_b1
  have _ := hrw64_bd; have _ := hrw64_1_bd
  unfold wLoadWvec
  sym =>
    fsteps_nogrp
    · ftactic =>
        have hsh : BitVec.setWidth 64 rw <<< (1 : Nat) = BitVec.setWidth 64 rw <<< 1#64 := rfl
        rw [hsh]
        exact hk hwv_b0 hwv_b1 hwv_lt61

private theorem wEntry_wp {Γ : Env} {Q : Post [.bool]} {X : XPost} {m : Mem 64}
    {hp : BitVec 64} {h0 : FullHdr} {R_hdr : Mem 64 → Prop}
    {kBody : BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 →
      Expr Val Cont [.bool]}
    (hm : (Eq (h0.At hp) ⋆ R_hdr) m)
    (hk : wp Γ Q X (kBody h0.delayed h0.watch_vec h0.watch_stk h0.wcap h0.wlen h0.wusable) m) :
    wp Γ Q X (wEntry hp kBody) m := by
  unfold wEntry
  sym =>
    fsteps_nogrp
    · ftactic => exact hk

/-! ## Loop Exit, Slow Fallback & Loop Step -/

private theorem perm5_hdr {A B C D E F : Mem 64 → Prop} {m : Mem 64}
    (hm : (B ⋆ (C ⋆ (E ⋆ (A ⋆ (D ⋆ F))))) m) :
    (A ⋆ ((D ⋆ F) ⋆ (B ⋆ (C ⋆ E)))) m := by
  framecalc

private theorem perm5_unhdr {A B C D E F : Mem 64 → Prop} {m : Mem 64}
    (hm : (A ⋆ ((D ⋆ F) ⋆ (B ⋆ (C ⋆ E)))) m) :
    (A ⋆ (B ⋆ (C ⋆ (D ⋆ (E ⋆ F))))) m := by
  framecalc

private theorem wStoreHdr_wp {Γ : Env} {Q : Post [.bool]} {X : XPost} {ml : Mem 64}
    {hp wlen wu : BitVec 64} {h0 : FullHdr} {R_hdr : Mem 64 → Prop}
    {kAfter : Expr Val Cont [.bool]}
    (hm : (Eq (h0.At hp) ⋆ R_hdr) ml)
    (hk : ∀ m' : Mem 64, (Eq (((h0.set_wlen wlen).set_wusable wu).At hp) ⋆ R_hdr) m' →
      wp Γ Q X kAfter m') :
    wp Γ Q X (wStoreHdr hp wlen wu kAfter) ml := by
  unfold wStoreHdr
  sym =>
    fsteps_nogrp
    · ftactic => exact hk _ (by assumption)

private theorem wStoreHdr_fast {Γ : Env} {Q : Post [.bool]} {X : XPost} {ml : Mem 64}
    {hp : BitVec 64} {h0 hL : FullHdr} {wvec wstk wsort del : List (BitVec 32)}
    {R : Mem 64 → Prop} {kAfter : Expr Val Cont [.bool]}
    (heqL : hL = flushHdr h0 hL.wlen hL.wusable) (hc : h0.CfgEq hL)
    (hm_l : WatchesFastMem hp h0 wvec wstk wsort del R ml)
    (hk : ∀ m' : Mem 64, FlushMem hp hL wvec wstk wsort del R m' → wp Γ Q X kAfter m') :
    wp Γ Q X (wStoreHdr hp hL.wlen hL.wusable kAfter) ml :=
  wStoreHdr_wp (perm5_hdr hm_l) fun m' hm' =>
    hk m' (watches_store_hdr heqL hc (perm5_unhdr hm'))

private theorem wSlow_wp {Γ : Env} {Q : Post [.bool]} {X : XPost} {ml : Mem 64}
    {hp di : BitVec 64} {F_cur : List (List Nat)} {h0 hL : FullHdr} {vs0 : ArrVals}
    {idx dlen skip_lit : Nat} {wvec wstk : List (BitVec 32)} {R : Mem 64 → Prop}
    (hctx : WatchesCtx Γ hp F_cur h0 vs0 dlen skip_lit R Q)
    (hdc_lt32 : h0.delayed_cap.toNat < 2 ^ 31) (hdlen_cap : dlen ≤ h0.delayed_cap.toNat)
    (hdi : di.toNat = 3 * dlen) (hidx_lt : idx < dlen)
    (heqL : hL = flushHdr h0 hL.wlen hL.wusable)
    (hfl : FlushLoopInv F_cur h0 hL vs0 (flushVals vs0 wvec wstk vs0.wsort) 0 idx dlen skip_lit)
    (hm_l : WatchesFastMem hp h0 wvec wstk vs0.wsort vs0.delayed R ml) :
    wp Γ Q X (wSlow hp di hL.wlen hL.wusable (BitVec.ofNat 64 (3 * idx))) ml :=
  wStoreHdr_fast (kAfter := wSlowCall hp di (BitVec.ofNat 64 (3 * idx)))
    heqL hfl.cfg hm_l fun m' hm' => by
      unfold wSlowCall
      c0_hcall hctx.1
      exact watches_slow_call hctx.2.2.2.2 hdc_lt32 hdlen_cap hdi hidx_lt hctx.2.2.2.1 heqL hfl hm'

private theorem wExit_wp {Γ : Env} {Q : Post [.bool]} {X : XPost} {ml : Mem 64}
    {hp : BitVec 64} {F_cur : List (List Nat)} {h0 hL : FullHdr} {vs0 : ArrVals}
    {idx dlen skip_lit : Nat} {wvec wstk : List (BitVec 32)} {R : Mem 64 → Prop}
    (hctx : WatchesCtx Γ hp F_cur h0 vs0 dlen skip_lit R Q)
    (heqL : hL = flushHdr h0 hL.wlen hL.wusable)
    (hfl : FlushLoopInv F_cur h0 hL vs0 (flushVals vs0 wvec wstk vs0.wsort) 0 idx dlen skip_lit)
    (hm_l : WatchesFastMem hp h0 wvec wstk vs0.wsort vs0.delayed R ml) :
    wp Γ Q X (wExit hp hL.wlen hL.wusable) ml :=
  wStoreHdr_fast (kAfter := Expr.ret (Arg.imm true, ()))
    heqL hfl.cfg hm_l fun _ hm' => watches_exit hctx.2.2.2.2 heqL hfl hm'

private abbrev WatchesLoopSt : Type :=
  Nat × FullHdr × List (BitVec 32) × List (BitVec 32)

private abbrev WatchesStepSt : Type :=
  FullHdr × List (BitVec 32) × List (BitVec 32)

private def WatchesStepInv (F_cur : List (List Nat)) (hp : BitVec 64) (h0 : FullHdr)
    (vs0 : ArrVals) (idx dlen skip_lit : Nat) (R : Mem 64 → Prop)
    (st : WatchesStepSt) (m' : Mem 64) : Prop :=
  st.1 = flushHdr h0 st.1.wlen st.1.wusable ∧
  FlushLoopInv F_cur h0 st.1 vs0 (flushVals vs0 st.2.1 st.2.2 vs0.wsort) 0 (idx + 1) dlen
    skip_lit ∧
  WatchesFastMem hp h0 st.2.1 st.2.2 vs0.wsort vs0.delayed R m'

private theorem bv64_add3_idx {idx dcap : Nat} (hlt : idx < dcap) (hcap : dcap < 2 ^ 31) :
    BitVec.ofNat 64 (3 * idx) + 3 = BitVec.ofNat 64 (3 * (idx + 1)) := by
  apply BitVec.eq_of_toNat_eq
  have h1 : 3 * (idx + 1) < 2 ^ 64 := mul3_lt_pow64 (Nat.succ_le_of_lt hlt) hcap
  have h0 : 3 * idx < 2 ^ 64 := mul3_lt_pow64 (Nat.le_of_lt hlt) hcap
  have hbv : (BitVec.ofNat 64 (3 * idx)).toNat = 3 * idx := bv64_ofNat_toNat h0
  change (BitVec.ofNat 64 (3 * idx) + 3#64).toNat = _
  rw [bv64_add3_toNat (hbv.symm ▸ (Nat.mul_succ 3 idx ▸ h1)), hbv, bv64_ofNat_toNat h1]
  exact (Nat.mul_succ 3 idx).symm

private theorem wDisp_wp {Γ : Env} {Q : Post [.bool]} {X : XPost} {ml : Mem 64}
    {hp di : BitVec 64} {F_cur : List (List Nat)} {h0 hL : FullHdr} {vs0 : ArrVals}
    {idx dlen skip_lit : Nat} {wvec wstk : List (BitVec 32)} {R : Mem 64 → Prop}
    {kLoop : Cont [i64, i64, i64]}
    (hctx : WatchesCtx Γ hp F_cur h0 vs0 dlen skip_lit R Q)
    (hdc_lt32 : h0.delayed_cap.toNat < 2 ^ 31) (hwc_lt32 : h0.wcap.toNat < 2 ^ 31)
    (hdlen_cap : dlen ≤ h0.delayed_cap.toNat) (hdi : di.toNat = 3 * dlen)
    (hidx_lt : idx < dlen) (heqL : hL = flushHdr h0 hL.wlen hL.wusable)
    (hfl : FlushLoopInv F_cur h0 hL vs0 (flushVals vs0 wvec wstk vs0.wsort) 0 idx dlen skip_lit)
    (hwv_len : wvec.length = 4 * h0.max_vars.toNat)
    (hws_len : wstk.length = h0.wcap.toNat)
    (hwso_len : vs0.wsort.length = 2 * h0.max_vars.toNat)
    (hwv_L : hL.wlen.toNat ≤ h0.wcap.toNat)
    (hwv_lt61 : wvec.length < 2 ^ 61) (hws_lt61 : wstk.length < 2 ^ 61)
    (h3i0 : 3 * idx < vs0.delayed.length) (h3i1 : 3 * idx + 1 < vs0.delayed.length)
    (h3i2 : 3 * idx + 2 < vs0.delayed.length)
    (hwv_b0 : 2 * (vs0.delayed[3 * idx]'h3i0).toNat < wvec.length)
    (hwv_b1 : 2 * (vs0.delayed[3 * idx]'h3i0).toNat + 1 < wvec.length)
    (hm_l : WatchesFastMem hp h0 wvec wstk vs0.wsort vs0.delayed R ml)
    (hNext : ∀ (st : WatchesStepSt) (m' : Mem 64),
      WatchesStepInv F_cur hp h0 vs0 idx dlen skip_lit R st m' →
      kLoop (st.1.wlen, st.1.wusable, BitVec.ofNat 64 (3 * (idx + 1)), ()) m') :
    wp Γ Q X (wDisp hp di h0.watch_vec h0.watch_stk h0.wcap (kLoop, ())
      hL.wlen hL.wusable (BitVec.ofNat 64 (3 * idx))
      (vs0.delayed[3 * idx + 1]'h3i1) (vs0.delayed[3 * idx + 2]'h3i2)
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
  have hd0 := delayed_get_eq rfl h3i0
  have hd1 := delayed_get_eq rfl h3i1
  have hd2 := delayed_get_eq rfl h3i2
  have hoff := delayed_get_eq rfl hwv_b0
  have hsz := delayed_get_eq rfl hwv_b1
  unfold wDisp
  let StepInv := WatchesStepInv F_cur hp h0 vs0 idx dlen skip_lit R
  refine wp_join_state (ts := [i64, i64]) (α := WatchesStepSt)
    (fun st => (st.1.wlen, st.1.wusable, ())) StepInv ?_ ?_
  · intro Js st m' hst
    rw [Blocks.get_here]
    change kLoop (st.1.wlen, st.1.wusable, BitVec.ofNat 64 (3 * idx) + 3, ()) m'
    rw [bv64_add3_idx (Nat.lt_of_lt_of_le hidx_lt hdlen_cap) hdc_lt32]
    exact hNext st m' hst
  · intro Js hJs
    refine wp_join0 (fun m'' => m'' = ml) ?_ ?_
    · intro Js1 m'' hm''
      subst m''
      rw [Blocks.get_here]
      refine wp_join_state1 (t := i64) (α := WatchesStepSt)
        (fun st => st.1.wlen)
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
          exact wSlow_wp hctx hdc_lt32 hdlen_cap hdi hidx_lt heqL hfl hm_l
        · intro Js3 hJs3
          exact wEmptyChk_wp (kStore := wEmptySt h0.watch_vec h0.watch_stk hL.wlen ow cr ridx
              (Js2_out, ())) hwc_lt32 hwv_L
            (fun hsz0 hwl_pos hwl2_le =>
              wEmptySt1_wp (kSt2 := wEndSt1 h0.watch_stk hL.wlen ow cr
                  (wAdd2Jump hL.wlen (Js2_out, ())))
                hwv_lt61 hwv_b0 hwv_b1 hm_l fun _ hm1 =>
                wEndSt1_wp (kSt2 := wAdd2Jump hL.wlen (Js2_out, ()))
                  hws_lt61 (hws_len.symm ▸ hwl2_le) (perm3_21 hm1) fun m' hm' =>
                  hJs2_out (flushHdr h0 (hL.wlen + 2#64) hL.wusable, _, _) m'
                    ⟨⟨flushHdr_eq_self _ _ _,
                      flush_empty_loopInv hL.wusable heqL hctx.2.1 hctx.2.2.1 hctx.2.2.2.1
                        hfl hidx_lt hd0 hd1 hd2 hwv_len hws_len hwso_len hsz hsz0 hwl_pos hwl2_le,
                      perm3_21 hm'⟩, rfl⟩)
            (hJs3 ml rfl)
      · intro Js2 hJs2
        exact wEndChk_wp (kStore := wEndSt h0.watch_vec h0.watch_stk hL.wlen ow cr ridx dsz
            (Js2_out, ())) hwc_lt32 hwv_L
          (fun hsz_pos hend_eq hwl2_le =>
            wEndSt1_wp (kSt2 := wEndSt2 h0.watch_vec hL.wlen ridx dsz (Js2_out, ()))
              hws_lt61 (hws_len.symm ▸ hwl2_le) (perm3_21 hm_l) fun _ hm1 =>
              wWvecBump_wp (kBump := wAdd2Jump hL.wlen (Js2_out, ()))
                hwv_lt61 hwv_b1 (perm3_21 hm1) fun m' hm' =>
                hJs2_out (flushHdr h0 (hL.wlen + 2#64) hL.wusable, _, _) m'
                  ⟨⟨flushHdr_eq_self _ _ _,
                    flush_end_loopInv hL.wusable heqL hctx.2.1 hctx.2.2.1 hctx.2.2.2.1
                      hfl hidx_lt hd0 hd1 hd2 hwv_len hws_len hwso_len hoff hsz
                      hsz_pos hend_eq hwl2_le,
                    hm'⟩, rfl⟩)
          (hJs2 ml rfl)
    · intro Js1 hJs1
      have hwl_ws : hL.wlen.toNat ≤ wstk.length := hws_len.symm ▸ hwv_L
      refine wSentinelChk_wp
        (kStore := wSentinelSt h0.watch_vec h0.watch_stk hL.wlen hL.wusable ow cr ridx doff dsz
          (Js, ()))
        hws_lt61 hwl_ws (perm3_21 hm_l) ?_ (hJs1 ml rfl)
      intro hsz_pos hend2_le h0_bd h1_bd hs0 hs1
      refine wSentinelSt1_wp
        (kSt2 := wWvecBump h0.watch_vec ridx dsz (wSentinelWu hL.wlen hL.wusable (Js, ())))
        hws_lt61 h0_bd h1_bd (perm3_21 hm_l) fun _ hm1 => ?_
      refine wWvecBump_wp (kBump := wSentinelWu hL.wlen hL.wusable (Js, ()))
        hwv_lt61 hwv_b1 (perm3_21 hm1) fun m' hm' => ?_
      refine wSentinelWu_wp fun wu' => ?_
      have hcomm := Nat.add_comm off_bv.toNat sz_bv.toNat
      have hfl_wu := flush_sentinel_loopInv wu' heqL hctx.2.1 hctx.2.2.1 hctx.2.2.2.1
        hfl hidx_lt hd0 hd1 hd2 hwv_len hws_len hwso_len hoff hsz
        hsz_pos hend2_le (hcomm ▸ hs0) (hcomm ▸ hs1)
      dsimp only at hfl_wu
      rw [← hcomm] at hfl_wu
      exact hJs (flushHdr h0 hL.wlen wu', _, _) m' ⟨flushHdr_eq_self _ _ _, hfl_wu, hm'⟩

private theorem flushLoopInv_lens {F_cur : List (List Nat)} {h0 hL : FullHdr} {vs0 : ArrVals}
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

private theorem wLoopHead_wp {Γ : Env} {Q : Post [.bool]} {X : XPost} {ml : Mem 64}
    {di : BitVec 64} {idx dlen dcap : Nat}
    {kIn kOut : Expr Val Cont [.bool]}
    (hidx_le : idx ≤ dlen) (hdlen_cap : dlen ≤ dcap) (hdc_lt32 : dcap < 2 ^ 31)
    (hdi : di.toNat = 3 * dlen)
    (hIn : idx < dlen → wp Γ Q X kIn ml)
    (hOut : wp Γ Q X kOut ml) :
    wp Γ Q X (wLoopHead di (BitVec.ofNat 64 (3 * idx)) kIn kOut) ml := by
  have h3i : (BitVec.ofNat 64 (3 * idx)).toNat = 3 * idx :=
    bv64_ofNat_toNat (mul3_lt_pow64 (Nat.le_trans hidx_le hdlen_cap) hdc_lt32)
  have _ := h3i
  unfold wLoopHead
  sym =>
    fsteps_nogrp
    · ftactic =>
        exact hIn (Nat.lt_of_mul_lt_mul_left (hdi ▸ (by assumption : 3 * idx < di.toNat)))
    · ftactic => exact hOut

private theorem wLoop_wp {Γ : Env} {Q : Post [.bool]} {X : XPost} {ml : Mem 64}
    {hp di : BitVec 64} {F_cur : List (List Nat)} {h0 hL : FullHdr} {vs0 : ArrVals}
    {idx dlen skip_lit : Nat} {wvec wstk : List (BitVec 32)} {R : Mem 64 → Prop}
    {kLoop : Cont [i64, i64, i64]}
    (hctx : WatchesCtx Γ hp F_cur h0 vs0 dlen skip_lit R Q)
    (hdl_len : vs0.delayed.length = 3 * h0.delayed_cap.toNat)
    (hdc_lt32 : h0.delayed_cap.toNat < 2 ^ 31)
    (hmv_lt32 : 2 * h0.max_vars.toNat < 2 ^ 32)
    (hwc_lt32 : h0.wcap.toNat < 2 ^ 31)
    (hdlen_cap : dlen ≤ h0.delayed_cap.toNat) (hdi : di.toNat = 3 * dlen)
    (hidx_le : idx ≤ dlen) (heqL : hL = flushHdr h0 hL.wlen hL.wusable)
    (hfl : FlushLoopInv F_cur h0 hL vs0 (flushVals vs0 wvec wstk vs0.wsort) 0 idx dlen skip_lit)
    (hm_l : WatchesFastMem hp h0 wvec wstk vs0.wsort vs0.delayed R ml)
    (hNext : idx < dlen → ∀ (st : WatchesStepSt) (m' : Mem 64),
      WatchesStepInv F_cur hp h0 vs0 idx dlen skip_lit R st m' →
      kLoop (st.1.wlen, st.1.wusable, BitVec.ofNat 64 (3 * (idx + 1)), ()) m') :
    wp Γ Q X (wLoop hp di h0.delayed h0.watch_vec h0.watch_stk h0.wcap (kLoop, ())
      hL.wlen hL.wusable (BitVec.ofNat 64 (3 * idx))) ml :=
  let j := BitVec.ofNat 64 (3 * idx)
  let kd := wDisp hp di h0.watch_vec h0.watch_stk h0.wcap (kLoop, ()) hL.wlen hL.wusable j
  wLoopHead_wp
    (kIn := wInLoop hp di h0.delayed h0.watch_vec h0.watch_stk h0.wcap (kLoop, ())
      hL.wlen hL.wusable j)
    (kOut := wExit hp hL.wlen hL.wusable)
    hidx_le hdlen_cap hdc_lt32 hdi
    (fun hidx_lt =>
      let ⟨hwv_len, hws_len, hwso_len, hwv_L⟩ := flushLoopInv_lens hfl
      have hrw_mv : (vs0.delayed[3 * idx]?.getD 0#32).toNat < 2 * h0.max_vars.toNat :=
        Nat.lt_of_lt_of_le (hctx.2.2.2.1 idx hidx_lt).1
          (Nat.mul_le_mul_left 2 hctx.2.1.toWatchHdrBounds.cur_vars_le)
      have hws_lt61 : wstk.length < 2 ^ 61 := wstk_len_lt61 hws_len hwc_lt32
      wLoadDel_wp (kWv := wLoadWvec h0.watch_vec kd)
        hdl_len hdc_lt32 (Nat.lt_of_lt_of_le hidx_lt hdlen_cap) (perm4_3 hm_l)
        fun h3i0 h3i1 h3i2 =>
          have hrw_eq :
              (vs0.delayed[3 * idx]?.getD 0#32).toNat = (vs0.delayed[3 * idx]'h3i0).toNat :=
            congrArg (fun o => (o.getD 0#32).toNat) (List.getElem?_eq_getElem h3i0)
          wLoadWvec_wp (kDisp := kd) hwv_len hmv_lt32 (hrw_eq ▸ hrw_mv) hm_l
            fun hwv_b0 hwv_b1 hwv_lt61 =>
              wDisp_wp hctx hdc_lt32 hwc_lt32 hdlen_cap hdi hidx_lt heqL hfl
                hwv_len hws_len hwso_len hwv_L hwv_lt61 hws_lt61 h3i0 h3i1 h3i2 hwv_b0 hwv_b1
                hm_l (hNext hidx_lt))
    (wExit_wp hctx heqL hfl hm_l)

private theorem wBody_wp {Γ : Env} {Q : Post [.bool]} {X : XPost} {m : Mem 64}
    {hp di : BitVec 64} {F_cur : List (List Nat)} {h0 : FullHdr} {vs0 : ArrVals}
    {dlen skip_lit : Nat} {R : Mem 64 → Prop}
    (hctx : WatchesCtx Γ hp F_cur h0 vs0 dlen skip_lit R Q)
    (hdl_len : vs0.delayed.length = 3 * h0.delayed_cap.toNat)
    (hdc_lt32 : h0.delayed_cap.toNat < 2 ^ 31)
    (hmv_lt32 : 2 * h0.max_vars.toNat < 2 ^ 32)
    (hwc_lt32 : h0.wcap.toNat < 2 ^ 31)
    (hdlen_cap : dlen ≤ h0.delayed_cap.toNat) (hdi : di.toNat = 3 * dlen)
    (hfl0 : FlushLoopInv F_cur h0 h0 vs0
      (flushVals vs0 vs0.watch_vec vs0.watch_stk vs0.wsort) 0 0 dlen skip_lit)
    (hm_f0 : WatchesFastMem hp h0 vs0.watch_vec vs0.watch_stk vs0.wsort vs0.delayed R m) :
    wp Γ Q X (wBody hp di h0.delayed h0.watch_vec h0.watch_stk h0.wcap h0.wlen h0.wusable) m := by
  unfold wBody
  refine wp_while_state (ts := [i64, i64, i64]) (α := WatchesLoopSt)
    (fun st => (st.2.1.wlen, st.2.1.wusable, BitVec.ofNat 64 (3 * st.1), ()))
    (fun st => dlen - st.1)
    (fun st ml =>
      st.1 ≤ dlen ∧
      st.2.1 = flushHdr h0 st.2.1.wlen st.2.1.wusable ∧
      FlushLoopInv F_cur h0 st.2.1 vs0 (flushVals vs0 st.2.2.1 st.2.2.2 vs0.wsort)
        0 st.1 dlen skip_lit ∧
      WatchesFastMem hp h0 st.2.2.1 st.2.2.2 vs0.wsort vs0.delayed R ml)
    ?_ ?_
  · intro J hJ
    exact hJ (0, h0, vs0.watch_vec, vs0.watch_stk) m
      ⟨Nat.zero_le _, (flushHdr_self h0).symm, hfl0, hm_f0⟩
  · intro J st ml ⟨hidx_le, heqL, hfl, hm_l⟩ hRec
    fsplit_wp (wLoop_wp hctx hdl_len hdc_lt32 hmv_lt32 hwc_lt32 hdlen_cap hdi
      hidx_le heqL hfl hm_l ?_)
    intro hidx_lt st' m' ⟨heq', hfl', hm'⟩
    exact hRec (st.1 + 1, st'.1, st'.2.1, st'.2.2) m'
      (Nat.sub_lt_sub_left hidx_lt (Nat.lt_succ_self st.1))
      ⟨Nat.succ_le_of_lt hidx_lt, heq', hfl', hm'⟩

/-- FrameCalc WP soundness proof for `kissat_flush_delayed_watches`. -/
public theorem kissat_flush_delayed_watches_wp (Γ : Env)
    (hPush : Γ.Has "kissat_push_watch" pushWatchSpec)
    (hSlow : Γ.Has "kissat_flush_delayed_slow" flushDelayedSlowSpec) :
    ∀ a m Q X, flushDelayedWatchesSpec a m Q X →
      Func.wp Γ kissat_flush_delayed_watches_body a m Q X := by
  rintro ⟨hp, di, ⟨⟩⟩ m Q X
    ⟨F_cur, h0, vs0, dlen, skip_lit, R, hb0, hl0, hlay0, hdi, hdlen_cap, hdok, hm0, hQ⟩
  have _ := hPush
  have hctx : WatchesCtx Γ hp F_cur h0 vs0 dlen skip_lit R Q := ⟨hSlow, hb0, hl0, hdok, hQ⟩
  have hdl_len : vs0.delayed.length = 3 * h0.delayed_cap.toNat := hl0 .delayed (by decide)
  have hdc_lt32 := propSearchHdrBounds_delayed_cap_lt32 hb0
  have hmv_lt32 := propSearchHdrBounds_max_vars_lt32 hb0
  have hwc_lt32 := propSearchHdrBounds_wcap_lt32 hb0
  have hm_hdr := flushMem_of_delayed hm0
  have hfl0 : FlushLoopInv F_cur h0 h0 vs0
      (flushVals vs0 vs0.watch_vec vs0.watch_stk vs0.wsort) 0 0 dlen skip_lit := by
    rw [flushVals_self]; exact FlushLoopInv.refl F_cur hb0 hl0 hlay0 0 dlen skip_lit
  exact wp_congr_expr (wEntry_eq hp di)
    (wEntry_wp (kBody := wBody hp di) hm_hdr
      (wBody_wp hctx hdl_len hdc_lt32 hmv_lt32 hwc_lt32 hdlen_cap hdi hfl0
        (perm_flush_to_fast hm_hdr)))

end LeanQbe.T.Examples.Kissat.Proofs.PropSearch
