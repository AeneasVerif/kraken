/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.PropSearch.Base
public import LeanQbe.T.Examples.Kissat.Spec.PropSearch.kissat_flush_delayed_slow
public import LeanQbe.T.Examples.Kissat.Proofs.PropSearch.Basic
public import LeanQbe.T.Examples.Kissat.Proofs.PropSearch.WatchFlushHelpers
public import LeanQbe.T.Examples.Kissat.Proofs.PropSearch.InnerHelpers
public import LeanQbe.T.Examples.Kissat.Proofs.PropSearch.kissat_flush_delayed_slow
public import LeanQbe.T.Examples.Kissat.Proofs.PropSearch.PostOvfCompact
public import LeanQbe.T.Examples.Kissat.Proofs.PropSearch.PostOvfExprs
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.ControlComb
import LeanQbe.T.Logic.FrameCalcExt.SubExpr
import LeanQbe.T.Examples.Kissat.Proofs.Common.BitVec
import LeanQbe.T.Examples.Kissat.Proofs.Lib.ArrSetLemmas

/-!
# Post-Scan Delayed-Watch Flush & Combined `J1` Tail (`Proofs.PropSearch.PostOvfTail`)

Structured QBE expressions and FrameCalc WP proofs for the post-compaction delayed-watch flush
block (`flushDelayedTailExpr`) and full `J1` exit tail (`postOvfTailExpr`, `PostOvfTailExit`,
`postOvfTailExpr_wp`).

Zero `Proof.*` imports (`R3`), zero `Src.*` imports, zero hub imports (`R9`), zero
`public section` (`R2`), `framecalc.check = true` (`R7`).
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.canonAddr true
set_option framecalc.normIdx true
set_option framecalc.foldPk true

namespace LeanQbe.T.Examples.Kissat.Proofs.PropSearch

open Std.ExtHashMap
open Std.Sat
open LeanQbe.T
open LeanQbe.T.FC
open scoped LeanQbe.T.FC
open LeanQbe.T.FC.Ext
open scoped LeanQbe.T.Examples.Kissat.Proofs.Lib.ArrSetAuto
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Arena
open LeanQbe.T.Examples.Kissat.Spec.Dense
open LeanQbe.T.Examples.Kissat.Spec.PropSearch
open LeanQbe.T.Examples.Kissat.Proofs.Common
open LeanQbe.T.Examples.Kissat.Proofs.Dense

/-! ## 2. Flush Separation & Composition Helpers -/

private theorem t_perm_uncarve {H A B C D E R : Mem 64 → Prop} {m : Mem 64}
    (hm : (H ⋆ (A ⋆ (B ⋆ (C ⋆ (D ⋆ (E ⋆ R)))))) m) :
    (H ⋆ (((A ⋆ (B ⋆ (C ⋆ D))) ⋆ E) ⋆ R)) m := by
  framecalc

private theorem t_perm_carve {H A B C D E R : Mem 64 → Prop} {m : Mem 64}
    (hm : (H ⋆ (((A ⋆ (B ⋆ (C ⋆ D))) ⋆ E) ⋆ R)) m) :
    (H ⋆ (A ⋆ (B ⋆ (C ⋆ (D ⋆ (E ⋆ R)))))) m := by
  framecalc

private theorem flushMem_to_propSearch {hp : BitVec 64} {h0 hMem h : FullHdr}
    {vs : ArrVals} {wvec' wstk' wsort' : List (BitVec 32)}
    {R : Mem 64 → Prop} {m : Mem 64}
    (_hc_mem : h0.CfgEq hMem) (hc_h : h0.CfgEq h)
    (hm : FlushMemCfg hp hMem h0 wvec' wstk' wsort' vs.delayed
      (ArrSet h0 (propSearchArrs.filter (· ∉ delayedFlushArrs)) vs ⋆ R) m) :
    let vs' := flushVals vs wvec' wstk' wsort'
    (Eq (hMem.At hp) ⋆ ArrSet h propSearchArrs vs' ⋆ R) m := by
  intro vs'
  dsimp only [FlushMemCfg] at hm
  have hdel_eq : ArrSet h0 delayedFlushArrs vs' = ArrSet h delayedFlushArrs vs' :=
    ArrSet.congr_hdr hc_h (as := delayedFlushArrs)
  have hdel_arr : ArrSet h0 delayedFlushArrs vs' =
      (array (t := i32) h0.watch_vec wvec' ⋆ (array (t := i32) h0.watch_stk wstk' ⋆
        (array (t := i32) h0.wsort wsort' ⋆ array (t := i32) h0.delayed vs.delayed))) := by
    rw [show delayedFlushArrs = [.watch_vec, .watch_stk, .wsort, .delayed] by rfl,
      ArrSet.cons, ArrSet.cons, ArrSet.cons, ArrSet.cons, ArrSet.nil, sep_emp]
    rfl
  have hrem_vals : ArrSet h0 (propSearchArrs.filter (· ∉ delayedFlushArrs)) vs' =
      ArrSet h0 (propSearchArrs.filter (· ∉ delayedFlushArrs)) vs :=
    ArrSet.congr_vals fun a ha => by
      have hm_f : a ∉ delayedFlushArrs := by
        simpa using of_decide_eq_true (List.mem_filter.mp ha).2
      dsimp only [vs', flushVals]
      rw [ArrVals.get_set_ne ((vs.set .watch_vec wvec').set .watch_stk wstk')
            (a := .wsort) (b := a) (fun he => hm_f (by subst he; decide)) wsort',
          ArrVals.get_set_ne (vs.set .watch_vec wvec')
            (a := .watch_stk) (b := a) (fun he => hm_f (by subst he; decide)) wstk',
          ArrVals.get_set_ne vs
            (a := .watch_vec) (b := a) (fun he => hm_f (by subst he; decide)) wvec']
  have hrem_hdr : ArrSet h0 (propSearchArrs.filter (· ∉ delayedFlushArrs)) vs' =
      ArrSet h (propSearchArrs.filter (· ∉ delayedFlushArrs)) vs' :=
    ArrSet.congr_hdr hc_h (as := propSearchArrs.filter (· ∉ delayedFlushArrs))
  rw [propSearchArrs_carve_delayedFlush h vs', ← hdel_eq, hdel_arr, ← hrem_hdr, hrem_vals,
    sep_assoc]
  exact t_perm_uncarve hm

private theorem propSearch_to_flushMemCfg {hp : BitVec 64} {hMem h0 : FullHdr}
    {vs : ArrVals} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (Eq (hMem.At hp) ⋆ ArrSet h0 propSearchArrs vs ⋆ R) m) :
    FlushMemCfg hp hMem h0 vs.watch_vec vs.watch_stk vs.wsort vs.delayed
      (ArrSet h0 (propSearchArrs.filter (· ∉ delayedFlushArrs)) vs ⋆ R) m := by
  have hdel_eq : ArrSet h0 delayedFlushArrs vs =
      (array (t := i32) h0.watch_vec vs.watch_vec ⋆
        (array (t := i32) h0.watch_stk vs.watch_stk ⋆
          (array (t := i32) h0.wsort vs.wsort ⋆
            array (t := i32) h0.delayed vs.delayed))) := by
    rw [show delayedFlushArrs = [.watch_vec, .watch_stk, .wsort, .delayed] by rfl,
      ArrSet.cons, ArrSet.cons, ArrSet.cons, ArrSet.cons, ArrSet.nil, sep_emp]
    rfl
  rw [propSearchArrs_carve_delayedFlush h0 vs, hdel_eq, sep_assoc] at hm
  exact t_perm_carve hm

private theorem flushTail_slow_call {hp di : BitVec 64} {F_cur : List (List Nat)}
    {hMem h0 hL : FullHdr} {vs0 : ArrVals} {idx dlen skip_lit : Nat}
    {R : Mem 64 → Prop} {Q' : Post [.bool]} {X : XPost}
    {wvec wstk : List (BitVec 32)} {m : Mem 64}
    (hc_mem : h0.CfgEq hMem)
    (hmem_cv : hMem.cur_vars = h0.cur_vars) (hmem_mv : hMem.max_vars = h0.max_vars)
    (hmem_al : hMem.arena_len = h0.arena_len) (hmem_dc : hMem.delayed_cap = h0.delayed_cap)
    (hmem_te : hMem.trail_end.toNat ≤ hMem.cur_vars.toNat)
    (hmem_prop : hMem.propagated.toNat ≤ hMem.trail_end.toNat)
    (hb0 : PropSearchHdrBounds h0)
    (_hdc_lt32 : h0.delayed_cap.toNat < 2 ^ 31)
    (hdlen_cap : dlen ≤ h0.delayed_cap.toNat) (hdi : di.toNat = 3 * dlen)
    (hidx_lt : idx < dlen)
    (hdok : DelayedWatchesOk h0.cur_vars.toNat h0.arena_len.toNat vs0.arena vs0.delayed dlen
      skip_lit)
    (heqL : hL = flushHdr h0 hL.wlen hL.wusable)
    (hfl : FlushLoopInv F_cur h0 hL vs0 (flushVals vs0 wvec wstk vs0.wsort) 0 idx dlen skip_lit)
    (hm : FlushMemCfg hp ((hMem.set_wlen hL.wlen).set_wusable hL.wusable) h0
      wvec wstk vs0.wsort vs0.delayed R m)
    (hk : ∀ (ok : Bool) (wlen' wu' : BitVec 64)
      (wvec' wstk' wsort' : List (BitVec 32)) (m' : Mem 64),
      let h' := flushHdr h0 wlen' wu'
      let vs' := flushVals vs0 wvec' wstk' wsort'
      let hMem' := (hMem.set_wlen wlen').set_wusable wu'
      FlushWatchesPost F_cur h0 h' vs0 vs' 0 dlen skip_lit →
      FlushMemCfg hp hMem' h0 wvec' wstk' wsort' vs0.delayed R m' → Q' (ok, ()) m') :
    flushDelayedSlowSpec (hp, BitVec.ofNat 64 (3 * idx), di, ()) m Q' X := by
  let hMs := (hMem.set_wlen hL.wlen).set_wusable hL.wusable
  let vsL := flushVals vs0 wvec wstk vs0.wsort
  have hc_Ms : h0.CfgEq hMs := hc_mem
  have hc_L : h0.CfgEq hL := by rw [heqL]; exact flushHdr_cfgEq h0 hL.wlen hL.wusable
  have hm_f : FlushMem hp hMs wvec wstk vs0.wsort vs0.delayed R m :=
    flushMem_of_cfg hc_Ms hm
  have hMs_eq : hMs = flushHdr hMs hMs.wlen hMs.wusable := (flushHdr_self hMs).symm
  have hm_d := flushMem_to_delayed (rfl : hMs.CfgEq hMs) hMs_eq hm_f
  rw [← hMs_eq] at hm_d
  have hMs_cv : hMs.cur_vars = h0.cur_vars := hmem_cv
  have hMs_mv : hMs.max_vars = h0.max_vars := hmem_mv
  have hMs_al : hMs.arena_len = h0.arena_len := hmem_al
  have hMs_dc : hMs.delayed_cap = h0.delayed_cap := hmem_dc
  have hMs_wl : hMs.wlen = hL.wlen := rfl
  have hMs_ac : hMs.arena_cap = h0.arena_cap := congrArg FullHdrCfg.arena_cap hc_Ms
  have hMs_wc : hMs.wcap = h0.wcap := congrArg FullHdrCfg.wcap hc_Ms
  have hb_Ms : PropSearchHdrBounds hMs :=
    { dense :=
        { max_vars_lt := by rw [hMs_mv]; exact hb0.dense.max_vars_lt
          arena_cap_lt := by rw [hMs_ac]; exact hb0.dense.arena_cap_lt
          wcap_lt := by rw [hMs_wc]; exact hb0.dense.wcap_lt
          cur_vars_le := by rw [hMs_cv, hMs_mv]; exact hb0.dense.cur_vars_le
          arena_len_le := by rw [hMs_al, hMs_ac]; exact hb0.dense.arena_len_le
          wlen_le := by
            have hwc : hL.wcap = hMs.wcap :=
              congrArg FullHdrCfg.wcap (hc_L.symm.trans hc_Ms).symm
            rw [hMs_wl, ← hwc]; exact hfl.bounds.dense.wlen_le
          trail_end_le := hmem_te
          propagated_le := hmem_prop }
      delayed_cap_lt := by rw [hMs_dc]; exact hb0.delayed_cap_lt }
  have hl_Ms : ArrLensOk hMs delayedFlushArrs vsL :=
    arrLensOk_congr_all (hc_L.symm.trans hc_Ms) hfl.lens
  have hlay_Ms :
      WatchStackLayout hMs.cur_vars.toNat hMs.wlen.toNat vsL.watch_vec vsL.watch_stk := by
    have hcv_L : hL.cur_vars = h0.cur_vars := by rw [heqL]; rfl
    rw [hMs_cv, hMs_wl, ← hcv_L]; exact hfl.layout
  have hdok_Ms : DelayedWatchesOk hMs.cur_vars.toNat hMs.arena_len.toNat vsL.arena vsL.delayed
      dlen skip_lit := by
    rw [hMs_cv, hMs_al]; exact hdok
  refine ⟨F_cur, hMs, vsL, idx, dlen, skip_lit, R, hb_Ms, hl_Ms, hlay_Ms,
    bv64_ofNat_toNat (by omega), hdi, hidx_lt, by rw [hMs_dc]; exact hdlen_cap,
    hdok_Ms, hm_d, fun ok wlen' wu' wvec' wstk' wsort' m' hp1 hm1 => ?_⟩
  let h' := flushHdr h0 wlen' wu'
  let hMem' := (hMem.set_wlen wlen').set_wusable wu'
  have hM'_eq : (hMs.set_wlen wlen').set_wusable wu' = hMem' := rfl
  have hvs_eq : ((vsL.set .watch_vec wvec').set .watch_stk wstk').set .wsort wsort' =
      flushVals vs0 wvec' wstk' wsort' :=
    flushVals_comp vs0 wvec wstk vs0.wsort wvec' wstk' wsort'
  rw [hM'_eq, hvs_eq] at hp1 hm1
  have hc_h' : h0.CfgEq h' := flushHdr_cfgEq h0 wlen' wu'
  have hc_M' : h0.CfgEq hMem' := hc_mem
  have hm_cfg' : FlushMemCfg hp hMem' h0 wvec' wstk' wsort' vs0.delayed R m' :=
    flushMem_to_cfg hc_M' (flushMem_of_delayed hm1)
  have hwl'_le : wlen'.toNat ≤ h0.wcap.toNat := by
    have hwc : hMem'.wcap = h0.wcap := congrArg FullHdrCfg.wcap hc_M'
    rw [← hwc]; exact hp1.bounds.dense.wlen_le
  have hcv_L : hL.cur_vars = h0.cur_vars := by rw [heqL]; rfl
  have hal_L : hL.arena_len = h0.arena_len := by rw [heqL]; rfl
  have hp_L :
      FlushWatchesPost F_cur hL h' vsL (flushVals vs0 wvec' wstk' wsort') idx dlen skip_lit :=
    flushWatchesPost_congr_hdr (hM1 := hMem')
      (hMs_cv.trans hcv_L.symm) (hMs_al.trans hal_L.symm) rfl
      hmem_cv hmem_al rfl (propSearchHdrBounds_flushHdr hb0 hwl'_le)
      (arrLensOk_congr_all (hc_M'.symm.trans hc_h') hp1.lens) hp1
  exact hk ok wlen' wu' wvec' wstk' wsort' m' (flushTail_compose_post heqL hfl hp_L) hm_cfg'

/-! ## 3. Delayed-Watch Flush WP (`flushDelayedTailExpr_wp`) -/

private def TailHdrBox (hp : BitVec 64) (hMem h0 : FullHdr)
    (wsort : List (BitVec 32)) (Rrem : Mem 64 → Prop) : Mem 64 → Prop :=
  Eq (hMem.At hp) ⋆ (array (t := i32) h0.wsort wsort ⋆ Rrem)

private abbrev TailFastMem (ctx : PropStaticCtx) (wstkPtr : BitVec 64) (hMem h0 : FullHdr)
    (wvec wstk wsort del : List (BitVec 32)) (Rrem : Mem 64 → Prop) : Mem 64 → Prop :=
  array (t := i32) ctx.wvecPtr wvec ⋆
    (array (t := i32) wstkPtr wstk ⋆
      (array (t := i32) ctx.delPtr del ⋆ TailHdrBox ctx.hp hMem h0 wsort Rrem))

fc_unfold TailFastMem

private theorem t_perm_flush_to_fast {A B C D E F : Mem 64 → Prop} {m : Mem 64}
    (hm : (A ⋆ (B ⋆ (C ⋆ (D ⋆ (E ⋆ F))))) m) :
    (B ⋆ (C ⋆ (E ⋆ (A ⋆ (D ⋆ F))))) m := by
  framecalc

private theorem t_perm_fast_to_flush {A B C D E F : Mem 64 → Prop} {m : Mem 64}
    (hm : (B ⋆ (C ⋆ (E ⋆ (A ⋆ (D ⋆ F))))) m) :
    (A ⋆ (B ⋆ (C ⋆ (D ⋆ (E ⋆ F))))) m := by
  framecalc

private theorem t_perm2 {A B C : Mem 64 → Prop} {m : Mem 64}
    (hm : (A ⋆ (B ⋆ C)) m) : (B ⋆ (A ⋆ C)) m := by
  framecalc

private theorem t_perm3 {A B C D : Mem 64 → Prop} {m : Mem 64}
    (hm : (A ⋆ (B ⋆ (C ⋆ D))) m) : (C ⋆ (A ⋆ (B ⋆ D))) m := by
  framecalc

private theorem tailFastMem_of_cfg {ctx : PropStaticCtx} {wstkPtr : BitVec 64}
    {hMem h0 : FullHdr} {wvec wstk wsort del : List (BitVec 32)} {Rrem : Mem 64 → Prop}
    {m : Mem 64} (hctx_wv : ctx.wvecPtr = h0.watch_vec) (hctx_del : ctx.delPtr = h0.delayed)
    (hwstk : wstkPtr = h0.watch_stk)
    (hm : FlushMemCfg ctx.hp hMem h0 wvec wstk wsort del Rrem m) :
    TailFastMem ctx wstkPtr hMem h0 wvec wstk wsort del Rrem m := by
  dsimp only [FlushMemCfg] at hm
  rw [← hctx_wv, ← hwstk, ← hctx_del] at hm
  exact t_perm_flush_to_fast hm

private theorem tailFastMem_to_cfg {ctx : PropStaticCtx} {wstkPtr : BitVec 64}
    {hMem h0 : FullHdr} {wvec wstk wsort del : List (BitVec 32)} {Rrem : Mem 64 → Prop}
    {m : Mem 64} (hctx_wv : ctx.wvecPtr = h0.watch_vec) (hctx_del : ctx.delPtr = h0.delayed)
    (hwstk : wstkPtr = h0.watch_stk)
    (hm : TailFastMem ctx wstkPtr hMem h0 wvec wstk wsort del Rrem m) :
    FlushMemCfg ctx.hp hMem h0 wvec wstk wsort del Rrem m := by
  dsimp only [TailFastMem, TailHdrBox] at hm
  rw [hctx_wv, hwstk, hctx_del] at hm
  exact t_perm_fast_to_flush hm

private theorem t_mul3_lt_pow64 {idx dcap : Nat} (hi : idx ≤ dcap) (hc : dcap < 2 ^ 31) :
    3 * idx < 2 ^ 64 :=
  Nat.lt_of_le_of_lt (Nat.mul_le_mul_left 3 hi)
    (Nat.lt_trans (Nat.mul_lt_mul_of_pos_left hc (by decide : 0 < 3)) (by decide))

private theorem t_bv64_add1_eq_lt {w : BitVec 64} {n : Nat}
    (h1 : w.toNat + 1 < n) (hn : n < 2 ^ 61) :
    (w + 1#64).toNat = w.toNat + 1 ∧ (w + 1#64).toNat < n := by
  have heq : (w + 1#64).toNat = w.toNat + 1 :=
    bv64_add1_toNat (Nat.lt_trans h1 (Nat.lt_trans hn (by decide)))
  exact ⟨heq, heq.symm ▸ h1⟩

private theorem t_bv64_u32_add_eq {a b : BitVec 32} :
    (BitVec.setWidth 64 a + BitVec.setWidth 64 b).toNat = a.toNat + b.toNat := by
  have ha : a.toNat < 2 ^ 64 := Nat.lt_trans a.isLt (by decide)
  have hb : b.toNat < 2 ^ 64 := Nat.lt_trans b.isLt (by decide)
  have hab : a.toNat + b.toNat < 2 ^ 64 :=
    Nat.lt_trans (Nat.add_lt_add a.isLt b.isLt) (by decide)
  simp only [BitVec.toNat_add, BitVec.toNat_setWidth,
    Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb, Nat.mod_eq_of_lt hab]

private theorem t_del_idx3_bounds {idx dcap len : Nat}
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
    rw [(t_bv64_add1_eq_lt (w := BitVec.ofNat 64 (3 * idx)) (h3i.symm ▸ h1) hlt61).1, h3i]
  have h3i_2 : (BitVec.ofNat 64 (3 * idx) + 2#64).toNat = 3 * idx + 2 := by
    rw [BitVec.toNat_add, h3i]
    exact Nat.mod_eq_of_lt (Nat.lt_trans h2 (Nat.lt_trans hlt61 (by decide)))
  exact ⟨h0, h1, h2, hlt61, h3i, h3i_1, h3i_2⟩

private theorem t_wvec_idx2_bounds {rw mv len : Nat}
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

private theorem t_wstk_len_lt61 {len wcap : Nat} (hlen : len = wcap) (hwc : wcap < 2 ^ 31) :
    len < 2 ^ 61 :=
  Nat.lt_trans (hlen ▸ hwc) (by decide)

private theorem t_bv64_add3_idx {idx dcap : Nat} (hlt : idx < dcap) (hcap : dcap < 2 ^ 31) :
    BitVec.ofNat 64 (3 * idx) + 3 = BitVec.ofNat 64 (3 * (idx + 1)) := by
  apply BitVec.eq_of_toNat_eq
  have h1 : 3 * (idx + 1) < 2 ^ 64 := t_mul3_lt_pow64 (Nat.succ_le_of_lt hlt) hcap
  have h0 : 3 * idx < 2 ^ 64 := t_mul3_lt_pow64 (Nat.le_of_lt hlt) hcap
  have hbv : (BitVec.ofNat 64 (3 * idx)).toNat = 3 * idx := bv64_ofNat_toNat h0
  change (BitVec.ofNat 64 (3 * idx) + 3#64).toNat = _
  rw [bv64_add3_toNat (hbv.symm ▸ (Nat.mul_succ 3 idx ▸ h1)), hbv, bv64_ofNat_toNat h1]
  exact (Nat.mul_succ 3 idx).symm

private c0_subexpr_slice! tHead from flushDelayedTailExpr at []
  cut [kPos at [to_jnz, jnzT], kZero at [to_jnz, jnzF]]
private c0_subexpr tPos from flushDelayedTailExpr at [to_jnz, jnzT]
private c0_subexpr_slice! tEntryHdr from tPos at []
  cut [kJoin at [to_group]]
private c0_subexpr tJoinOuter from tPos at [to_group]
private c0_subexpr! tExitBody from tPos at [to_group, body 0]
private c0_subexpr tWhile from tPos at [to_group, entry]
private c0_subexpr! tLoop from tWhile at [body 0]
private c0_subexpr_slice! tLoopHead from tLoop at []
  cut [kIn at [to_jnz, jnzT], kOut at [to_jnz, jnzF]]
private c0_subexpr tInLoop from tLoop at [to_jnz, jnzT]
private c0_subexpr_slice! tLoadEntry from tInLoop at []
  cut [kDisp at [to_group]]
private c0_subexpr_slice! tLoadDel from tLoadEntry at []
  cut [kWv at [to_load 3, loadSkip]]
private c0_subexpr tLoadWvec from tLoadEntry at [to_load 3, loadSkip]
private c0_subexpr tDisp from tInLoop at [to_group]

private c0_subexpr_slice! tSentinelPre from flushSentinelBranchExpr at []
  cut [kLoads at [to_jnz, jnzT, to_jnz, jnzT]]
private c0_subexpr_slice! tSentinelLds from flushSentinelBranchExpr
  at [to_jnz, jnzT, to_jnz, jnzT]
  cut [kStore at [to_jnz, jnzT, to_jnz, jnzT]]
private c0_subexpr tSentinelSt from flushSentinelBranchExpr
  at [to_jnz, jnzT, to_jnz, jnzT, to_jnz, jnzT, to_jnz, jnzT]
private c0_subexpr_slice! tSentinelSt1 from tSentinelSt at []
  cut [kSt2 at [to_store 2, storeSkip]]
private c0_subexpr tSentinelWu from tSentinelSt at [to_store 3, storeSkip]

private c0_subexpr_slice! tEndChk from flushEndBranchExpr at []
  cut [kStore at [to_jnz, jnzT, to_jnz, jnzT, to_jnz, jnzT]]
private c0_subexpr tEndSt from flushEndBranchExpr
  at [to_jnz, jnzT, to_jnz, jnzT, to_jnz, jnzT]
private c0_subexpr_slice! tEndSt1 from tEndSt at []
  cut [kSt2 at [to_store 2, storeSkip]]
private c0_subexpr tEndSt2 from tEndSt at [to_store 2, storeSkip]
private c0_subexpr_slice! tWvecBump from tEndSt2 at []
  cut [kBump at [to_store, storeSkip]]
private c0_subexpr tAdd2Jump from tEndSt2 at [to_store, storeSkip]

private c0_subexpr tEmpty from tDisp at [entry, body 0, entry, body 0, entry]
private c0_subexpr_slice! tEmptyChk from tEmpty at []
  cut [kStore at [to_jnz, jnzT, to_jnz, jnzT, to_jnz, jnzT]]
private c0_subexpr tEmptySt from tEmpty at [to_jnz, jnzT, to_jnz, jnzT, to_jnz, jnzT]
private c0_subexpr_slice! tEmptySt1 from tEmptySt at []
  cut [kSt2 at [to_store 2, storeSkip]]

private c0_subexpr tSlow from tDisp at [entry, body 0, entry, body 0, body 0]
private c0_subexpr_slice! tSlowStore from tSlow at []
  cut [kAfter at [to_store 2, storeSkip]]
private c0_subexpr tSlowJoin from tSlow at [to_store 2, storeSkip]
private c0_subexpr tSlowReload from tSlow at [to_store 2, storeSkip, body 0]

/-! ## Pure 2-Atom Building-Block Lemmas for `flushDelayedTailExpr` -/

private theorem tHead_wp {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    {di : BitVec 64} {kPos kZero : Expr Val Cont [i64]}
    (hPos : 0 < di.toNat → wp Γ Q X kPos m)
    (hZero : di.toNat = 0 → wp Γ Q X kZero m) :
    wp Γ Q X (tHead di kPos kZero) m := by
  unfold tHead
  sym =>
    fsteps_nogrp
    · ftactic =>
        exact hPos (by simpa using (by assumption : BitVec.toNat (0 : BitVec 64) < di.toNat))
    · ftactic =>
        have hnp : ¬0 < di.toNat := by
          simpa using (by assumption : ¬BitVec.toNat (0 : BitVec 64) < di.toNat)
        exact hZero (Nat.eq_zero_of_not_pos hnp)

private theorem tEntryHdr_wp {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    {ctx : PropStaticCtx} {hMem : FullHdr} {R_hdr : Mem 64 → Prop}
    {kJoin : BitVec 64 → BitVec 64 → BitVec 64 → Expr Val Cont [i64]}
    (hm : (Eq (hMem.At ctx.hp) ⋆ R_hdr) m)
    (hk : wp Γ Q X (kJoin hMem.wcap hMem.wlen hMem.wusable) m) :
    wp Γ Q X (tEntryHdr ctx kJoin) m := by
  unfold tEntryHdr
  sym =>
    fsteps_nogrp
    · ftactic => exact hk

private theorem tSlowStore_wp {Γ : Env} {Q : Post [i64]} {X : XPost} {ml : Mem 64}
    {ctx : PropStaticCtx} {wl wu : BitVec 64} {hMem : FullHdr} {R_hdr : Mem 64 → Prop}
    {kAfter : Expr Val Cont [i64]}
    (hm : (Eq (hMem.At ctx.hp) ⋆ R_hdr) ml)
    (hk : ∀ m' : Mem 64, (Eq (((hMem.set_wlen wl).set_wusable wu).At ctx.hp) ⋆ R_hdr) m' →
      wp Γ Q X kAfter m') :
    wp Γ Q X (tSlowStore ctx wl wu kAfter) ml := by
  unfold tSlowStore
  sym =>
    fsteps_nogrp
    · ftactic => exact hk _ (by assumption)

private theorem tSlowReload_wp {Γ : Env} {Q : Post [i64]} {X : XPost} {mc : Mem 64}
    {ctx : PropStaticCtx} {hMem' : FullHdr} {R_hdr : Mem 64 → Prop}
    {kJ5 : Cont [i64, i64, i64, i64, i64]} {j cf' : BitVec 64}
    (hm : (Eq (hMem'.At ctx.hp) ⋆ R_hdr) mc)
    (hk : kJ5 (hMem'.watch_stk, cf', hMem'.wlen, hMem'.wusable, j, ()) mc) :
    wp Γ Q X (tSlowReload ctx (kJ5, ()) j cf') mc := by
  unfold tSlowReload
  sym =>
    fsteps_nogrp

private theorem tWvecBump_wp {Γ : Env} {Q : Post [i64]} {X : XPost} {ml : Mem 64}
    {ctx : PropStaticCtx} {rw sz_bv : BitVec 32}
    {wvec : List (BitVec 32)} {R_wv : Mem 64 → Prop}
    {kBump : Expr Val Cont [i64]}
    (hwv_lt61 : wvec.length < 2 ^ 61) (hwv_b1 : 2 * rw.toNat + 1 < wvec.length)
    (hm : (array (t := i32) ctx.wvecPtr wvec ⋆ R_wv) ml)
    (hOk : ∀ (m' : Mem 64),
      let wvec' := wvec.set (2 * rw.toNat + 1)
        (BitVec.setWidth 32 (BitVec.setWidth 64 sz_bv + 2#64))
      (array (t := i32) ctx.wvecPtr wvec' ⋆ R_wv) m' →
      wp Γ Q X kBump m') :
    wp Γ Q X (tWvecBump ctx (BitVec.setWidth 64 rw <<< 1#64)
      (BitVec.setWidth 64 sz_bv) kBump) ml := by
  have hrw64_1 := bv64_shl1_u32_add1 rw
  have hrw64_1_bd : (BitVec.setWidth 64 rw <<< 1#64 + 1#64).toNat < wvec.length :=
    hrw64_1.symm ▸ hwv_b1
  have _ := hwv_lt61; have _ := hrw64_1_bd
  unfold tWvecBump
  sym =>
    fsteps_nogrp
    · ftactic =>
        exact hOk _ (by rw [← (by assumption : _ = wvec.set _ _)]; assumption)

private theorem tEndSt1_wp {Γ : Env} {Q : Post [i64]} {X : XPost} {ml : Mem 64}
    {wstkPtr wl : BitVec 64} {ow cr : BitVec 32}
    {wstk : List (BitVec 32)} {R_ws : Mem 64 → Prop}
    {kSt2 : Expr Val Cont [i64]}
    (hws_lt61 : wstk.length < 2 ^ 61) (hwl2_ws : wl.toNat + 2 ≤ wstk.length)
    (hm : (array (t := i32) wstkPtr wstk ⋆ R_ws) ml)
    (hOk : ∀ (m' : Mem 64),
      let wstk' := (wstk.set wl.toNat ow).set (wl.toNat + 1) cr
      (array (t := i32) wstkPtr wstk' ⋆ R_ws) m' →
      wp Γ Q X kSt2 m') :
    wp Γ Q X (tEndSt1 wstkPtr wl ow cr kSt2) ml := by
  have hwl1_ws : wl.toNat + 1 < wstk.length := hwl2_ws
  have hwl0_ws : wl.toNat < wstk.length := Nat.lt_trans (Nat.lt_succ_self _) hwl1_ws
  obtain ⟨hwl1_eq, hwl1_bd⟩ := t_bv64_add1_eq_lt hwl1_ws hws_lt61
  have _ := hwl0_ws; have _ := hwl1_eq; have _ := hwl1_bd
  unfold tEndSt1
  sym =>
    fsteps_nogrp
    · ftactic =>
        have hws_eq2 : _ = (wstk.set wl.toNat ow).set (wl.toNat + 1) cr :=
          list_set2_eq (by assumption) (by assumption)
        exact hOk _ (by rw [← hws_eq2]; assumption)

private theorem tSentinelPre_wp {Γ : Env} {Q : Post [i64]} {X : XPost} {ml : Mem 64}
    {wl : BitVec 64} {off_bv sz_bv : BitVec 32}
    {kJ8 : Cont []} {kLoads : Expr Val Cont [i64]}
    (hwl_le : wl.toNat ≤ 2 ^ 61)
    (hOk : 0 < sz_bv.toNat → off_bv.toNat + sz_bv.toNat + 2 ≤ wl.toNat → wp Γ Q X kLoads ml)
    (hFail : kJ8 () ml) :
    wp Γ Q X (tSentinelPre wl (BitVec.setWidth 64 off_bv)
      (BitVec.setWidth 64 sz_bv) kJ8 kLoads) ml := by
  have _ := hwl_le
  unfold tSentinelPre
  sym =>
    fsteps_nogrp
    · ftactic => exact hOk (by assumption) (by assumption)

private theorem tSentinelLds_wp {Γ : Env} {Q : Post [i64]} {X : XPost} {ml : Mem 64}
    {wstkPtr : BitVec 64} {off_bv sz_bv : BitVec 32}
    {wstk : List (BitVec 32)} {R_stk : Mem 64 → Prop}
    {kJ8 : Cont []} {kStore : Expr Val Cont [i64]}
    (hws_lt61 : wstk.length < 2 ^ 61)
    (h0_bd : off_bv.toNat + sz_bv.toNat < wstk.length)
    (h1_bd : off_bv.toNat + sz_bv.toNat + 1 < wstk.length)
    (hm : (array (t := i32) wstkPtr wstk ⋆ R_stk) ml)
    (hOk :
      wstk[off_bv.toNat + sz_bv.toNat]? = some 0xFFFFFFFF#32 →
      wstk[off_bv.toNat + sz_bv.toNat + 1]? = some 0xFFFFFFFF#32 →
      wp Γ Q X kStore ml)
    (hFail : kJ8 () ml) :
    wp Γ Q X (tSentinelLds wstkPtr (BitVec.setWidth 64 off_bv)
      (BitVec.setWidth 64 sz_bv) kJ8 kStore) ml := by
  have hsum := t_bv64_u32_add_eq (a := off_bv) (b := sz_bv)
  have hsum0_bd : (BitVec.setWidth 64 off_bv + BitVec.setWidth 64 sz_bv).toNat < wstk.length :=
    hsum.symm ▸ h0_bd
  obtain ⟨hsum1, hsum1_bd⟩ :=
    t_bv64_add1_eq_lt (w := BitVec.setWidth 64 off_bv + BitVec.setWidth 64 sz_bv)
      (hsum.symm ▸ h1_bd) hws_lt61
  have _ := hsum; have _ := hsum0_bd; have _ := hsum1; have _ := hsum1_bd
  unfold tSentinelLds
  sym =>
    fsteps_nogrp
    · ftactic =>
        have hs0 : wstk[off_bv.toNat + sz_bv.toNat]? = some 0xFFFFFFFF#32 := by
          rw [List.getElem?_eq_getElem h0_bd]; exact congrArg some (by assumption)
        have hs1 : wstk[off_bv.toNat + sz_bv.toNat + 1]? = some 0xFFFFFFFF#32 := by
          rw [List.getElem?_eq_getElem h1_bd]; exact congrArg some (by assumption)
        exact hOk hs0 hs1

private theorem tSentinelSt1_wp {Γ : Env} {Q : Post [i64]} {X : XPost} {ml : Mem 64}
    {wstkPtr : BitVec 64} {ow cr off_bv sz_bv : BitVec 32}
    {wstk : List (BitVec 32)} {R_ws : Mem 64 → Prop}
    {kSt2 : Expr Val Cont [i64]}
    (hws_lt61 : wstk.length < 2 ^ 61)
    (h0_bd : off_bv.toNat + sz_bv.toNat < wstk.length)
    (h1_bd : off_bv.toNat + sz_bv.toNat + 1 < wstk.length)
    (hm : (array (t := i32) wstkPtr wstk ⋆ R_ws) ml)
    (hOk : ∀ (m' : Mem 64),
      let wstk' := (wstk.set (off_bv.toNat + sz_bv.toNat) ow).set
        (off_bv.toNat + sz_bv.toNat + 1) cr
      (array (t := i32) wstkPtr wstk' ⋆ R_ws) m' →
      wp Γ Q X kSt2 m') :
    wp Γ Q X (tSentinelSt1 wstkPtr ow cr (BitVec.setWidth 64 off_bv)
      (BitVec.setWidth 64 sz_bv) kSt2) ml := by
  have hsum := t_bv64_u32_add_eq (a := off_bv) (b := sz_bv)
  have hsum0_bd : (BitVec.setWidth 64 off_bv + BitVec.setWidth 64 sz_bv).toNat < wstk.length :=
    hsum.symm ▸ h0_bd
  obtain ⟨hsum1, hsum1_bd⟩ :=
    t_bv64_add1_eq_lt (w := BitVec.setWidth 64 off_bv + BitVec.setWidth 64 sz_bv)
      (hsum.symm ▸ h1_bd) hws_lt61
  have _ := hsum0_bd; have _ := hsum1; have _ := hsum1_bd
  unfold tSentinelSt1
  sym =>
    fsteps_nogrp
    · ftactic =>
        have hws_eq2 : _ =
            (wstk.set (off_bv.toNat + sz_bv.toNat) ow).set
              (off_bv.toNat + sz_bv.toNat + 1) cr :=
          list_set2_eq (by assumption) (by assumption)
        exact hOk _ (by rw [← hws_eq2]; assumption)

private theorem tSentinelWu_wp {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    {wstkPtr confl wl wu : BitVec 64} {kJ7 : Cont [i64, i64, i64, i64]}
    (hOk : ∀ wu' : BitVec 64, kJ7 (wstkPtr, confl, wl, wu', ()) m) :
    wp Γ Q X (tSentinelWu wstkPtr confl wl wu kJ7) m := by
  unfold tSentinelWu
  refine wp_join_state1 (t := i64) (α := BitVec 64) (fun x => x)
    (fun _ m'' => m'' = m)
    (fun _ wu' m'' hm'' => by subst hm''; rw [Blocks.get_here]; exact hOk wu') ?_
  intro _ _
  sym =>
    fsteps_nogrp
    · ftactic => rfl
    · ftactic => rfl

private theorem tEndChk_wp {Γ : Env} {Q : Post [i64]} {X : XPost} {ml : Mem 64}
    {wl wcap : BitVec 64} {off_bv sz_bv : BitVec 32}
    {kJ10 : Cont []} {kStore : Expr Val Cont [i64]}
    (hwc_lt32 : wcap.toNat < 2 ^ 31) (hwl_le : wl.toNat ≤ wcap.toNat)
    (hOk : 0 < sz_bv.toNat → off_bv.toNat + sz_bv.toNat = wl.toNat →
      wl.toNat + 2 ≤ wcap.toNat → wp Γ Q X kStore ml)
    (hFail : kJ10 () ml) :
    wp Γ Q X (tEndChk wl wcap (BitVec.setWidth 64 off_bv)
      (BitVec.setWidth 64 sz_bv) kJ10 kStore) ml := by
  have _ := hwc_lt32; have _ := hwl_le
  unfold tEndChk
  sym =>
    fsteps_nogrp
    · ftactic =>
        exact hOk (by assumption) (bv32_sum_eq_u64_toNat (by assumption)) (by assumption)

private theorem tEmptyChk_wp {Γ : Env} {Q : Post [i64]} {X : XPost} {ml : Mem 64}
    {wcap wl : BitVec 64} {sz_bv : BitVec 32}
    {kFail : Cont []} {kStore : Expr Val Cont [i64]}
    (hwc_lt32 : wcap.toNat < 2 ^ 31) (hwl_le : wl.toNat ≤ wcap.toNat)
    (hOk : sz_bv.toNat = 0 → 0 < wl.toNat → wl.toNat + 2 ≤ wcap.toNat → wp Γ Q X kStore ml)
    (hFail : kFail () ml) :
    wp Γ Q X (tEmptyChk wcap wl (BitVec.setWidth 64 sz_bv) (kFail, ()) kStore) ml := by
  have _ := hwc_lt32; have _ := hwl_le
  unfold tEmptyChk
  sym =>
    fsteps_nogrp
    · ftactic =>
        exact hOk (bv32_toNat_eq_zero_of_setWidth64 (by assumption))
          (by simpa using (by assumption : BitVec.toNat (0 : BitVec 64) < wl.toNat))
          (by assumption)

private theorem tEmptySt1_wp {Γ : Env} {Q : Post [i64]} {X : XPost} {ml : Mem 64}
    {ctx : PropStaticCtx} {wl : BitVec 64} {rw : BitVec 32}
    {wvec : List (BitVec 32)} {R_wv : Mem 64 → Prop}
    {kSt2 : Expr Val Cont [i64]}
    (hwv_lt61 : wvec.length < 2 ^ 61)
    (hwv_b0 : 2 * rw.toNat < wvec.length) (hwv_b1 : 2 * rw.toNat + 1 < wvec.length)
    (hm : (array (t := i32) ctx.wvecPtr wvec ⋆ R_wv) ml)
    (hOk : ∀ (m' : Mem 64),
      let wvec' := (wvec.set (2 * rw.toNat) (BitVec.setWidth 32 wl)).set (2 * rw.toNat + 1) 2#32
      (array (t := i32) ctx.wvecPtr wvec' ⋆ R_wv) m' →
      wp Γ Q X kSt2 m') :
    wp Γ Q X (tEmptySt1 ctx wl (BitVec.setWidth 64 rw <<< 1#64) kSt2) ml := by
  have hrw64 := bv64_shl1_u32 rw
  have hrw64_1 := bv64_shl1_u32_add1 rw
  have hrw64_bd : (BitVec.setWidth 64 rw <<< 1#64).toNat < wvec.length := hrw64.symm ▸ hwv_b0
  have hrw64_1_bd : (BitVec.setWidth 64 rw <<< 1#64 + 1#64).toNat < wvec.length :=
    hrw64_1.symm ▸ hwv_b1
  have _ := hwv_lt61; have _ := hrw64_bd; have _ := hrw64_1_bd
  unfold tEmptySt1
  sym =>
    fsteps_nogrp
    · ftactic =>
        have hwv_eq2 : _ =
            (wvec.set (2 * rw.toNat) (BitVec.setWidth 32 wl)).set (2 * rw.toNat + 1) 2#32 :=
          list_set2_eq (by assumption) (by assumption)
        exact hOk _ (by rw [← hwv_eq2]; assumption)

private theorem tLoadDel_wp {Γ : Env} {Q : Post [i64]} {X : XPost} {ml : Mem 64}
    {ctx : PropStaticCtx} {del : List (BitVec 32)} {R_del : Mem 64 → Prop}
    {idx dcap : Nat}
    {kWv : BitVec 32 → BitVec 32 → BitVec 32 → Expr Val Cont [i64]}
    (hdl_len : del.length = 3 * dcap) (hdcap_lt : dcap < 2 ^ 31) (hidx_lt : idx < dcap)
    (hm : (array (t := i32) ctx.delPtr del ⋆ R_del) ml)
    (hk : ∀ (h3i0 : 3 * idx < del.length) (h3i1 : 3 * idx + 1 < del.length)
      (h3i2 : 3 * idx + 2 < del.length),
      wp Γ Q X (kWv (del[3 * idx]'h3i0) (del[3 * idx + 1]'h3i1) (del[3 * idx + 2]'h3i2)) ml) :
    wp Γ Q X (tLoadDel ctx (BitVec.ofNat 64 (3 * idx)) kWv) ml := by
  obtain ⟨h3i0, h3i1, h3i2, hdl_lt61, h3i, h3i_1, h3i_2⟩ :=
    t_del_idx3_bounds hdl_len hdcap_lt hidx_lt
  have h3i_bd0 : (BitVec.ofNat 64 (3 * idx)).toNat < del.length := h3i.symm ▸ h3i0
  have h3i_bd1 : (BitVec.ofNat 64 (3 * idx) + 1#64).toNat < del.length := h3i_1.symm ▸ h3i1
  have h3i_bd2 : (BitVec.ofNat 64 (3 * idx) + 2#64).toNat < del.length := h3i_2.symm ▸ h3i2
  have _ := hdl_lt61; have _ := h3i_bd0; have _ := h3i_bd1; have _ := h3i_bd2
  unfold tLoadDel
  sym =>
    fsteps_nogrp
    · ftactic =>
        simpa only [h3i, h3i_1, h3i_2] using hk h3i0 h3i1 h3i2

private theorem tLoadWvec_wp {Γ : Env} {Q : Post [i64]} {X : XPost} {ml : Mem 64}
    {ctx : PropStaticCtx} {wvec : List (BitVec 32)} {R_wv : Mem 64 → Prop}
    {rw ow cr : BitVec 32} {mv : Nat}
    {kDisp : BitVec 32 → BitVec 32 → BitVec 64 → BitVec 64 → BitVec 64 → Expr Val Cont [i64]}
    (hwv_len : wvec.length = 4 * mv) (hmv_lt : 2 * mv < 2 ^ 32) (hrw_lt : rw.toNat < 2 * mv)
    (hm : (array (t := i32) ctx.wvecPtr wvec ⋆ R_wv) ml)
    (hk : ∀ (hwv_b0 : 2 * rw.toNat < wvec.length) (hwv_b1 : 2 * rw.toNat + 1 < wvec.length),
      wvec.length < 2 ^ 61 →
      wp Γ Q X (kDisp ow cr (BitVec.setWidth 64 rw <<< 1#64)
        (BitVec.setWidth 64 (wvec[2 * rw.toNat]'hwv_b0))
        (BitVec.setWidth 64 (wvec[2 * rw.toNat + 1]'hwv_b1))) ml) :
    wp Γ Q X (tLoadWvec ctx kDisp rw ow cr) ml := by
  obtain ⟨hwv_b0, hwv_b1, hwv_lt61⟩ := t_wvec_idx2_bounds hwv_len hmv_lt hrw_lt
  have hrw64 := bv64_shl1_u32 rw
  have hrw64_1 := bv64_shl1_u32_add1 rw
  have hrw64_bd : (BitVec.setWidth 64 rw <<< 1#64).toNat < wvec.length := hrw64.symm ▸ hwv_b0
  have hrw64_1_bd : (BitVec.setWidth 64 rw <<< 1#64 + 1#64).toNat < wvec.length :=
    hrw64_1.symm ▸ hwv_b1
  have _ := hrw64_bd; have _ := hrw64_1_bd
  unfold tLoadWvec
  sym =>
    fsteps_nogrp
    · ftactic =>
        have hsh : BitVec.setWidth 64 rw <<< (1 : Nat) = BitVec.setWidth 64 rw <<< 1#64 := rfl
        simpa only [hrw64, hrw64_1, hsh] using hk hwv_b0 hwv_b1 hwv_lt61

/-! ## Loop Step, Slow Fallback, Exit Block & `flushDelayedTailExpr_wp` -/

private abbrev FlushStepSt : Type := FullHdr × List (BitVec 32) × List (BitVec 32)

private def FlushStepInv (F_cur : List (List Nat)) (ctx : PropStaticCtx) (wstkPtr : BitVec 64)
    (hMem h0 : FullHdr) (vs0 : ArrVals) (idx dlen skip_lit : Nat) (Rrem : Mem 64 → Prop)
    (st : FlushStepSt) (m' : Mem 64) : Prop :=
  st.1 = flushHdr h0 st.1.wlen st.1.wusable ∧
  FlushLoopInv F_cur h0 st.1 vs0 (flushVals vs0 st.2.1 st.2.2 vs0.wsort) 0 (idx + 1) dlen
    skip_lit ∧
  TailFastMem ctx wstkPtr hMem h0 st.2.1 st.2.2 vs0.wsort vs0.delayed Rrem m'

private abbrev TailExitSt : Type :=
  FullHdr × FullHdr × List (BitVec 32) × List (BitVec 32) ×
    List (BitVec 32) × BitVec 64 × BitVec 64

private def TailExitInv (F_cur : List (List Nat)) (ctx : PropStaticCtx)
    (hMem h0 : FullHdr) (vs0 : ArrVals) (di confl : BitVec 64)
    (dlen skip_lit : Nat) (Rrem : Mem 64 → Prop)
    (st : TailExitSt) (m' : Mem 64) : Prop :=
  let hMem' := st.1
  let h' := st.2.1
  let wvec' := st.2.2.1
  let wstk' := st.2.2.2.1
  let wsort' := st.2.2.2.2.1
  let cf' := st.2.2.2.2.2.1
  let j' := st.2.2.2.2.2.2
  h' = flushHdr h0 h'.wlen h'.wusable ∧
  (cf' = confl ∨ cf' = 2#64) ∧
  FlushWatchesPost F_cur h0 h' vs0 (flushVals vs0 wvec' wstk' wsort') 0 dlen skip_lit ∧
  (j'.toNat < di.toNat → hMem' = (hMem.set_wlen h'.wlen).set_wusable h'.wusable) ∧
  (di.toNat ≤ j'.toNat → hMem' = hMem) ∧
  FlushMemCfg ctx.hp hMem' h0 wvec' wstk' wsort' vs0.delayed Rrem m'

private def TailLoopCtx (Γ : Env) (ctx : PropStaticCtx)
    (wstkPtr : BitVec 64) (hMem h0 : FullHdr) (vs0 : ArrVals)
    (dlen skip_lit : Nat) : Prop :=
  Γ.Has "kissat_flush_delayed_slow" flushDelayedSlowSpec ∧
  ctx.wvecPtr = h0.watch_vec ∧ ctx.delPtr = h0.delayed ∧ wstkPtr = h0.watch_stk ∧
  h0.CfgEq hMem ∧
  hMem.cur_vars = h0.cur_vars ∧ hMem.max_vars = h0.max_vars ∧
  hMem.arena_len = h0.arena_len ∧ hMem.delayed_cap = h0.delayed_cap ∧
  hMem.trail_end.toNat ≤ hMem.cur_vars.toNat ∧
  hMem.propagated.toNat ≤ hMem.trail_end.toNat ∧
  PropSearchHdrBounds h0 ∧ ArrLensOk h0 delayedFlushArrs vs0 ∧
  DelayedWatchesOk h0.cur_vars.toNat h0.arena_len.toNat vs0.arena vs0.delayed dlen skip_lit

private abbrev TailJ12St : Type :=
  FullHdr × FullHdr × List (BitVec 32) × List (BitVec 32) × List (BitVec 32) × BitVec 64

private theorem tSlow_wp {Γ : Env} {Q : Post [i64]} {X : XPost} {ml : Mem 64}
    {F_cur : List (List Nat)} {ctx : PropStaticCtx} {wstkPtr di confl : BitVec 64}
    {hMem h0 hL : FullHdr} {vs0 : ArrVals} {idx dlen skip_lit : Nat}
    {wvec wstk : List (BitVec 32)} {Rrem : Mem 64 → Prop}
    {kJ5 : Cont [i64, i64, i64, i64, i64]}
    (tlc : TailLoopCtx Γ ctx wstkPtr hMem h0 vs0 dlen skip_lit)
    (hdc_lt32 : h0.delayed_cap.toNat < 2 ^ 31)
    (hdlen_cap : dlen ≤ h0.delayed_cap.toNat) (hdi : di.toNat = 3 * dlen)
    (hidx_lt : idx < dlen) (heqL : hL = flushHdr h0 hL.wlen hL.wusable)
    (hfl : FlushLoopInv F_cur h0 hL vs0 (flushVals vs0 wvec wstk vs0.wsort) 0 idx dlen skip_lit)
    (hm_l : TailFastMem ctx wstkPtr hMem h0 wvec wstk vs0.wsort vs0.delayed Rrem ml)
    (hJ5 : ∀ (st : TailExitSt) (mc : Mem 64),
      TailExitInv F_cur ctx hMem h0 vs0 di confl dlen skip_lit Rrem st mc →
      kJ5 (st.2.1.watch_stk, st.2.2.2.2.2.1, st.2.1.wlen, st.2.1.wusable,
        st.2.2.2.2.2.2, ()) mc) :
    wp Γ Q X (tSlow ctx di confl (kJ5, ()) hL.wlen hL.wusable (BitVec.ofNat 64 (3 * idx))) ml := by
  obtain ⟨hSlow, hctx_wv, hctx_del, hwstk, hc0, hmem_cv, hmem_mv, hmem_al, hmem_dc,
    hmem_te, hmem_prop, hb0, _, hdok⟩ := tlc
  have hm_cfg := tailFastMem_to_cfg hctx_wv hctx_del hwstk hm_l
  clear hm_l
  let j := BitVec.ofNat 64 (3 * idx)
  have hlt_cap := Nat.lt_of_lt_of_le hidx_lt hdlen_cap
  have hj_lt_di : j.toNat < di.toNat := by
    rw [bv64_ofNat_toNat (t_mul3_lt_pow64 (Nat.le_of_lt hlt_cap) hdc_lt32), hdi]
    exact Nat.mul_lt_mul_of_pos_left hidx_lt (by decide : 0 < 3)
  refine tSlowStore_wp (kAfter := tSlowJoin ctx di confl (kJ5, ()) j) hm_cfg fun ms hms => ?_
  unfold tSlowJoin
  let J12Inv : TailJ12St → Mem 64 → Prop := fun st mc =>
    let hMem' := st.1; let h' := st.2.1; let wvec' := st.2.2.1
    let wstk' := st.2.2.2.1; let wsort' := st.2.2.2.2.1; let cf' := st.2.2.2.2.2
    h' = flushHdr h0 h'.wlen h'.wusable ∧
    (cf' = confl ∨ cf' = 2#64) ∧
    FlushWatchesPost F_cur h0 h' vs0 (flushVals vs0 wvec' wstk' wsort') 0 dlen skip_lit ∧
    hMem' = (hMem.set_wlen h'.wlen).set_wusable h'.wusable ∧
    FlushMemCfg ctx.hp hMem' h0 wvec' wstk' wsort' vs0.delayed Rrem mc
  refine wp_join_state1 (t := i64) (α := TailJ12St)
    (fun st => st.2.2.2.2.2) J12Inv ?_ ?_
  · intro _ st mc ⟨heqh', hcf', hp', hmMem', hm'⟩
    rw [Blocks.get_here]
    have hws_m : st.1.watch_stk = st.2.1.watch_stk := by
      rw [hmMem', heqh', fullHdr_watch_stk_flushHdr]
      exact (cfgEq_watch_stk hc0).symm
    have hwl_m : st.1.wlen = st.2.1.wlen := by rw [hmMem']; rfl
    have hwu_m : st.1.wusable = st.2.1.wusable := by rw [hmMem']; rfl
    exact tSlowReload_wp hm'
      (hws_m.symm ▸ hwl_m.symm ▸ hwu_m.symm ▸
        hJ5 (st.1, st.2.1, st.2.2.1, st.2.2.2.1, st.2.2.2.2.1, st.2.2.2.2.2, j) mc
          ⟨heqh', hcf', hp', fun _ => hmMem',
            fun hge => absurd (Nat.lt_of_lt_of_le hj_lt_di hge) (Nat.lt_irrefl _), hm'⟩)
  · intro J12 hJ12
    c0_hcall hSlow
    refine flushTail_slow_call hc0 hmem_cv hmem_mv hmem_al hmem_dc hmem_te hmem_prop hb0 hdc_lt32
      hdlen_cap hdi hidx_lt hdok heqL hfl hms
      fun ok wlen' wu' wvec' wstk' wsort' m' hp' hm' => ?_
    have hM_eq : (hMem.set_wlen wlen').set_wusable wu' =
        (hMem.set_wlen (flushHdr h0 wlen' wu').wlen).set_wusable
          (flushHdr h0 wlen' wu').wusable := by
      rw [fullHdr_wlen_flushHdr, fullHdr_wusable_flushHdr]
    sym =>
      fstep
      · ftactic =>
          exact hJ12 ((hMem.set_wlen wlen').set_wusable wu', flushHdr h0 wlen' wu',
            wvec', wstk', wsort', confl) m'
            ⟨flushHdr_eq_self _ _ _, Or.inl rfl, hp', hM_eq, hm'⟩
      · ftactic =>
          exact hJ12 ((hMem.set_wlen wlen').set_wusable wu', flushHdr h0 wlen' wu',
            wvec', wstk', wsort', 2#64) m'
            ⟨flushHdr_eq_self _ _ _, Or.inr rfl, hp', hM_eq, hm'⟩

private theorem tDisp_wp {Γ : Env} {Q : Post [i64]} {X : XPost} {ml : Mem 64}
    {F_cur : List (List Nat)} {ctx : PropStaticCtx} {wstkPtr di confl : BitVec 64}
    {hMem h0 hL : FullHdr} {vs0 : ArrVals} {idx dlen skip_lit : Nat}
    {wvec wstk : List (BitVec 32)} {Rrem : Mem 64 → Prop}
    {kJ5 : Cont [i64, i64, i64, i64, i64]} {kJ6 : Cont [i64, i64, i64]}
    (tlc : TailLoopCtx Γ ctx wstkPtr hMem h0 vs0 dlen skip_lit)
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
    (hm_l : TailFastMem ctx wstkPtr hMem h0 wvec wstk vs0.wsort vs0.delayed Rrem ml)
    (hJ5 : ∀ (st : TailExitSt) (mc : Mem 64),
      TailExitInv F_cur ctx hMem h0 vs0 di confl dlen skip_lit Rrem st mc →
      kJ5 (st.2.1.watch_stk, st.2.2.2.2.2.1, st.2.1.wlen, st.2.1.wusable,
        st.2.2.2.2.2.2, ()) mc)
    (hNext : ∀ (st : FlushStepSt) (m' : Mem 64),
      FlushStepInv F_cur ctx wstkPtr hMem h0 vs0 idx dlen skip_lit Rrem st m' →
      kJ6 (st.1.wlen, st.1.wusable, BitVec.ofNat 64 (3 * (idx + 1)), ()) m') :
    wp Γ Q X (tDisp ctx wstkPtr di confl hMem.wcap (kJ5, ()) (kJ6, ())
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
  have hwstk := tlc.2.2.2.1
  have hwc_mem0 : hMem.wcap = h0.wcap := congrArg FullHdrCfg.wcap tlc.2.2.2.2.1
  have hwc_m_lt32 : hMem.wcap.toNat < 2 ^ 31 := hwc_mem0.symm ▸ hwc_lt32
  have hwv_Lm : hL.wlen.toNat ≤ hMem.wcap.toNat := hwc_mem0.symm ▸ hwv_L
  have hb0 := tlc.2.2.2.2.2.2.2.2.2.2.2.1
  have hl0_del := tlc.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hdok := tlc.2.2.2.2.2.2.2.2.2.2.2.2.2
  have hd0 := delayed_get_eq rfl h3i0
  have hd1 := delayed_get_eq rfl h3i1
  have hd2 := delayed_get_eq rfl h3i2
  have hoff := delayed_get_eq rfl hwv_b0
  have hsz := delayed_get_eq rfl hwv_b1
  unfold tDisp
  let StepInv := FlushStepInv F_cur ctx wstkPtr hMem h0 vs0 idx dlen skip_lit Rrem
  refine wp_join_state (ts := [i64, i64, i64, i64]) (α := FlushStepSt)
    (fun st => (st.1.watch_stk, confl, st.1.wlen, st.1.wusable, ())) StepInv ?_ ?_
  · intro J7 st m' hst
    rw [Blocks.get_here]
    change kJ6 (st.1.wlen, st.1.wusable, BitVec.ofNat 64 (3 * idx) + 3, ()) m'
    rw [t_bv64_add3_idx (Nat.lt_of_lt_of_le hidx_lt hdlen_cap) hdc_lt32]
    exact hNext st m' hst
  · intro J7 hJ7
    refine wp_join0 (fun m'' => m'' = ml) ?_ ?_
    · intro J8 m'' hm''
      subst m''
      rw [Blocks.get_here]
      refine wp_join_state (ts := [i64, i64, i64, i64]) (α := FlushStepSt)
        (fun st => (st.1.watch_stk, confl, st.1.wlen, st.1.wusable, ()))
        (fun st m' => StepInv st m' ∧ st.1.wusable = hL.wusable)
        (fun _ st m' ⟨hst, _⟩ => by rw [Blocks.get_here]; exact hJ7 st m' hst) ?_
      intro J9 hJ9
      refine wp_join0 (fun m'' => m'' = ml) ?_ ?_
      · intro J10 m'' hm''
        subst m''
        rw [Blocks.get_here]
        refine wp_join0 (fun m'' => m'' = ml) ?_ ?_
        · intro J11 m'' hm''
          subst m''
          rw [Blocks.get_here]
          exact tSlow_wp tlc hdc_lt32 hdlen_cap hdi hidx_lt heqL hfl hm_l hJ5
        · intro J11 hJ11
          exact tEmptyChk_wp
            (kStore := tEmptySt ctx wstkPtr confl hL.wlen hL.wusable ow cr ridx (J9, ()))
            hwc_m_lt32 hwv_Lm
            (fun hsz0 hwl_pos hwl2_m =>
              have hwl2_le : hL.wlen.toNat + 2 ≤ h0.wcap.toNat := hwc_mem0 ▸ hwl2_m
              tEmptySt1_wp
                (kSt2 := tEndSt1 wstkPtr hL.wlen ow cr
                  (tAdd2Jump wstkPtr confl hL.wlen hL.wusable J9))
                hwv_lt61 hwv_b0 hwv_b1 hm_l fun _ hm1 =>
                tEndSt1_wp (kSt2 := tAdd2Jump wstkPtr confl hL.wlen hL.wusable J9)
                  hws_lt61 (hws_len.symm ▸ hwl2_le) (t_perm2 hm1) fun m' hm' =>
                  hwstk.symm ▸
                    hJ9 (flushHdr h0 (hL.wlen + 2#64) hL.wusable, _, _) m'
                      ⟨⟨flushHdr_eq_self _ _ _,
                        flush_empty_loopInv hL.wusable heqL hb0 hl0_del hdok hfl hidx_lt
                          hd0 hd1 hd2 hwv_len hws_len hwso_len hsz hsz0 hwl_pos hwl2_le,
                        t_perm2 hm'⟩, rfl⟩)
            (hJ11 ml rfl)
      · intro J10 hJ10
        change wp Γ Q X (tEndChk hL.wlen hMem.wcap doff dsz J10
          (tEndSt ctx wstkPtr confl hL.wlen hL.wusable ridx ow cr dsz J9)) ml
        exact tEndChk_wp
          (kStore := tEndSt ctx wstkPtr confl hL.wlen hL.wusable ridx ow cr dsz J9)
          hwc_m_lt32 hwv_Lm
          (fun hsz_pos hend_eq hwl2_m =>
            have hwl2_le : hL.wlen.toNat + 2 ≤ h0.wcap.toNat := hwc_mem0 ▸ hwl2_m
            tEndSt1_wp (kSt2 := tEndSt2 ctx wstkPtr confl hL.wlen hL.wusable ridx dsz J9)
              hws_lt61 (hws_len.symm ▸ hwl2_le) (t_perm2 hm_l) fun _ hm1 =>
              tWvecBump_wp (kBump := tAdd2Jump wstkPtr confl hL.wlen hL.wusable J9)
                hwv_lt61 hwv_b1 (t_perm2 hm1) fun m' hm' =>
                hwstk.symm ▸
                  hJ9 (flushHdr h0 (hL.wlen + 2#64) hL.wusable, _, _) m'
                    ⟨⟨flushHdr_eq_self _ _ _,
                      flush_end_loopInv hL.wusable heqL hb0 hl0_del hdok hfl hidx_lt
                        hd0 hd1 hd2 hwv_len hws_len hwso_len hoff hsz hsz_pos hend_eq hwl2_le,
                      hm'⟩, rfl⟩)
          (hJ10 ml rfl)
    · intro J8 hJ8
      have hwl_ws : hL.wlen.toNat ≤ wstk.length := hws_len.symm ▸ hwv_L
      let kSt := tSentinelSt ctx wstkPtr confl hL.wlen hL.wusable ridx ow cr doff dsz J7
      change wp Γ Q X (tSentinelPre hL.wlen doff dsz J8
        (tSentinelLds wstkPtr doff dsz J8 kSt)) ml
      refine tSentinelPre_wp (kLoads := tSentinelLds wstkPtr doff dsz J8 kSt)
        (Nat.le_of_lt (Nat.lt_of_le_of_lt hwl_ws hws_lt61)) ?_ (hJ8 ml rfl)
      intro hsz_pos hend2_le
      have h1_bd : off_bv.toNat + sz_bv.toNat + 1 < wstk.length := Nat.le_trans hend2_le hwl_ws
      have h0_bd : off_bv.toNat + sz_bv.toNat < wstk.length :=
        Nat.lt_trans (Nat.lt_succ_self _) h1_bd
      refine tSentinelLds_wp (kStore := kSt) hws_lt61 h0_bd h1_bd (t_perm2 hm_l) ?_ (hJ8 ml rfl)
      intro hs0 hs1
      refine tSentinelSt1_wp
        (kSt2 := tWvecBump ctx ridx dsz (tSentinelWu wstkPtr confl hL.wlen hL.wusable J7))
        hws_lt61 h0_bd h1_bd (t_perm2 hm_l) fun _ hm1 => ?_
      refine tWvecBump_wp (kBump := tSentinelWu wstkPtr confl hL.wlen hL.wusable J7)
        hwv_lt61 hwv_b1 (t_perm2 hm1) fun m' hm' => ?_
      refine tSentinelWu_wp fun wu' => ?_
      have hcomm := Nat.add_comm off_bv.toNat sz_bv.toNat
      have hfl_wu := flush_sentinel_loopInv wu' heqL hb0 hl0_del hdok
        hfl hidx_lt hd0 hd1 hd2 hwv_len hws_len hwso_len hoff hsz
        hsz_pos hend2_le (hcomm ▸ hs0) (hcomm ▸ hs1)
      dsimp only at hfl_wu
      rw [← hcomm] at hfl_wu
      exact hwstk.symm ▸ hJ7 (flushHdr h0 hL.wlen wu', _, _) m'
        ⟨flushHdr_eq_self _ _ _, hfl_wu, hm'⟩

private theorem t_flushLoopInv_lens {F_cur : List (List Nat)} {h0 hL : FullHdr} {vs0 : ArrVals}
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
    rw [← hcc]; exact hfl.bounds.dense.wlen_le
  exact ⟨hwv, hws, hwso, hwl⟩

private theorem tLoopHead_wp {Γ : Env} {Q : Post [i64]} {X : XPost} {ml : Mem 64}
    {di : BitVec 64} {idx dlen dcap : Nat}
    {kIn kOut : Expr Val Cont [i64]}
    (hidx_le : idx ≤ dlen) (hdlen_cap : dlen ≤ dcap) (hdc_lt32 : dcap < 2 ^ 31)
    (hdi : di.toNat = 3 * dlen)
    (hIn : idx < dlen → wp Γ Q X kIn ml)
    (hOut : idx = dlen → BitVec.ofNat 64 (3 * idx) = di → wp Γ Q X kOut ml) :
    wp Γ Q X (tLoopHead di (BitVec.ofNat 64 (3 * idx)) kIn kOut) ml := by
  have h3i : (BitVec.ofNat 64 (3 * idx)).toNat = 3 * idx :=
    bv64_ofNat_toNat (t_mul3_lt_pow64 (Nat.le_trans hidx_le hdlen_cap) hdc_lt32)
  have _ := h3i
  unfold tLoopHead
  sym =>
    fsteps_nogrp
    · ftactic =>
        exact hIn (Nat.lt_of_mul_lt_mul_left (hdi ▸ (by assumption : 3 * idx < di.toNat)))
    · ftactic =>
        have hge : dlen ≤ idx :=
          Nat.le_of_mul_le_mul_left (hdi ▸ (by assumption : di.toNat ≤ 3 * idx)) (by decide)
        have heq_idx : idx = dlen := Nat.le_antisymm hidx_le hge
        have hbv_di : BitVec.ofNat 64 (3 * idx) = di :=
          BitVec.eq_of_toNat_eq (h3i.trans ((congrArg (3 * ·) heq_idx).trans hdi.symm))
        exact hOut heq_idx hbv_di

private theorem tLoop_wp {Γ : Env} {Q : Post [i64]} {X : XPost} {ml : Mem 64}
    {F_cur : List (List Nat)} {ctx : PropStaticCtx} {wstkPtr di confl : BitVec 64}
    {hMem h0 hL : FullHdr} {vs0 : ArrVals} {idx dlen skip_lit : Nat}
    {wvec wstk : List (BitVec 32)} {Rrem : Mem 64 → Prop}
    {kJ5 : Cont [i64, i64, i64, i64, i64]} {kJ6 : Cont [i64, i64, i64]}
    (tlc : TailLoopCtx Γ ctx wstkPtr hMem h0 vs0 dlen skip_lit)
    (hdl_len : vs0.delayed.length = 3 * h0.delayed_cap.toNat)
    (hdc_lt32 : h0.delayed_cap.toNat < 2 ^ 31)
    (hmv_lt32 : 2 * h0.max_vars.toNat < 2 ^ 32)
    (hwc_lt32 : h0.wcap.toNat < 2 ^ 31)
    (hdlen_cap : dlen ≤ h0.delayed_cap.toNat) (hdi : di.toNat = 3 * dlen)
    (hidx_le : idx ≤ dlen) (heqL : hL = flushHdr h0 hL.wlen hL.wusable)
    (hfl : FlushLoopInv F_cur h0 hL vs0 (flushVals vs0 wvec wstk vs0.wsort) 0 idx dlen skip_lit)
    (hm_l : TailFastMem ctx wstkPtr hMem h0 wvec wstk vs0.wsort vs0.delayed Rrem ml)
    (hJ5 : ∀ (st : TailExitSt) (mc : Mem 64),
      TailExitInv F_cur ctx hMem h0 vs0 di confl dlen skip_lit Rrem st mc →
      kJ5 (st.2.1.watch_stk, st.2.2.2.2.2.1, st.2.1.wlen, st.2.1.wusable,
        st.2.2.2.2.2.2, ()) mc)
    (hNext : idx < dlen → ∀ (st : FlushStepSt) (m' : Mem 64),
      FlushStepInv F_cur ctx wstkPtr hMem h0 vs0 idx dlen skip_lit Rrem st m' →
      kJ6 (st.1.wlen, st.1.wusable, BitVec.ofNat 64 (3 * (idx + 1)), ()) m') :
    wp Γ Q X (tLoop ctx wstkPtr di confl hMem.wcap (kJ5, ()) (kJ6, ())
      hL.wlen hL.wusable (BitVec.ofNat 64 (3 * idx))) ml :=
  let j := BitVec.ofNat 64 (3 * idx)
  let kd := tDisp ctx wstkPtr di confl hMem.wcap (kJ5, ()) (kJ6, ()) hL.wlen hL.wusable j
  tLoopHead_wp
    (kIn := tInLoop ctx wstkPtr di confl hMem.wcap (kJ5, ()) (kJ6, ()) hL.wlen hL.wusable j)
    (kOut := Expr.jump kJ5
      (Arg.var wstkPtr, Arg.var confl, Arg.var hL.wlen, Arg.var hL.wusable, Arg.var j, ()))
    hidx_le hdlen_cap hdc_lt32 hdi
    (fun hidx_lt =>
      let ⟨hwv_len, hws_len, hwso_len, hwv_L⟩ := t_flushLoopInv_lens hfl
      have hb0 := tlc.2.2.2.2.2.2.2.2.2.2.2.1
      have hdok := tlc.2.2.2.2.2.2.2.2.2.2.2.2.2
      have hrw_mv : (vs0.delayed[3 * idx]?.getD 0#32).toNat < 2 * h0.max_vars.toNat :=
        Nat.lt_of_lt_of_le (hdok idx hidx_lt).1
          (Nat.mul_le_mul_left 2 hb0.dense.cur_vars_le)
      have hws_lt61 : wstk.length < 2 ^ 61 := t_wstk_len_lt61 hws_len hwc_lt32
      tLoadDel_wp (kWv := tLoadWvec ctx kd)
        hdl_len hdc_lt32 (Nat.lt_of_lt_of_le hidx_lt hdlen_cap) (t_perm3 hm_l)
        fun h3i0 h3i1 h3i2 =>
          have hrw_eq :
              (vs0.delayed[3 * idx]?.getD 0#32).toNat = (vs0.delayed[3 * idx]'h3i0).toNat :=
            congrArg (fun o => (o.getD 0#32).toNat) (List.getElem?_eq_getElem h3i0)
          tLoadWvec_wp (kDisp := kd) hwv_len hmv_lt32 (hrw_eq ▸ hrw_mv) hm_l
            fun hwv_b0 hwv_b1 hwv_lt61 =>
              tDisp_wp tlc hdc_lt32 hwc_lt32 hdlen_cap hdi hidx_lt heqL hfl
                hwv_len hws_len hwso_len hwv_L hwv_lt61 hws_lt61 h3i0 h3i1 h3i2 hwv_b0 hwv_b1
                hm_l hJ5 (hNext hidx_lt))
    fun hidx_eq hbv_di => by
      subst hidx_eq
      have hws_L : wstkPtr = hL.watch_stk := by rw [heqL]; exact tlc.2.2.2.1
      change kJ5 (wstkPtr, confl, hL.wlen, hL.wusable, BitVec.ofNat 64 (3 * idx), ()) ml
      rw [hbv_di, hws_L]
      exact hJ5 (hMem, hL, wvec, wstk, vs0.wsort, confl, di) ml
        ⟨heqL, Or.inl rfl, hfl.toPost, fun hlt => absurd hlt (Nat.lt_irrefl _),
          fun _ => rfl, tailFastMem_to_cfg tlc.2.1 tlc.2.2.1 tlc.2.2.2.1 hm_l⟩

private theorem tExitBody_wp {Γ : Env} {Q : Post [i64]} {X : XPost} {m' : Mem 64}
    {F_cur : List (List Nat)} {ctx : PropStaticCtx} {hMem h0 : FullHdr} {vs0 : ArrVals}
    {di confl : BitVec 64} {dlen skip_lit : Nat} {Rrem : Mem 64 → Prop}
    {kExit : BitVec 64 → BitVec 64 → Expr Val Cont [i64]}
    {st : TailExitSt}
    (hst : TailExitInv F_cur ctx hMem h0 vs0 di confl dlen skip_lit Rrem st m')
    (hkPost : ∀ (m'' : Mem 64),
      FlushMemCfg ctx.hp ((hMem.set_wlen st.2.1.wlen).set_wusable st.2.1.wusable) h0
        st.2.2.1 st.2.2.2.1 st.2.2.2.2.1 vs0.delayed Rrem m'' →
      wp Γ Q X (kExit st.2.1.watch_stk st.2.2.2.2.2.1) m'') :
    wp Γ Q X (tExitBody ctx di kExit st.2.1.watch_stk st.2.2.2.2.2.1
      st.2.1.wlen st.2.1.wusable st.2.2.2.2.2.2) m' := by
  obtain ⟨_, _, _, hlt_m, hge_m, hm'⟩ := hst
  unfold tExitBody
  refine wp_join0 (fun m'' =>
      FlushMemCfg ctx.hp ((hMem.set_wlen st.2.1.wlen).set_wusable st.2.1.wusable) h0
        st.2.2.1 st.2.2.2.1 st.2.2.2.2.1 vs0.delayed Rrem m'')
    (fun _ m'' hm'' => by rw [Blocks.get_here]; exact hkPost m'' hm'') ?_
  intro J6w hJ6w
  sym =>
    fstep
    fstep
    · ftactic =>
        rw [hge_m (by assumption)] at hm'
        exact tSlowStore_wp (kAfter := Expr.jump (ts := []) J6w ()) hm'
          fun m'' hm'' => hJ6w m'' hm''
    · ftactic =>
        have hlt : st.2.2.2.2.2.2.toNat < di.toNat :=
          Nat.lt_of_not_ge (by assumption)
        rw [hlt_m hlt] at hm'
        exact hJ6w m' hm'

private abbrev TailLoopSt : Type :=
  Nat × FullHdr × List (BitVec 32) × List (BitVec 32)

private theorem flushDelayedTailExpr_wp {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    {F_cur : List (List Nat)}
    {ctx : PropStaticCtx} {hMem h0 : FullHdr} {vs0 : ArrVals}
    {wstkPtr di confl : BitVec 64} {dlen skip_lit : Nat} {R : Mem 64 → Prop}
    {kExit : BitVec 64 → BitVec 64 → Expr Val Cont [i64]}
    (hFlushSlow : Γ.Has "kissat_flush_delayed_slow" flushDelayedSlowSpec)
    (hctx_wv : ctx.wvecPtr = h0.watch_vec) (hctx_del : ctx.delPtr = h0.delayed)
    (hwstk : wstkPtr = h0.watch_stk) (hc0 : h0.CfgEq hMem)
    (hmem_wlen : hMem.wlen = h0.wlen) (hmem_wu : hMem.wusable = h0.wusable)
    (hmem_cv : hMem.cur_vars = h0.cur_vars) (hmem_mv : hMem.max_vars = h0.max_vars)
    (hmem_al : hMem.arena_len = h0.arena_len) (hmem_dc : hMem.delayed_cap = h0.delayed_cap)
    (hmem_te : hMem.trail_end.toNat ≤ hMem.cur_vars.toNat)
    (hmem_prop : hMem.propagated.toNat ≤ hMem.trail_end.toNat)
    (hb0 : PropSearchHdrBounds h0) (hl0 : ArrLensOk h0 propSearchArrs vs0)
    (hlay0 : WatchStackLayout h0.cur_vars.toNat h0.wlen.toNat vs0.watch_vec vs0.watch_stk)
    (hdi : di.toNat = 3 * dlen) (hdlen_cap : dlen ≤ h0.delayed_cap.toNat)
    (hdok : DelayedWatchesOk h0.cur_vars.toNat h0.arena_len.toNat vs0.arena vs0.delayed dlen
      skip_lit)
    (hm : (Eq (hMem.At ctx.hp) ⋆ ArrSet h0 propSearchArrs vs0 ⋆ R) m)
    (hk : ∀ (wp' cf' : BitVec 64) (h' : FullHdr) (wvec' wstk' wsort' : List (BitVec 32))
      (m' : Mem 64),
      wp' = h'.watch_stk →
      h' = flushHdr h0 h'.wlen h'.wusable →
      (cf' = confl ∨ cf' = 2#64) →
      (0 < dlen →
        FlushWatchesPost F_cur h0 h' vs0 (flushVals vs0 wvec' wstk' wsort') 0 dlen skip_lit) →
      (dlen = 0 → h' = h0 ∧ flushVals vs0 wvec' wstk' wsort' = vs0 ∧ cf' = confl) →
      (Eq (((hMem.set_wlen h'.wlen).set_wusable h'.wusable).At ctx.hp) ⋆
        ArrSet h' propSearchArrs (flushVals vs0 wvec' wstk' wsort') ⋆ R) m' →
      wp Γ Q X (kExit wp' cf') m') :
    wp Γ Q X (flushDelayedTailExpr ctx wstkPtr di confl kExit) m := by
  refine wp_congr_expr (tHead_eq ctx wstkPtr di confl kExit)
    (tHead_wp
      (kPos := tPos ctx wstkPtr di confl kExit)
      (kZero := kExit wstkPtr confl) ?_ ?_)
  · intro hdi_pos
    have hdlen_pos : 0 < dlen := by
      cases dlen with
      | zero => rw [Nat.mul_zero] at hdi; exact False.elim (Nat.ne_of_gt hdi_pos hdi)
      | succ n => exact Nat.zero_lt_succ n
    have hl0_del : ArrLensOk h0 delayedFlushArrs vs0 := fun a ha =>
      hl0 a (by revert a ha; decide)
    have tlc : TailLoopCtx Γ ctx wstkPtr hMem h0 vs0 dlen skip_lit :=
      ⟨hFlushSlow, hctx_wv, hctx_del, hwstk, hc0, hmem_cv, hmem_mv, hmem_al, hmem_dc,
        hmem_te, hmem_prop, hb0, hl0_del, hdok⟩
    have hdc_lt32 := propSearchHdrBounds_delayed_cap_lt32 hb0
    have hmv_lt32 := propSearchHdrBounds_max_vars_lt32 hb0
    have hwc_lt32 := propSearchHdrBounds_wcap_lt32 hb0
    have hdl_len : vs0.delayed.length = 3 * h0.delayed_cap.toNat := hl0 .delayed (by decide)
    let Rrem := ArrSet h0 (propSearchArrs.filter (· ∉ delayedFlushArrs)) vs0 ⋆ R
    have hm_f0 := propSearch_to_flushMemCfg hm
    have hfl0 : FlushLoopInv F_cur h0 h0 vs0
        (flushVals vs0 vs0.watch_vec vs0.watch_stk vs0.wsort) 0 0 dlen skip_lit := by
      rw [flushVals_self]; exact FlushLoopInv.refl F_cur hb0 hl0_del hlay0 0 dlen skip_lit
    refine tEntryHdr_wp (kJoin := tJoinOuter ctx wstkPtr di confl kExit) hm_f0 ?_
    unfold tJoinOuter
    refine wp_join_state (ts := [i64, i64, i64, i64, i64]) (α := TailExitSt)
      (fun st => (st.2.1.watch_stk, st.2.2.2.2.2.1, st.2.1.wlen, st.2.1.wusable,
        st.2.2.2.2.2.2, ()))
      (TailExitInv F_cur ctx hMem h0 vs0 di confl dlen skip_lit Rrem) ?_ ?_
    · intro J5 st m' hst
      fsplit_wp (tExitBody_wp hst ?_)
      intro m'' hm''
      have hc_h' : h0.CfgEq st.2.1 := by
        rw [hst.1]; exact flushHdr_cfgEq h0 st.2.1.wlen st.2.1.wusable
      exact hk st.2.1.watch_stk st.2.2.2.2.2.1 st.2.1
        st.2.2.1 st.2.2.2.1 st.2.2.2.2.1 m'' rfl hst.1 hst.2.1
        (fun _ => hst.2.2.1) (fun hz => absurd (hz ▸ hdlen_pos) (Nat.lt_irrefl 0))
        (flushMem_to_propSearch hc0 hc_h' hm'')
    · intro J5 hJ5
      refine wp_while_state (ts := [i64, i64, i64]) (α := TailLoopSt)
        (fun st => (st.2.1.wlen, st.2.1.wusable, BitVec.ofNat 64 (3 * st.1), ()))
        (fun st => dlen - st.1)
        (fun st ml =>
          st.1 ≤ dlen ∧
          st.2.1 = flushHdr h0 st.2.1.wlen st.2.1.wusable ∧
          FlushLoopInv F_cur h0 st.2.1 vs0 (flushVals vs0 st.2.2.1 st.2.2.2 vs0.wsort)
            0 st.1 dlen skip_lit ∧
          TailFastMem ctx wstkPtr hMem h0 st.2.2.1 st.2.2.2 vs0.wsort vs0.delayed Rrem ml)
        ?_ ?_
      · intro J6 hJ6
        rw [hmem_wlen, hmem_wu]
        exact hJ6 (0, h0, vs0.watch_vec, vs0.watch_stk) m
          ⟨Nat.zero_le _, (flushHdr_self h0).symm, hfl0,
            tailFastMem_of_cfg hctx_wv hctx_del hwstk hm_f0⟩
      · intro J6 st ml ⟨hidx_le, heqL, hfl, hm_l⟩ hRec
        fsplit_wp (tLoop_wp tlc hdl_len hdc_lt32 hmv_lt32 hwc_lt32 hdlen_cap hdi
          hidx_le heqL hfl hm_l hJ5 ?_)
        intro hidx_lt st' m' ⟨heq', hfl', hm'⟩
        exact hRec (st.1 + 1, st'.1, st'.2.1, st'.2.2) m'
          (Nat.sub_lt_sub_left hidx_lt (Nat.lt_succ_self st.1))
          ⟨Nat.succ_le_of_lt hidx_lt, heq', hfl', hm'⟩
  · intro hdi_z
    have hdlen_z : dlen = 0 := by
      cases dlen with
      | zero => rfl
      | succ n =>
        rw [hdi_z] at hdi
        exact absurd hdi (Nat.ne_of_lt (Nat.mul_pos (by decide) (Nat.zero_lt_succ n)))
    have hmem_self : (hMem.set_wlen h0.wlen).set_wusable h0.wusable = hMem := by
      rw [← hmem_wlen, ← hmem_wu]; exact (flushHdr_self hMem).symm
    have hm' : (Eq (((hMem.set_wlen h0.wlen).set_wusable h0.wusable).At ctx.hp) ⋆
        ArrSet h0 propSearchArrs (flushVals vs0 vs0.watch_vec vs0.watch_stk vs0.wsort) ⋆
        R) m := by
      rw [hmem_self, flushVals_self]; exact hm
    exact hk wstkPtr confl h0 vs0.watch_vec vs0.watch_stk vs0.wsort m
      hwstk (flushHdr_self h0).symm (Or.inl rfl)
      (fun hp => absurd (hdlen_z ▸ hp) (Nat.lt_irrefl 0))
      (fun _ => ⟨rfl, flushVals_self vs0, rfl⟩) hm'

/-! ## 4. Complete `J1` Post-Inner-Loop Tail (`PostOvfTailExit`, `postOvfTailExpr_wp`) -/

/-- Postcondition packaged by `postOvfTailExpr_wp` on exiting `J1`. -/
public structure PostOvfTailExit (F_cur : List (List Nat)) (ctx_hp : BitVec 64)
    (hMem h : FullHdr) (vs : ArrVals) (confl wp' cf' : BitVec 64)
    (hMem' h' : FullHdr) (vs' : ArrVals) (noLargeIn : Prop)
    (R : Mem 64 → Prop) (m' : Mem 64) : Prop where
  hMem'_eq : ∃ wl wu, hMem' = (hMem.set_wlen wl).set_wusable wu ∧ h' = flushHdr h wl wu
  wp_eq : wp' = h'.watch_stk
  cf_cases : cf' = confl ∨ cf' = 2#64
  bounds : PropSearchHdrBounds h'
  lens : ArrLensOk h' propSearchArrs vs'
  unowned : ∀ a, a ∉ propSearchArrs → vs'.get a = vs.get a
  unowned_del : ∀ a, a ∉ delayedFlushArrs → vs'.get a = vs.get a
  arena_eq : vs'.arena = vs.arena
  delayed_eq : vs'.delayed = vs.delayed
  watches : WatchesInv F_cur h'.cur_vars.toNat h'.arena_len.toNat h'.wlen.toNat
    vs'.arena vs'.watch_vec vs'.watch_stk
  large_pairs : ∀ l < 2 * h'.cur_vars.toNat,
    arenaWatchLargePairsOk (arenaClauseRefs vs'.arena h'.arena_len.toNat) vs'.arena
      (if cf' = 2#64 then 1#64 else 0#64) h'.cur_vars.toNat l
      (arenaWatchLargePairs vs'.watch_stk (watchOff vs'.watch_vec l) (watchSize vs'.watch_vec l))
  no_large : noLargeIn → PropNoLarge h' vs'
  mem : (Eq (hMem'.At ctx_hp) ⋆ ArrSet h' propSearchArrs vs' ⋆ R) m'

private theorem postOvfTailExit_of_flush {F_cur : List (List Nat)} {ctx_hp : BitVec 64}
    {hMem h h1 h' : FullHdr} {vs vs1 : ArrVals} {confl wp' cf' wu1 : BitVec 64}
    {ws1 wv1 wvec' wstk' wsort' : List (BitVec 32)} {notLit32 : BitVec 32} {dlen : Nat}
    {noLargeIn : Prop} {R : Mem 64 → Prop} {m' : Mem 64}
    (hnot : notLit32.toNat < 2 * h.cur_vars.toNat)
    (hh1 : h1 = h.set_wusable wu1)
    (hvs1_unown : ∀ a, a ∉ delayedFlushArrs → vs1.get a = vs.get a)
    (hvs1_ar : vs1.arena = vs.arena) (hvs1_del : vs1.delayed = vs.delayed)
    (hvs1_wv : vs1.watch_vec = wv1) (hvs1_ws : vs1.watch_stk = ws1)
    (hb1 : PropSearchHdrBounds h1) (hl1 : ArrLensOk h1 propSearchArrs vs1)
    (hw1 : WatchesInv F_cur h.cur_vars.toNat h.arena_len.toNat h.wlen.toNat vs.arena wv1 ws1)
    (hlp_not1 : arenaWatchLargePairsOk (arenaClauseRefs vs.arena h.arena_len.toNat) vs.arena 0#64
      h.cur_vars.toNat notLit32.toNat
      (arenaWatchLargePairs ws1 (watchOff wv1 notLit32.toNat) (watchSize wv1 notLit32.toNat)))
    (hoth_pairs1 : ∀ l < 2 * h.cur_vars.toNat, l ≠ notLit32.toNat →
      arenaWatchLargePairs ws1 (watchOff wv1 l) (watchSize wv1 l) =
        arenaWatchLargePairs vs.watch_stk (watchOff vs.watch_vec l) (watchSize vs.watch_vec l))
    (hother : ∀ l < 2 * h.cur_vars.toNat, l ≠ notLit32.toNat →
      arenaWatchLargePairsOk (arenaClauseRefs vs.arena h.arena_len.toNat) vs.arena 0#64
        h.cur_vars.toNat l
        (arenaWatchLargePairs vs.watch_stk (watchOff vs.watch_vec l) (watchSize vs.watch_vec l)))
    (hdp1 : DelayedWatchesPairsOk h.cur_vars.toNat h.arena_len.toNat vs.arena wv1 ws1
      vs.delayed 0 dlen notLit32.toNat)
    (hwp' : wp' = h'.watch_stk) (heqh' : h' = flushHdr h1 h'.wlen h'.wusable)
    (hcf' : cf' = confl ∨ cf' = 2#64)
    (hpos : 0 < dlen →
      FlushWatchesPost F_cur h1 h' vs1 (flushVals vs1 wvec' wstk' wsort') 0 dlen notLit32.toNat)
    (hzero : dlen = 0 →
      h' = h1 ∧ flushVals vs1 wvec' wstk' wsort' = vs1 ∧ cf' = confl)
    (hnl_out : noLargeIn → PropNoLarge h' (flushVals vs1 wvec' wstk' wsort'))
    (hm' : (Eq ((((hMem.set_wusable wu1).set_wlen h'.wlen).set_wusable h'.wusable).At ctx_hp) ⋆
      ArrSet h' propSearchArrs (flushVals vs1 wvec' wstk' wsort') ⋆ R) m') :
    PostOvfTailExit F_cur ctx_hp hMem h vs confl wp' cf'
      ((hMem.set_wlen h'.wlen).set_wusable h'.wusable) h'
      (flushVals vs1 wvec' wstk' wsort') noLargeIn R m' := by
  let vs' := flushVals vs1 wvec' wstk' wsort'
  have hcv1 : h1.cur_vars = h.cur_vars := by rw [hh1]; exact fullHdr_cur_vars_set_wusable h wu1
  have hal1 : h1.arena_len = h.arena_len := by rw [hh1]; exact fullHdr_arena_len_set_wusable h wu1
  have hwl1 : h1.wlen = h.wlen := by rw [hh1]; exact fullHdr_wlen_set_wusable h wu1
  have hvs'_ar : vs'.arena = vs.arena := (flushVals_arena vs1 wvec' wstk' wsort').trans hvs1_ar
  have hvs'_del : vs'.delayed = vs.delayed := hvs1_del
  have hother1 : ∀ l < 2 * h1.cur_vars.toNat, l ≠ notLit32.toNat →
      arenaWatchLargePairsOk (arenaClauseRefs vs1.arena h1.arena_len.toNat) vs1.arena 0#64
        h1.cur_vars.toNat l
        (arenaWatchLargePairs vs1.watch_stk
          (watchOff vs1.watch_vec l) (watchSize vs1.watch_vec l)) := by
    intro l hl_lt hne
    rw [hcv1] at hl_lt
    rw [hcv1, hal1, hvs1_ar, hvs1_ws, hvs1_wv, hoth_pairs1 l hl_lt hne]
    exact hother l hl_lt hne
  have hunown_1 : ∀ a, a ∉ delayedFlushArrs → vs'.get a = vs1.get a :=
    flushVals_unowned vs1 wvec' wstk' wsort'
  have hunown_del : ∀ a, a ∉ delayedFlushArrs → vs'.get a = vs.get a := fun a ha => by
    rw [hunown_1 a ha]; exact hvs1_unown a ha
  have hunown : ∀ a, a ∉ propSearchArrs → vs'.get a = vs.get a := fun a ha =>
    hunown_del a (fun hd => ha (delayedFlushArrs_subset_propSearch hd))
  have hmem_fin : ((hMem.set_wusable wu1).set_wlen h'.wlen).set_wusable h'.wusable =
      (hMem.set_wlen h'.wlen).set_wusable h'.wusable :=
    fullHdr_set_wusable_wlen_wusable hMem wu1 h'.wlen h'.wusable
  have hh_fin : h' = flushHdr h h'.wlen h'.wusable := by
    rw [heqh', hh1]; exact flushHdr_comp h h.wlen wu1 h'.wlen h'.wusable
  have hb' : PropSearchHdrBounds h' := by
    rcases Nat.eq_zero_or_pos dlen with rfl | hd_pos
    · obtain ⟨rfl, _, _⟩ := hzero rfl; exact hb1
    · exact (hpos hd_pos).bounds
  have hl' : ArrLensOk h' propSearchArrs vs' := by
    rcases Nat.eq_zero_or_pos dlen with rfl | hd_pos
    · obtain ⟨rfl, hvs_e, _⟩ := hzero rfl
      have hvs_e' : vs' = vs1 := hvs_e
      rw [hvs_e']; exact hl1
    · exact flushTail_arrLens heqh' hl1 (hpos hd_pos).lens hunown_1
  have hw' : WatchesInv F_cur h'.cur_vars.toNat h'.arena_len.toNat h'.wlen.toNat
      vs'.arena vs'.watch_vec vs'.watch_stk := by
    rcases Nat.eq_zero_or_pos dlen with rfl | hd_pos
    · obtain ⟨rfl, hvs_e, _⟩ := hzero rfl
      have hvs_e' : vs' = vs1 := hvs_e
      rw [hvs_e', hcv1, hal1, hvs1_ar, hwl1, hvs1_wv, hvs1_ws]; exact hw1
    · exact (hpos hd_pos).watches_pres (by
        rw [hcv1, hal1, hvs1_ar, hwl1, hvs1_wv, hvs1_ws]; exact hw1)
  have hpairs0 : ∀ l < 2 * h'.cur_vars.toNat,
      arenaWatchLargePairsOk (arenaClauseRefs vs'.arena h'.arena_len.toNat) vs'.arena 0#64
        h'.cur_vars.toNat l
        (arenaWatchLargePairs vs'.watch_stk
          (watchOff vs'.watch_vec l) (watchSize vs'.watch_vec l)) := by
    intro l hl_lt
    rcases Nat.eq_zero_or_pos dlen with rfl | hd_pos
    · obtain ⟨rfl, hvs_e, _⟩ := hzero rfl
      have hvs_e' : vs' = vs1 := hvs_e
      rw [hvs_e']
      by_cases hln : l = notLit32.toNat
      · subst hln
        rw [hcv1, hal1, hvs1_ar, hvs1_ws, hvs1_wv]
        exact hlp_not1
      · exact hother1 l hl_lt hln
    · have hp_d := hpos hd_pos
      by_cases hln : l = notLit32.toNat
      · subst hln
        obtain ⟨hsz_s, hstk_s⟩ := hp_d.skip_pres (by rwa [hcv1])
        have hcv' : h'.cur_vars = h1.cur_vars := by
          rw [heqh']; exact fullHdr_cur_vars_flushHdr h1 h'.wlen h'.wusable
        have hal' : h'.arena_len = h1.arena_len := by
          rw [heqh']; exact fullHdr_arena_len_flushHdr h1 h'.wlen h'.wusable
        have hcong : arenaWatchLargePairs vs'.watch_stk (watchOff vs'.watch_vec notLit32.toNat)
            (watchSize vs'.watch_vec notLit32.toNat) =
            arenaWatchLargePairs vs1.watch_stk (watchOff vs1.watch_vec notLit32.toNat)
              (watchSize vs1.watch_vec notLit32.toNat) := by
          rw [hsz_s]
          exact Dense.arenaWatchLargePairs_congr_slice hstk_s
        rw [hcv', hcv1, hal', hal1, hvs'_ar, hcong, hvs1_ws, hvs1_wv]
        exact hlp_not1
      · exact hp_d.pairs_pres
          (by rw [hcv1, hal1, hvs1_ar, hvs1_ws, hvs1_wv, hvs1_del]; exact hdp1)
          (fun l' hl' hne' => by
            rw [hcv1, hal1, hvs1_ar, hvs1_ws, hvs1_wv]
            exact hw1.slices l' (by rwa [← hcv1])) hother1 l hl_lt hln
  have hpairs_fin : ∀ l < 2 * h'.cur_vars.toNat,
      arenaWatchLargePairsOk (arenaClauseRefs vs'.arena h'.arena_len.toNat) vs'.arena
        (if cf' = 2#64 then 1#64 else 0#64) h'.cur_vars.toNat l
        (arenaWatchLargePairs vs'.watch_stk
          (watchOff vs'.watch_vec l) (watchSize vs'.watch_vec l)) := by
    intro l hl_lt
    split
    · exact arenaWatchLargePairsOk_weaken_oom (by decide) (hpairs0 l hl_lt)
    · exact hpairs0 l hl_lt
  rw [hmem_fin] at hm'
  exact
    { hMem'_eq := ⟨h'.wlen, h'.wusable, rfl, hh_fin⟩
      wp_eq := hwp'
      cf_cases := hcf'
      bounds := hb'
      lens := hl'
      unowned := hunown
      unowned_del := hunown_del
      arena_eq := hvs'_ar
      delayed_eq := hvs'_del
      watches := hw'
      large_pairs := hpairs_fin
      no_large := hnl_out
      mem := hm' }

/-- Full FrameCalc WP soundness theorem for `postOvfTailExpr`. -/
public theorem postOvfTailExpr_wp {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    {F_cur : List (List Nat)}
    {ctx : PropStaticCtx} {hSlice hMem h : FullHdr} {vs : ArrVals}
    {wstkPtr nl64 off p q ed di confl : BitVec 64} {notLit32 : BitVec 32}
    {dlen : Nat} {noLargeIn : Prop} {R : Mem 64 → Prop}
    {kExit : BitVec 64 → BitVec 64 → Expr Val Cont [i64]}
    (hFlushSlow : Γ.Has "kissat_flush_delayed_slow" flushDelayedSlowSpec)
    (hm_ctx : ctx.wvecPtr = h.watch_vec) (hctx_del : ctx.delPtr = h.delayed)
    (hnl64 : nl64.toNat = 2 * notLit32.toNat) (hwstk : wstkPtr = h.watch_stk)
    (hcfg_mem : hSlice.CfgEq hMem) (hcfg_eq : hSlice.CfgEq h)
    (hmem_wl : hMem.wlen = h.wlen) (hmem_wu : hMem.wusable = h.wusable)
    (hmem_cv : hMem.cur_vars = h.cur_vars) (hmem_mv : hMem.max_vars = h.max_vars)
    (hmem_al : hMem.arena_len = h.arena_len) (hmem_dc : hMem.delayed_cap = h.delayed_cap)
    (hmem_te : hMem.trail_end.toNat ≤ hMem.cur_vars.toNat)
    (hmem_prop : hMem.propagated.toNat ≤ hMem.trail_end.toNat)
    (hb : PropSearchHdrBounds h) (hl : ArrLensOk h propSearchArrs vs)
    (hnot : notLit32.toNat < 2 * h.cur_vars.toNat)
    (hsw : SplitWatchesInv F_cur h.cur_vars.toNat h.arena_len.toNat h.wlen.toNat
      vs.arena vs.watch_vec vs.watch_stk notLit32.toNat off.toNat q.toNat p.toNat ed.toNat)
    (hsp : SplitLargePairsOk h.cur_vars.toNat h.arena_len.toNat 0#64
      vs.arena vs.watch_stk notLit32.toNat off.toNat q.toNat p.toNat ed.toNat)
    (hother : ∀ l < 2 * h.cur_vars.toNat, l ≠ notLit32.toNat →
      arenaWatchLargePairsOk (arenaClauseRefs vs.arena h.arena_len.toNat) vs.arena 0#64
        h.cur_vars.toNat l
        (arenaWatchLargePairs vs.watch_stk (watchOff vs.watch_vec l) (watchSize vs.watch_vec l)))
    (hdi : di.toNat = 3 * dlen) (hdlen_cap : dlen ≤ h.delayed_cap.toNat)
    (hdok : DelayedWatchesOk h.cur_vars.toNat h.arena_len.toNat vs.arena vs.delayed dlen
      notLit32.toNat)
    (hdp : DelayedWatchesPairsOk h.cur_vars.toNat h.arena_len.toNat vs.arena vs.watch_vec
      vs.watch_stk vs.delayed 0 dlen notLit32.toNat)
    (hnl_in : noLargeIn → InnerNoLarge h vs notLit32.toNat off.toNat q.toNat p.toNat ed.toNat di)
    (hm : (Eq (hMem.At ctx.hp) ⋆ ArrSet h propSearchArrs vs ⋆ R) m)
    (hk : ∀ wp' cf' hMem' h' vs' m',
      PostOvfTailExit F_cur ctx.hp hMem h vs confl wp' cf' hMem' h' vs' noLargeIn R m' →
      wp Γ Q X (kExit wp' cf') m') :
    wp Γ Q X (postOvfTailExpr ctx wstkPtr nl64 off p q ed di confl kExit) m := by
  unfold postOvfTailExpr
  have hwv_len : vs.watch_vec.length = 4 * h.max_vars.toNat := hl .watch_vec (by decide)
  have hcur_le : h.cur_vars.toNat ≤ h.max_vars.toNat := hb.dense.cur_vars_le
  have hwvec_bd : 2 * notLit32.toNat + 1 < vs.watch_vec.length := by omega
  have hws_len : vs.watch_stk.length = h.wcap.toNat := hl .watch_stk (by decide)
  have hsz32 : q.toNat + (ed.toNat - p.toNat) - off.toNat < 2 ^ 32 := by
    have := SplitWatchesInv.end_le_wlen hsw hnot
    have := hb.dense.wlen_le
    have := hb.dense.wcap_lt
    unfold dimacsBound at this
    have := hsw.q_ge
    have := hsw.q_le_p
    have := hsw.p_le_end
    omega
  refine compactSliceExpr_wp hm_ctx hnl64 hwstk hmem_wu hb hl hwvec_bd hnot hsw hm ?_
  intro wu1 ws1 m1 hlen1 hpre1 hmid1 hdead1 hout1 hm1
  let wv1 := vs.watch_vec.set (2 * notLit32.toNat + 1)
    (BitVec.ofNat 32 (q.toNat + (ed.toNat - p.toNat) - off.toNat))
  let vs1 := (vs.set .watch_stk ws1).set .watch_vec wv1
  let hMem1 := hMem.set_wusable wu1
  let h1 := h.set_wusable wu1
  obtain ⟨hlay1, hw1, hlp_not1, hoth_pairs1, hdp1⟩ := compactSlice_post_invs hsw hsp hdok hdp
    hnot hwvec_bd hsz32 hlen1 hpre1 hmid1 hdead1 hout1
  have hb1 : PropSearchHdrBounds h1 := propSearchHdrBounds_set_wusable hb wu1
  have hl1 : ArrLensOk h1 propSearchArrs vs1 :=
    arrLensOk_prop_set_stk_vec hl (by rw [hlen1, hws_len]) (by rw [List.length_set]; exact hwv_len)
  have hc_h1 : h.CfgEq h1 := fullHdr_cfgEq_set_wusable h wu1
  have hc_M1 : hMem.CfgEq hMem1 := fullHdr_cfgEq_set_wusable hMem wu1
  have hc_01 : h1.CfgEq hMem1 := hc_h1.symm.trans ((hcfg_eq.symm.trans hcfg_mem).trans hc_M1)
  have h1_wlen : hMem1.wlen = h1.wlen := by
    dsimp only [hMem1, h1]
    rw [fullHdr_wlen_set_wusable, fullHdr_wlen_set_wusable]; exact hmem_wl
  have h1_wu : hMem1.wusable = h1.wusable := by
    dsimp only [hMem1, h1]
    rw [fullHdr_wusable_set_wusable, fullHdr_wusable_set_wusable]
  have h1_cv : hMem1.cur_vars = h1.cur_vars := by
    dsimp only [hMem1, h1]
    rw [fullHdr_cur_vars_set_wusable, fullHdr_cur_vars_set_wusable]; exact hmem_cv
  have h1_mv : hMem1.max_vars = h1.max_vars :=
    (congrArg FullHdrCfg.max_vars hc_M1).symm.trans
      (hmem_mv.trans (congrArg FullHdrCfg.max_vars hc_h1))
  have h1_al : hMem1.arena_len = h1.arena_len := by
    dsimp only [hMem1, h1]
    rw [fullHdr_arena_len_set_wusable, fullHdr_arena_len_set_wusable]; exact hmem_al
  have h1_dc : hMem1.delayed_cap = h1.delayed_cap :=
    (congrArg FullHdrCfg.delayed_cap hc_M1).symm.trans
      (hmem_dc.trans (congrArg FullHdrCfg.delayed_cap hc_h1))
  have h1_te : hMem1.trail_end.toNat ≤ hMem1.cur_vars.toNat := by
    dsimp only [hMem1]
    rw [fullHdr_trail_end_set_wusable, fullHdr_cur_vars_set_wusable]; exact hmem_te
  have h1_prop : hMem1.propagated.toNat ≤ hMem1.trail_end.toNat := by
    dsimp only [hMem1]
    rw [fullHdr_propagated_set_wusable, fullHdr_trail_end_set_wusable]; exact hmem_prop
  have hcv1 : h1.cur_vars = h.cur_vars := fullHdr_cur_vars_set_wusable h wu1
  have hal1 : h1.arena_len = h.arena_len := fullHdr_arena_len_set_wusable h wu1
  have hother1 : ∀ l < 2 * h1.cur_vars.toNat, l ≠ notLit32.toNat →
      arenaWatchLargePairsOk (arenaClauseRefs vs1.arena h1.arena_len.toNat) vs1.arena 0#64
        h1.cur_vars.toNat l
        (arenaWatchLargePairs vs1.watch_stk
          (watchOff vs1.watch_vec l) (watchSize vs1.watch_vec l)) := by
    intro l hl_lt hne
    rw [hcv1] at hl_lt
    rw [hcv1, hal1]
    change arenaWatchLargePairsOk _ _ _ _ _
      (arenaWatchLargePairs ws1 (watchOff wv1 l) (watchSize wv1 l))
    rw [hoth_pairs1 l hl_lt hne]
    exact hother l hl_lt hne
  have hdel_1 : ctx.delPtr = h1.delayed :=
    hctx_del.trans (congrArg FullHdrCfg.delayed hc_h1)
  have hwv_1 : ctx.wvecPtr = h1.watch_vec :=
    hm_ctx.trans (congrArg FullHdrCfg.watch_vec hc_h1)
  have hwstk1 : wstkPtr = h1.watch_stk :=
    hwstk.trans (congrArg FullHdrCfg.watch_stk hc_h1)
  let TailSt := BitVec 64 × BitVec 64 × FullHdr × FullHdr × ArrVals
  let TailInv : TailSt → Mem 64 → Prop := fun (wp', cf', hMem', h', vs') m' =>
    PostOvfTailExit F_cur ctx.hp hMem h vs confl wp' cf' hMem' h' vs' noLargeIn R m'
  have hself_pairs1 := compactSlice_self_large_pairs hsw hnot hwvec_bd hsz32 hpre1 hmid1
  refine wp_join_state (ts := [i64, i64]) (α := TailSt)
    (fun (wp', cf', _, _, _) => (wp', cf', ())) TailInv ?_ ?_
  · intro J4 ⟨wp', cf', hMem', h', vs'⟩ m' hexit
    rw [Blocks.get_here]
    exact hk wp' cf' hMem' h' vs' m' hexit
  · intro J4 hJ4
    refine flushDelayedTailExpr_wp (F_cur := F_cur) (hMem := hMem1) (h0 := h1) (vs0 := vs1)
      hFlushSlow hwv_1 hdel_1 hwstk1 hc_01 h1_wlen h1_wu h1_cv h1_mv h1_al h1_dc h1_te h1_prop
      hb1 hl1 (by rw [hcv1]; dsimp only [h1]; rw [fullHdr_wlen_set_wusable]; exact hlay1)
      hdi hdlen_cap (by rw [hcv1, hal1]; exact hdok) hm1 ?_
    intro wp' cf' h' wvec' wstk' wsort' m' hwp' heqh' hcf' hpos hzero hm'
    have hnl_out : noLargeIn → PropNoLarge h' (flushVals vs1 wvec' wstk' wsort') := by
      intro hnl_hyp
      obtain ⟨hq_nl, hp_nl, hoth_nl, hdi_nl⟩ := hnl_in hnl_hyp
      have hdlen0 : dlen = 0 := by simp only [hdi_nl, BitVec.toNat_zero] at hdi; omega
      obtain ⟨rfl, hvs_e, _⟩ := hzero hdlen0
      rw [hvs_e]
      intro l hl
      rw [hcv1] at hl
      by_cases hln : l = notLit32.toNat
      · subst hln
        simp only [vs1, arrset_simp]
        rw [hself_pairs1, hq_nl, hp_nl, List.append_nil]
      · simp only [vs1, arrset_simp]
        rw [hoth_pairs1 l hl hln]
        exact hoth_nl l hl hln
    exact hJ4 ⟨wp', cf', (hMem.set_wlen h'.wlen).set_wusable h'.wusable, h',
      flushVals vs1 wvec' wstk' wsort'⟩ m'
      (postOvfTailExit_of_flush hnot rfl
        (fun a ha => by
          dsimp only [vs1]
          rw [ArrVals.get_set_ne (vs.set .watch_stk ws1)
                (a := .watch_vec) (b := a) (fun he => ha (by subst he; decide)) wv1,
              ArrVals.get_set_ne vs
                (a := .watch_stk) (b := a) (fun he => ha (by subst he; decide)) ws1])
        (arrVals_set_stk_vec_arena vs ws1 wv1) rfl rfl rfl hb1 hl1 hw1 hlp_not1 hoth_pairs1
        hother hdp1 hwp' heqh' hcf' hpos hzero hnl_out hm')

end LeanQbe.T.Examples.Kissat.Proofs.PropSearch
