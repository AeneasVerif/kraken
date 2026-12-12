/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Proofs.Reorder.ImplPhases
import LeanQbe.T.Examples.Kissat.Proofs.Lib.BvIndex
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalcExt.SubExpr
import LeanQbe.T.Logic.ControlComb
import LeanQbe.T.Examples.Kissat.Proofs.Common.BitVec

/-!
# Canonical WP Proof for `kissat_reorder_impl` (`Proofs.Reorder.kissat_reorder_impl`)

Certifies `Src.Reorder.kissat_reorder_impl` against:
- `reorderImplSpecWith F L` (frame-parameterized), and
- `Spec.Reorder.reorderImplSpec` (canonical 14-array small-footprint spec).

Delegates Loop 2 (`reorder_arena_wp`), the stable branch (`reorder_stable_wp`), and the focused
branch (`reorder_focus_wp`) to `Proofs.Reorder.ImplPhases`.
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.canonAddr true
set_option framecalc.foldPk true

namespace LeanQbe.T.Examples.Kissat.Proofs.Reorder

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.FC
open LeanQbe.T.FC.Ext
open scoped LeanQbe.T.FC
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Arena
open LeanQbe.T.Examples.Kissat.Spec.Float64
open LeanQbe.T.Examples.Kissat.Spec.Heap
open LeanQbe.T.Examples.Kissat.Spec.Reorder
open LeanQbe.T.Examples.Kissat.Src.Reorder
open LeanQbe.T.Examples.Kissat.Proofs.Common hiding bv64_add1_toNat bv64_mul4_div4
open LeanQbe.T.Examples.Kissat.Proofs.Lib.BvIndex hiding
  bv64_add_toNat bv64_add1_toNat bv64_mul4_div4 bv64_sub1_toNat
  bv64_lshr1_toNat bv64_shl1_add1_toNat

private c0_subexpr! reorderLoop1Sub from kissat_reorder_impl_body at [to_group]
private c0_subexpr! reorderAfter1Sub from reorderLoop1Sub at [body 0, to_jnz, jnzF]
private c0_subexpr! reorderLoop34Sub from reorderAfter1Sub at [body 0]
private c0_subexpr! reorderLoop4Sub from reorderLoop34Sub at [body 0, to_jnz, jnzF]
private c0_subexpr! reorderLoop3WatchSub from reorderLoop34Sub at
  [body 0, to_jnz, jnzT, to_group, entry, to_jnz, jnzT, to_jnz, jnzT, to_group, entry,
   to_jnz, jnzT, to_jnz, jnzT, to_jnz, jnzT, to_group]

private noncomputable abbrev reorderLoop34Expr (hp : BitVec 64) (h : FullHdr) :
    Expr Val Cont [i64] :=
  reorderLoop34Sub hp h.cur_vars (h.cur_vars <<< (1 : Nat)) h.wlen
    h.values h.flags h.watch_vec h.watch_stk h.wsort h.tarjan_mark h.tarjan_reach

private noncomputable abbrev reorderLoop4Expr (hp : BitVec 64) (h : FullHdr) :
    Expr Val Cont [i64] :=
  reorderLoop4Sub hp h.cur_vars h.flags h.wsort h.tarjan_mark h.tarjan_reach

/-! ## 1. Compact Sub-Footprint Focus Helpers (`WlWrMem` & `WatchScanMem`) -/

private def WlWrMem (tmkPtr trcPtr : BitVec 64) (wl wr : List (BitVec 64))
    (Rw : Mem 64 → Prop) : Mem 64 → Prop :=
  array64 tmkPtr wl ⋆ array64 trcPtr wr ⋆ Rw

private def WlWrRestMem (hp : BitVec 64) (h : FullHdr) (vs0 : ArrVals)
    (F : ReorderExtraFrame) (R : Mem 64 → Prop) : Mem 64 → Prop :=
  Eq (h.At hp) ⋆ array (t := i8) h.values vs0.values ⋆ array (t := i32) h.flags vs0.flags ⋆
    array (t := i32) h.arena vs0.arena ⋆ array (t := i32) h.watch_vec vs0.watch_vec ⋆
    array (t := i32) h.watch_stk vs0.watch_stk ⋆ array (t := i32) h.wsort vs0.wsort ⋆
    array (t := i32) h.q_prev vs0.q_prev ⋆ array (t := i32) h.q_next vs0.q_next ⋆
    array (t := i32) h.q_stamp vs0.q_stamp ⋆ array64 h.score vs0.score ⋆
    array (t := i32) h.heap vs0.heap ⋆ array (t := i32) h.pos vs0.pos ⋆ F hp h ⋆ R

private theorem wlWrMem_of_flat {hp : BitVec 64} {h : FullHdr} {vs0 : ArrVals}
    {wl wr : List (BitVec 64)} {F : ReorderExtraFrame} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (ReorderFlatMem hp h vs0.values vs0.flags vs0.arena vs0.watch_vec vs0.watch_stk
      vs0.wsort vs0.q_prev vs0.q_next vs0.q_stamp wl wr vs0.score vs0.heap vs0.pos ⋆
      F hp h ⋆ R) m) :
    WlWrMem h.tarjan_mark h.tarjan_reach wl wr (WlWrRestMem hp h vs0 F R) m := by
  dsimp only [WlWrMem, WlWrRestMem, ReorderFlatMem, FullHdr.At] at hm ⊢
  framecalc using hm

private theorem flat_of_wlWrMem {hp : BitVec 64} {h : FullHdr} {vs0 : ArrVals}
    {wl wr : List (BitVec 64)} {F : ReorderExtraFrame} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : WlWrMem h.tarjan_mark h.tarjan_reach wl wr (WlWrRestMem hp h vs0 F R) m) :
    (ReorderFlatMem hp h vs0.values vs0.flags vs0.arena vs0.watch_vec vs0.watch_stk
      vs0.wsort vs0.q_prev vs0.q_next vs0.q_stamp wl wr vs0.score vs0.heap vs0.pos ⋆
      F hp h ⋆ R) m := by
  dsimp only [WlWrMem, WlWrRestMem, ReorderFlatMem, FullHdr.At] at hm ⊢
  framecalc using hm

private def WlWrInv (tmkPtr trcPtr : BitVec 64) (tmkLen trcLen : Nat)
    (Rw : Mem 64 → Prop) (mw : Mem 64) : Prop :=
  ∃ wl wr : List (BitVec 64),
    wl.length = tmkLen / 2 ∧ wr.length = trcLen / 2 ∧
    WlWrMem tmkPtr trcPtr wl wr Rw mw

private def WatchScanMem (valsPtr flagsPtr wstkPtr tmkPtr trcPtr : BitVec 64)
    (vals : List (BitVec 8)) (flags wstk : List (BitVec 32))
    (wl wr : List (BitVec 64)) (R3 : Mem 64 → Prop) : Mem 64 → Prop :=
  array (t := i8) valsPtr vals ⋆ array (t := i32) flagsPtr flags ⋆
    array (t := i32) wstkPtr wstk ⋆ array64 tmkPtr wl ⋆ array64 trcPtr wr ⋆ R3

private def WatchRestMem (hp : BitVec 64) (h : FullHdr) (vs0 : ArrVals)
    (F : ReorderExtraFrame) (R : Mem 64 → Prop) : Mem 64 → Prop :=
  Eq (h.At hp) ⋆ array (t := i32) h.arena vs0.arena ⋆
    array (t := i32) h.watch_vec vs0.watch_vec ⋆ array (t := i32) h.wsort vs0.wsort ⋆
    array (t := i32) h.q_prev vs0.q_prev ⋆ array (t := i32) h.q_next vs0.q_next ⋆
    array (t := i32) h.q_stamp vs0.q_stamp ⋆ array64 h.score vs0.score ⋆
    array (t := i32) h.heap vs0.heap ⋆ array (t := i32) h.pos vs0.pos ⋆ F hp h ⋆ R

private theorem watchScanMem_of_flat {hp : BitVec 64} {h : FullHdr} {vs0 : ArrVals}
    {wl wr : List (BitVec 64)} {F : ReorderExtraFrame} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (ReorderFlatMem hp h vs0.values vs0.flags vs0.arena vs0.watch_vec vs0.watch_stk
      vs0.wsort vs0.q_prev vs0.q_next vs0.q_stamp wl wr vs0.score vs0.heap vs0.pos ⋆
      F hp h ⋆ R) m) :
    WatchScanMem h.values h.flags h.watch_stk h.tarjan_mark h.tarjan_reach
      vs0.values vs0.flags vs0.watch_stk wl wr (WatchRestMem hp h vs0 F R) m := by
  dsimp only [WatchScanMem, WatchRestMem, ReorderFlatMem, FullHdr.At] at hm ⊢
  framecalc using hm

private theorem flat_of_watchScanMem {hp : BitVec 64} {h : FullHdr} {vs0 : ArrVals}
    {wl wr : List (BitVec 64)} {F : ReorderExtraFrame} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : WatchScanMem h.values h.flags h.watch_stk h.tarjan_mark h.tarjan_reach
      vs0.values vs0.flags vs0.watch_stk wl wr (WatchRestMem hp h vs0 F R) m) :
    (ReorderFlatMem hp h vs0.values vs0.flags vs0.arena vs0.watch_vec vs0.watch_stk
      vs0.wsort vs0.q_prev vs0.q_next vs0.q_stamp wl wr vs0.score vs0.heap vs0.pos ⋆
      F hp h ⋆ R) m := by
  dsimp only [WatchScanMem, WatchRestMem, ReorderFlatMem, FullHdr.At] at hm ⊢
  framecalc using hm

private def WatchWInv (valsPtr flagsPtr wstkPtr tmkPtr trcPtr : BitVec 64)
    (vals : List (BitVec 8)) (flags wstk : List (BitVec 32))
    (tmkLen trcLen : Nat) (R3 : Mem 64 → Prop) (mw : Mem 64) : Prop :=
  ∃ wl wr : List (BitVec 64),
    wl.length = tmkLen / 2 ∧ wr.length = trcLen / 2 ∧
    WatchScanMem valsPtr flagsPtr wstkPtr tmkPtr trcPtr vals flags wstk wl wr R3 mw

/-- Store `nw` into `wl[idx]` and jump to `J ()` inside the 5-array `WatchScanMem`. -/
private theorem step_store_wl {Γ : Env} {Q : Post [i64]} {X : XPost}
    {valsPtr flagsPtr wstkPtr tmkPtr trcPtr idx nw : BitVec 64}
    {vals : List (BitVec 8)} {flags wstk : List (BitVec 32)}
    {tmkLen trcLen : Nat} {wl wr : List (BitVec 64)} {R3 : Mem 64 → Prop}
    {J : Cont []} {m : Mem 64}
    (hidx : idx.toNat < wl.length)
    (hwl : wl.length = tmkLen / 2) (hwr : wr.length = trcLen / 2)
    (hm : WatchScanMem valsPtr flagsPtr wstkPtr tmkPtr trcPtr vals flags wstk wl wr R3 m)
    (hJ : ∀ m',
      WatchWInv valsPtr flagsPtr wstkPtr tmkPtr trcPtr vals flags wstk tmkLen trcLen R3 m' →
      J () m') :
    wp Γ Q X (.store (Arg.var (t := i64) nw) (Arg.var (t := i64) (tmkPtr + idx * 8))
      (.jump J ())) m := by
  dsimp only [WatchScanMem] at hm
  sym =>
    fsteps_nogrp
    ftactic =>
      rename_i m' pk _ hpk hm'
      exact ⟨pk, wr, hpk.trans hwl, hwr, by dsimp only [WatchScanMem]; framecalc using hm'⟩

/-- Store `nw` into `wr[idx]` and jump to `J ()` inside the 5-array `WatchScanMem`. -/
private theorem step_store_wr {Γ : Env} {Q : Post [i64]} {X : XPost}
    {valsPtr flagsPtr wstkPtr tmkPtr trcPtr idx nw : BitVec 64}
    {vals : List (BitVec 8)} {flags wstk : List (BitVec 32)}
    {tmkLen trcLen : Nat} {wl wr : List (BitVec 64)} {R3 : Mem 64 → Prop}
    {J : Cont []} {m : Mem 64}
    (hidx : idx.toNat < wr.length)
    (hwl : wl.length = tmkLen / 2) (hwr : wr.length = trcLen / 2)
    (hm : WatchScanMem valsPtr flagsPtr wstkPtr tmkPtr trcPtr vals flags wstk wl wr R3 m)
    (hJ : ∀ m',
      WatchWInv valsPtr flagsPtr wstkPtr tmkPtr trcPtr vals flags wstk tmkLen trcLen R3 m' →
      J () m') :
    wp Γ Q X (.store (Arg.var (t := i64) nw) (Arg.var (t := i64) (trcPtr + idx * 8))
      (.jump J ())) m := by
  dsimp only [WatchScanMem] at hm
  sym =>
    fsteps_nogrp
    ftactic =>
      rename_i m' pk _ hpk hm'
      exact ⟨wl, pk, hwl, hpk.trans hwr, by dsimp only [WatchScanMem]; framecalc using hm'⟩

/-! ## 2. Loop 3 Binary-Watch Inner Loop (`reorder_loop3_watch_wp`) -/

private theorem ov_lt_of_oth {x : BitVec 32} {cv len : Nat}
    (hx : (x &&& 2147483647).toNat < 2 * cv) (hcv : cv ≤ len) :
    (((x &&& 2147483647) >>> (1 : BitVec 32)).setWidth 64).toNat < len := by
  change (x &&& 2147483647#32).toNat < 2 * cv at hx
  change (((x &&& 2147483647#32) >>> 1#32).setWidth 64).toNat < len
  rw [bv32_ushr1_bv_zext64_toNat]; omega

private theorem reorder_loop3_watch_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    {F : ReorderExtraFrame} {hp lit off wendV : BitVec 64} {h : FullHdr} {vs0 : ArrVals}
    {R : Mem 64 → Prop} {wl3 wr3 : List (BitVec 64)} {Jw3b : Cont []} {m3 : Mem 64}
    (hAdd : Γ.Has "f64u_add" f64uAddSpec)
    (hok : ReorderOk h vs0)
    (hlit_lt : lit.toNat < 2 * h.cur_vars.toNat)
    (hoff_le : off.toNat ≤ wendV.toNat)
    (hwend_le : wendV.toNat ≤ h.wlen.toNat)
    (hwl3 : wl3.length = vs0.tarjan_mark.length / 2)
    (hwr3 : wr3.length = vs0.tarjan_reach.length / 2)
    (hm3 : (ReorderFlatMem hp h vs0.values vs0.flags vs0.arena vs0.watch_vec vs0.watch_stk
      vs0.wsort vs0.q_prev vs0.q_next vs0.q_stamp wl3 wr3 vs0.score vs0.heap vs0.pos ⋆
      F hp h ⋆ R) m3)
    (hJw3b : ∀ m', ReorderWInv hp h vs0 F R m' → Jw3b () m') :
    wp Γ Q X
      (reorderLoop3WatchSub (h.cur_vars <<< (1 : Nat)) h.values h.flags h.watch_stk
        h.tarjan_mark h.tarjan_reach lit (lit >>> (1 : BitVec 64))
        off (Jw3b, ()) wendV) m3 := by
  have hcv_lt := hok.cur_vars_lt
  have hwlen_lt := hok.wlen_lt
  have hvals_len := hok.vals_len
  have hflags_len := hok.flags_len
  have hwstk_len := hok.wstk_len
  have htmk_len := hok.tmk_len
  have htrc_len := hok.trc_len
  have hnlits : (h.cur_vars <<< (1 : Nat)).toNat = 2 * h.cur_vars.toNat :=
    bv64_shl1_lt63_toNat (by pruned_omega)
  have hlvar_lt : (lit >>> (1 : BitVec 64)).toNat < h.cur_vars.toNat := by
    change (lit >>> (1 : Nat)).toNat < h.cur_vars.toNat
    rw [bv64_lshr1_toNat]; pruned_omega
  have hwend_lt32 : wendV.toNat < 2 ^ 32 := by pruned_omega
  let R3 := WatchRestMem hp h vs0 F R
  let WWInv := WatchWInv h.values h.flags h.watch_stk h.tarjan_mark h.tarjan_reach
    vs0.values vs0.flags vs0.watch_stk vs0.tarjan_mark.length vs0.tarjan_reach.length R3
  dsimp only [reorderLoop3WatchSub]
  refine wp_while_break_state
    (fun w : BitVec 64 => (w, ()))
    (fun _ mw => WWInv mw)
    (fun w : BitVec 64 => (w, ()))
    (fun w => wendV.toNat - w.toNat)
    (fun w mw => w.toNat ≤ wendV.toNat ∧ WWInv mw)
    ?_ ?_ ?_
  · rintro B _ mw ⟨wlW, wrW, hwlW, hwrW, hmW⟩
    rw [Blocks.get_here]; exact hJw3b mw ⟨wlW, wrW, hwlW, hwrW, flat_of_watchScanMem hmW⟩
  · rintro B L wpCur mw hB hL ⟨hwp_le, wlW, wrW, hwlW, hwrW, hmW⟩
    rw [Blocks.get_here]
    have hwlW_ge : h.cur_vars.toNat ≤ wlW.length := by rw [hwlW]; pruned_omega
    have hwrW_ge : h.cur_vars.toNat ≤ wrW.length := by rw [hwrW]; pruned_omega
    dsimp only [WatchScanMem] at hmW
    sym =>
      fsteps_nogrp
      · ftactic =>
          have hwp_lt : wpCur.toNat < wendV.toNat := by assumption
          have hwp1 : (wpCur + 1).toNat = wpCur.toNat + 1 :=
            bv64_add1_toNat (by pruned_omega)
          have hwp2 : (wpCur + 2).toNat = wpCur.toNat + 2 :=
            bv64_add_toNat (b := 2) (by change wpCur.toNat + 2 < 2 ^ 64; pruned_omega)
          pruned_omega
      · ftactic =>
          have hwp_lt : wpCur.toNat < wendV.toNat := by assumption
          have hwp1 : (wpCur + 1).toNat = wpCur.toNat + 1 :=
            bv64_add1_toNat (by pruned_omega)
          have hwp2 : (wpCur + 2).toNat = wpCur.toNat + 2 :=
            bv64_add_toNat (b := 2) (by change wpCur.toNat + 2 < 2 ^ 64; pruned_omega)
          have hwp1_lt : wpCur.toNat + 1 < wendV.toNat := by pruned_omega
          exact ⟨by pruned_omega, wlW, wrW, hwlW, hwrW, hmW⟩
      · ftactic => exact ⟨wlW, wrW, hwlW, hwrW, hmW⟩
      · ftactic =>
          have hwp_lt : wpCur.toNat < wendV.toNat := by assumption
          have hwp_lt32 : wpCur.toNat < 2 ^ 32 := by pruned_omega
          refine wp_join_group (ts := [])
            (fun _ mw' => WWInv mw')
            (fun _ _ mw' hmw' => by
              rw [Blocks.get_here, wp_let_add_eq, wp_jump]
              have hwp1 : (wpCur + 1).toNat = wpCur.toNat + 1 :=
                bv64_add1_toNat (by pruned_omega)
              exact hL (wpCur + 1) mw' (by pruned_omega)
                ⟨by pruned_omega, hmw'⟩)
            (fun Jbin hJbin => by
              sym =>
                fsteps_nogrp
                · ftactic =>
                    have hoth_lt :
                        (vs0.watch_stk[wpCur.toNat]'(by pruned_omega) &&&
                          (2147483647 : BitVec 32)).toNat < 2 * h.cur_vars.toNat := by
                      have hc1 :
                          (vs0.watch_stk[wpCur.toNat]'(by pruned_omega) &&&
                            (2147483647 : BitVec 32)).toNat % 2 ^ 64 <
                            (h.cur_vars <<< (1 : Nat)).toNat := by assumption
                      have hlt := (vs0.watch_stk[wpCur.toNat]'(by pruned_omega) &&&
                        (2147483647 : BitVec 32)).isLt
                      pruned_omega
                    have hov_lt :
                        (((vs0.watch_stk[wpCur.toNat]'(by pruned_omega) &&&
                          (2147483647 : BitVec 32)) >>> (1 : BitVec 32)).setWidth 64).toNat <
                          h.cur_vars.toNat :=
                      ov_lt_of_oth hoth_lt (Nat.le_refl _)
                    refine wp_join_group (ts := [])
                      (fun _ mw' => WWInv mw')
                      (fun _ _ mw' hmw' => by
                        rw [Blocks.get_here]; exact hJbin () mw' hmw')
                      (fun Jov hJov => by
                        sym =>
                          fsteps_nogrp
                          · ftactic =>
                              refine wp_join_group (ts := [])
                                (fun _ mw1 => WWInv mw1)
                                (fun _ _ mw1 ⟨wl1, wr1, hwl1, hwr1, hm1⟩ => by
                                  rw [Blocks.get_here]
                                  have hwl1_ge : h.cur_vars.toNat ≤ wl1.length := by
                                    rw [hwl1]; pruned_omega
                                  have hwr1_ge : h.cur_vars.toNat ≤ wr1.length := by
                                    rw [hwr1]; pruned_omega
                                  refine wp_join_group (ts := [])
                                    (fun _ mw2 => WWInv mw2)
                                    (fun _ _ mw2 hmw2 => by
                                      rw [Blocks.get_here]; exact hJov () mw2 hmw2)
                                    (fun Jo hJo => by
                                      dsimp only [WatchScanMem] at hm1
                                      sym =>
                                        fsteps_nogrp
                                        · ftactic =>
                                            refine wp_call_of_spec _ _
                                              (hAdd _ mw1 _ X fun nw => ?_)
                                            exact step_store_wl (ov_lt_of_oth hoth_lt hwl1_ge)
                                              hwl1 hwr1 hm1 (fun _ h' => hJo () _ h')
                                        · ftactic =>
                                            refine wp_call_of_spec _ _
                                              (hAdd _ mw1 _ X fun nw => ?_)
                                            exact step_store_wr (ov_lt_of_oth hoth_lt hwr1_ge)
                                              hwl1 hwr1 hm1 (fun _ h' => hJo () _ h')))
                                (fun Jl1 hJl1 => by
                                  sym =>
                                    fsteps_nogrp
                                    · ftactic =>
                                        refine wp_call_of_spec _ _
                                          (hAdd _ mw _ X fun nw => ?_)
                                        exact step_store_wl (by pruned_omega)
                                          hwlW hwrW hmW (fun _ h' => hJl1 () _ h')
                                    · ftactic =>
                                        refine wp_call_of_spec _ _
                                          (hAdd _ mw _ X fun nw => ?_)
                                        exact step_store_wr (by pruned_omega)
                                          hwlW hwrW hmW (fun _ h' => hJl1 () _ h'))
                          all_goals ftactic =>
                            exact ⟨wlW, wrW, hwlW, hwrW, hmW⟩)
                all_goals ftactic =>
                  exact ⟨wlW, wrW, hwlW, hwrW, hmW⟩)
      · ftactic => exact ⟨wlW, wrW, hwlW, hwrW, hmW⟩
  · intro B L _ hL
    exact hL off m3 ⟨hoff_le, wl3, wr3, hwl3, hwr3, watchScanMem_of_flat hm3⟩

/-! ## 3. Loop 4 & Loop 3 + Top-Level `kissat_reorder_impl_wp` -/

private theorem reorder_loop4_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    {F : ReorderExtraFrame} {L : ArrVals → Prop}
    {hp : BitVec 64} {h : FullHdr} {vs0 : ArrVals} {R : Mem 64 → Prop} {m3 : Mem 64}
    (hAdd : Γ.Has "f64u_add" f64uAddSpec)
    (hMul : Γ.Has "f64u_mul" f64uMulSpec)
    (hRescale : Γ.Has "kissat_rescale_scores" (rescaleScoresSpecWith F L))
    (hHeapUp : Γ.Has "kissat_bubble_up" bubbleUpSpec)
    (hSift : Γ.Has "kissat_reorder_sift" (reorderSiftSpecWith F L))
    (hMtf : Γ.Has "kissat_move_to_front" (moveToFrontSpecWith F L))
    (hF : ∀ hp h1 h2, ReorderHdrPres h1 h2 → F hp h1 = F hp h2)
    (hL_pres : ∀ v1 v2, ReorderArrsPres v1 v2 → L v1 → L v2)
    (hok : ReorderOk h vs0)
    (hL : L vs0)
    (hm3 : ReorderWInv hp h vs0 F R m3)
    (hQ : ∀ (r : BitVec 64) (h' : FullHdr) (vs' : ArrVals) (m' : Mem 64),
      ReorderHdrPres h h' → ReorderArrsPres vs0 vs' →
      (ReorderMem hp h' vs' ⋆ F hp h' ⋆ R) m' → Q (r, ()) m') :
    wp Γ Q X (reorderLoop4Expr hp h) m3 := by
  have hcv_lt := hok.cur_vars_lt
  have htmk_len := hok.tmk_len
  have htrc_len := hok.trc_len
  let Rw := WlWrRestMem hp h vs0 F R
  let WW4 := WlWrInv h.tarjan_mark h.tarjan_reach vs0.tarjan_mark.length vs0.tarjan_reach.length Rw
  rcases hm3 with ⟨wl3, wr3, hwl3, hwr3, hm3_fl⟩
  dsimp only [reorderLoop4Expr, reorderLoop4Sub]
  refine wp_while_state1 (fun fv : BitVec 64 => fv) (fun fv => h.cur_vars.toNat - fv.toNat)
    (fun fv m4 => fv.toNat ≤ h.cur_vars.toNat ∧ WW4 m4)
    (fun Jf hJf => by
      rw [wp_jump]
      exact hJf 0#64 m3 ⟨Nat.zero_le _, wl3, wr3, hwl3, hwr3, wlWrMem_of_flat hm3_fl⟩)
    (fun Jf fv m4 ⟨hfv_le, wl4, wr4, hwl4, hwr4, hm4_w⟩ hJf => ?_)
  rw [Blocks.get_here]
  have hwl4_ge : h.cur_vars.toNat ≤ wl4.length := by rw [hwl4]; pruned_omega
  have hwr4_ge : h.cur_vars.toNat ≤ wr4.length := by rw [hwr4]; pruned_omega
  dsimp only [WlWrMem] at hm4_w
  sym =>
    fsteps_nogrp
    · ftactic =>
        have hfv_lt : fv.toNat < h.cur_vars.toNat := by assumption
        refine wp_join_group (ts := [i64])
          (fun _ m4' => m4 = m4')
          (fun _ ⟨nv, ⟨⟩⟩ m4' hmeq => by
            subst hmeq
            rw [Blocks.get_here]
            have hfv1 : (fv + 1).toNat = fv.toNat + 1 := bv64_add1_toNat (by pruned_omega)
            sym =>
              fsteps_nogrp
              · ftactic => pruned_omega
              · ftactic =>
                  rename_i m_wl pk_wl _ hpk_wl hm_wl
                  exact ⟨by pruned_omega, pk_wl, wr4, hpk_wl.trans hwl4, hwr4,
                    by dsimp only [WlWrMem]; framecalc using hm_wl⟩)
          (fun Jt hJt => by
            sym =>
              fsteps_nogrp
              · ftactic =>
                  refine wp_call_of_spec _ _ (hMul _ m4 _ X fun pm => ?_)
                  sym =>
                    fsteps_nogrp
                    ftactic =>
                      refine wp_call_of_spec _ _ (hAdd _ m4 _ X fun pa => ?_)
                      rw [wp_jump]; exact hJt (pa, ()) m4 rfl
              · ftactic =>
                  refine wp_call_of_spec _ _ (hMul _ m4 _ X fun pm => ?_)
                  sym =>
                    fsteps_nogrp
                    ftactic =>
                      refine wp_call_of_spec _ _ (hAdd _ m4 _ X fun pa => ?_)
                      rw [wp_jump]; exact hJt (pa, ()) m4 rfl)
    · ftactic =>
        have hm4 := flat_of_wlWrMem hm4_w
        clear hm4_w
        dsimp only [ReorderFlatMem, WlWrRestMem, FullHdr.At] at hm4 ⊢
        sym =>
          fsteps_nogrp
          · ftactic =>
              exact reorder_stable_wp hAdd hRescale hHeapUp hL_pres hok hL hwl4 hwr4 hm4 hQ
          · ftactic =>
              exact reorder_focus_wp hSift hMtf hF hL_pres hok hL hwl4 hwr4 hm4 hQ

private theorem watch_wsz_le {off wsz wlen : Nat} (ho : off < wlen) (_hwl : wlen < 2 ^ 32)
    (hwsz : wsz < 2 ^ 32)
    (hc : wsz % 2 ^ 64 ≤ (2 ^ 64 - off % 2 ^ 64 + wlen) % 2 ^ 64) :
    wsz ≤ wlen - off := by
  omega

private theorem reorder_loop34_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    {F : ReorderExtraFrame} {L : ArrVals → Prop}
    {hp : BitVec 64} {h : FullHdr} {vs0 : ArrVals} {R : Mem 64 → Prop} {m2 : Mem 64}
    (hAdd : Γ.Has "f64u_add" f64uAddSpec)
    (hMul : Γ.Has "f64u_mul" f64uMulSpec)
    (hRescale : Γ.Has "kissat_rescale_scores" (rescaleScoresSpecWith F L))
    (hHeapUp : Γ.Has "kissat_bubble_up" bubbleUpSpec)
    (hSift : Γ.Has "kissat_reorder_sift" (reorderSiftSpecWith F L))
    (hMtf : Γ.Has "kissat_move_to_front" (moveToFrontSpecWith F L))
    (hF : ∀ hp h1 h2, ReorderHdrPres h1 h2 → F hp h1 = F hp h2)
    (hL_pres : ∀ v1 v2, ReorderArrsPres v1 v2 → L v1 → L v2)
    (hok : ReorderOk h vs0)
    (hL : L vs0)
    (hm2 : ReorderWInv hp h vs0 F R m2)
    (hQ : ∀ (r : BitVec 64) (h' : FullHdr) (vs' : ArrVals) (m' : Mem 64),
      ReorderHdrPres h h' → ReorderArrsPres vs0 vs' →
      (ReorderMem hp h' vs' ⋆ F hp h' ⋆ R) m' → Q (r, ()) m') :
    wp Γ Q X (reorderLoop34Expr hp h) m2 := by
  have hcv_lt := hok.cur_vars_lt
  have hwlen_lt := hok.wlen_lt
  have hvals_len := hok.vals_len
  have hflags_len := hok.flags_len
  have hwvec_len := hok.wvec_len
  have hwstk_len := hok.wstk_len
  have htmk_len := hok.tmk_len
  have htrc_len := hok.trc_len
  have hnlits : (h.cur_vars <<< (1 : Nat)).toNat = 2 * h.cur_vars.toNat :=
    bv64_shl1_lt63_toNat (by pruned_omega)
  dsimp only [reorderLoop34Expr, reorderLoop34Sub]
  refine wp_while_state1 (fun lit : BitVec 64 => lit)
    (fun lit => (h.cur_vars <<< (1 : Nat)).toNat - lit.toNat)
    (fun lit m3 => lit.toNat ≤ (h.cur_vars <<< (1 : Nat)).toNat ∧ ReorderWInv hp h vs0 F R m3)
    (fun Jl hJl => by rw [wp_jump]; exact hJl 0#64 m2 ⟨Nat.zero_le _, hm2⟩)
    (fun Jl lit m3 ⟨hlit_le, wl3, wr3, hwl3, hwr3, hm3⟩ hJl => ?_)
  rw [Blocks.get_here]
  dsimp only [ReorderFlatMem] at hm3
  sym =>
    fsteps_nogrp
    · ftactic =>
        have hlit_lt : lit.toNat < (h.cur_vars <<< (1 : Nat)).toNat := by assumption
        have hlit_lt2 : lit.toNat < 2 * h.cur_vars.toNat := by pruned_omega
        have hlvar_lt : (lit >>> (1 : Nat)).toNat < h.cur_vars.toNat := by
          rw [bv64_lshr1_toNat]; pruned_omega
        refine wp_join_group (ts := [])
          (fun _ m3' => ReorderWInv hp h vs0 F R m3')
          (fun _ _ m3' hm3' => by
            rw [Blocks.get_here, wp_let_add_eq, wp_jump]
            have hlit1 : (lit + 1).toNat = lit.toNat + 1 := bv64_add1_toNat (by pruned_omega)
            exact hJl (lit + 1) m3' (by pruned_omega)
              ⟨by pruned_omega, hm3'⟩)
          (fun Jw3 hJw3 => ?_)
        sym =>
          fsteps_nogrp
          · ftactic =>
              refine wp_join_group (ts := [])
                (fun _ m3' => ReorderWInv hp h vs0 F R m3')
                (fun _ _ m3' hm3' => by
                  rw [Blocks.get_here]; exact hJw3 () m3' hm3')
                (fun Jw3b hJw3b => ?_)
              sym =>
                fsteps_nogrp
                · ftactic =>
                    let off32 := vs0.watch_vec[2 * lit.toNat]'(by pruned_omega)
                    let wsz32 := vs0.watch_vec[2 * lit.toNat + 1]'(by pruned_omega)
                    let offV : BitVec 64 := BitVec.setWidth 64 off32
                    let wszV : BitVec 64 := BitVec.setWidth 64 wsz32
                    have hoffV_eq : offV.toNat = off32.toNat := bv32_zext64_toNat off32
                    have hwszV_eq : wszV.toNat = wsz32.toNat := bv32_zext64_toNat wsz32
                    have hoffV_lt : offV.toNat < h.wlen.toNat := by
                      have hc1 : off32.toNat % 2 ^ 64 < h.wlen.toNat := by assumption
                      have := off32.isLt
                      rw [hoffV_eq]; pruned_omega
                    have hwszV_le : wszV.toNat ≤ h.wlen.toNat - offV.toNat := by
                      rw [hoffV_eq, hwszV_eq]
                      exact watch_wsz_le (by rw [← hoffV_eq]; exact hoffV_lt) hwlen_lt
                        wsz32.isLt (by assumption)
                    have hsum_eq : (offV + wszV).toNat = offV.toNat + wszV.toNat :=
                      bv64_add_toNat (by pruned_omega)
                    exact reorder_loop3_watch_wp (off := offV) (wendV := offV + wszV)
                      hAdd hok hlit_lt2 (by pruned_omega) (by pruned_omega)
                      hwl3 hwr3 hm3 (fun m' hm' => hJw3b () m' hm')
                all_goals ftactic => exact ⟨wl3, wr3, hwl3, hwr3, hm3⟩
          all_goals ftactic => exact ⟨wl3, wr3, hwl3, hwr3, hm3⟩
    · ftactic =>
        exact reorder_loop4_wp hAdd hMul hRescale hHeapUp hSift hMtf hF hL_pres hok hL
          ⟨wl3, wr3, hwl3, hwr3, hm3⟩ hQ

/-- Frame-parameterized WP proof of `kissat_reorder_impl(h)`. -/
public theorem kissat_reorder_impl_wp_framed {Γ : Env} {F : ReorderExtraFrame}
    {L : ArrVals → Prop}
    (hAdd : Γ.Has "f64u_add" f64uAddSpec)
    (hMul : Γ.Has "f64u_mul" f64uMulSpec)
    (hArenaNext : Γ.Has "kissat_arena_next" arenaNextSpec)
    (hRescale : Γ.Has "kissat_rescale_scores" (rescaleScoresSpecWith F L))
    (hHeapUp : Γ.Has "kissat_bubble_up" bubbleUpSpec)
    (hSift : Γ.Has "kissat_reorder_sift" (reorderSiftSpecWith F L))
    (hMtf : Γ.Has "kissat_move_to_front" (moveToFrontSpecWith F L))
    (hF : ∀ hp h1 h2, ReorderHdrPres h1 h2 → F hp h1 = F hp h2)
    (hL_pres : ∀ v1 v2, ReorderArrsPres v1 v2 → L v1 → L v2) :
    (reorderImplSpecWith F L).Le (Func.wp Γ kissat_reorder_impl.body) := by
  rintro ⟨hp, ⟨⟩⟩ m Q X ⟨h, vs0, R, hok, hL, hm0, hQ⟩
  change BitVec 64 at hp
  have hcv_lt := hok.cur_vars_lt
  have htmk_len := hok.tmk_len
  have htrc_len := hok.trc_len
  have hfl0 : (ReorderFlatMem hp h vs0.values vs0.flags vs0.arena vs0.watch_vec vs0.watch_stk
      vs0.wsort vs0.q_prev vs0.q_next vs0.q_stamp
      (packU32ToU64 vs0.tarjan_mark) (packU32ToU64 vs0.tarjan_reach)
      vs0.score vs0.heap vs0.pos ⋆ F hp h ⋆ R) m := by
    rw [sep_assoc] at hm0
    have hm1 := reorderMem_to_flat hok.tmk_even hok.trc_even hm0
    rw [← sep_assoc] at hm1
    exact hm1
  clear hm0
  have hwl0 : (packU32ToU64 vs0.tarjan_mark).length = vs0.tarjan_mark.length / 2 :=
    packU32ToU64_length vs0.tarjan_mark
  have hwr0 : (packU32ToU64 vs0.tarjan_reach).length = vs0.tarjan_reach.length / 2 :=
    packU32ToU64_length vs0.tarjan_reach
  let Rw := WlWrRestMem hp h vs0 F R
  let WW1 := WlWrInv h.tarjan_mark h.tarjan_reach vs0.tarjan_mark.length vs0.tarjan_reach.length Rw
  unfold Func.wp kissat_reorder_impl
  dsimp only [Fn.body]
  unfold kissat_reorder_impl_body
  dsimp only
  dsimp only [ReorderFlatMem] at hfl0
  sym =>
    fsteps_nogrp
    ftactic =>
      have hfl0_w := wlWrMem_of_flat (by dsimp only [ReorderFlatMem]; exact hfl0)
      clear hfl0
      refine wp_while_state1 (fun z : BitVec 64 => z) (fun z => h.cur_vars.toNat - z.toNat)
        (fun z m1 => z.toNat ≤ h.cur_vars.toNat ∧ WW1 m1)
        (fun Jz hJz => by
          rw [wp_jump]
          exact hJz 0#64 m ⟨Nat.zero_le _, packU32ToU64 vs0.tarjan_mark,
            packU32ToU64 vs0.tarjan_reach, hwl0, hwr0, hfl0_w⟩)
        (fun Jz z m1 ⟨hz_le, wl1, wr1, hwl1, hwr1, hm1_w⟩ hJz => ?_)
      rw [Blocks.get_here]
      have hwl1_ge : h.cur_vars.toNat ≤ wl1.length := by rw [hwl1]; pruned_omega
      have hwr1_ge : h.cur_vars.toNat ≤ wr1.length := by rw [hwr1]; pruned_omega
      dsimp only [WlWrMem] at hm1_w
      sym =>
        fsteps_nogrp
        · ftactic =>
            have hz1 : (z + 1).toNat = z.toNat + 1 := bv64_add1_toNat (by pruned_omega)
            pruned_omega
        · ftactic =>
            have hz_lt : z.toNat < h.cur_vars.toNat := by assumption
            have hz1 : (z + 1).toNat = z.toNat + 1 := bv64_add1_toNat (by pruned_omega)
            rename_i m_wl pk_wl _ hpk_wl hm_wl m_wr pk_wr _ hpk_wr hm_wr
            exact ⟨by pruned_omega, pk_wl, pk_wr, hpk_wl.trans hwl1,
              hpk_wr.trans hwr1, by dsimp only [WlWrMem]; framecalc using hm_wr⟩
        · ftactic =>
            have hm1 := flat_of_wlWrMem hm1_w
            refine wp_join_group (ts := [i64])
              (fun _ m2 => ReorderWInv hp h vs0 F R m2)
              (fun _ _ m2 hm2 => by
                rw [Blocks.get_here]
                exact reorder_loop34_wp hAdd hMul hRescale hHeapUp hSift hMtf hF
                  hL_pres hok hL hm2 hQ)
              (fun J_after2 hAfter2 =>
                reorder_arena_wp hAdd hArenaNext hok ⟨wl1, wr1, hwl1, hwr1, hm1⟩
                  (fun p m2 hm2 => hAfter2 (p, ()) m2 hm2))

/-- Canonical WP proof of `kissat_reorder_impl(h)` against `Spec.Reorder.reorderImplSpec`. -/
public theorem kissat_reorder_impl_wp {Γ : Env}
    (hAdd : Γ.Has "f64u_add" f64uAddSpec)
    (hMul : Γ.Has "f64u_mul" f64uMulSpec)
    (hArenaNext : Γ.Has "kissat_arena_next" arenaNextSpec)
    (hRescale : Γ.Has "kissat_rescale_scores" rescaleScoresSpec)
    (hHeapUp : Γ.Has "kissat_bubble_up" bubbleUpSpec)
    (hSift : Γ.Has "kissat_reorder_sift" reorderSiftSpec)
    (hMtf : Γ.Has "kissat_move_to_front" Spec.Bump.moveToFrontSpec) :
    reorderImplSpec.Le (Func.wp Γ kissat_reorder_impl.body) := by
  intro xs m Q X hPre
  refine kissat_reorder_impl_wp_framed (F := reorderEmpFrame) (L := fun _ => True)
    hAdd hMul hArenaNext
    (fun xs m Q X h => hRescale xs m Q X (rescaleScoresSpecWith_le_emp xs m Q X h))
    hHeapUp
    (fun xs m Q X h => hSift xs m Q X (reorderSiftSpecWith_le_emp xs m Q X h))
    (fun xs m Q X h => hMtf xs m Q X (moveToFrontSpecWith_le_emp xs m Q X h))
    (fun _ _ _ _ => rfl) (fun _ _ _ h => h)
    xs m Q X (reorderImplSpec_le_emp xs m Q X hPre)

end LeanQbe.T.Examples.Kissat.Proofs.Reorder
