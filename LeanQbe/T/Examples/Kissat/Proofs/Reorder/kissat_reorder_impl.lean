/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Proofs.Reorder.ImplPhases
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.ControlComb

/-!
# Canonical WP Proof for `kissat_reorder_impl` (`Proofs.Reorder.kissat_reorder_impl`)

Certifies `Src.Reorder.kissat_reorder_impl` against:
- `reorderImplSpecWith F` (frame-parameterized, for both `Proofs.Reorder.cert` at
  `F = reorderEmpFrame` and `Proof.Reorder.Shim` at the 27-array legacy hole), and
- `Spec.Reorder.reorderImplSpec` (canonical 14-array small-footprint spec).

Delegates Loop 2 (`reorder_arena_wp`), the stable branch (`reorder_stable_wp`), and the focused
branch (`reorder_focus_wp`) to `Proofs.Reorder.ImplPhases`. Zero `Proof.*` imports, zero `FullMem`,
zero `public section`, `framecalc.check = true`.
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.Kissat.Proofs.Reorder

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.FC
open scoped LeanQbe.T.FC
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Arena
open LeanQbe.T.Examples.Kissat.Spec.Float64
open LeanQbe.T.Examples.Kissat.Spec.Heap
open LeanQbe.T.Examples.Kissat.Spec.Reorder
open LeanQbe.T.Examples.Kissat.Src.Reorder

/-- Re-associate right-nested `fsteps_nogrp` heap back to `ReorderFlatMem` in O(1) heartbeats. -/
private theorem reorderFlatMem_of_rassoc {hp : BitVec 64} {h : FullHdr} {vs0 : ArrVals}
    {wl wr : List (BitVec 64)} {F : ReorderExtraFrame} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (Eq (h.toBytes.At hp) ⋆ (array (t := i8) h.values vs0.values ⋆
      (array (t := i32) h.flags vs0.flags ⋆ (array (t := i32) h.arena vs0.arena ⋆
      (array (t := i32) h.watch_vec vs0.watch_vec ⋆ (array (t := i32) h.watch_stk vs0.watch_stk ⋆
      (array (t := i32) h.wsort vs0.wsort ⋆ (array (t := i32) h.q_prev vs0.q_prev ⋆
      (array (t := i32) h.q_next vs0.q_next ⋆ (array (t := i32) h.q_stamp vs0.q_stamp ⋆
      (array64 h.tarjan_mark wl ⋆ (array64 h.tarjan_reach wr ⋆
      (array64 h.score vs0.score ⋆ (array (t := i32) h.heap vs0.heap ⋆
      (array (t := i32) h.pos vs0.pos ⋆ (F hp h ⋆ R)))))))))))))))) m) :
    (ReorderFlatMem hp h vs0.values vs0.flags vs0.arena vs0.watch_vec vs0.watch_stk
      vs0.wsort vs0.q_prev vs0.q_next vs0.q_stamp wl wr vs0.score vs0.heap vs0.pos ⋆
      F hp h ⋆ R) m := by
  dsimp only [ReorderFlatMem, FullHdr.At]; framecalc using hm

/-- Store `nw` into `wl[idx]` and jump to `J ()`, avoiding repeated `grind` over outer hyps. -/
private theorem step_store_wl {Γ : Env} {Q : Post [i64]} {X : XPost} {F : ReorderExtraFrame}
    {hp idx nw : BitVec 64} {h : FullHdr} {vs0 : ArrVals} {R : Mem 64 → Prop}
    {wl wr : List (BitVec 64)} {J : Cont []} {m : Mem 64}
    (hok : ReorderOk h vs0) (hidx : idx.toNat < h.cur_vars.toNat)
    (hwl : wl.length = vs0.tarjan_mark.length / 2)
    (hwr : wr.length = vs0.tarjan_reach.length / 2)
    (hm : (ReorderFlatMem hp h vs0.values vs0.flags vs0.arena vs0.watch_vec vs0.watch_stk
      vs0.wsort vs0.q_prev vs0.q_next vs0.q_stamp wl wr vs0.score vs0.heap vs0.pos ⋆
      F hp h ⋆ R) m)
    (hJ : ∀ m', ReorderWInv hp h vs0 F R m' → J () m') :
    wp Γ Q X (.store (Arg.var (t := i64) nw) (Arg.var (t := i64) (h.tarjan_mark + idx * 8))
      (.jump J ())) m := by
  have hcv := hok.cur_vars_lt; have htmk := hok.tmk_len
  dsimp only [ReorderFlatMem] at hm
  sym =>
    fsteps_nogrp
    ftactic =>
      rename_i m' pk _ hpk hm'
      exact ⟨pk, wr, hpk.trans hwl, hwr, reorderFlatMem_of_rassoc hm'⟩

/-- Store `nw` into `wr[idx]` and jump to `J ()`, avoiding repeated `grind` over outer hyps. -/
private theorem step_store_wr {Γ : Env} {Q : Post [i64]} {X : XPost} {F : ReorderExtraFrame}
    {hp idx nw : BitVec 64} {h : FullHdr} {vs0 : ArrVals} {R : Mem 64 → Prop}
    {wl wr : List (BitVec 64)} {J : Cont []} {m : Mem 64}
    (hok : ReorderOk h vs0) (hidx : idx.toNat < h.cur_vars.toNat)
    (hwl : wl.length = vs0.tarjan_mark.length / 2)
    (hwr : wr.length = vs0.tarjan_reach.length / 2)
    (hm : (ReorderFlatMem hp h vs0.values vs0.flags vs0.arena vs0.watch_vec vs0.watch_stk
      vs0.wsort vs0.q_prev vs0.q_next vs0.q_stamp wl wr vs0.score vs0.heap vs0.pos ⋆
      F hp h ⋆ R) m)
    (hJ : ∀ m', ReorderWInv hp h vs0 F R m' → J () m') :
    wp Γ Q X (.store (Arg.var (t := i64) nw) (Arg.var (t := i64) (h.tarjan_reach + idx * 8))
      (.jump J ())) m := by
  have hcv := hok.cur_vars_lt; have htrc := hok.trc_len
  dsimp only [ReorderFlatMem] at hm
  sym =>
    fsteps_nogrp
    ftactic =>
      rename_i m' pk _ hpk hm'
      exact ⟨wl, pk, hwl, hpk.trans hwr, reorderFlatMem_of_rassoc hm'⟩

private def eToJnz {rs : List Ty} : Expr Val Cont rs → Expr Val Cont rs
  | .let_ _ k => eToJnz (k (dummyTup _))
  | .load t _ k => eToJnz (k (dummyVal t))
  | .store _ _ k => eToJnz k
  | e => e

private def eToLd32 {rs : List Ty} (v : BitVec 32) : Expr Val Cont rs → Expr Val Cont rs
  | .let_ _ k => eToLd32 v (k (dummyTup _))
  | .load (.bits 32) _ k => k v
  | e => e

/-- Sub-expression of the inner binary-watch loop `while (wp < wend)` inside Loop 3. -/
private def reorderLoop3WatchExpr (hp : BitVec 64) (h : FullHdr)
    (lit off wsz : BitVec 64) (Jw3b : Cont []) : Expr Val Cont [i64] :=
  let e1 := eJnzT (eSkipLet (eGrpHead1 (dummyCont1 i64) lit (reorderLoop34Expr hp h)))
  let e2 := eLet64 (lit >>> (1#64 : BitVec 64)) (eSkipLet e1)
  let e3 := eJnzT (eToJnz (eJnzT (eToJnz (eGrpBody0 (fun _ _ => True) e2))))
  let e4 := eLet64 off (eToLd32 0#32 e3)
  let e5 := eLet64 wsz (eToLd32 0#32 e4)
  let e6 := eJnzT (eToJnz (eJnzT (eToJnz (eJnzT (eToJnz (eGrpBody0 Jw3b e5))))))
  eLet64 (off + wsz) e6

/-- Independent WP proof of the inner binary-watch scan `while (wp < wend)` inside Loop 3. -/
private theorem reorder_loop3_watch_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    {F : ReorderExtraFrame} {hp lit off wsz : BitVec 64} {h : FullHdr} {vs0 : ArrVals}
    {R : Mem 64 → Prop} {wl3 wr3 : List (BitVec 64)} {Jw3b : Cont []} {m3 : Mem 64}
    (hAdd : Γ.Has "f64u_add" f64uAddSpec)
    (hok : ReorderOk h vs0)
    (hlit_lt : lit.toNat < 2 * h.cur_vars.toNat)
    (hoff_le : off.toNat ≤ (off + wsz).toNat)
    (hwend_le : (off + wsz).toNat ≤ h.wlen.toNat)
    (hwl3 : wl3.length = vs0.tarjan_mark.length / 2)
    (hwr3 : wr3.length = vs0.tarjan_reach.length / 2)
    (hm3 : (ReorderFlatMem hp h vs0.values vs0.flags vs0.arena vs0.watch_vec vs0.watch_stk
      vs0.wsort vs0.q_prev vs0.q_next vs0.q_stamp wl3 wr3 vs0.score vs0.heap vs0.pos ⋆
      F hp h ⋆ R) m3)
    (hJw3b : ∀ m', ReorderWInv hp h vs0 F R m' → Jw3b () m') :
    wp Γ Q X (reorderLoop3WatchExpr hp h lit off wsz Jw3b) m3 := by
  have hcv_lt := hok.cur_vars_lt
  have hwlen_lt := hok.wlen_lt
  have hvals_len := hok.vals_len
  have hflags_len := hok.flags_len
  have hwstk_len := hok.wstk_len
  have htmk_len := hok.tmk_len
  have htrc_len := hok.trc_len
  have hnlits : (h.cur_vars <<< (1 : Nat)).toNat = 2 * h.cur_vars.toNat :=
    bv64_shl1_toNat (by omega)
  have hlvar_lt : (lit >>> (1#64 : BitVec 64)).toNat < h.cur_vars.toNat := by
    change (lit >>> (1 : Nat)).toNat < h.cur_vars.toNat
    rw [bv64_lshr1_toNat]; omega
  let wend : Nat := (off + wsz).toNat
  have hwend_lt32 : wend < 2 ^ 32 := by dsimp only [wend]; omega
  dsimp only [reorderLoop3WatchExpr, reorderLoop34Expr, reorderAfter1Expr, reorderLoop1Expr,
    kissat_reorder_impl_body, eToJnz, eToLd32, eSkipLet, eLet64, eLd64, eJnzT, eJnzE,
    eGrpBody1, eGrpBody0, eGrpHead1, Blocks.get, ↓reduceDIte]
  refine wp_while_break_state
    (fun w : BitVec 64 => (w, ()))
    (fun _ mw => ReorderWInv hp h vs0 F R mw)
    (fun w : BitVec 64 => (w, ()))
    (fun w => wend - w.toNat)
    (fun w mw => w.toNat ≤ wend ∧ ReorderWInv hp h vs0 F R mw)
    ?_ ?_ ?_
  · rintro B _ mw hmw
    rw [Blocks.get_here]; exact hJw3b mw hmw
  · rintro B L wpCur mw hB hL ⟨hwp_le, wlW, wrW, hwlW, hwrW, hmW⟩
    rw [Blocks.get_here]
    dsimp only [ReorderFlatMem] at hmW
    sym =>
      fsteps_nogrp
      · ftactic =>
          have hwp_lt : wpCur.toNat < wend := by assumption
          have hwp_lt32 : wpCur.toNat < 2 ^ 32 := by omega
          bv_omega
      · ftactic =>
          have hwp_lt : wpCur.toNat < wend := by assumption
          have hwp1_lt : wpCur.toNat + 1 < wend := by
            have hc2 : (wpCur.toNat + (1#64).toNat) % 2 ^ 64 < wend := by assumption
            have h1 : (1#64).toNat = 1 := rfl
            rw [h1] at hc2; omega
          have hwp_lt32 : wpCur.toNat < 2 ^ 32 := by omega
          exact ⟨by bv_omega, wlW, wrW, hwlW, hwrW, hmW⟩
      · ftactic => exact ⟨wlW, wrW, hwlW, hwrW, hmW⟩
      · ftactic =>
          have hwp_lt : wpCur.toNat < wend := by assumption
          have hwp_lt32 : wpCur.toNat < 2 ^ 32 := by omega
          refine wp_join_group (ts := [])
            (fun _ mw' => ReorderWInv hp h vs0 F R mw')
            (fun _ _ mw' hmw' => by
              rw [Blocks.get_here]
              sym =>
                fsteps_nogrp
                · ftactic => bv_omega
                · ftactic => exact ⟨by bv_omega, hmw'⟩)
            (fun Jbin hJbin => by
              sym =>
                fsteps_nogrp
                · ftactic =>
                    have hoth_lt :
                        (vs0.watch_stk[(wpCur * 4#64).toNat / 4]'(by
                          have := bv64_mul4_div4 (x := wpCur) (by omega); omega) &&&
                          2147483647#32).toNat < 2 * h.cur_vars.toNat := by
                      have hc1 :
                          (vs0.watch_stk[(wpCur * 4#64).toNat / 4]'(by
                            have := bv64_mul4_div4 (x := wpCur) (by omega)
                            omega) &&& 2147483647#32).toNat % 2 ^ 64 <
                            (h.cur_vars <<< (1 : Nat)).toNat := by assumption
                      have hlt := (vs0.watch_stk[(wpCur * 4#64).toNat / 4]'(by
                        have := bv64_mul4_div4 (x := wpCur) (by omega); omega) &&&
                        2147483647#32).isLt
                      omega
                    have hov_lt :
                        (((vs0.watch_stk[(wpCur * 4#64).toNat / 4]'(by
                          have := bv64_mul4_div4 (x := wpCur) (by omega); omega) &&&
                          2147483647#32) >>> (1#32 : BitVec 32)).setWidth 64).toNat <
                          h.cur_vars.toNat := by
                      rw [bv32_ushr1_bv_zext64_toNat]; omega
                    refine wp_join_group (ts := [])
                      (fun _ mw' => ReorderWInv hp h vs0 F R mw')
                      (fun _ _ mw' hmw' => by
                        rw [Blocks.get_here]; exact hJbin () mw' hmw')
                      (fun Jov hJov => by
                        sym =>
                          fsteps_nogrp
                          · ftactic =>
                              refine wp_join_group (ts := [])
                                (fun _ mw1 => ReorderWInv hp h vs0 F R mw1)
                                (fun _ _ mw1 ⟨wl1, wr1, hwl1, hwr1, hm1⟩ => by
                                  rw [Blocks.get_here]
                                  dsimp only [ReorderFlatMem] at hm1
                                  refine wp_join_group (ts := [])
                                    (fun _ mw2 => ReorderWInv hp h vs0 F R mw2)
                                    (fun _ _ mw2 hmw2 => by
                                      rw [Blocks.get_here]
                                      exact hJov () mw2 hmw2)
                                    (fun Jo hJo => by
                                      sym =>
                                        fsteps_nogrp
                                        · ftactic =>
                                            refine wp_call_of_spec _ _
                                              (hAdd _ mw1 _ X fun nw => ?_)
                                            exact step_store_wl hok hov_lt hwl1
                                              hwr1 hm1 (fun _ h' => hJo () _ h')
                                        · ftactic =>
                                            refine wp_call_of_spec _ _
                                              (hAdd _ mw1 _ X fun nw => ?_)
                                            exact step_store_wr hok hov_lt hwl1
                                              hwr1 hm1 (fun _ h' => hJo () _ h')))
                                (fun Jl1 hJl1 => by
                                  sym =>
                                    fsteps_nogrp
                                    · ftactic =>
                                        refine wp_call_of_spec _ _
                                          (hAdd _ mw _ X fun nw => ?_)
                                        exact step_store_wl hok hlvar_lt hwlW
                                          hwrW hmW (fun _ h' => hJl1 () _ h')
                                    · ftactic =>
                                        refine wp_call_of_spec _ _
                                          (hAdd _ mw _ X fun nw => ?_)
                                        exact step_store_wr hok hlvar_lt hwlW
                                          hwrW hmW (fun _ h' => hJl1 () _ h'))
                          all_goals ftactic =>
                            exact ⟨wlW, wrW, hwlW, hwrW, hmW⟩)
                all_goals ftactic =>
                  exact ⟨wlW, wrW, hwlW, hwrW, hmW⟩)
      · ftactic => exact ⟨wlW, wrW, hwlW, hwrW, hmW⟩
  · intro B L _ hL
    exact hL off m3 ⟨hoff_le, wl3, wr3, hwl3, hwr3, hm3⟩

/-- Independent WP proof of Loop 4 (weight fold `wl[fv] := max + 2*min`) and stable/focused
dispatch in `kissat_reorder_impl`. -/
private theorem reorder_loop4_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    {F : ReorderExtraFrame} {L : ArrVals → Prop}
    {hp : BitVec 64} {h : FullHdr} {vs0 : ArrVals} {R : Mem 64 → Prop} {m3 : Mem 64}
    (hAdd : Γ.Has "f64u_add" f64uAddSpec)
    (hMul : Γ.Has "f64u_mul" f64uMulSpec)
    (hRescale : Γ.Has "kissat_rescale_scores" (rescaleScoresSpecWith F L))
    (hHeapUp : Γ.Has "kissat_bubble_up" bubbleUpSpec)
    (hSift : Γ.Has "kissat_reorder_sift" (reorderSiftSpecWith F L))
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
  dsimp only [reorderLoop4Expr, reorderLoop34Expr, reorderAfter1Expr, reorderLoop1Expr,
    kissat_reorder_impl_body, eSkipLet, eLet64, eLd64, eJnzT, eJnzE, eGrpBody1, eGrpHead1,
    Blocks.get, ↓reduceDIte]
  refine wp_while_state1 (fun fv : BitVec 64 => fv) (fun fv => h.cur_vars.toNat - fv.toNat)
    (fun fv m4 => fv.toNat ≤ h.cur_vars.toNat ∧ ReorderWInv hp h vs0 F R m4)
    (fun Jf hJf => by
      sym =>
        fsteps_nogrp
        ftactic => exact ⟨Nat.zero_le _, hm3⟩)
    (fun Jf fv m4 ⟨hfv_le, wl4, wr4, hwl4, hwr4, hm4⟩ hJf => ?_)
  rw [Blocks.get_here]
  dsimp only [ReorderFlatMem] at hm4
  sym =>
    fsteps_nogrp
    · ftactic =>
        have hfv_lt : fv.toNat < h.cur_vars.toNat := by assumption
        refine wp_join_group (ts := [i64])
          (fun _ m4' => m4 = m4')
          (fun _ ⟨nv, ⟨⟩⟩ m4' hmeq => by
            subst hmeq
            rw [Blocks.get_here]
            sym =>
              fsteps_nogrp
              · ftactic => bv_omega
              · ftactic =>
                  rename_i m_wl pk_wl _ hpk_wl hm_wl
                  exact ⟨by bv_omega, pk_wl, wr4, hpk_wl.trans hwl4, hwr4,
                    by dsimp only [ReorderFlatMem, FullHdr.At]; framecalc using hm_wl⟩)
          (fun Jt hJt => by
            sym =>
              fsteps_nogrp
              · ftactic =>
                  refine wp_call_of_spec _ _ (hMul _ m4 _ X fun pm => ?_)
                  sym =>
                    fsteps_nogrp
                    ftactic =>
                      refine wp_call_of_spec _ _ (hAdd _ m4 _ X fun pa => ?_)
                      sym =>
                        fsteps_nogrp
                        ftactic => rfl
              · ftactic =>
                  refine wp_call_of_spec _ _ (hMul _ m4 _ X fun pm => ?_)
                  sym =>
                    fsteps_nogrp
                    ftactic =>
                      refine wp_call_of_spec _ _ (hAdd _ m4 _ X fun pa => ?_)
                      sym =>
                        fsteps_nogrp
                        ftactic => rfl)
    · ftactic =>
        exact reorder_stable_wp hAdd hRescale hHeapUp hL_pres hok hL hwl4 hwr4 hm4 hQ
    · ftactic =>
        exact reorder_focus_wp hSift hF hL_pres hok hL hwl4 hwr4 hm4 hQ

/-- Independent WP proof of Loop 3 (binary watch scan), delegating Loop 4 + dispatch to
`reorder_loop4_wp`. -/
private theorem reorder_loop34_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    {F : ReorderExtraFrame} {L : ArrVals → Prop}
    {hp : BitVec 64} {h : FullHdr} {vs0 : ArrVals} {R : Mem 64 → Prop} {m2 : Mem 64}
    (hAdd : Γ.Has "f64u_add" f64uAddSpec)
    (hMul : Γ.Has "f64u_mul" f64uMulSpec)
    (hRescale : Γ.Has "kissat_rescale_scores" (rescaleScoresSpecWith F L))
    (hHeapUp : Γ.Has "kissat_bubble_up" bubbleUpSpec)
    (hSift : Γ.Has "kissat_reorder_sift" (reorderSiftSpecWith F L))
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
    bv64_shl1_toNat (by omega)
  dsimp only [reorderLoop34Expr, reorderAfter1Expr, reorderLoop1Expr, kissat_reorder_impl_body,
    eSkipLet, eLet64, eLd64, eJnzT, eJnzE, eGrpBody1, eGrpHead1, Blocks.get, ↓reduceDIte]
  refine wp_while_state1 (fun lit : BitVec 64 => lit)
    (fun lit => (h.cur_vars <<< (1 : Nat)).toNat - lit.toNat)
    (fun lit m3 => lit.toNat ≤ (h.cur_vars <<< (1 : Nat)).toNat ∧ ReorderWInv hp h vs0 F R m3)
    (fun Jl hJl => by
      sym =>
        fsteps_nogrp
        ftactic => exact ⟨Nat.zero_le _, hm2⟩)
    (fun Jl lit m3 ⟨hlit_le, wl3, wr3, hwl3, hwr3, hm3⟩ hJl => ?_)
  rw [Blocks.get_here]
  dsimp only [ReorderFlatMem] at hm3
  sym =>
    fsteps_nogrp
    · ftactic =>
        have hlit_lt : lit.toNat < (h.cur_vars <<< (1 : Nat)).toNat := by assumption
        have hlit_lt2 : lit.toNat < 2 * h.cur_vars.toNat := by omega
        have hlvar_lt : (lit >>> (1 : Nat)).toNat < h.cur_vars.toNat := by
          rw [bv64_lshr1_toNat]; omega
        refine wp_join_group (ts := [])
          (fun _ m3' => ReorderWInv hp h vs0 F R m3')
          (fun _ _ m3' hm3' => by
            rw [Blocks.get_here]
            sym =>
              fsteps_nogrp
              · ftactic => bv_omega
              · ftactic => exact ⟨by bv_omega, hm3'⟩)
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
                    have hsh_lit : (lit <<< (1 : Nat)).toNat = 2 * lit.toNat :=
                      bv64_shl1_toNat (by omega)
                    have hoff_idx :
                        (lit <<< (1 : Nat)).toNat * (4 % 2 ^ 64) % 2 ^ 64 / 4 = 2 * lit.toNat := by
                      omega
                    have hwsz_idx :
                        ((lit <<< (1 : Nat)).toNat + 1) % 2 ^ 64 * (4 % 2 ^ 64) % 2 ^ 64 / 4 =
                          2 * lit.toNat + 1 := by omega
                    have hoff_eq :
                        vs0.watch_vec[(lit <<< (1 : Nat)).toNat * (4 % 2 ^ 64) % 2 ^ 64 / 4]'(by
                          omega) = vs0.watch_vec[2 * lit.toNat]'(by omega) := by
                      congr 1
                    have hwsz_eq :
                        vs0.watch_vec[((lit <<< (1 : Nat)).toNat + 1) % 2 ^ 64 *
                          (4 % 2 ^ 64) % 2 ^ 64 / 4]'(by omega) =
                          vs0.watch_vec[2 * lit.toNat + 1]'(by omega) := by
                      congr 1
                    let offN : Nat := (vs0.watch_vec[2 * lit.toNat]'(by omega)).toNat
                    let wszN : Nat := (vs0.watch_vec[2 * lit.toNat + 1]'(by omega)).toNat
                    let wend : Nat := offN + wszN
                    have hwend_le : wend ≤ h.wlen.toNat := by
                      have hc1 :
                          (vs0.watch_vec[(lit <<< (1 : Nat)).toNat * (4 % 2 ^ 64) % 2 ^ 64 / 4]'(by
                            omega)).toNat % 2 ^ 64 < h.wlen.toNat := by assumption
                      have hc2 :
                          (vs0.watch_vec[((lit <<< (1 : Nat)).toNat + 1) % 2 ^ 64 *
                            (4 % 2 ^ 64) % 2 ^ 64 / 4]'(by omega)).toNat % 2 ^ 64 ≤
                            (2 ^ 64 -
                              (vs0.watch_vec[(lit <<< (1 : Nat)).toNat *
                                (4 % 2 ^ 64) % 2 ^ 64 / 4]'(by omega)).toNat % 2 ^ 64 +
                              h.wlen.toNat) % 2 ^ 64 := by assumption
                      rw [hoff_eq] at hc1 hc2
                      rw [hwsz_eq] at hc2
                      have hlt1 := (vs0.watch_vec[2 * lit.toNat]'(by omega)).isLt
                      have hlt2 := (vs0.watch_vec[2 * lit.toNat + 1]'(by omega)).isLt
                      dsimp only [wend, offN, wszN]
                      omega
                    let offV : BitVec 64 :=
                      BitVec.setWidth 64 (vs0.watch_vec[(lit <<< (1#64 : BitVec 64) *
                        4#64).toNat / 4]'(by
                        have : (lit <<< (1#64 : BitVec 64)).toNat = 2 * lit.toNat := hsh_lit
                        have := bv64_mul4_div4 (x := lit <<< (1#64 : BitVec 64)) (by omega)
                        omega))
                    let wszV : BitVec 64 :=
                      BitVec.setWidth 64 (vs0.watch_vec[((lit <<< (1#64 : BitVec 64) + 1#64) *
                        4#64).toNat / 4]'(by
                        have : (lit <<< (1#64 : BitVec 64)).toNat = 2 * lit.toNat := hsh_lit
                        have := bv64_mul4_div4 (x := lit <<< (1#64 : BitVec 64) + 1#64)
                          (by bv_omega)
                        bv_omega))
                    have hoffV_eq : offV.toNat = offN := by
                      have : (lit <<< (1#64 : BitVec 64)).toNat = 2 * lit.toNat := hsh_lit
                      have hmul4 := bv64_mul4_div4 (x := lit <<< (1#64 : BitVec 64)) (by omega)
                      dsimp only [offV, offN]
                      rw [bv32_setWidth64_toNat]
                      congr 1
                    have hwszV_eq : wszV.toNat = wszN := by
                      have : (lit <<< (1#64 : BitVec 64)).toNat = 2 * lit.toNat := hsh_lit
                      have hmul4 := bv64_mul4_div4 (x := lit <<< (1#64 : BitVec 64) + 1#64)
                        (by bv_omega)
                      dsimp only [wszV, wszN]
                      rw [bv32_setWidth64_toNat]
                      congr 1
                    have hsum_eq : (offV + wszV).toNat = wend := by
                      have hlt1 : offV.toNat < 2 ^ 32 := by
                        rw [hoffV_eq]; exact (vs0.watch_vec[2 * lit.toNat]'(by omega)).isLt
                      have hlt2 : wszV.toNat < 2 ^ 32 := by
                        rw [hwszV_eq]; exact (vs0.watch_vec[2 * lit.toNat + 1]'(by omega)).isLt
                      dsimp only [wend]; bv_omega
                    have h_e := reorder_loop3_watch_wp (Q := Q) (X := X) (off := offV)
                      (wsz := wszV) hAdd hok hlit_lt2
                      (by rw [hoffV_eq, hsum_eq]; dsimp only [wend]; omega)
                      (by rw [hsum_eq]; exact hwend_le)
                      hwl3 hwr3 hm3 (fun m' hm' => hJw3b () m' hm')
                    dsimp only [reorderLoop3WatchExpr, reorderLoop34Expr, reorderAfter1Expr,
                      reorderLoop1Expr, kissat_reorder_impl_body, eToJnz, eToLd32, eSkipLet,
                      eLet64, eLd64, eJnzT, eJnzE, eGrpBody1, eGrpBody0, eGrpHead1, Blocks.get,
                      ↓reduceDIte] at h_e
                    exact h_e
                all_goals ftactic => exact ⟨wl3, wr3, hwl3, hwr3, hm3⟩
          all_goals ftactic => exact ⟨wl3, wr3, hwl3, hwr3, hm3⟩
    · ftactic =>
        exact reorder_loop4_wp hAdd hMul hRescale hHeapUp hSift hF hL_pres hok hL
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
      (packPairs64 vs0.tarjan_mark) (packPairs64 vs0.tarjan_reach)
      vs0.score vs0.heap vs0.pos ⋆ F hp h ⋆ R) m := by
    rw [sep_assoc] at hm0
    have hm1 := reorderMem_to_flat hok.tmk_even hok.trc_even hm0
    rw [← sep_assoc] at hm1
    exact hm1
  clear hm0
  have hwl0 : (packPairs64 vs0.tarjan_mark).length = vs0.tarjan_mark.length / 2 :=
    packPairs64_length vs0.tarjan_mark
  have hwr0 : (packPairs64 vs0.tarjan_reach).length = vs0.tarjan_reach.length / 2 :=
    packPairs64_length vs0.tarjan_reach
  unfold Func.wp kissat_reorder_impl
  dsimp only [Fn.body]
  unfold kissat_reorder_impl_body
  dsimp only
  dsimp only [ReorderFlatMem] at hfl0
  sym =>
    fsteps_nogrp
    ftactic =>
      refine wp_while_state1 (fun z : BitVec 64 => z) (fun z => h.cur_vars.toNat - z.toNat)
        (fun z m1 => z.toNat ≤ h.cur_vars.toNat ∧ ReorderWInv hp h vs0 F R m1)
        (fun Jz hJz => by
          sym =>
            fsteps_nogrp
            ftactic =>
              exact ⟨Nat.zero_le _, packPairs64 vs0.tarjan_mark, packPairs64 vs0.tarjan_reach,
                hwl0, hwr0, hfl0⟩)
        (fun Jz z m1 ⟨hz_le, wl1, wr1, hwl1, hwr1, hm1⟩ hJz => ?_)
      rw [Blocks.get_here]
      dsimp only [ReorderFlatMem] at hm1
      sym =>
        fsteps_nogrp
        · ftactic => bv_omega
        · ftactic =>
            have hz_lt : z.toNat < h.cur_vars.toNat := by assumption
            rename_i m_wl pk_wl _ hpk_wl hm_wl m_wr pk_wr _ hpk_wr hm_wr
            exact ⟨by bv_omega, pk_wl, pk_wr, hpk_wl.trans hwl1, hpk_wr.trans hwr1,
              reorderFlatMem_of_rassoc hm_wr⟩
        · ftactic =>
            refine wp_join_group (ts := [i64])
              (fun _ m2 => ReorderWInv hp h vs0 F R m2)
              (fun _ _ m2 hm2 => by
                rw [Blocks.get_here]
                exact reorder_loop34_wp hAdd hMul hRescale hHeapUp hSift hF hL_pres hok hL hm2 hQ)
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
    (hSift : Γ.Has "kissat_reorder_sift" reorderSiftSpec) :
    reorderImplSpec.Le (Func.wp Γ kissat_reorder_impl.body) := by
  intro xs m Q X hPre
  refine kissat_reorder_impl_wp_framed (F := reorderEmpFrame) (L := fun _ => True)
    hAdd hMul hArenaNext
    (fun xs m Q X h => hRescale xs m Q X (rescaleScoresSpecWith_le_emp xs m Q X h))
    hHeapUp
    (fun xs m Q X h => hSift xs m Q X (reorderSiftSpecWith_le_emp xs m Q X h))
    (fun _ _ _ _ => rfl) (fun _ _ _ h => h)
    xs m Q X (reorderImplSpec_le_emp xs m Q X hPre)

end LeanQbe.T.Examples.Kissat.Proofs.Reorder
