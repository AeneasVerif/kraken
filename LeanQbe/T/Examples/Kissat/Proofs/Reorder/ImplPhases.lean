/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Proofs.Reorder.ImplHelpers
public import LeanQbe.T.Examples.Kissat.Spec.Float64.f64u_add
public import LeanQbe.T.Examples.Kissat.Spec.Float64.f64u_mul
public import LeanQbe.T.Examples.Kissat.Src.Reorder
public import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalcExt.SubExpr
import LeanQbe.T.Logic.ControlComb
import LeanQbe.T.Examples.Kissat.Proofs.Common.BitVec
import LeanQbe.T.Examples.Kissat.Proofs.Lib.BvIndex

/-!
# Modular Phase Proofs for `kissat_reorder_impl` (`Proofs.Reorder.ImplPhases`)

Projects the three delegated phase sub-expressions out of `Src.Reorder.kissat_reorder_impl_body`
and certifies three independent phase theorems with `framecalc.check = true`,
`framecalc.canonAddr = true`, and `framecalc.foldPk = true`:
1. `reorder_arena_wp` (Loop 2: arena clause scan, sat/count pass, weight add, `arena_next`).
2. `reorder_stable_wp` (stable branch: `rescale_scores`, collect, inline heapsort, `bubble_up`).
3. `reorder_focus_wp` (focused branch: collect, `reorder_sift` heapsort, queue reset/relink).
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
  bv64_add1_toNat bv64_mul4_div4 bv64_sub1_toNat bv64_lshr1_toNat

/-! ## 1. HOAS Sub-Expressions Extracted via `SubExpr` v2 (`c0_subexpr!`) -/

private c0_subexpr! reorderLoop1Sub from kissat_reorder_impl_body at [to_group]
private c0_subexpr! reorderAfter1Sub from reorderLoop1Sub at [body 0, to_jnz, jnzF]
c0_subexpr! reorderArenaSub from reorderAfter1Sub at [entry]
private c0_subexpr! reorderLoop34Sub from reorderAfter1Sub at [body 0]
private c0_subexpr! reorderLoop4Sub from reorderLoop34Sub at [body 0, to_jnz, jnzF]
private c0_subexpr! reorderDispatchSub from reorderLoop4Sub at [body 0, to_jnz, jnzF]
c0_subexpr! reorderStableSub from reorderDispatchSub at [to_jnz, jnzT]
c0_subexpr! reorderFocusSub from reorderDispatchSub at [to_jnz, jnzF]
private c0_subexpr! reorderFocusRelinkSub from reorderFocusSub at
  [body 0, to_jnz, jnzF, body 0]
private c0_subexpr! reorderStableBuildSub from reorderStableSub at
  [to_group, body 0, to_jnz, jnzF, entry, to_jnz, jnzT, to_group]
private c0_subexpr! reorderStableExtractSub from reorderStableBuildSub at
  [body 0, to_jnz, jnzF]
private c0_subexpr! reorderStableExtractSiftSub from reorderStableExtractSub at
  [body 0, to_jnz, jnzT, to_group]
private c0_subexpr! reorderStableSiftBodySub from reorderStableExtractSiftSub at
  [entry, body 0]

/-- Sub-expression of Loop 2 (`while (p < alen)`), parameterized by break target `J_after2`. -/
public noncomputable abbrev reorderArenaExpr (hp : BitVec 64) (h : FullHdr)
    (J_after2 : Cont [i64]) : Expr Val Cont [i64] :=
  reorderArenaSub hp (h.cur_vars <<< (1 : Nat)) h.arena_len
    h.values h.arena h.tarjan_mark h.tarjan_reach (J_after2, ())

/-- Sub-expression of the `stable != 0` branch. -/
public noncomputable abbrev reorderStableExpr (hp : BitVec 64) (h : FullHdr) :
    Expr Val Cont [i64] :=
  reorderStableSub hp h.cur_vars h.flags h.wsort h.tarjan_mark

/-- Sub-expression of the `stable == 0` (focused) branch. -/
public noncomputable abbrev reorderFocusExpr (hp : BitVec 64) (h : FullHdr) :
    Expr Val Cont [i64] :=
  reorderFocusSub hp h.cur_vars h.flags h.wsort

private noncomputable abbrev reorderFocusRelinkExpr (hp : BitVec 64) (h : FullHdr)
    (n : BitVec 64) : Expr Val Cont [i64] :=
  reorderFocusRelinkSub hp h.wsort n

private noncomputable abbrev reorderStableBuildExpr (_hp : BitVec 64) (h : FullHdr)
    (n_s : BitVec 64) (Jsort : Cont []) : Expr Val Cont [i64] :=
  reorderStableBuildSub h.wsort h.tarjan_mark h.score n_s (Jsort, ()) (n_s >>> (1 : Nat))

private noncomputable abbrev reorderStableExtractExpr (_hp : BitVec 64) (h : FullHdr)
    (n_s : BitVec 64) (Jsort : Cont []) : Expr Val Cont [i64] :=
  reorderStableExtractSub h.wsort h.tarjan_mark h.score n_s (Jsort, ())

private noncomputable abbrev reorderStableExtractSiftExpr (_hp : BitVec 64) (h : FullHdr)
    (e1 : BitVec 64) (Je : Cont [i64]) : Expr Val Cont [i64] :=
  reorderStableExtractSiftSub h.wsort h.tarjan_mark h.score (Je, ()) e1

/-- Shared weight-array invariant carried across Loops 1–4. -/
@[expose] public def ReorderWInv (hp : BitVec 64) (h : FullHdr) (vs0 : ArrVals)
    (F : ReorderExtraFrame) (R : Mem 64 → Prop) (mw : Mem 64) : Prop :=
  ∃ wl wr : List (BitVec 64),
    wl.length = vs0.tarjan_mark.length / 2 ∧ wr.length = vs0.tarjan_reach.length / 2 ∧
    (ReorderFlatMem hp h vs0.values vs0.flags vs0.arena vs0.watch_vec vs0.watch_stk
      vs0.wsort vs0.q_prev vs0.q_next vs0.q_stamp wl wr vs0.score vs0.heap vs0.pos ⋆
      F hp h ⋆ R) mw

/-! ## 2. Compact 3-Array Sift Helper & Stable-Mode Branch (`reorder_stable_wp`) -/

private def SiftMem (wsortPtr tmkPtr scPtr : BitVec 64) (ws : List (BitVec 32))
    (wl sc : List (BitVec 64)) (Rs : Mem 64 → Prop) : Mem 64 → Prop :=
  array (t := i32) wsortPtr ws ⋆ array64 tmkPtr wl ⋆ array64 scPtr sc ⋆ Rs

private def SiftRestMem (hp : BitVec 64) (hHdr h : FullHdr) (vs0 : ArrVals)
    (qp qn qs : List (BitVec 32)) (wr : List (BitVec 64)) (hpA psA : List (BitVec 32))
    (F : ReorderExtraFrame) (R : Mem 64 → Prop) : Mem 64 → Prop :=
  Eq (hHdr.At hp) ⋆ array (t := i8) h.values vs0.values ⋆ array (t := i32) h.flags vs0.flags ⋆
    array (t := i32) h.arena vs0.arena ⋆ array (t := i32) h.watch_vec vs0.watch_vec ⋆
    array (t := i32) h.watch_stk vs0.watch_stk ⋆ array (t := i32) h.q_prev qp ⋆
    array (t := i32) h.q_next qn ⋆ array (t := i32) h.q_stamp qs ⋆
    array64 h.tarjan_reach wr ⋆ array (t := i32) h.heap hpA ⋆ array (t := i32) h.pos psA ⋆
    F hp hHdr ⋆ R

private theorem siftMem_of_flatHdr {hp : BitVec 64} {hHdr h : FullHdr} {vs0 : ArrVals}
    {ws qp qn qs : List (BitVec 32)} {wl wr sc : List (BitVec 64)} {hpA psA : List (BitVec 32)}
    {F : ReorderExtraFrame} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (ReorderFlatMemHdr hp hHdr h vs0.values vs0.flags vs0.arena vs0.watch_vec vs0.watch_stk
      ws qp qn qs wl wr sc hpA psA ⋆ F hp hHdr ⋆ R) m) :
    SiftMem h.wsort h.tarjan_mark h.score ws wl sc
      (SiftRestMem hp hHdr h vs0 qp qn qs wr hpA psA F R) m := by
  dsimp only [SiftMem, SiftRestMem, ReorderFlatMemHdr, FullHdr.At] at hm ⊢
  framecalc using hm

private theorem flatHdr_of_siftMem {hp : BitVec 64} {hHdr h : FullHdr} {vs0 : ArrVals}
    {ws qp qn qs : List (BitVec 32)} {wl wr sc : List (BitVec 64)} {hpA psA : List (BitVec 32)}
    {F : ReorderExtraFrame} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : SiftMem h.wsort h.tarjan_mark h.score ws wl sc
      (SiftRestMem hp hHdr h vs0 qp qn qs wr hpA psA F R) m) :
    (ReorderFlatMemHdr hp hHdr h vs0.values vs0.flags vs0.arena vs0.watch_vec vs0.watch_stk
      ws qp qn qs wl wr sc hpA psA ⋆ F hp hHdr ⋆ R) m := by
  dsimp only [SiftMem, SiftRestMem, ReorderFlatMemHdr, FullHdr.At] at hm ⊢
  framecalc using hm

private def SiftInvB (wsortPtr tmkPtr scPtr : BitVec 64) (wsLen nNat cvNat : Nat)
    (wl sc : List (BitVec 64)) (Rs : Mem 64 → Prop) :
    (BitVec 64 × List (BitVec 32)) → Mem 64 → Prop :=
  fun (_, ws1) m1 =>
    ws1.length = wsLen ∧ WsortBounded ws1 nNat cvNat ∧
      SiftMem wsortPtr tmkPtr scPtr ws1 wl sc Rs m1

/-- Shared single-iteration WP proof for the inline max-heap sift loop body used in both
`build_heap` (`bound = n_s`) and `extract_max` (`bound = e1`). Operates purely on the 3-array
`SiftMem` footprint. -/
private theorem reorder_stable_sift_body_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    {wsortPtr tmkPtr scPtr bound root : BitVec 64} {wsLen nNat cvNat : Nat}
    {wl sc : List (BitVec 64)} {ws1 : List (BitVec 32)} {Rs : Mem 64 → Prop}
    {B L : Cont [i64]} {m1 : Mem 64}
    (hcv_lt : cvNat < 2 ^ 29)
    (hws_ge : cvNat ≤ wsLen)
    (hwl_ge : cvNat ≤ wl.length)
    (hsc_ge : cvNat ≤ sc.length)
    (hbound_le : bound.toNat ≤ nNat)
    (hn_le : nNat ≤ cvNat)
    (hroot : root.toNat < bound.toNat)
    (hws1 : ws1.length = wsLen)
    (hwb1 : WsortBounded ws1 nNat cvNat)
    (hm1 : SiftMem wsortPtr tmkPtr scPtr ws1 wl sc Rs m1)
    (hB : ∀ st m', SiftInvB wsortPtr tmkPtr scPtr wsLen nNat cvNat wl sc Rs st m' →
      B (st.1, ()) m')
    (hL : ∀ st m', bound.toNat - st.1.toNat < bound.toNat - root.toNat →
      (st.1.toNat < bound.toNat ∧
        SiftInvB wsortPtr tmkPtr scPtr wsLen nNat cvNat wl sc Rs st m') →
      L (st.1, ()) m') :
    wp Γ Q X (reorderStableSiftBodySub wsortPtr tmkPtr scPtr bound (B, ()) (L, ()) root)
      m1 := by
  dsimp only [SiftMem] at hm1
  have hbound_cv : bound.toNat ≤ cvNat := Nat.le_trans hbound_le hn_le
  have hroot_cv : root.toNat < cvNat := Nat.lt_of_lt_of_le hroot hbound_cv
  have hsh_root : (root <<< (1 : Nat)).toNat = 2 * root.toNat :=
    bv64_shl1_lt63_toNat (x := root) (by omega)
  have hch_eq : ((root <<< (1 : Nat)) + 1#64).toNat = 2 * root.toNat + 1 := by
    rw [bv64_add1_toNat (by rw [hsh_root]; omega), hsh_root]
  have hrch_eq : ((root <<< (1 : Nat)) + 1#64 + 1#64).toNat = 2 * root.toNat + 2 := by
    rw [bv64_add1_toNat (by rw [hch_eq]; omega), hch_eq]
  have hroot_ws : root.toNat < ws1.length := by omega
  have hbv_lt : (ws1[root.toNat]'hroot_ws).toNat < cvNat :=
    wb_get hwb1 (by omega) hroot_ws
  dsimp only [reorderStableSiftBodySub]
  sym =>
    fsteps_nogrp
    · ftactic => exact hB ⟨root, ws1⟩ _ ⟨hws1, hwb1, hm1⟩
    · ftactic =>
        have hch_lt : ((root <<< (1 : Nat)) + 1#64).toNat < bound.toNat := by
          have h1 : ¬bound.toNat ≤ ((root <<< (1 : Nat)) + 1#64).toNat := by assumption
          omega
        have hcv1_lt : (ws1[2 * root.toNat + 1]'(by omega)).toNat < cvNat :=
          wb_get hwb1 (by omega) (by omega)
        sym =>
          fsteps_nogrp
          ftactic =>
            refine wp_join_group (ts := [i64, i32, i64, i64])
              (fun xs m' => m1 = m' ∧
                (xs.1 = root ∨ xs.1 = (root <<< (1 : Nat)) + 1#64) ∧
                xs.1.toNat < bound.toNat ∧ xs.2.1.toNat < cvNat) ?_ ?_
            · rintro J1 ⟨best1, bv1, bw1, bs1, ⟨⟩⟩ m' ⟨hm1_eq, hx_eq, hx_lt, hxv_lt⟩
              subst hm1_eq
              rw [Blocks.get_here]; dsimp only at hx_eq hx_lt hxv_lt
              sym =>
                fsteps_nogrp
                ftactic =>
                  refine wp_join_group (ts := [i64, i32])
                    (fun ys m'' => m1 = m'' ∧
                      (ys.1 = root ∨ ys.1 = (root <<< (1 : Nat)) + 1#64 ∨
                        ys.1 = (root <<< (1 : Nat)) + 1#64 + 1#64) ∧
                      ys.1.toNat < bound.toNat ∧ ys.2.1.toNat < cvNat) ?_ ?_
                  · rintro J2 ⟨best2, bv2, ⟨⟩⟩ m'' ⟨hm2_eq, hy_eq, hy_lt, hyv_lt⟩
                    subst hm2_eq
                    rw [Blocks.get_here]; dsimp only at hy_eq hy_lt hyv_lt
                    have hbest2_ws : best2.toNat < ws1.length := by omega
                    sym =>
                      fsteps_nogrp
                      · ftactic => exact hB ⟨root, ws1⟩ _ ⟨hws1, hwb1, hm1⟩
                      · ftactic =>
                          have hne : best2 ≠ root := by assumption
                          have hgt : root.toNat < best2.toNat := by
                            rcases hy_eq with h0 | h0 | h0
                            · exact absurd h0 hne
                            · subst h0; omega
                            · subst h0; omega
                          refine hL ⟨best2, (ws1.set root.toNat bv2).set best2.toNat
                            (ws1[root.toNat]'hroot_ws)⟩ _ (by dsimp only; omega)
                            ⟨hy_lt, by simp [hws1],
                             wb_swap hwb1 hyv_lt (wb_get hwb1 (by omega) hroot_ws), ?_⟩
                          dsimp only [SiftMem]
                          framecalc
                  · intro J2 hJ2
                    sym =>
                      fsteps_nogrp
                      · ftactic =>
                          have hrch_lt :
                              ((root <<< (1 : Nat)) + 1#64 + 1#64).toNat < bound.toNat := by
                            have h1 :
                                ((root <<< (1 : Nat)).toNat + (1 : BitVec 64).toNat +
                                  (1 : BitVec 64).toNat) % 2 ^ 64 < bound.toNat := by
                              assumption
                            have h1b : (1 : BitVec 64).toNat = 1 := rfl
                            rw [hsh_root, h1b, Nat.mod_eq_of_lt (by omega)] at h1
                            omega
                          have hrv_lt : (ws1[2 * root.toNat + 2]'(by omega)).toNat < cvNat :=
                            wb_get hwb1 (by omega) (by omega)
                          sym =>
                            fsteps_nogrp
                            ftactic =>
                              refine wp_join_group (ts := [i64, i32])
                                (fun zs m'' => m1 = m'' ∧
                                  (zs.1 = root ∨ zs.1 = (root <<< (1 : Nat)) + 1#64 ∨
                                    zs.1 = (root <<< (1 : Nat)) + 1#64 + 1#64) ∧
                                  zs.1.toNat < bound.toNat ∧ zs.2.1.toNat < cvNat)
                                (fun _ zs m'' ⟨hm3_eq, hz⟩ => by
                                  subst hm3_eq
                                  rw [Blocks.get_here]; exact hJ2 zs m1 ⟨Eq.refl _, hz⟩)
                                (fun J3 hJ3 => by
                                  sym =>
                                    fsteps_nogrp
                                    all_goals ftactic =>
                                      refine ⟨Eq.refl _, ?_, ?_, ?_⟩
                                      · first
                                        | exact Or.inr (Or.inr (Eq.refl _))
                                        | exact hx_eq.imp_right Or.inl
                                      · first | exact hrch_lt | exact hx_lt
                                      · first | exact hrv_lt | exact hxv_lt)
                      · ftactic =>
                          exact ⟨Eq.refl _, hx_eq.imp_right Or.inl, hx_lt, hxv_lt⟩
            · intro J1 hJ1
              sym =>
                fsteps_nogrp
                all_goals ftactic =>
                  refine ⟨Eq.refl _, ?_, ?_, ?_⟩
                  · first | exact Or.inl (Eq.refl _) | exact Or.inr (Eq.refl _)
                  · first | exact hroot | exact hch_lt
                  · first | exact hbv_lt | exact hcv1_lt

/-- Independent WP proof of the inline sift inside `extract_max` (after `ws[0]`/`ws[e1]` swap). -/
private theorem reorder_stable_extract_sift_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    {F : ReorderExtraFrame} {hp scinc' n_s e e1 : BitVec 64} {h : FullHdr} {vs0 : ArrVals}
    {R : Mem 64 → Prop} {wl4 wr4 sc1 : List (BitVec 64)} {ws4 : List (BitVec 32)}
    {Je : Cont [i64]} {m4 : Mem 64}
    (hok : ReorderOk h vs0)
    (hn_le : n_s.toNat ≤ h.cur_vars.toNat)
    (he_le : e.toNat ≤ n_s.toNat)
    (he_gt1 : 1 < e.toNat)
    (he1_eq : e1 = e - 1#64)
    (hwl4 : wl4.length = vs0.tarjan_mark.length / 2)
    (hsc1 : sc1.length = vs0.score.length)
    (hws4 : ws4.length = vs0.wsort.length)
    (hwb4 : WsortBounded ws4 n_s.toNat h.cur_vars.toNat)
    (hm4 : (ReorderFlatMemHdr hp (h.set_scinc scinc') h vs0.values vs0.flags vs0.arena
      vs0.watch_vec vs0.watch_stk ws4 vs0.q_prev vs0.q_next vs0.q_stamp
      wl4 wr4 sc1 vs0.heap vs0.pos ⋆ F hp (h.set_scinc scinc') ⋆ R) m4)
    (hJe : ∀ (st' : BitVec 64) (m'' : Mem 64), st'.toNat < e.toNat →
      (st'.toNat ≤ n_s.toNat ∧
        ∃ ws3 : List (BitVec 32), ws3.length = vs0.wsort.length ∧
          WsortBounded ws3 n_s.toNat h.cur_vars.toNat ∧
          (ReorderFlatMemHdr hp (h.set_scinc scinc') h vs0.values vs0.flags vs0.arena
            vs0.watch_vec vs0.watch_stk ws3 vs0.q_prev vs0.q_next vs0.q_stamp
            wl4 wr4 sc1 vs0.heap vs0.pos ⋆ F hp (h.set_scinc scinc') ⋆ R) m'') →
      Je (st', ()) m'') :
    wp Γ Q X (reorderStableExtractSiftExpr hp h e1 Je) m4 := by
  have hcv_lt := hok.cur_vars_lt
  have hws_len := hok.wsort_len
  have htmk_len := hok.tmk_len
  have hsc_len := hok.score_len
  have he1_toNat : e1.toNat = e.toNat - 1 := by subst he1_eq; bv_arith
  have hwl_ge : h.cur_vars.toNat ≤ wl4.length := by rw [hwl4]; pruned_omega
  have hsc_ge : h.cur_vars.toNat ≤ sc1.length := by rw [hsc1]; exact hsc_len
  let Rs := SiftRestMem hp (h.set_scinc scinc') h vs0 vs0.q_prev vs0.q_next vs0.q_stamp
    wr4 vs0.heap vs0.pos F R
  let InvB := SiftInvB h.wsort h.tarjan_mark h.score vs0.wsort.length n_s.toNat
    h.cur_vars.toNat wl4 sc1 Rs
  dsimp only [reorderStableExtractSiftExpr, reorderStableExtractSiftSub]
  refine wp_while_break_state
    (fun st : BitVec 64 × List (BitVec 32) => (st.1, ())) InvB
    (fun st => (st.1, ())) (fun st => e1.toNat - st.1.toNat)
    (fun st m1 => st.1.toNat < e1.toNat ∧ InvB st m1) ?_ ?_ ?_
  · rintro B ⟨_, ws1⟩ m1 ⟨hws1, hwb1, hm1⟩
    rw [Blocks.get_here, wp_jump]
    exact hJe e1 m1 (by pruned_omega) ⟨by pruned_omega, ws1, hws1, hwb1, flatHdr_of_siftMem hm1⟩
  · rintro B L ⟨root, ws1⟩ m1 hB hL ⟨hroot, hws1, hwb1, hm1⟩
    rw [Blocks.get_here]
    exact reorder_stable_sift_body_wp hcv_lt hws_len hwl_ge hsc_ge
      (by pruned_omega) hn_le hroot hws1 hwb1 hm1 hB hL
  · intro B L _ hL
    exact hL ⟨0#64, ws4⟩ m4 ⟨by dsimp only; pruned_omega, hws4, hwb4, siftMem_of_flatHdr hm4⟩

/-- Independent WP proof of the `extract_max` loop inside `stable != 0`. -/
private theorem reorder_stable_extract_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    {F : ReorderExtraFrame} {hp scinc' n_s : BitVec 64} {h : FullHdr} {vs0 : ArrVals}
    {R : Mem 64 → Prop} {wl4 wr4 sc1 : List (BitVec 64)} {ws2 : List (BitVec 32)}
    {Jsort : Cont []} {mb : Mem 64}
    (hok : ReorderOk h vs0)
    (hn_le : n_s.toNat ≤ h.cur_vars.toNat)
    (hwl4 : wl4.length = vs0.tarjan_mark.length / 2)
    (hsc1 : sc1.length = vs0.score.length)
    (hws2 : ws2.length = vs0.wsort.length)
    (hwb2 : WsortBounded ws2 n_s.toNat h.cur_vars.toNat)
    (hmb : (ReorderFlatMemHdr hp (h.set_scinc scinc') h vs0.values vs0.flags vs0.arena
      vs0.watch_vec vs0.watch_stk ws2 vs0.q_prev vs0.q_next vs0.q_stamp
      wl4 wr4 sc1 vs0.heap vs0.pos ⋆ F hp (h.set_scinc scinc') ⋆ R) mb)
    (hJsort : ∀ (ws3 : List (BitVec 32)) (me : Mem 64),
      ws3.length = vs0.wsort.length → WsortBounded ws3 n_s.toNat h.cur_vars.toNat →
      (ReorderFlatMemHdr hp (h.set_scinc scinc') h vs0.values vs0.flags vs0.arena
        vs0.watch_vec vs0.watch_stk ws3 vs0.q_prev vs0.q_next vs0.q_stamp
        wl4 wr4 sc1 vs0.heap vs0.pos ⋆ F hp (h.set_scinc scinc') ⋆ R) me →
      Jsort () me) :
    wp Γ Q X (reorderStableExtractExpr hp h n_s Jsort) mb := by
  have hcv_lt := hok.cur_vars_lt
  have hws_len := hok.wsort_len
  dsimp only [reorderStableExtractExpr, reorderStableExtractSub]
  refine wp_while_state1 (fun e : BitVec 64 => e) (fun e => e.toNat)
    (fun e me => e.toNat ≤ n_s.toNat ∧
      ∃ ws3 : List (BitVec 32), ws3.length = vs0.wsort.length ∧
        WsortBounded ws3 n_s.toNat h.cur_vars.toNat ∧
        (ReorderFlatMemHdr hp (h.set_scinc scinc') h vs0.values vs0.flags vs0.arena
          vs0.watch_vec vs0.watch_stk ws3 vs0.q_prev vs0.q_next vs0.q_stamp
          wl4 wr4 sc1 vs0.heap vs0.pos ⋆ F hp (h.set_scinc scinc') ⋆ R) me)
    (fun Je hJe => by
      rw [wp_jump]; exact hJe n_s mb ⟨Nat.le_refl _, ws2, hws2, hwb2, hmb⟩)
    (fun Je e me ⟨he_le, ws3, hws3, hwb3, hme⟩ hJe => ?_)
  rw [Blocks.get_here]
  have hme_sift := siftMem_of_flatHdr hme
  clear hme
  dsimp only [SiftMem] at hme_sift
  sym =>
    fsteps_nogrp
    · ftactic =>
        have he_gt1 : 1 < e.toNat := by assumption
        have he1 := bv64_sub1_toNat (x := e) (by pruned_omega)
        have he4 := bv64_mul4_div4 (x := e - 1#64) (by rw [he1]; pruned_omega)
        have hws3_ge : h.cur_vars.toNat ≤ ws3.length := by rw [hws3]; exact hws_len
        have h0_lt : (ws3[0]'(by pruned_omega)).toNat < h.cur_vars.toNat :=
          wb_get hwb3 (by pruned_omega) (by pruned_omega)
        have he_lt : (ws3[e.toNat - 1]'(by pruned_omega)).toNat < h.cur_vars.toNat :=
          wb_get hwb3 (by pruned_omega) (by pruned_omega)
        rename_i m_sw1 pk1 hpk1 hpk1_len hm1 m_sw2 pk2 hpk2 hpk2_len hm2
        have hwb4 : WsortBounded pk2 n_s.toNat h.cur_vars.toNat := by
          rw [hpk2, hpk1]; exact wb_swap hwb3 he_lt h0_lt
        exact reorder_stable_extract_sift_wp (ws4 := pk2) hok hn_le he_le he_gt1 rfl hwl4 hsc1
          (hpk2_len.trans (hpk1_len.trans hws3)) hwb4
          (flatHdr_of_siftMem (m := m_sw2) (by dsimp only [SiftMem]; framecalc using hm2)) hJe
    · ftactic =>
        exact hJsort ws3 me hws3 hwb3 (flatHdr_of_siftMem hme_sift)

/-- Independent WP proof of the `build_heap` loop inside `stable != 0` (`n_s > 1`). -/
private theorem reorder_stable_build_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    {F : ReorderExtraFrame} {hp scinc' n_s : BitVec 64} {h : FullHdr} {vs0 : ArrVals}
    {R : Mem 64 → Prop} {wl4 wr4 sc1 : List (BitVec 64)} {ws1 : List (BitVec 32)}
    {Jsort : Cont []} {hms : Mem 64}
    (hok : ReorderOk h vs0)
    (hn_le : n_s.toNat ≤ h.cur_vars.toNat)
    (hwl4 : wl4.length = vs0.tarjan_mark.length / 2)
    (hsc1 : sc1.length = vs0.score.length)
    (hws1 : ws1.length = vs0.wsort.length)
    (hwb1 : WsortBounded ws1 n_s.toNat h.cur_vars.toNat)
    (hms_mem : (ReorderFlatMemHdr hp (h.set_scinc scinc') h vs0.values vs0.flags vs0.arena
      vs0.watch_vec vs0.watch_stk ws1 vs0.q_prev vs0.q_next vs0.q_stamp
      wl4 wr4 sc1 vs0.heap vs0.pos ⋆ F hp (h.set_scinc scinc') ⋆ R) hms)
    (hJsort : ∀ (ws3 : List (BitVec 32)) (me : Mem 64),
      ws3.length = vs0.wsort.length → WsortBounded ws3 n_s.toNat h.cur_vars.toNat →
      (ReorderFlatMemHdr hp (h.set_scinc scinc') h vs0.values vs0.flags vs0.arena
        vs0.watch_vec vs0.watch_stk ws3 vs0.q_prev vs0.q_next vs0.q_stamp
        wl4 wr4 sc1 vs0.heap vs0.pos ⋆ F hp (h.set_scinc scinc') ⋆ R) me →
      Jsort () me) :
    wp Γ Q X (reorderStableBuildExpr hp h n_s Jsort) hms := by
  have hcv_lt := hok.cur_vars_lt
  have hws_len := hok.wsort_len
  have htmk_len := hok.tmk_len
  have hsc_len := hok.score_len
  have hwl_ge : h.cur_vars.toNat ≤ wl4.length := by rw [hwl4]; pruned_omega
  have hsc_ge : h.cur_vars.toNat ≤ sc1.length := by rw [hsc1]; exact hsc_len
  let Rs := SiftRestMem hp (h.set_scinc scinc') h vs0 vs0.q_prev vs0.q_next vs0.q_stamp
    wr4 vs0.heap vs0.pos F R
  let InvB := SiftInvB h.wsort h.tarjan_mark h.score vs0.wsort.length n_s.toNat
    h.cur_vars.toNat wl4 sc1 Rs
  dsimp only [reorderStableBuildExpr, reorderStableBuildSub]
  refine wp_while_state1 (fun s : BitVec 64 => s) (fun s => s.toNat)
    (fun s mb => s.toNat ≤ n_s.toNat ∧
      ∃ ws2 : List (BitVec 32), ws2.length = vs0.wsort.length ∧
        WsortBounded ws2 n_s.toNat h.cur_vars.toNat ∧
        (ReorderFlatMemHdr hp (h.set_scinc scinc') h vs0.values vs0.flags vs0.arena
          vs0.watch_vec vs0.watch_stk ws2 vs0.q_prev vs0.q_next vs0.q_stamp
          wl4 wr4 sc1 vs0.heap vs0.pos ⋆ F hp (h.set_scinc scinc') ⋆ R) mb)
    (fun Jb hJb => by
      rw [wp_jump]
      exact hJb (n_s >>> (1 : Nat)) hms
        ⟨by rw [BitVec.toNat_ushiftRight]; exact Nat.div_le_self _ _, ws1, hws1, hwb1, hms_mem⟩)
    (fun Jb s mb ⟨hs_le, ws2, hws2, hwb2, hmb⟩ hJb => ?_)
  rw [Blocks.get_here]
  sym =>
    fsteps_nogrp
    · ftactic =>
        have hs_pos : 0 < s.toNat := by assumption
        have hs1_toNat : (s - 1#64).toNat = s.toNat - 1 := bv64_sub1_toNat hs_pos
        refine wp_while_break_state
          (fun st : BitVec 64 × List (BitVec 32) => (st.1, ())) InvB
          (fun st => (st.1, ())) (fun st => n_s.toNat - st.1.toNat)
          (fun st m1 => st.1.toNat < n_s.toNat ∧ InvB st m1) ?_ ?_ ?_
        · rintro B ⟨_, ws'⟩ m1 ⟨hws', hwb', hm1⟩
          rw [Blocks.get_here, wp_jump]
          exact hJb (s - 1#64) m1 (by pruned_omega)
            ⟨by pruned_omega, ws', hws', hwb', flatHdr_of_siftMem hm1⟩
        · rintro B L ⟨root, ws'⟩ m1 hB hL ⟨hroot, hws', hwb', hm1⟩
          rw [Blocks.get_here]
          exact reorder_stable_sift_body_wp hcv_lt hws_len hwl_ge hsc_ge
            (Nat.le_refl _) hn_le hroot hws' hwb' hm1 hB hL
        · intro B L _ hL
          exact hL ⟨s - 1#64, ws2⟩ mb
            ⟨by dsimp only; rw [hs1_toNat]; pruned_omega, hws2, hwb2, siftMem_of_flatHdr hmb⟩
    · ftactic =>
        exact reorder_stable_extract_wp hok hn_le hwl4 hsc1 hws2 hwb2 hmb hJsort

private def CollectRestMem (hp : BitVec 64) (hHdr h : FullHdr) (vs0 : ArrVals)
    (wl wr sc : List (BitVec 64)) (F : ReorderExtraFrame) (R : Mem 64 → Prop) : Mem 64 → Prop :=
  Eq (hHdr.At hp) ⋆ array (t := i8) h.values vs0.values ⋆
    array (t := i32) h.arena vs0.arena ⋆ array (t := i32) h.watch_vec vs0.watch_vec ⋆
    array (t := i32) h.watch_stk vs0.watch_stk ⋆ array (t := i32) h.q_prev vs0.q_prev ⋆
    array (t := i32) h.q_next vs0.q_next ⋆ array (t := i32) h.q_stamp vs0.q_stamp ⋆
    array64 h.tarjan_mark wl ⋆ array64 h.tarjan_reach wr ⋆ array64 h.score sc ⋆
    array (t := i32) h.heap vs0.heap ⋆ array (t := i32) h.pos vs0.pos ⋆
    F hp hHdr ⋆ R

private theorem collectMem_of_flatHdr {hp : BitVec 64} {hHdr h : FullHdr} {vs0 : ArrVals}
    {ws : List (BitVec 32)} {wl wr sc : List (BitVec 64)}
    {F : ReorderExtraFrame} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (ReorderFlatMemHdr hp hHdr h vs0.values vs0.flags vs0.arena vs0.watch_vec vs0.watch_stk
      ws vs0.q_prev vs0.q_next vs0.q_stamp wl wr sc vs0.heap vs0.pos ⋆ F hp hHdr ⋆ R) m) :
    (array (t := i32) h.flags vs0.flags ⋆ array (t := i32) h.wsort ws ⋆
      CollectRestMem hp hHdr h vs0 wl wr sc F R) m := by
  dsimp only [CollectRestMem, ReorderFlatMemHdr, FullHdr.At] at hm ⊢; framecalc using hm

private theorem flatHdr_of_collectMem {hp : BitVec 64} {hHdr h : FullHdr} {vs0 : ArrVals}
    {ws : List (BitVec 32)} {wl wr sc : List (BitVec 64)}
    {F : ReorderExtraFrame} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (array (t := i32) h.flags vs0.flags ⋆ array (t := i32) h.wsort ws ⋆
      CollectRestMem hp hHdr h vs0 wl wr sc F R) m) :
    (ReorderFlatMemHdr hp hHdr h vs0.values vs0.flags vs0.arena vs0.watch_vec vs0.watch_stk
      ws vs0.q_prev vs0.q_next vs0.q_stamp wl wr sc vs0.heap vs0.pos ⋆ F hp hHdr ⋆ R) m := by
  dsimp only [CollectRestMem, ReorderFlatMemHdr, FullHdr.At] at hm ⊢; framecalc using hm

/-- Independent WP proof of the `stable != 0` branch of `kissat_reorder_impl`. -/
public theorem reorder_stable_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    {F : ReorderExtraFrame} {L : ArrVals → Prop}
    {hp : BitVec 64} {h : FullHdr} {vs0 : ArrVals} {R : Mem 64 → Prop}
    {wl4 wr4 : List (BitVec 64)} {m4 : Mem 64}
    (hAdd : Γ.Has "f64u_add" f64uAddSpec)
    (hRescale : Γ.Has "kissat_rescale_scores" (rescaleScoresSpecWith F L))
    (hHeapUp : Γ.Has "kissat_bubble_up" bubbleUpSpec)
    (hL_pres : ∀ v1 v2, ReorderArrsPres v1 v2 → L v1 → L v2)
    (hok : ReorderOk h vs0)
    (hL : L vs0)
    (hwl4 : wl4.length = vs0.tarjan_mark.length / 2)
    (hwr4 : wr4.length = vs0.tarjan_reach.length / 2)
    (hm4 : (ReorderFlatMem hp h vs0.values vs0.flags vs0.arena vs0.watch_vec vs0.watch_stk
      vs0.wsort vs0.q_prev vs0.q_next vs0.q_stamp wl4 wr4 vs0.score vs0.heap vs0.pos ⋆
      F hp h ⋆ R) m4)
    (hQ : ∀ (r : BitVec 64) (h' : FullHdr) (vs' : ArrVals) (m' : Mem 64),
      ReorderHdrPres h h' → ReorderArrsPres vs0 vs' →
      (ReorderMem hp h' vs' ⋆ F hp h' ⋆ R) m' → Q (r, ()) m') :
    wp Γ Q X (reorderStableExpr hp h) m4 := by
  have hcv_lt := hok.cur_vars_lt
  have hflags_len := hok.flags_len
  have hws_len := hok.wsort_len
  have htmk_len := hok.tmk_len
  have hsc_len := hok.score_len
  have hfl4 : FlatLen vs0 vs0.wsort vs0.q_prev vs0.q_next vs0.q_stamp
      wl4 wr4 vs0.score vs0.heap vs0.pos :=
    ⟨rfl, rfl, rfl, rfl, hwl4, hwr4, rfl, rfl, rfl⟩
  dsimp only [reorderStableExpr, reorderStableSub]
  refine wp_call_of_spec _ _
    (call_rescale_scores hRescale hok hfl4 (hL_pres _ _ (hfl4.to_pres hok) hL) hm4
      fun scinc' sc1 m5 hsc1 hm5 => ?_)
  dsimp only [ReorderFlatMemHdr, Arg.val] at hm5
  sym =>
    fsteps_nogrp
    ftactic =>
      refine wp_while_state (ts := [i64, i64]) (fun p : BitVec 64 × BitVec 64 × PUnit => p)
        (fun p => h.cur_vars.toNat - p.2.1.toNat)
        (fun p ms => p.1.toNat ≤ p.2.1.toNat ∧ p.2.1.toNat ≤ h.cur_vars.toNat ∧
          ∃ ws1 : List (BitVec 32), ws1.length = vs0.wsort.length ∧
            WsortBounded ws1 p.1.toNat h.cur_vars.toNat ∧
            (ReorderFlatMemHdr hp (h.set_scinc scinc') h vs0.values vs0.flags vs0.arena
              vs0.watch_vec vs0.watch_stk ws1 vs0.q_prev vs0.q_next vs0.q_stamp
              wl4 wr4 sc1 vs0.heap vs0.pos ⋆ F hp (h.set_scinc scinc') ⋆ R) ms)
        (fun Js hJs => by
          rw [wp_jump]; exact hJs (0#64, 0#64, ()) m5 ⟨Nat.zero_le _, Nat.zero_le _, vs0.wsort,
            rfl, wb_zero _ _, hm5⟩)
        (fun Js ⟨n_s, sv, ⟨⟩⟩ ms ⟨hns_sv, hsv_cv, ws1, hws1, hwb1, hms⟩ hJs => ?_)
      rw [Blocks.get_here]
      dsimp only at hns_sv hsv_cv hwb1
      have hms_col := collectMem_of_flatHdr hms
      clear hms
      sym =>
        fsteps_nogrp
        · ftactic =>
            have hsv_lt : sv.toNat < h.cur_vars.toNat := by assumption
            have hsv4 := bv64_mul4_div4 (x := sv) (by pruned_omega)
            have hns4 := bv64_mul4_div4 (x := n_s) (by pruned_omega)
            have hsv32 := bv64_trunc32_toNat (x := sv) (by pruned_omega)
            have hws1_ge : h.cur_vars.toNat ≤ ws1.length := by rw [hws1]; exact hws_len
            refine wp_join_group (ts := [i64])
              (fun q ms' => q.1.toNat ≤ sv.toNat + 1 ∧
                ∃ ws2 : List (BitVec 32), ws2.length = vs0.wsort.length ∧
                  WsortBounded ws2 q.1.toNat h.cur_vars.toNat ∧
                  (ReorderFlatMemHdr hp (h.set_scinc scinc') h vs0.values vs0.flags
                    vs0.arena vs0.watch_vec vs0.watch_stk ws2 vs0.q_prev
                    vs0.q_next vs0.q_stamp wl4 wr4 sc1 vs0.heap vs0.pos ⋆
                    F hp (h.set_scinc scinc') ⋆ R) ms')
              (fun _ ⟨n_s', ⟨⟩⟩ ms' ⟨hn', ws2, hws2, hwb2, hms'⟩ => by
                rw [Blocks.get_here]; dsimp only at hn' ⊢
                have hsv1 : (sv + 1#64).toNat = sv.toNat + 1 := by bv_arith
                rw [wp_let_add_eq, wp_jump]
                exact hJs (n_s', sv + 1#64, ()) ms' (by dsimp only; pruned_omega)
                  ⟨by dsimp only; pruned_omega, by dsimp only; pruned_omega, ws2, hws2, hwb2,
                    hms'⟩)
              (fun Jn hJn => by
                sym =>
                  fsteps_nogrp
                  · ftactic =>
                      have hns1' : (n_s + 1).toNat = n_s.toNat + 1 :=
                        bv64_add1_toNat (by pruned_omega)
                      exact ⟨by rw [hns1']; pruned_omega,
                        ws1.set ((n_s * 4#64).toNat / 4) (sv.setWidth 32),
                        by simp [hws1],
                        by rw [hns1', hns4]
                           exact wb_push hwb1 (by pruned_omega) (by pruned_omega),
                        flatHdr_of_collectMem (by framecalc)⟩
                  · ftactic =>
                      exact ⟨by pruned_omega, ws1, hws1, hwb1,
                        flatHdr_of_collectMem hms_col⟩)
        · ftactic =>
            have hms := flatHdr_of_collectMem hms_col
            clear hms_col
            refine wp_join_group (ts := [])
              (fun _ ms' => ∃ ws2 : List (BitVec 32), ws2.length = vs0.wsort.length ∧
                WsortBounded ws2 n_s.toNat h.cur_vars.toNat ∧
                (ReorderFlatMemHdr hp (h.set_scinc scinc') h vs0.values vs0.flags
                  vs0.arena vs0.watch_vec vs0.watch_stk ws2 vs0.q_prev
                  vs0.q_next vs0.q_stamp wl4 wr4 sc1 vs0.heap vs0.pos ⋆
                  F hp (h.set_scinc scinc') ⋆ R) ms')
              (fun _ _ ms' ⟨ws2, hws2, hwb2, hms'⟩ => by
                rw [Blocks.get_here]
                refine wp_while_state1 (fun rem : BitVec 64 => rem) (fun rem => rem.toNat)
                  (fun rem mr => rem.toNat ≤ n_s.toNat ∧
                    ∃ (sc2 : List (BitVec 64)) (hp2 ps2 : List (BitVec 32)),
                      sc2.length = vs0.score.length ∧ hp2.length = vs0.heap.length ∧
                      ps2.length = vs0.pos.length ∧
                      (ReorderFlatMemHdr hp (h.set_scinc scinc') h vs0.values vs0.flags
                        vs0.arena vs0.watch_vec vs0.watch_stk ws2 vs0.q_prev
                        vs0.q_next vs0.q_stamp wl4 wr4 sc2 hp2 ps2 ⋆
                        F hp (h.set_scinc scinc') ⋆ R) mr)
                  (fun Jr hJr => by
                    rw [wp_jump]
                    exact hJr n_s ms'
                      ⟨Nat.le_refl _, sc1, vs0.heap, vs0.pos, hsc1, rfl, rfl, hms'⟩)
                  (fun Jr rem mr ⟨hrem, sc2, hp2, ps2, hsc2, hhp2, hps2, hmr⟩ hJr => ?_)
                rw [Blocks.get_here]
                have hmr_s := siftMem_of_flatHdr hmr
                clear hmr
                dsimp only [SiftMem] at hmr_s
                sym =>
                  fsteps_nogrp
                  · ftactic =>
                      have hrem_pos : 0 < rem.toNat := by assumption
                      have hrem1 := bv64_sub1_toNat hrem_pos
                      have hrem4 := bv64_mul4_div4 (x := rem - 1#64) (by rw [hrem1]; pruned_omega)
                      have hws2_ge : h.cur_vars.toNat ≤ ws2.length := by rw [hws2]; exact hws_len
                      have hwl4_ge : h.cur_vars.toNat ≤ wl4.length := by rw [hwl4]; pruned_omega
                      have hsc2_ge : h.cur_vars.toNat ≤ sc2.length := by rw [hsc2]; exact hsc_len
                      have hidx_lt :
                          (ws2[((rem - 1#64) * 4#64).toNat / 4]'(by
                            rw [hrem4, hrem1]; pruned_omega)).toNat < h.cur_vars.toNat := by
                        simp only [hrem4]
                        exact wb_get hwb2 (by rw [hrem1]; pruned_omega)
                          (by rw [hrem1]; pruned_omega)
                      sym =>
                        fsteps_nogrp
                        ftactic =>
                          refine wp_call_of_spec _ _ (hAdd _ mr _ X fun nsc => ?_)
                          sym =>
                            fsteps_nogrp
                            ftactic =>
                              rename_i m_sc pk_sc hpk_sc hpk_sc_len hm_sc
                              have hfl3 : FlatLen vs0 ws2 vs0.q_prev vs0.q_next
                                  vs0.q_stamp wl4 wr4 pk_sc hp2 ps2 :=
                                ⟨hws2, rfl, rfl, rfl, hwl4, hwr4, hpk_sc_len.trans hsc2, hhp2, hps2⟩
                              have hm_sc_fl := flatHdr_of_siftMem (m := m_sc)
                                (by dsimp only [SiftMem]; framecalc using hm_sc)
                              refine wp_call_of_spec _ _
                                (call_bubble_up (scinc' := scinc') (hp := hp) (F := F) (R := R)
                                  hHeapUp hok hfl3 hm_sc_fl
                                  fun hp3 ps3 mr' hhp3 hps3 hmr' => ?_)
                              rw [wp_jump]
                              exact hJr (rem - 1#64) mr' (by pruned_omega)
                                ⟨by pruned_omega, pk_sc, hp3, ps3, hpk_sc_len.trans hsc2,
                                  hhp3.trans hhp2, hps3.trans hps2, hmr'⟩
                  · ftactic =>
                      exact close_reorder_ret hok (reorderHdrPres_set_scinc h scinc')
                        ⟨hws2, rfl, rfl, rfl, hwl4, hwr4, hsc2, hhp2, hps2⟩
                        (flatHdr_of_siftMem hmr_s) hQ)
              (fun Jsort hJsort => ?_)
            sym =>
              fsteps_nogrp
              · ftactic =>
                  exact reorder_stable_build_wp hok (by dsimp only; pruned_omega)
                    hwl4 hsc1 hws1 hwb1 hms
                    (fun ws3 me hws3 hwb3 hme => hJsort () me ⟨ws3, hws3, hwb3, hme⟩)
              · ftactic => exact ⟨ws1, hws1, hwb1, hms⟩

/-! ## 3. Focused-Mode Branch (`reorder_focus_wp`) -/

/-- Frame a call to `kissat_reorder_sift(hp, start, lim)` directly out of `ReorderFlatMem`. -/
private theorem call_reorder_sift {Γ : Env} {F : ReorderExtraFrame} {L : ArrVals → Prop}
    (hSift : Γ.Has "kissat_reorder_sift" (reorderSiftSpecWith F L))
    {hp start lim : BitVec 64} {h : FullHdr} {vs0 : ArrVals}
    {ws qp qn qs : List (BitVec 32)} {wl wr sc : List (BitVec 64)}
    {hpA psA : List (BitVec 32)} {R : Mem 64 → Prop}
    {m : Mem 64} {P : Post []} {X : XPost}
    (hok : ReorderOk h vs0)
    (hws : ws.length = vs0.wsort.length) (hqs : qs.length = vs0.q_stamp.length)
    (hwl : wl.length = vs0.tarjan_mark.length / 2)
    (hwb : WsortBounded ws lim.toNat h.cur_vars.toNat)
    (hL : L (mkReorderArrVals vs0 ws qp qn qs wl wr sc hpA psA))
    (hm : (ReorderFlatMem hp h vs0.values vs0.flags vs0.arena vs0.watch_vec vs0.watch_stk
      ws qp qn qs wl wr sc hpA psA ⋆ F hp h ⋆ R) m)
    (hcont : ∀ (ws' : List (BitVec 32)) (m' : Mem 64),
      ws'.length = ws.length → WsortBounded ws' lim.toNat h.cur_vars.toNat →
      (∀ j, lim.toNat ≤ j → ws'[j]? = ws[j]?) →
      (ReorderFlatMem hp h vs0.values vs0.flags vs0.arena vs0.watch_vec vs0.watch_stk
        ws' qp qn qs wl wr sc hpA psA ⋆ F hp h ⋆ R) m' →
      P () m') :
    Γ "kissat_reorder_sift" [i64, i64, i64] [] (hp, start, lim, ()) m P X := by
  apply hSift
  have hcv := hok.cur_vars_lt
  have hws0 := hok.wsort_len
  have htmk := hok.tmk_len
  have hqs0 := hok.q_stamp_len
  have hsok : SiftOk h ws wl qs :=
    ⟨by pruned_omega, by rw [hws]; exact hws0, by rw [hwl]; pruned_omega, by rw [hqs]; exact hqs0⟩
  exact ⟨h, vs0, ws, qp, qn, qs, wl, wr, sc, hpA, psA, R, hsok, hwb, hL, hm, hcont⟩

/-- Independent WP proof of the post-sort queue relink phase (`kissat_move_to_front` loop)
of focused mode. -/
private theorem reorder_focus_relink_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    {F : ReorderExtraFrame} {L : ArrVals → Prop} {hp n : BitVec 64} {h : FullHdr} {vs0 : ArrVals}
    {R : Mem 64 → Prop} {wl4 wr4 : List (BitVec 64)} {ws2 : List (BitVec 32)} {ma' : Mem 64}
    (hMtf : Γ.Has "kissat_move_to_front" (moveToFrontSpecWith F L))
    (_hF : ∀ hp h1 h2, ReorderHdrPres h1 h2 → F hp h1 = F hp h2)
    (hL_pres : ∀ v1 v2, ReorderArrsPres v1 v2 → L v1 → L v2)
    (hok : ReorderOk h vs0)
    (hL : L vs0)
    (hn_le : n.toNat ≤ h.cur_vars.toNat)
    (hwl4 : wl4.length = vs0.tarjan_mark.length / 2)
    (hwr4 : wr4.length = vs0.tarjan_reach.length / 2)
    (hws2 : ws2.length = vs0.wsort.length)
    (_hwb2 : WsortBounded ws2 n.toNat h.cur_vars.toNat)
    (hma' : (ReorderFlatMem hp h vs0.values vs0.flags vs0.arena vs0.watch_vec vs0.watch_stk
      ws2 vs0.q_prev vs0.q_next vs0.q_stamp wl4 wr4 vs0.score vs0.heap vs0.pos ⋆
      F hp h ⋆ R) ma')
    (hQ : ∀ (r : BitVec 64) (h' : FullHdr) (vs' : ArrVals) (m' : Mem 64),
      ReorderHdrPres h h' → ReorderArrsPres vs0 vs' →
      (ReorderMem hp h' vs' ⋆ F hp h' ⋆ R) m' → Q (r, ()) m') :
    wp Γ Q X (reorderFocusRelinkExpr hp h n) ma' := by
  have hcv_lt := hok.cur_vars_lt
  have hws_len := hok.wsort_len
  dsimp only [reorderFocusRelinkExpr, reorderFocusRelinkSub]
  sym =>
    fsteps_nogrp
    · ftactic =>
        have hfl_r : FlatLen vs0 ws2 vs0.q_prev vs0.q_next vs0.q_stamp wl4 wr4
            vs0.score vs0.heap vs0.pos :=
          ⟨hws2, rfl, rfl, rfl, hwl4, hwr4, rfl, rfl, rfl⟩
        have hhp := reorderHdrPres_refl h
        refine close_reorder_ret (h' := h) hok hhp hfl_r ?_ hQ
        rw [← reorderFlatMem_eq_hdr (reorderHdrPres_cfgEq hhp)]
        exact hma'
    · ftactic =>
        have hn_pos : 0 < n.toNat := bv_ne_zero_pos (by assumption)
        refine wp_while_state1 (fun qi : BitVec 64 => qi) (fun qi => n.toNat - qi.toNat)
          (fun qi mq => qi.toNat ≤ n.toNat ∧
            ∃ (h1 : FullHdr) (qp1 qn1 qs1 : List (BitVec 32)),
              ReorderHdrPres h h1 ∧
              qp1.length = vs0.q_prev.length ∧ qn1.length = vs0.q_next.length ∧
              qs1.length = vs0.q_stamp.length ∧
              (ReorderFlatMem hp h1 vs0.values vs0.flags vs0.arena vs0.watch_vec
                vs0.watch_stk ws2 qp1 qn1 qs1 wl4 wr4 vs0.score vs0.heap vs0.pos ⋆
                F hp h1 ⋆ R) mq)
          (fun Jq hJq => by
            sym =>
              fsteps_nogrp
              ftactic =>
                exact ⟨Nat.zero_le _, h, vs0.q_prev, vs0.q_next, vs0.q_stamp,
                  reorderHdrPres_refl h, rfl, rfl, rfl, hma'⟩)
          (fun Jq qi mq ⟨hqi_le, h1, qp1, qn1, qs1, hhp1, hqp1, hqn1, hqs1, hmq⟩ hJq => ?_)
        rw [Blocks.get_here]
        rw [reorderFlatMem_eq_hdr (reorderHdrPres_cfgEq hhp1)] at hmq
        have hmq_s := siftMem_of_flatHdr hmq
        clear hmq
        dsimp only [SiftMem] at hmq_s
        sym =>
          fsteps_nogrp
          · ftactic =>
              have hqi_lt : qi.toNat < n.toNat := by assumption
              have hqi_cv : qi.toNat < h.cur_vars.toNat := Nat.lt_of_lt_of_le hqi_lt hn_le
              have hqi4 := bv64_mul4_div4 (x := qi) (by pruned_omega)
              have hws2_ge : h.cur_vars.toNat ≤ ws2.length := by rw [hws2]; exact hws_len
              have hfl1 : FlatLen vs0 ws2 qp1 qn1 qs1 wl4 wr4 vs0.score vs0.heap vs0.pos :=
                ⟨hws2, hqp1, hqn1, hqs1, hwl4, hwr4, rfl, rfl, rfl⟩
              have hok1 : ReorderOk h1 vs0 := reorderOk_of_hdrPres hhp1 hok
              have hqi1 : (qi + 1#64).toNat = qi.toNat + 1 := by bv_arith
              sym =>
                fsteps_nogrp
                ftactic =>
                  have hmq_back :
                      (ReorderFlatMem hp h1 vs0.values vs0.flags vs0.arena vs0.watch_vec
                        vs0.watch_stk ws2 qp1 qn1 qs1 wl4 wr4 vs0.score vs0.heap vs0.pos ⋆
                        F hp h1 ⋆ R) mq := by
                    rw [reorderFlatMem_eq_hdr (reorderHdrPres_cfgEq hhp1)]
                    exact flatHdr_of_siftMem hmq_s
                  refine wp_call_of_spec _ _
                    (call_move_to_front (F := F) (R := R) hMtf hok1 hfl1
                      (hL_pres _ _ (hfl1.to_pres hok) hL) hmq_back
                      fun qp2 qn2 qs2 qf2 ql2 qcs2 qsi2 qss2 mq' hqp2 hqn2 hqs2 hmq' => ?_)
                  rw [wp_let_add_eq, wp_jump]
                  exact hJq (qi + 1#64) mq' (by pruned_omega)
                    ⟨by pruned_omega, Spec.Bump.queueHdrSet h1 qf2 ql2 qcs2 qsi2 qss2,
                      qp2, qn2, qs2,
                      reorderHdrPres_trans hhp1
                        (reorderHdrPres_queueHdrSet h1 qf2 ql2 qcs2 qsi2 qss2),
                      hqp2.trans hqp1, hqn2.trans hqn1, hqs2.trans hqs1, hmq'⟩
          · ftactic =>
              have hfl_q : FlatLen vs0 ws2 qp1 qn1 qs1 wl4 wr4 vs0.score vs0.heap vs0.pos :=
                ⟨hws2, hqp1, hqn1, hqs1, hwl4, hwr4, rfl, rfl, rfl⟩
              exact close_reorder_ret (h' := h1) hok hhp1 hfl_q (flatHdr_of_siftMem hmq_s) hQ

/-- Independent WP proof of the `stable == 0` (focused) branch of `kissat_reorder_impl`. -/
public theorem reorder_focus_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    {F : ReorderExtraFrame} {L : ArrVals → Prop}
    {hp : BitVec 64} {h : FullHdr} {vs0 : ArrVals} {R : Mem 64 → Prop}
    {wl4 wr4 : List (BitVec 64)} {m4 : Mem 64}
    (hSift : Γ.Has "kissat_reorder_sift" (reorderSiftSpecWith F L))
    (hMtf : Γ.Has "kissat_move_to_front" (moveToFrontSpecWith F L))
    (hF : ∀ hp h1 h2, ReorderHdrPres h1 h2 → F hp h1 = F hp h2)
    (hL_pres : ∀ v1 v2, ReorderArrsPres v1 v2 → L v1 → L v2)
    (hok : ReorderOk h vs0)
    (hL : L vs0)
    (hwl4 : wl4.length = vs0.tarjan_mark.length / 2)
    (hwr4 : wr4.length = vs0.tarjan_reach.length / 2)
    (hm4 : (ReorderFlatMem hp h vs0.values vs0.flags vs0.arena vs0.watch_vec vs0.watch_stk
      vs0.wsort vs0.q_prev vs0.q_next vs0.q_stamp wl4 wr4 vs0.score vs0.heap vs0.pos ⋆
      F hp h ⋆ R) m4)
    (hQ : ∀ (r : BitVec 64) (h' : FullHdr) (vs' : ArrVals) (m' : Mem 64),
      ReorderHdrPres h h' → ReorderArrsPres vs0 vs' →
      (ReorderMem hp h' vs' ⋆ F hp h' ⋆ R) m' → Q (r, ()) m') :
    wp Γ Q X (reorderFocusExpr hp h) m4 := by
  have hcv_lt := hok.cur_vars_lt
  have hflags_len := hok.flags_len
  have hws_len := hok.wsort_len
  dsimp only [reorderFocusExpr, reorderFocusSub]
  refine wp_while_state (ts := [i64, i64]) (fun p : BitVec 64 × BitVec 64 × PUnit => p)
    (fun p => h.cur_vars.toNat - p.2.1.toNat)
    (fun p ma => p.1.toNat ≤ p.2.1.toNat ∧ p.2.1.toNat ≤ h.cur_vars.toNat ∧
      ∃ ws1 : List (BitVec 32), ws1.length = vs0.wsort.length ∧
        WsortBounded ws1 p.1.toNat h.cur_vars.toNat ∧
        (ReorderFlatMem hp h vs0.values vs0.flags vs0.arena vs0.watch_vec vs0.watch_stk
          ws1 vs0.q_prev vs0.q_next vs0.q_stamp wl4 wr4 vs0.score vs0.heap vs0.pos ⋆
          F hp h ⋆ R) ma)
    (fun Ja hJa => by
      rw [wp_jump]; exact hJa (0#64, 0#64, ()) m4
        ⟨Nat.zero_le _, Nat.zero_le _, vs0.wsort, rfl, wb_zero _ _, hm4⟩)
    (fun Ja ⟨n, av, ⟨⟩⟩ ma ⟨hn_av, hav_cv, ws1, hws1, hwb1, hma⟩ hJa => ?_)
  rw [Blocks.get_here]
  dsimp only at hn_av hav_cv hwb1
  have hma_col := collectMem_of_flatHdr (hHdr := h) hma
  clear hma
  sym =>
    fsteps_nogrp
    · ftactic =>
        have hav_lt : av.toNat < h.cur_vars.toNat := by assumption
        have hav4 := bv64_mul4_div4 (x := av) (by pruned_omega)
        have hn4 := bv64_mul4_div4 (x := n) (by pruned_omega)
        have hav32 := bv64_trunc32_toNat (x := av) (by pruned_omega)
        have hws1_ge : h.cur_vars.toNat ≤ ws1.length := by rw [hws1]; exact hws_len
        refine wp_join_group (ts := [i64])
          (fun q ma' => q.1.toNat ≤ av.toNat + 1 ∧
            ∃ ws2 : List (BitVec 32), ws2.length = vs0.wsort.length ∧
              WsortBounded ws2 q.1.toNat h.cur_vars.toNat ∧
              (ReorderFlatMem hp h vs0.values vs0.flags vs0.arena vs0.watch_vec vs0.watch_stk
                ws2 vs0.q_prev vs0.q_next vs0.q_stamp wl4 wr4 vs0.score vs0.heap vs0.pos ⋆
                F hp h ⋆ R) ma')
          (fun _ ⟨n', ⟨⟩⟩ ma' ⟨hn', ws2, hws2, hwb2, hma'⟩ => by
            rw [Blocks.get_here]; dsimp only at hn' ⊢
            have hav1 : (av + 1#64).toNat = av.toNat + 1 := by bv_arith
            rw [wp_let_add_eq, wp_jump]
            exact hJa (n', av + 1#64, ()) ma' (by dsimp only; pruned_omega)
              ⟨by dsimp only; pruned_omega, by dsimp only; pruned_omega, ws2, hws2, hwb2, hma'⟩)
          (fun Jn hJn => by
            sym =>
              fsteps_nogrp
              · ftactic =>
                  have hn1' : (n + 1).toNat = n.toNat + 1 :=
                    bv64_add1_toNat (by pruned_omega)
                  exact ⟨by rw [hn1']; pruned_omega,
                    ws1.set ((n * 4#64).toNat / 4) (av.setWidth 32),
                    by simp [hws1],
                    by rw [hn1', hn4]
                       exact wb_push hwb1 (by pruned_omega) (by pruned_omega),
                    flatHdr_of_collectMem (hHdr := h) (by framecalc)⟩
              · ftactic =>
                  exact ⟨by pruned_omega, ws1, hws1, hwb1,
                    flatHdr_of_collectMem (hHdr := h) hma_col⟩)
    · ftactic =>
        have hma := flatHdr_of_collectMem (hHdr := h) hma_col
        clear hma_col
        refine wp_join_group (ts := [])
          (fun _ ma' => ∃ ws2 : List (BitVec 32), ws2.length = vs0.wsort.length ∧
            WsortBounded ws2 n.toNat h.cur_vars.toNat ∧
            (ReorderFlatMem hp h vs0.values vs0.flags vs0.arena vs0.watch_vec vs0.watch_stk
              ws2 vs0.q_prev vs0.q_next vs0.q_stamp wl4 wr4 vs0.score vs0.heap vs0.pos ⋆
              F hp h ⋆ R) ma')
          (fun _ _ ma' ⟨ws2, hws2, hwb2, hma'⟩ => by
            rw [Blocks.get_here]
            exact reorder_focus_relink_wp hMtf hF hL_pres hok hL (by dsimp only; pruned_omega)
              hwl4 hwr4 hws2 hwb2 hma' hQ)
          (fun Jsort hJsort => ?_)
        sym =>
          fsteps_nogrp
          · ftactic =>
              refine wp_while_state1 (fun s : BitVec 64 => s) (fun s => s.toNat)
                (fun s mb => s.toNat ≤ n.toNat ∧
                  ∃ ws2 : List (BitVec 32), ws2.length = vs0.wsort.length ∧
                    WsortBounded ws2 n.toNat h.cur_vars.toNat ∧
                    (ReorderFlatMem hp h vs0.values vs0.flags vs0.arena vs0.watch_vec
                      vs0.watch_stk ws2 vs0.q_prev vs0.q_next vs0.q_stamp wl4 wr4
                      vs0.score vs0.heap vs0.pos ⋆ F hp h ⋆ R) mb)
                (fun Jb hJb => by
                  rw [wp_jump]
                  exact hJb (n >>> (1 : Nat)) ma
                    ⟨by rw [BitVec.toNat_ushiftRight]; exact Nat.div_le_self _ _,
                      ws1, hws1, hwb1, hma⟩)
                (fun Jb s mb ⟨hs_le, ws2, hws2, hwb2, hmb⟩ hJb => ?_)
              rw [Blocks.get_here]
              sym =>
                fsteps_nogrp
                · ftactic =>
                    have hs_pos : 0 < s.toNat := by assumption
                    have hfl2 : FlatLen vs0 ws2 vs0.q_prev vs0.q_next vs0.q_stamp
                        wl4 wr4 vs0.score vs0.heap vs0.pos :=
                      ⟨hws2, rfl, rfl, rfl, hwl4, hwr4, rfl, rfl, rfl⟩
                    have hs1 : (s - 1#64).toNat = s.toNat - 1 := bv64_sub1_toNat hs_pos
                    refine wp_call_of_spec _ _
                      (call_reorder_sift (F := F) (R := R) hSift hok hws2 rfl hwl4 hwb2
                        (hL_pres _ _ (hfl2.to_pres hok) hL) hmb
                        fun ws3 mb' hws3 hwb3 _ hmb' => ?_)
                    rw [wp_jump]
                    exact hJb (s - 1#64) mb' (by pruned_omega)
                      ⟨by pruned_omega, ws3, hws3.trans hws2, hwb3, hmb'⟩
                · ftactic =>
                    refine wp_while_state1 (fun e : BitVec 64 => e) (fun e => e.toNat)
                      (fun e me => e.toNat ≤ n.toNat ∧
                        ∃ ws3 : List (BitVec 32), ws3.length = vs0.wsort.length ∧
                          WsortBounded ws3 n.toNat h.cur_vars.toNat ∧
                          (ReorderFlatMem hp h vs0.values vs0.flags vs0.arena vs0.watch_vec
                            vs0.watch_stk ws3 vs0.q_prev vs0.q_next vs0.q_stamp wl4 wr4
                            vs0.score vs0.heap vs0.pos ⋆ F hp h ⋆ R) me)
                      (fun Je hJe => by
                        rw [wp_jump]; exact hJe n mb ⟨Nat.le_refl _, ws2, hws2, hwb2, hmb⟩)
                      (fun Je e me ⟨he_le, ws3, hws3, hwb3, hme⟩ hJe => ?_)
                    rw [Blocks.get_here]
                    have hme_s := siftMem_of_flatHdr (hHdr := h) hme
                    clear hme
                    dsimp only [SiftMem] at hme_s
                    sym =>
                      fsteps_nogrp
                      · ftactic =>
                          have he_gt1 : 1 < e.toNat := by assumption
                          have he1 := bv64_sub1_toNat (x := e) (by pruned_omega)
                          have he4 := bv64_mul4_div4 (x := e - 1#64) (by rw [he1]; pruned_omega)
                          have hws3_ge : h.cur_vars.toNat ≤ ws3.length := by
                            rw [hws3]; exact hws_len
                          have h0_lt : (ws3[0]'(by pruned_omega)).toNat < h.cur_vars.toNat :=
                            wb_get hwb3 (by pruned_omega) (by pruned_omega)
                          have he_lt :
                              (ws3[e.toNat - 1]'(by pruned_omega)).toNat < h.cur_vars.toNat :=
                            wb_get hwb3 (by pruned_omega) (by pruned_omega)
                          rename_i m1 pk1 hpk1 hpk1_l hm1 m2 pk2 hpk2 hpk2_l hm2
                          have hwb4 : WsortBounded pk2 n.toNat h.cur_vars.toNat := by
                            rw [hpk2, hpk1]; exact wb_swap hwb3 he_lt h0_lt
                          have hfl4 : FlatLen vs0 pk2 vs0.q_prev vs0.q_next vs0.q_stamp
                              wl4 wr4 vs0.score vs0.heap vs0.pos :=
                            ⟨hpk2_l.trans (hpk1_l.trans hws3), rfl, rfl, rfl, hwl4, hwr4,
                             rfl, rfl, rfl⟩
                          have hm2_fl := flatHdr_of_siftMem (hHdr := h) (m := m2)
                            (by dsimp only [SiftMem]; framecalc using hm2)
                          refine wp_call_of_spec _ _
                            (call_reorder_sift (lim := e - 1#64) (F := F) (R := R) hSift hok
                              (hpk2_l.trans (hpk1_l.trans hws3)) rfl hwl4
                              (wb_shrink hwb4 (by rw [he1]; pruned_omega))
                              (hL_pres _ _ (hfl4.to_pres hok) hL) hm2_fl
                              fun ws4 me' hws4 hwb4' hpres4 hme' => ?_)
                          rw [wp_jump]
                          exact hJe (e - 1#64) me' (by pruned_omega)
                            ⟨by pruned_omega, ws4,
                              hws4.trans (hpk2_l.trans (hpk1_l.trans hws3)),
                              wb_lift hwb4 hwb4' hpres4, hme'⟩
                      · ftactic => exact ⟨ws3, hws3, hwb3, flatHdr_of_siftMem (hHdr := h) hme_s⟩
          · ftactic => exact ⟨ws1, hws1, hwb1, hma⟩

/-! ## 4. Loop 2 Arena Clause-Weight Scan (`reorder_arena_wp`) -/

private def ArenaScanMem (valsPtr arenaPtr tmkPtr trcPtr : BitVec 64)
    (vals : List (BitVec 8)) (arena : List (BitVec 32))
    (wl wr : List (BitVec 64)) (Ra : Mem 64 → Prop) : Mem 64 → Prop :=
  array (t := i8) valsPtr vals ⋆ array (t := i32) arenaPtr arena ⋆
    array64 tmkPtr wl ⋆ array64 trcPtr wr ⋆ Ra

private def ArenaRestMem (hp : BitVec 64) (h : FullHdr) (vs0 : ArrVals)
    (F : ReorderExtraFrame) (R : Mem 64 → Prop) : Mem 64 → Prop :=
  Eq (h.At hp) ⋆ array (t := i32) h.flags vs0.flags ⋆
    array (t := i32) h.watch_vec vs0.watch_vec ⋆ array (t := i32) h.watch_stk vs0.watch_stk ⋆
    array (t := i32) h.wsort vs0.wsort ⋆ array (t := i32) h.q_prev vs0.q_prev ⋆
    array (t := i32) h.q_next vs0.q_next ⋆ array (t := i32) h.q_stamp vs0.q_stamp ⋆
    array64 h.score vs0.score ⋆ array (t := i32) h.heap vs0.heap ⋆
    array (t := i32) h.pos vs0.pos ⋆ F hp h ⋆ R

private theorem arenaScanMem_of_flat {hp : BitVec 64} {h : FullHdr} {vs0 : ArrVals}
    {wl wr : List (BitVec 64)} {F : ReorderExtraFrame} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (ReorderFlatMem hp h vs0.values vs0.flags vs0.arena vs0.watch_vec vs0.watch_stk
      vs0.wsort vs0.q_prev vs0.q_next vs0.q_stamp wl wr vs0.score vs0.heap vs0.pos ⋆
      F hp h ⋆ R) m) :
    ArenaScanMem h.values h.arena h.tarjan_mark h.tarjan_reach vs0.values vs0.arena wl wr
      (ArenaRestMem hp h vs0 F R) m := by
  dsimp only [ArenaScanMem, ArenaRestMem, ReorderFlatMem, FullHdr.At] at hm ⊢
  framecalc using hm

private theorem flat_of_arenaScanMem {hp : BitVec 64} {h : FullHdr} {vs0 : ArrVals}
    {wl wr : List (BitVec 64)} {F : ReorderExtraFrame} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : ArenaScanMem h.values h.arena h.tarjan_mark h.tarjan_reach vs0.values vs0.arena wl wr
      (ArenaRestMem hp h vs0 F R) m) :
    (ReorderFlatMem hp h vs0.values vs0.flags vs0.arena vs0.watch_vec vs0.watch_stk
      vs0.wsort vs0.q_prev vs0.q_next vs0.q_stamp wl wr vs0.score vs0.heap vs0.pos ⋆
      F hp h ⋆ R) m := by
  dsimp only [ArenaScanMem, ArenaRestMem, ReorderFlatMem, FullHdr.At] at hm ⊢
  framecalc using hm

private def ArenaWInv (valsPtr arenaPtr tmkPtr trcPtr : BitVec 64)
    (vals : List (BitVec 8)) (arena : List (BitVec 32))
    (tmkLen trcLen : Nat) (Ra : Mem 64 → Prop) (mw : Mem 64) : Prop :=
  ∃ wl wr : List (BitVec 64),
    wl.length = tmkLen / 2 ∧ wr.length = trcLen / 2 ∧
    ArenaScanMem valsPtr arenaPtr tmkPtr trcPtr vals arena wl wr Ra mw

private theorem arena_clen_le {p alen csz : Nat} (hp3 : p + 3 ≤ alen) (_hal : alen < 2 ^ 32)
    (hcsz : csz < 2 ^ 32)
    (hc : csz % 2 ^ 64 ≤ (2 ^ 64 - (p + 3) % 2 ^ 64 + alen) % 2 ^ 64) :
    csz ≤ alen - (p + 3) := by
  omega

private theorem arena_ci_lt {ci clen : Nat} (hcl : clen < 2 ^ 32) (hc : ci < clen % 2 ^ 64) :
    ci < clen := by
  omega

/-- Independent WP proof of Loop 2 (`while (p < alen)`) in `kissat_reorder_impl`. -/
public theorem reorder_arena_wp {Γ : Env} {Q : Post [i64]} {X : XPost} {F : ReorderExtraFrame}
    {hp : BitVec 64} {h : FullHdr} {vs0 : ArrVals} {R : Mem 64 → Prop}
    {J_after2 : Cont [i64]} {m1 : Mem 64}
    (hAdd : Γ.Has "f64u_add" f64uAddSpec)
    (hArenaNext : Γ.Has "kissat_arena_next" arenaNextSpec)
    (hok : ReorderOk h vs0)
    (hm1 : ReorderWInv hp h vs0 F R m1)
    (hAfter2 : ∀ (p : BitVec 64) (m2 : Mem 64),
      ReorderWInv hp h vs0 F R m2 → J_after2 (p, ()) m2) :
    wp Γ Q X (reorderArenaExpr hp h J_after2) m1 := by
  have hcv_lt := hok.cur_vars_lt
  have halen_lt := hok.arena_len_lt
  have hvals_len := hok.vals_len
  have harena_len : h.arena_len.toNat ≤ vs0.arena.length := by
    have := hok.arena_ok.len_le; have := hok.arena_ok.cap; pruned_omega
  have htmk_len := hok.tmk_len
  have htrc_len := hok.trc_len
  have hnlits : (h.cur_vars <<< (1 : Nat)).toNat = 2 * h.cur_vars.toNat :=
    bv64_shl1_lt63_toNat (by pruned_omega)
  let Ra := ArenaRestMem hp h vs0 F R
  let AWInv := ArenaWInv h.values h.arena h.tarjan_mark h.tarjan_reach vs0.values vs0.arena
    vs0.tarjan_mark.length vs0.tarjan_reach.length Ra
  dsimp only [reorderArenaExpr, reorderArenaSub]
  refine wp_while_state1 (fun p : BitVec 64 => p) (fun p => h.arena_len.toNat - p.toNat)
    (fun _ m2 => ReorderWInv hp h vs0 F R m2)
    (fun Jp hJp => by rw [wp_jump]; exact hJp 0#64 m1 hm1)
    (fun Jp p m2 ⟨wl2, wr2, hwl2, hwr2, hm2⟩ hJp => ?_)
  rw [Blocks.get_here]
  have hm2_a := arenaScanMem_of_flat hm2
  clear hm2
  dsimp only [ArenaScanMem] at hm2_a
  sym =>
    fsteps_nogrp
    · ftactic => exact ⟨wl2, wr2, hwl2, hwr2, flat_of_arenaScanMem hm2_a⟩
    · ftactic =>
        have hp_lt : p.toNat < h.arena_len.toNat := by assumption
        have hp3_le : p.toNat + 3 ≤ h.arena_len.toNat := by pruned_omega
        have hwl2_ge : h.cur_vars.toNat ≤ wl2.length := by rw [hwl2]; pruned_omega
        have hwr2_ge : h.cur_vars.toNat ≤ wr2.length := by rw [hwr2]; pruned_omega
        sym =>
          fsteps_nogrp
          ftactic =>
            refine wp_join_group (ts := [])
              (fun _ m3 => AWInv m3)
              (fun _ _ m3 ⟨wl3, wr3, hwl3, hwr3, hm3_a⟩ => by
                rw [Blocks.get_here]
                have hm3 := flat_of_arenaScanMem hm3_a
                sym =>
                  fsteps_nogrp
                  ftactic =>
                    refine wp_call_of_spec _ _
                      (call_arena_next (F := F) (R := R) hArenaNext hok hm3
                        fun np => ?_)
                    sym =>
                      fsteps_nogrp
                      · ftactic => exact ⟨wl3, wr3, hwl3, hwr3, hm3⟩
                      · ftactic =>
                          have := bv32_zext64_toNat np
                          pruned_omega
                      · ftactic => exact ⟨wl3, wr3, hwl3, hwr3, hm3⟩)
              (fun Jcl hJcl => ?_)
            sym =>
              fsteps_nogrp
              · ftactic =>
                  have hcl_le : (vs0.arena[p.toNat + 2]'(by pruned_omega)).toNat ≤
                      h.arena_len.toNat - (p.toNat + 3) :=
                    arena_clen_le hp3_le halen_lt
                      (vs0.arena[p.toNat + 2]'(by pruned_omega)).isLt (by assumption)
                  let clen := (vs0.arena[p.toNat + 2]'(by pruned_omega)).toNat
                  have hcl_lt : clen < 2 ^ 32 := (vs0.arena[p.toNat + 2]'(by pruned_omega)).isLt
                  refine wp_while_break_state
                    (fun st : Bool × BitVec 64 × BitVec 64 => (st.1, st.2.1, st.2.2, ()))
                    (fun _ ms => m2 = ms)
                    (fun st : BitVec 64 × BitVec 64 => (st.1, st.2, ()))
                    (fun st => clen - st.2.toNat)
                    (fun st ms => st.2.toNat ≤ clen ∧ m2 = ms)
                    ?_ ?_ ?_
                  · rintro B ⟨sat, sz, ci⟩ ms rfl
                    rw [Blocks.get_here]
                    refine wp_join_group (ts := [i64, i64])
                      (fun _ mw => AWInv mw)
                      (fun _ _ mw hmw => by
                        rw [Blocks.get_here]; exact hJcl () mw hmw)
                      (fun Jif hJif => ?_)
                    sym =>
                      fsteps_nogrp
                      · ftactic => exact ⟨wl2, wr2, hwl2, hwr2, hm2_a⟩
                      · ftactic =>
                          refine wp_join_group (ts := [i64])
                            (fun _ ms' => m2 = ms')
                            (fun _ ⟨sz', ⟨⟩⟩ ms' hmeq => by
                              subst hmeq
                              rw [Blocks.get_here]
                              sym =>
                                fsteps_nogrp
                                ftactic =>
                                  refine wp_while_state1 (fun ci : BitVec 64 => ci)
                                    (fun ci => clen - ci.toNat)
                                    (fun ci mw => ci.toNat ≤ clen ∧ AWInv mw)
                                    (fun Jw hJw => by
                                      rw [wp_jump]
                                      exact hJw 0#64 m2
                                        ⟨Nat.zero_le _, wl2, wr2, hwl2, hwr2, hm2_a⟩)
                                    (fun Jw ci mw ⟨hci_le, wlW, wrW, hwlW, hwrW, hmW⟩
                                      hJw => ?_)
                                  rw [Blocks.get_here]
                                  have hwlW_ge : h.cur_vars.toNat ≤ wlW.length := by
                                    rw [hwlW]; pruned_omega
                                  have hwrW_ge : h.cur_vars.toNat ≤ wrW.length := by
                                    rw [hwrW]; pruned_omega
                                  dsimp only [ArenaScanMem] at hmW
                                  sym =>
                                    fsteps_nogrp
                                    · ftactic =>
                                        have hci_lt : ci.toNat < clen :=
                                          arena_ci_lt hcl_lt (by assumption)
                                        have hci_lt32 : ci.toNat < 2 ^ 32 := by pruned_omega
                                        refine wp_join_group (ts := [])
                                          (fun _ mw' => AWInv mw')
                                          (fun _ _ mw' hmw' => by
                                            rw [Blocks.get_here, wp_let_add_eq, wp_jump]
                                            have hci1 : (ci + 1#64).toNat = ci.toNat + 1 := by
                                              bv_arith
                                            exact hJw (ci + 1#64) mw'
                                              (by pruned_omega)
                                              ⟨by pruned_omega, hmw'⟩)
                                          (fun Jl hJl => by
                                            sym =>
                                              fsteps_nogrp
                                              · ftactic =>
                                                  refine wp_join_group (ts := [])
                                                    (fun _ mw' => AWInv mw')
                                                    (fun _ _ mw' hmw' => by
                                                      rw [Blocks.get_here]; exact hJl () mw' hmw')
                                                    (fun Jlr hJlr => by
                                                      sym =>
                                                        fsteps_nogrp
                                                        · ftactic =>
                                                            refine wp_call_of_spec _ _
                                                              (hAdd _ mw _ X fun nw => ?_)
                                                            sym =>
                                                              fsteps_nogrp
                                                              ftactic =>
                                                                rename_i m_wl pk_wl _ hpk_wl hm_wl
                                                                exact ⟨pk_wl, wrW,
                                                                  hpk_wl.trans hwlW, hwrW,
                                                                  by dsimp only [ArenaScanMem]
                                                                     framecalc using hm_wl⟩
                                                        · ftactic =>
                                                            refine wp_call_of_spec _ _
                                                              (hAdd _ mw _ X fun nw => ?_)
                                                            sym =>
                                                              fsteps_nogrp
                                                              ftactic =>
                                                                rename_i m_wr pk_wr _ hpk_wr hm_wr
                                                                exact ⟨wlW, pk_wr, hwlW,
                                                                  hpk_wr.trans hwrW,
                                                                  by dsimp only [ArenaScanMem]
                                                                     framecalc using hm_wr⟩)
                                              · ftactic =>
                                                  exact ⟨wlW, wrW, hwlW, hwrW, hmW⟩)
                                    · ftactic => exact ⟨wlW, wrW, hwlW, hwrW, hmW⟩)
                            (fun Jsz hJsz => by
                              sym =>
                                fsteps_nogrp
                                all_goals ftactic => rfl)
                      · ftactic => exact ⟨wl2, wr2, hwl2, hwr2, hm2_a⟩
                  · rintro B L ⟨sz, ci⟩ ms hB hL ⟨hci_le, rfl⟩
                    rw [Blocks.get_here]; dsimp only at hci_le
                    sym =>
                      fsteps_nogrp
                      · ftactic =>
                          have hci_lt : ci.toNat < clen :=
                            arena_ci_lt hcl_lt (by assumption)
                          have hci_lt32 : ci.toNat < 2 ^ 32 := by pruned_omega
                          refine wp_join_group (ts := [Ty.bool, i64])
                            (fun _ ms' => m2 = ms')
                            (fun _ ⟨_, sz', ⟨⟩⟩ ms' hmeq => by
                              subst hmeq
                              rw [Blocks.get_here, wp_let_add_eq, wp_jump]
                              have hci1 : (ci + 1#64).toNat = ci.toNat + 1 := by bv_arith
                              exact hL ⟨sz', ci + 1#64⟩ m2 (by dsimp only; pruned_omega)
                                ⟨by dsimp only; pruned_omega, rfl⟩)
                            (fun Jv hJv => by
                              sym =>
                                fsteps_nogrp
                                · ftactic => exact hB ⟨true, sz, ci⟩ m2 rfl
                                · ftactic =>
                                    refine wp_join_group (ts := [i64])
                                      (fun _ ms' => m2 = ms')
                                      (fun _ ⟨sz', ⟨⟩⟩ ms' hmeq => by
                                        subst hmeq
                                        rw [Blocks.get_here]
                                        exact hJv (false, sz', ()) m2 rfl)
                                      (fun Jinc hJinc => by
                                        sym =>
                                          fsteps_nogrp
                                          all_goals ftactic => rfl)
                                · ftactic => rfl)
                      · ftactic => exact hB ⟨false, sz, ci⟩ m2 rfl
                  · intro B L _ hL
                    exact hL ⟨0#64, 0#64⟩ m2 ⟨Nat.zero_le _, rfl⟩
              · ftactic => exact ⟨wl2, wr2, hwl2, hwr2, hm2_a⟩
              · ftactic => exact ⟨wl2, wr2, hwl2, hwr2, hm2_a⟩
    · ftactic => exact ⟨wl2, wr2, hwl2, hwr2, flat_of_arenaScanMem hm2_a⟩

end LeanQbe.T.Examples.Kissat.Proofs.Reorder
