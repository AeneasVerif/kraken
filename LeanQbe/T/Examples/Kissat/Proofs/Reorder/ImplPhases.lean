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
import LeanQbe.T.Logic.C0StepRules
import LeanQbe.T.Logic.ControlComb
import LeanQbe.T.Examples.Kissat.Proofs.Common.BitVec
import LeanQbe.T.Examples.Kissat.Proofs.Lib.BvIndex

/-!
# Modular Phase Proofs for `kissat_reorder_impl` (`Proofs.Reorder.ImplPhases`)

Projects the three delegated phase sub-expressions out of `Src.Reorder.kissat_reorder_impl_body`
and certifies three independent phase theorems with `framecalc.check = true`,
`framecalc.canonAddr = true`, and `framecalc.normIdx = true`:
1. `reorder_arena_wp` (Loop 2: arena clause scan, sat/count pass, weight add, `arena_next`).
2. `reorder_stable_wp` (stable branch: `rescale_scores`, collect, inline heapsort, `bubble_up`).
3. `reorder_focus_wp` (focused branch: collect, `reorder_sift` heapsort, queue reset/relink).
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.canonAddr true
set_option framecalc.normIdx true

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

/-! ## 1b. `O(1)` Direct `wp` Array/Header Combinators -/

private theorem wp_ld_hdr64 {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    {h : FullHdr} {p : BitVec 64} {R : Mem 64 → Prop} {off : Nat} {val : BitVec 64}
    {k : Val i64 → Expr Val Cont [i64]}
    (hoff : off + 8 ≤ 1152) (hslice : (h.toBytes.drop off).take 8 = Int.toBytes 8 val.toInt)
    (hm : (Eq (h.At p) ⋆ R) m) (hk : wp Γ Q X (k val) m) :
    wp Γ Q X (.load i64 (.var (p + BitVec.ofNat 64 off)) k) m := by
  have hblen := FullHdr.toBytes_length h
  have hsp := bytes_slice p h.toBytes off 8 (by omega) (by omega); rw [hslice] at hsp
  have hm1 : (bytes p h.toBytes ⋆ R) m := hm
  rw [hsp, sep_assoc] at hm1
  exact wp_load_of (loadVal_cell64 hm1) hk

private theorem wp_ld8 {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    {a i : BitVec 64} {xs : List (BitVec 8)} {R : Mem 64 → Prop} {idx : Nat}
    {k : Val i8 → Expr Val Cont [i64]}
    (hm : (array (t := i8) a xs ⋆ R) m) (hidx : i.toNat = idx) (hi : idx < xs.length)
    (hk : wp Γ Q X (k (xs[idx]'hi)) m) :
    wp Γ Q X (.load i8 (.var (a + i)) k) m := by
  have hi' : i.toNat < xs.length := hidx ▸ hi
  have hld := c0_load_array8 hm hi'
  have hget : xs[i.toNat]'hi' = xs[idx]'hi := by congr 1
  rw [hget] at hld; exact wp_load_of hld hk

private theorem wp_ld32 {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    {a i : BitVec 64} {xs : List (BitVec 32)} {R : Mem 64 → Prop} {idx : Nat}
    {k : Val i32 → Expr Val Cont [i64]}
    (hm : (array (t := i32) a xs ⋆ R) m) (hidx : i.toNat = idx) (hi : idx < xs.length)
    (hk : wp Γ Q X (k (xs[idx]'hi)) m) :
    wp Γ Q X (.load i32 (.var (a + i * 4#64)) k) m := by
  have hi' : i.toNat < xs.length := hidx ▸ hi
  have hld := c0_load_array (t := i32) hm hi' rfl (by decide)
  have hget : xs[i.toNat]'hi' = xs[idx]'hi := by congr 1
  rw [hget] at hld; exact wp_load_of hld hk

private theorem wp_ld64 {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    {a i : BitVec 64} {xs : List (BitVec 64)} {R : Mem 64 → Prop} {idx : Nat}
    {k : Val i64 → Expr Val Cont [i64]}
    (hm : (array64 a xs ⋆ R) m) (hidx : i.toNat = idx) (hi : idx < xs.length)
    (hk : wp Γ Q X (k (xs[idx]'hi)) m) :
    wp Γ Q X (.load i64 (.var (a + i * 8#64)) k) m := by
  have hi' : i.toNat < xs.length := hidx ▸ hi
  have hld := c0_load_array64 hm hi'
  have hget : xs[i.toNat]'hi' = xs[idx]'hi := by congr 1
  rw [hget] at hld; exact wp_load_of hld hk

private theorem wp_st32 {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    {a i : BitVec 64} {v : Arg Val i32} {xs : List (BitVec 32)} {R : Mem 64 → Prop} {idx : Nat}
    {k : Expr Val Cont [i64]}
    (hm : (array (t := i32) a xs ⋆ R) m) (hidx : i.toNat = idx) (hi : idx < xs.length)
    (hk : ∀ m', (array (t := i32) a (xs.set idx v.val) ⋆ R) m' → wp Γ Q X k m') :
    wp Γ Q X (.store (t := i32) v (.var (a + i * 4#64)) k) m := by
  have hi' : i.toNat < xs.length := hidx ▸ hi
  have ⟨hok, hm'⟩ := c0_store_array (t := i32) v.val hm hi' rfl (by decide)
  rw [hidx] at hm'; exact ⟨hok, hk _ hm'⟩

private theorem wp_st64 {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    {a i : BitVec 64} {v : Arg Val i64} {xs : List (BitVec 64)} {R : Mem 64 → Prop} {idx : Nat}
    {k : Expr Val Cont [i64]}
    (hm : (array64 a xs ⋆ R) m) (hidx : i.toNat = idx) (hi : idx < xs.length)
    (hk : ∀ m', (array64 a (xs.set idx v.val) ⋆ R) m' → wp Γ Q X k m') :
    wp Γ Q X (.store (t := i64) v (.var (a + i * 8#64)) k) m := by
  have hi' : i.toNat < xs.length := hidx ▸ hi
  have ⟨hok, hm'⟩ := c0_store_array64 v.val hm hi'
  rw [hidx] at hm'; exact ⟨hok, hk _ hm'⟩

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
  fperm [SiftMem, SiftRestMem, ReorderFlatMemHdr] hm

private theorem flatHdr_of_siftMem {hp : BitVec 64} {hHdr h : FullHdr} {vs0 : ArrVals}
    {ws qp qn qs : List (BitVec 32)} {wl wr sc : List (BitVec 64)} {hpA psA : List (BitVec 32)}
    {F : ReorderExtraFrame} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : SiftMem h.wsort h.tarjan_mark h.score ws wl sc
      (SiftRestMem hp hHdr h vs0 qp qn qs wr hpA psA F R) m) :
    (ReorderFlatMemHdr hp hHdr h vs0.values vs0.flags vs0.arena vs0.watch_vec vs0.watch_stk
      ws qp qn qs wl wr sc hpA psA ⋆ F hp hHdr ⋆ R) m := by
  fperm [SiftMem, SiftRestMem, ReorderFlatMemHdr] hm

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
    (hcv_lt : cvNat < 2 ^ 29) (hws_ge : cvNat ≤ wsLen)
    (hwl_ge : cvNat ≤ wl.length) (hsc_ge : cvNat ≤ sc.length)
    (hbound_le : bound.toNat ≤ nNat) (hn_le : nNat ≤ cvNat)
    (hroot : root.toNat < bound.toNat) (hws1 : ws1.length = wsLen)
    (hwb1 : WsortBounded ws1 nNat cvNat) (hm1 : SiftMem wsortPtr tmkPtr scPtr ws1 wl sc Rs m1)
    (hB : ∀ st m', SiftInvB wsortPtr tmkPtr scPtr wsLen nNat cvNat wl sc Rs st m' →
      B (st.1, ()) m')
    (hL : ∀ st m', bound.toNat - st.1.toNat < bound.toNat - root.toNat →
      (st.1.toNat < bound.toNat ∧
        SiftInvB wsortPtr tmkPtr scPtr wsLen nNat cvNat wl sc Rs st m') →
      L (st.1, ()) m') :
    wp Γ Q X (reorderStableSiftBodySub wsortPtr tmkPtr scPtr bound (B, ()) (L, ()) root)
      m1 := by
  have hbound_cv : bound.toNat ≤ cvNat := Nat.le_trans hbound_le hn_le
  have hroot_cv : root.toNat < cvNat := Nat.lt_of_lt_of_le hroot hbound_cv
  have hsh_root : (root <<< BitVec.signExtend 64 1#32).toNat = 2 * root.toNat :=
    bv64_shl1_bv_toNat (by omega)
  have hch_eq : ((root <<< BitVec.signExtend 64 1#32) + 1#64).toNat = 2 * root.toNat + 1 := by
    rw [bv64_add1_toNat (by rw [hsh_root]; omega), hsh_root]
  have hrch_eq : ((root <<< BitVec.signExtend 64 1#32) + 1#64 + 1#64).toNat =
      2 * root.toNat + 2 := by
    rw [bv64_add1_toNat (by rw [hch_eq]; omega), hch_eq]
  have hroot_ws : root.toNat < ws1.length := by omega
  have hbv_lt : (ws1[root.toNat]'hroot_ws).toNat < cvNat := wb_get hwb1 (by omega) hroot_ws
  let ch := (root <<< BitVec.signExtend 64 1#32) + 1#64
  dsimp only [reorderStableSiftBodySub]
  c0_hfast_nogrp_nobound
  · exact hB ⟨root, ws1⟩ m1 ⟨hws1, hwb1, hm1⟩
  · have hch_lt : 2 * root.toNat + 1 < bound.toNat := by
      have h1 : ¬ bound.toNat ≤ ch.toNat := by assumption
      dsimp only [ch] at h1; rw [hch_eq] at h1; omega
    have hch_ws : 2 * root.toNat + 1 < ws1.length := by omega
    have hcv1_lt : (ws1[2 * root.toNat + 1]'hch_ws).toNat < cvNat :=
      wb_get hwb1 (by omega) hch_ws
    refine wp_ld32 (by fperm [SiftMem] hm1) rfl hroot_ws ?_; c0_hfast_nogrp_nobound
    refine wp_ld64 (by fperm [SiftMem] hm1) (bv32_zext64_toNat _) (by omega) ?_
    c0_hfast_nogrp_nobound
    refine wp_ld64 (by fperm [SiftMem] hm1) (bv32_zext64_toNat _) (by omega) ?_
    c0_hfast_nogrp_nobound
    refine wp_ld32 (by fperm [SiftMem] hm1) hch_eq hch_ws ?_; c0_hfast_nogrp_nobound
    refine wp_ld64 (by fperm [SiftMem] hm1) (bv32_zext64_toNat _) (by omega) ?_
    c0_hfast_nogrp_nobound
    refine wp_ld64 (by fperm [SiftMem] hm1) (bv32_zext64_toNat _) (by omega) ?_
    c0_hfast_nogrp_nobound
    refine wp_join_group (ts := [i64, i32, i64, i64])
      (fun xs m' => m1 = m' ∧ (xs.1 = root ∨ xs.1 = ch) ∧
        xs.1.toNat < bound.toNat ∧ xs.2.1.toNat < cvNat) ?_ ?_
    · rintro _ ⟨best1, bv1, bw1, bs1, ⟨⟩⟩ m' ⟨rfl, hx_eq, hx_lt, hxv_lt⟩
      rw [Blocks.get_here]; dsimp only at hx_eq hx_lt hxv_lt; c0_hfast_nogrp_nobound
      refine wp_join_group (ts := [i64, i32])
        (fun ys m'' => m1 = m'' ∧ (ys.1 = root ∨ ys.1 = ch ∨ ys.1 = ch + 1#64) ∧
          ys.1.toNat < bound.toNat ∧ ys.2.1.toNat < cvNat) ?_ ?_
      · rintro _ ⟨best2, bv2, ⟨⟩⟩ m'' ⟨rfl, hy_eq, hy_lt, hyv_lt⟩
        rw [Blocks.get_here]; dsimp only at hy_eq hy_lt hyv_lt; c0_hfast_nogrp_nobound
        · exact hB ⟨root, ws1⟩ m1 ⟨hws1, hwb1, hm1⟩
        · have hne : best2 ≠ root := hc
          have hgt : root.toNat < best2.toNat := by
            rcases hy_eq with h0 | h0 | h0
            · exact absurd h0 hne
            · subst h0; dsimp only [ch]; rw [hch_eq]; omega
            · subst h0; dsimp only [ch]; rw [hrch_eq]; omega
          have hbest2_ws : best2.toNat < ws1.length := by omega
          refine wp_ld32 (by fperm [SiftMem] hm1) rfl hroot_ws ?_; c0_hfast_nogrp_nobound
          refine wp_st32 (by fperm [SiftMem] hm1) rfl hroot_ws fun m2 hm2 => ?_
          c0_hfast_nogrp_nobound
          refine wp_st32 hm2 rfl (by simp [hbest2_ws]) fun m3 hm3 => ?_
          c0_hfast_nogrp_nobound
          exact hL ⟨best2, (ws1.set root.toNat bv2).set best2.toNat (ws1[root.toNat]'hroot_ws)⟩
            m3 (by dsimp only; omega)
            ⟨hy_lt, by simp [hws1], wb_swap hwb1 hyv_lt hbv_lt, by fperm [SiftMem] hm3⟩
      · intro _ hJ2; c0_hfast_nogrp_nobound
        · have hrch_lt : 2 * root.toNat + 2 < bound.toNat := by
            have h1 : ((root <<< BitVec.signExtend 64 1#32) + 1#64 + 1#64).toNat <
                bound.toNat := by
              have h1' : (ch + 1#64).toNat < bound.toNat := by
                have h2 : ((root <<< (1 : Nat)).toNat + (1 : BitVec 64).toNat +
                    (1 : BitVec 64).toNat) % 2 ^ 64 < bound.toNat := by assumption
                have h1b : (1 : BitVec 64).toNat = 1 := rfl
                have hsh : (root <<< (1 : Nat)).toNat = 2 * root.toNat :=
                  bv64_shl1_lt63_toNat (by omega)
                rw [hsh, h1b, Nat.mod_eq_of_lt (by omega)] at h2
                dsimp only [ch]; rw [hrch_eq]; exact h2
              exact h1'
            rw [hrch_eq] at h1; exact h1
          have hrch_ws : 2 * root.toNat + 2 < ws1.length := by omega
          have hrv_lt : (ws1[2 * root.toNat + 2]'hrch_ws).toNat < cvNat :=
            wb_get hwb1 (by omega) hrch_ws
          refine wp_ld32 (by fperm [SiftMem] hm1) hrch_eq hrch_ws ?_; c0_hfast_nogrp_nobound
          refine wp_ld64 (by fperm [SiftMem] hm1) (bv32_zext64_toNat _) (by omega) ?_
          c0_hfast_nogrp_nobound
          refine wp_ld64 (by fperm [SiftMem] hm1) (bv32_zext64_toNat _) (by omega) ?_
          c0_hfast_nogrp_nobound
          refine wp_join_group (ts := [i64, i32])
            (fun zs m'' => m1 = m'' ∧ (zs.1 = root ∨ zs.1 = ch ∨ zs.1 = ch + 1#64) ∧
              zs.1.toNat < bound.toNat ∧ zs.2.1.toNat < cvNat)
            (fun _ zs m'' ⟨rfl, hz⟩ => by
              rw [Blocks.get_here]; c0_hfast_nogrp_nobound; exact hJ2 zs m1 ⟨rfl, hz⟩)
            (fun _ hJ3 => by
              c0_hfast_nogrp_nobound
              all_goals
                refine hJ3 _ m1 ⟨rfl, ?_, ?_, ?_⟩
                · first | exact Or.inr (Or.inr rfl) | exact hx_eq.imp_right Or.inl
                · first
                  | (dsimp only; rw [show (root <<< (1 : Nat) + 1 + 1) = (ch + 1#64) from rfl,
                      show (ch + 1#64).toNat = 2 * root.toNat + 2 from hrch_eq]; exact hrch_lt)
                  | exact hx_lt
                · first | exact hrv_lt | exact hxv_lt)
        · exact hJ2 _ m1 ⟨rfl, hx_eq.imp_right Or.inl, hx_lt, hxv_lt⟩
    · intro _ hJ1
      c0_hfast_nogrp_nobound
      all_goals
        refine hJ1 _ m1 ⟨rfl, ?_, ?_, ?_⟩
        · first | exact Or.inl rfl | exact Or.inr rfl
        · first
          | exact hroot
          | (dsimp only; rw [show (root <<< (1 : Nat) + 1) = ch from rfl,
              show ch.toNat = 2 * root.toNat + 1 from hch_eq]; exact hch_lt)
        · first | exact hbv_lt | exact hcv1_lt
  · exact hB ⟨root, ws1⟩ m1 ⟨hws1, hwb1, hm1⟩

/-- Independent WP proof of the inline sift inside `extract_max` (after `ws[0]`/`ws[e1]` swap). -/
private theorem reorder_stable_extract_sift_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    {F : ReorderExtraFrame} {hp scinc' n_s e e1 : BitVec 64} {h : FullHdr} {vs0 : ArrVals}
    {R : Mem 64 → Prop} {wl4 wr4 sc1 : List (BitVec 64)} {ws4 : List (BitVec 32)}
    {Je : Cont [i64]} {m4 : Mem 64}
    (hok : ReorderOk h vs0) (hn_le : n_s.toNat ≤ h.cur_vars.toNat)
    (he_le : e.toNat ≤ n_s.toNat) (he_gt1 : 1 < e.toNat) (he1_eq : e1 = e - 1#64)
    (hwl4 : wl4.length = vs0.tarjan_mark.length / 2) (hsc1 : sc1.length = vs0.score.length)
    (hws4 : ws4.length = vs0.wsort.length) (hwb4 : WsortBounded ws4 n_s.toNat h.cur_vars.toNat)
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
  have hcv_lt := hok.cur_vars_lt; have hws_len := hok.wsort_len
  have htmk_len := hok.tmk_len; have hsc_len := hok.score_len
  have he1_toNat : e1.toNat = e.toNat - 1 := by subst he1_eq; exact bv64_sub1_toNat (by omega)
  have hwl_ge : h.cur_vars.toNat ≤ wl4.length := by rw [hwl4]; omega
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
    exact hJe e1 m1 (by omega) ⟨by omega, ws1, hws1, hwb1, flatHdr_of_siftMem hm1⟩
  · rintro B L ⟨root, ws1⟩ m1 hB hL ⟨hroot, hws1, hwb1, hm1⟩
    rw [Blocks.get_here]
    exact reorder_stable_sift_body_wp hcv_lt hws_len hwl_ge hsc_ge
      (by omega) hn_le hroot hws1 hwb1 hm1 hB hL
  · intro B L _ hL
    exact hL ⟨0#64, ws4⟩ m4 ⟨by dsimp only; change 0 < _; omega, hws4, hwb4, siftMem_of_flatHdr hm4⟩

/-- Independent WP proof of the `extract_max` loop inside `stable != 0`. -/
private theorem reorder_stable_extract_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    {F : ReorderExtraFrame} {hp scinc' n_s : BitVec 64} {h : FullHdr} {vs0 : ArrVals}
    {R : Mem 64 → Prop} {wl4 wr4 sc1 : List (BitVec 64)} {ws2 : List (BitVec 32)}
    {Jsort : Cont []} {mb : Mem 64}
    (hok : ReorderOk h vs0) (hn_le : n_s.toNat ≤ h.cur_vars.toNat)
    (hwl4 : wl4.length = vs0.tarjan_mark.length / 2) (hsc1 : sc1.length = vs0.score.length)
    (hws2 : ws2.length = vs0.wsort.length) (hwb2 : WsortBounded ws2 n_s.toNat h.cur_vars.toNat)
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
  have hcv_lt := hok.cur_vars_lt; have hws_len := hok.wsort_len
  dsimp only [reorderStableExtractExpr, reorderStableExtractSub]
  refine wp_while_state1 (fun e : BitVec 64 => e) (fun e => e.toNat)
    (fun e me => e.toNat ≤ n_s.toNat ∧
      ∃ ws3 : List (BitVec 32), ws3.length = vs0.wsort.length ∧
        WsortBounded ws3 n_s.toNat h.cur_vars.toNat ∧
        (ReorderFlatMemHdr hp (h.set_scinc scinc') h vs0.values vs0.flags vs0.arena
          vs0.watch_vec vs0.watch_stk ws3 vs0.q_prev vs0.q_next vs0.q_stamp
          wl4 wr4 sc1 vs0.heap vs0.pos ⋆ F hp (h.set_scinc scinc') ⋆ R) me)
    (fun Je hJe => by rw [wp_jump]; exact hJe n_s mb ⟨Nat.le_refl _, ws2, hws2, hwb2, hmb⟩)
    (fun Je e me ⟨he_le, ws3, hws3, hwb3, hme⟩ hJe => ?_)
  rw [Blocks.get_here]; c0_hfast_nogrp_nobound
  · have he_gt1 : 1 < e.toNat := hc
    have he1 := bv64_sub1_toNat (x := e) (by omega)
    have h0_ws : 0 < ws3.length := by omega
    have he1_ws : e.toNat - 1 < ws3.length := by omega
    have h0_lt : (ws3[0]'h0_ws).toNat < h.cur_vars.toNat := wb_get hwb3 (by omega) h0_ws
    have he_lt : (ws3[e.toNat - 1]'he1_ws).toNat < h.cur_vars.toNat :=
      wb_get hwb3 (by omega) he1_ws
    have hme_s := siftMem_of_flatHdr hme
    refine wp_ld32 (idx := 0) (by fperm [SiftMem] hme_s) rfl h0_ws ?_; c0_hfast_nogrp_nobound
    refine wp_ld32 (by fperm [SiftMem] hme_s) he1 he1_ws ?_
    refine wp_st32 (idx := 0) (by fperm [SiftMem] hme_s) rfl h0_ws fun m_sw1 hm1 => ?_
    c0_hfast_nogrp_nobound
    refine wp_st32 hm1 he1 (by simp [he1_ws]) fun m_sw2 hm2 => ?_; c0_hfast_nogrp_nobound
    exact reorder_stable_extract_sift_wp
      (ws4 := (ws3.set 0 (ws3[e.toNat - 1]'he1_ws)).set (e.toNat - 1) (ws3[0]'h0_ws))
      hok hn_le he_le he_gt1 rfl hwl4 hsc1
      (by simp [hws3]) (wb_swap hwb3 he_lt h0_lt)
      (flatHdr_of_siftMem (by fperm [SiftMem] hm2)) hJe
  · exact hJsort ws3 me hws3 hwb3 hme

/-- Independent WP proof of the `build_heap` loop inside `stable != 0` (`n_s > 1`). -/
private theorem reorder_stable_build_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    {F : ReorderExtraFrame} {hp scinc' n_s : BitVec 64} {h : FullHdr} {vs0 : ArrVals}
    {R : Mem 64 → Prop} {wl4 wr4 sc1 : List (BitVec 64)} {ws1 : List (BitVec 32)}
    {Jsort : Cont []} {hms : Mem 64}
    (hok : ReorderOk h vs0) (hn_le : n_s.toNat ≤ h.cur_vars.toNat)
    (hwl4 : wl4.length = vs0.tarjan_mark.length / 2) (hsc1 : sc1.length = vs0.score.length)
    (hws1 : ws1.length = vs0.wsort.length) (hwb1 : WsortBounded ws1 n_s.toNat h.cur_vars.toNat)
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
  have hcv_lt := hok.cur_vars_lt; have hws_len := hok.wsort_len
  have htmk_len := hok.tmk_len; have hsc_len := hok.score_len
  have hwl_ge : h.cur_vars.toNat ≤ wl4.length := by rw [hwl4]; omega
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
  rw [Blocks.get_here]; c0_hfast_nogrp_nobound
  · have hs_pos : 0 < s.toNat := hc
    have hs1_toNat : (s - 1#64).toNat = s.toNat - 1 := bv64_sub1_toNat hs_pos
    refine wp_while_break_state
      (fun st : BitVec 64 × List (BitVec 32) => (st.1, ())) InvB
      (fun st => (st.1, ())) (fun st => n_s.toNat - st.1.toNat)
      (fun st m1 => st.1.toNat < n_s.toNat ∧ InvB st m1) ?_ ?_ ?_
    · rintro B ⟨_, ws'⟩ m1 ⟨hws', hwb', hm1⟩
      rw [Blocks.get_here, wp_jump]
      exact hJb (s - 1#64) m1 (by omega) ⟨by omega, ws', hws', hwb', flatHdr_of_siftMem hm1⟩
    · rintro B L ⟨root, ws'⟩ m1 hB hL ⟨hroot, hws', hwb', hm1⟩
      rw [Blocks.get_here]
      exact reorder_stable_sift_body_wp hcv_lt hws_len hwl_ge hsc_ge
        (Nat.le_refl _) hn_le hroot hws' hwb' hm1 hB hL
    · intro B L _ hL
      exact hL ⟨s - 1#64, ws2⟩ mb
        ⟨by dsimp only; rw [hs1_toNat]; omega, hws2, hwb2, siftMem_of_flatHdr hmb⟩
  · exact reorder_stable_extract_wp hok hn_le hwl4 hsc1 hws2 hwb2 hmb hJsort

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
  fperm [CollectRestMem, ReorderFlatMemHdr] hm

private theorem flatHdr_of_collectMem {hp : BitVec 64} {hHdr h : FullHdr} {vs0 : ArrVals}
    {ws : List (BitVec 32)} {wl wr sc : List (BitVec 64)}
    {F : ReorderExtraFrame} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (array (t := i32) h.flags vs0.flags ⋆ array (t := i32) h.wsort ws ⋆
      CollectRestMem hp hHdr h vs0 wl wr sc F R) m) :
    (ReorderFlatMemHdr hp hHdr h vs0.values vs0.flags vs0.arena vs0.watch_vec vs0.watch_stk
      ws vs0.q_prev vs0.q_next vs0.q_stamp wl wr sc vs0.heap vs0.pos ⋆ F hp hHdr ⋆ R) m := by
  fperm [CollectRestMem, ReorderFlatMemHdr] hm

/-- Independent WP proof of the `stable != 0` branch of `kissat_reorder_impl`. -/
public theorem reorder_stable_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    {F : ReorderExtraFrame} {L : ArrVals → Prop}
    {hp : BitVec 64} {h : FullHdr} {vs0 : ArrVals} {R : Mem 64 → Prop}
    {wl4 wr4 : List (BitVec 64)} {m4 : Mem 64}
    (hAdd : Γ.Has "f64u_add" f64uAddSpec)
    (hRescale : Γ.Has "kissat_rescale_scores" (rescaleScoresSpecWith F L))
    (hHeapUp : Γ.Has "kissat_bubble_up" bubbleUpSpec)
    (hL_pres : ∀ v1 v2, ReorderArrsPres v1 v2 → L v1 → L v2)
    (hok : ReorderOk h vs0) (hL : L vs0)
    (hwl4 : wl4.length = vs0.tarjan_mark.length / 2)
    (hwr4 : wr4.length = vs0.tarjan_reach.length / 2)
    (hm4 : (ReorderFlatMem hp h vs0.values vs0.flags vs0.arena vs0.watch_vec vs0.watch_stk
      vs0.wsort vs0.q_prev vs0.q_next vs0.q_stamp wl4 wr4 vs0.score vs0.heap vs0.pos ⋆
      F hp h ⋆ R) m4)
    (hQ : ∀ (r : BitVec 64) (h' : FullHdr) (vs' : ArrVals) (m' : Mem 64),
      ReorderHdrPres h h' → ReorderArrsPres vs0 vs' →
      (ReorderMem hp h' vs' ⋆ F hp h' ⋆ R) m' → Q (r, ()) m') :
    wp Γ Q X (reorderStableExpr hp h) m4 := by
  have hcv_lt := hok.cur_vars_lt; have hflags_len := hok.flags_len
  have hws_len := hok.wsort_len; have htmk_len := hok.tmk_len; have hsc_len := hok.score_len
  have hfl4 : FlatLen vs0 vs0.wsort vs0.q_prev vs0.q_next vs0.q_stamp
      wl4 wr4 vs0.score vs0.heap vs0.pos := ⟨rfl, rfl, rfl, rfl, hwl4, hwr4, rfl, rfl, rfl⟩
  dsimp only [reorderStableExpr, reorderStableSub]
  refine wp_call_of_spec _ _
    (call_rescale_scores hRescale hok hfl4 (hL_pres _ _ (hfl4.to_pres hok) hL) hm4
      fun scinc' sc1 m5 hsc1 hm5 => ?_)
  c0_hfast_nogrp_nobound
  refine wp_ld_hdr64 (by decide) (FullHdr.slice_score (h.set_scinc scinc'))
    (by fperm [ReorderFlatMemHdr] hm5) ?_
  rw [show (h.set_scinc scinc').score = h.score from rfl]
  refine wp_while_state (ts := [i64, i64]) (fun p : BitVec 64 × BitVec 64 × PUnit => p)
    (fun p => h.cur_vars.toNat - p.2.1.toNat)
    (fun p ms => p.1.toNat ≤ p.2.1.toNat ∧ p.2.1.toNat ≤ h.cur_vars.toNat ∧
      ∃ ws1 : List (BitVec 32), ws1.length = vs0.wsort.length ∧
        WsortBounded ws1 p.1.toNat h.cur_vars.toNat ∧
        (ReorderFlatMemHdr hp (h.set_scinc scinc') h vs0.values vs0.flags vs0.arena
          vs0.watch_vec vs0.watch_stk ws1 vs0.q_prev vs0.q_next vs0.q_stamp
          wl4 wr4 sc1 vs0.heap vs0.pos ⋆ F hp (h.set_scinc scinc') ⋆ R) ms)
    (fun Js hJs => by
      c0_hfast_nogrp_nobound
      exact hJs (0#64, 0#64, ()) m5
        ⟨Nat.zero_le _, Nat.zero_le _, vs0.wsort, rfl, wb_zero _ _, hm5⟩)
    (fun Js ⟨n_s, sv, ⟨⟩⟩ ms ⟨hns_sv, hsv_cv, ws1, hws1, hwb1, hms⟩ hJs => ?_)
  rw [Blocks.get_here]; dsimp only at hns_sv hsv_cv hwb1; c0_hfast_nogrp_nobound
  · have hsv_lt : sv.toNat < h.cur_vars.toNat := hc
    have hsv_fl : sv.toNat < vs0.flags.length := by omega
    have hns_ws : n_s.toNat < ws1.length := by omega
    have hsv32 := bv64_trunc32_toNat (x := sv) (by omega)
    have hms_col := collectMem_of_flatHdr hms
    refine wp_join_group (ts := [i64])
      (fun q ms' => q.1.toNat ≤ sv.toNat + 1 ∧
        ∃ ws2 : List (BitVec 32), ws2.length = vs0.wsort.length ∧
          WsortBounded ws2 q.1.toNat h.cur_vars.toNat ∧
          (ReorderFlatMemHdr hp (h.set_scinc scinc') h vs0.values vs0.flags vs0.arena
            vs0.watch_vec vs0.watch_stk ws2 vs0.q_prev vs0.q_next vs0.q_stamp
            wl4 wr4 sc1 vs0.heap vs0.pos ⋆ F hp (h.set_scinc scinc') ⋆ R) ms')
      (fun _ ⟨n_s', ⟨⟩⟩ ms' ⟨hn', ws2, hws2, hwb2, hms'⟩ => by
        rw [Blocks.get_here]; dsimp only at hn' ⊢; c0_hfast_nogrp_nobound
        have hsv1 : (sv + 1#64).toNat = sv.toNat + 1 := bv64_add1_toNat (by omega)
        exact hJs (n_s', sv + 1#64, ()) ms' (by dsimp only; omega)
          ⟨by dsimp only; omega, by dsimp only; omega, ws2, hws2, hwb2, hms'⟩)
      (fun _ hJn => ?_)
    c0_hfast_nogrp_nobound
    refine wp_ld32 (by fperm hms_col) rfl hsv_fl ?_; c0_hfast_nogrp_nobound
    · refine wp_st32 (by fperm hms_col) rfl hns_ws fun ms' hms' => ?_; c0_hfast_nogrp_nobound
      have hns1' : (n_s + 1#64).toNat = n_s.toNat + 1 := bv64_add1_toNat (by omega)
      exact hJn (n_s + 1#64, ()) ms'
        ⟨by rw [hns1']; omega, ws1.set n_s.toNat (sv.setWidth 32), by simp [hws1],
          by rw [hns1']; exact wb_push hwb1 (by omega) (by omega),
          flatHdr_of_collectMem (by fperm hms')⟩
    · exact hJn (n_s, ()) ms ⟨by dsimp only; omega, ws1, hws1, hwb1, hms⟩
  · refine wp_join0 (fun ms' => ∃ ws2 : List (BitVec 32), ws2.length = vs0.wsort.length ∧
        WsortBounded ws2 n_s.toNat h.cur_vars.toNat ∧
        (ReorderFlatMemHdr hp (h.set_scinc scinc') h vs0.values vs0.flags vs0.arena
          vs0.watch_vec vs0.watch_stk ws2 vs0.q_prev vs0.q_next vs0.q_stamp
          wl4 wr4 sc1 vs0.heap vs0.pos ⋆ F hp (h.set_scinc scinc') ⋆ R) ms') ?_ ?_
    · rintro _ ms' ⟨ws2, hws2, hwb2, hms'⟩; rw [Blocks.get_here]
      refine wp_while_state1 (fun rem : BitVec 64 => rem) (fun rem => rem.toNat)
        (fun rem mr => rem.toNat ≤ n_s.toNat ∧
          ∃ (sc2 : List (BitVec 64)) (hp2 ps2 : List (BitVec 32)),
            sc2.length = vs0.score.length ∧ hp2.length = vs0.heap.length ∧
            ps2.length = vs0.pos.length ∧
            (ReorderFlatMemHdr hp (h.set_scinc scinc') h vs0.values vs0.flags vs0.arena
              vs0.watch_vec vs0.watch_stk ws2 vs0.q_prev vs0.q_next vs0.q_stamp
              wl4 wr4 sc2 hp2 ps2 ⋆ F hp (h.set_scinc scinc') ⋆ R) mr)
        (fun Jr hJr => by
          c0_hfast_nogrp_nobound
          exact hJr n_s ms' ⟨Nat.le_refl _, sc1, vs0.heap, vs0.pos, hsc1, rfl, rfl, hms'⟩)
        (fun Jr rem mr ⟨hrem, sc2, hp2, ps2, hsc2, hhp2, hps2, hmr⟩ hJr => ?_)
      rw [Blocks.get_here]; c0_hfast_nogrp_nobound
      · have hrem_pos : 0 < rem.toNat := hc
        have hrem1 := bv64_sub1_toNat hrem_pos
        have hrem_ws : rem.toNat - 1 < ws2.length := by rw [hws2]; omega
        have hidx_lt : (ws2[rem.toNat - 1]'hrem_ws).toNat < h.cur_vars.toNat :=
          wb_get hwb2 (by omega) hrem_ws
        have hmr_s := siftMem_of_flatHdr hmr
        refine wp_ld32 (by fperm [SiftMem] hmr_s) hrem1 hrem_ws ?_; c0_hfast_nogrp_nobound
        refine wp_ld64 (by fperm [SiftMem] hmr_s) (bv32_zext64_toNat _)
          (by rw [hsc2]; omega) ?_; c0_hfast_nogrp_nobound
        refine wp_ld64 (by fperm [SiftMem] hmr_s) (bv32_zext64_toNat _)
          (by rw [hwl4]; omega) ?_; c0_hfast_nogrp_nobound
        refine wp_call_of_spec _ _ (hAdd _ mr _ X fun nsc => ?_)
        refine wp_st64 (by fperm [SiftMem] hmr_s) (bv32_zext64_toNat _)
          (by rw [hsc2]; omega) fun m_sc hm_sc => ?_; c0_hfast_nogrp_nobound
        have hfl3 : FlatLen vs0 ws2 vs0.q_prev vs0.q_next vs0.q_stamp wl4 wr4
            (sc2.set (ws2[rem.toNat - 1]'hrem_ws).toNat nsc) hp2 ps2 :=
          ⟨hws2, rfl, rfl, rfl, hwl4, hwr4, (List.length_set ..).trans hsc2, hhp2, hps2⟩
        refine wp_call_of_spec _ _
          (call_bubble_up (scinc' := scinc') (hp := hp) (F := F) (R := R)
            hHeapUp hok hfl3 (flatHdr_of_siftMem (by fperm [SiftMem] hm_sc))
            fun hp3 ps3 mr' hhp3 hps3 hmr' => ?_)
        rw [wp_jump]
        exact hJr (rem - 1#64) mr' (by omega)
          ⟨by omega, _, hp3, ps3, (List.length_set ..).trans hsc2,
            hhp3.trans hhp2, hps3.trans hps2, hmr'⟩
      · exact close_reorder_ret hok (reorderHdrPres_set_scinc h scinc')
          ⟨hws2, rfl, rfl, rfl, hwl4, hwr4, hsc2, hhp2, hps2⟩ hmr hQ
    · intro Jsort hJsort; c0_hfast_nogrp_nobound
      · exact reorder_stable_build_wp hok (by omega) hwl4 hsc1 hws1 hwb1 hms
          (fun ws3 me hws3 hwb3 hme => hJsort me ⟨ws3, hws3, hwb3, hme⟩)
      · exact hJsort ms ⟨ws1, hws1, hwb1, hms⟩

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
        ws' qp qn qs wl wr sc hpA psA ⋆ F hp h ⋆ R) m' → P () m') :
    Γ "kissat_reorder_sift" [i64, i64, i64] [] (hp, start, lim, ()) m P X := by
  apply hSift
  have hcv := hok.cur_vars_lt; have hws0 := hok.wsort_len
  have htmk := hok.tmk_len; have hqs0 := hok.q_stamp_len
  have hsok : SiftOk h ws wl qs :=
    ⟨by omega, by rw [hws]; exact hws0, by rw [hwl]; omega, by rw [hqs]; exact hqs0⟩
  exact ⟨h, vs0, ws, qp, qn, qs, wl, wr, sc, hpA, psA, R, hsok, hwb, hL, hm, hcont⟩

/-- Independent WP proof of the post-sort queue relink phase (`kissat_move_to_front` loop)
of focused mode. -/
private theorem reorder_focus_relink_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    {F : ReorderExtraFrame} {L : ArrVals → Prop} {hp n : BitVec 64} {h : FullHdr} {vs0 : ArrVals}
    {R : Mem 64 → Prop} {wl4 wr4 : List (BitVec 64)} {ws2 : List (BitVec 32)} {ma' : Mem 64}
    (hMtf : Γ.Has "kissat_move_to_front" (moveToFrontSpecWith F L))
    (_hF : ∀ hp h1 h2, ReorderHdrPres h1 h2 → F hp h1 = F hp h2)
    (hL_pres : ∀ v1 v2, ReorderArrsPres v1 v2 → L v1 → L v2)
    (hok : ReorderOk h vs0) (hL : L vs0) (hn_le : n.toNat ≤ h.cur_vars.toNat)
    (hwl4 : wl4.length = vs0.tarjan_mark.length / 2)
    (hwr4 : wr4.length = vs0.tarjan_reach.length / 2)
    (hws2 : ws2.length = vs0.wsort.length) (_hwb2 : WsortBounded ws2 n.toNat h.cur_vars.toNat)
    (hma' : (ReorderFlatMem hp h vs0.values vs0.flags vs0.arena vs0.watch_vec vs0.watch_stk
      ws2 vs0.q_prev vs0.q_next vs0.q_stamp wl4 wr4 vs0.score vs0.heap vs0.pos ⋆
      F hp h ⋆ R) ma')
    (hQ : ∀ (r : BitVec 64) (h' : FullHdr) (vs' : ArrVals) (m' : Mem 64),
      ReorderHdrPres h h' → ReorderArrsPres vs0 vs' →
      (ReorderMem hp h' vs' ⋆ F hp h' ⋆ R) m' → Q (r, ()) m') :
    wp Γ Q X (reorderFocusRelinkExpr hp h n) ma' := by
  have hcv_lt := hok.cur_vars_lt; have hws_len := hok.wsort_len
  dsimp only [reorderFocusRelinkExpr, reorderFocusRelinkSub]
  c0_hfast_nogrp_nobound
  · have hfl_r : FlatLen vs0 ws2 vs0.q_prev vs0.q_next vs0.q_stamp wl4 wr4
        vs0.score vs0.heap vs0.pos := ⟨hws2, rfl, rfl, rfl, hwl4, hwr4, rfl, rfl, rfl⟩
    have hhp := reorderHdrPres_refl h
    refine close_reorder_ret (h' := h) hok hhp hfl_r ?_ hQ
    rw [← reorderFlatMem_eq_hdr (reorderHdrPres_cfgEq hhp)]; exact hma'
  · refine wp_while_state1 (fun qi : BitVec 64 => qi) (fun qi => n.toNat - qi.toNat)
      (fun qi mq => qi.toNat ≤ n.toNat ∧
        ∃ (h1 : FullHdr) (qp1 qn1 qs1 : List (BitVec 32)),
          ReorderHdrPres h h1 ∧ qp1.length = vs0.q_prev.length ∧
          qn1.length = vs0.q_next.length ∧ qs1.length = vs0.q_stamp.length ∧
          (ReorderFlatMem hp h1 vs0.values vs0.flags vs0.arena vs0.watch_vec vs0.watch_stk
            ws2 qp1 qn1 qs1 wl4 wr4 vs0.score vs0.heap vs0.pos ⋆ F hp h1 ⋆ R) mq)
      (fun Jq hJq => by
        c0_hfast_nogrp_nobound
        exact hJq 0#64 ma' ⟨Nat.zero_le _, h, vs0.q_prev, vs0.q_next, vs0.q_stamp,
          reorderHdrPres_refl h, rfl, rfl, rfl, hma'⟩)
      (fun Jq qi mq ⟨hqi_le, h1, qp1, qn1, qs1, hhp1, hqp1, hqn1, hqs1, hmq⟩ hJq => ?_)
    rw [Blocks.get_here]; c0_hfast_nogrp_nobound
    · have hqi_lt : qi.toNat < n.toNat := hc
      have hqi_ws : qi.toNat < ws2.length := by omega
      have hmq_h : (ReorderFlatMemHdr hp h1 h vs0.values vs0.flags vs0.arena vs0.watch_vec
          vs0.watch_stk ws2 qp1 qn1 qs1 wl4 wr4 vs0.score vs0.heap vs0.pos ⋆ F hp h1 ⋆ R) mq := by
        rwa [reorderFlatMem_eq_hdr (reorderHdrPres_cfgEq hhp1)] at hmq
      refine wp_ld32 (by fperm [ReorderFlatMemHdr] hmq_h) rfl hqi_ws ?_; c0_hfast_nogrp_nobound
      have hfl1 : FlatLen vs0 ws2 qp1 qn1 qs1 wl4 wr4 vs0.score vs0.heap vs0.pos :=
        ⟨hws2, hqp1, hqn1, hqs1, hwl4, hwr4, rfl, rfl, rfl⟩
      have hok1 : ReorderOk h1 vs0 := reorderOk_of_hdrPres hhp1 hok
      have hqi1 : (qi + 1#64).toNat = qi.toNat + 1 := bv64_add1_toNat (by omega)
      refine wp_call_of_spec _ _
        (call_move_to_front (F := F) (R := R) hMtf hok1 hfl1
          (hL_pres _ _ (hfl1.to_pres hok) hL) hmq
          fun qp2 qn2 qs2 qf2 ql2 qcs2 qsi2 qss2 mq' hqp2 hqn2 hqs2 hmq' => ?_)
      rw [wp_let_add_eq, wp_jump]
      exact hJq (qi + 1#64) mq' (by omega)
        ⟨by omega, Spec.Bump.queueHdrSet h1 qf2 ql2 qcs2 qsi2 qss2, qp2, qn2, qs2,
          reorderHdrPres_trans hhp1 (reorderHdrPres_queueHdrSet h1 qf2 ql2 qcs2 qsi2 qss2),
          hqp2.trans hqp1, hqn2.trans hqn1, hqs2.trans hqs1, hmq'⟩
    · have hfl_q : FlatLen vs0 ws2 qp1 qn1 qs1 wl4 wr4 vs0.score vs0.heap vs0.pos :=
        ⟨hws2, hqp1, hqn1, hqs1, hwl4, hwr4, rfl, rfl, rfl⟩
      rw [reorderFlatMem_eq_hdr (reorderHdrPres_cfgEq hhp1)] at hmq
      exact close_reorder_ret (h' := h1) hok hhp1 hfl_q hmq hQ

/-- Independent WP proof of the `stable == 0` (focused) branch of `kissat_reorder_impl`. -/
public theorem reorder_focus_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    {F : ReorderExtraFrame} {L : ArrVals → Prop}
    {hp : BitVec 64} {h : FullHdr} {vs0 : ArrVals} {R : Mem 64 → Prop}
    {wl4 wr4 : List (BitVec 64)} {m4 : Mem 64}
    (hSift : Γ.Has "kissat_reorder_sift" (reorderSiftSpecWith F L))
    (hMtf : Γ.Has "kissat_move_to_front" (moveToFrontSpecWith F L))
    (hF : ∀ hp h1 h2, ReorderHdrPres h1 h2 → F hp h1 = F hp h2)
    (hL_pres : ∀ v1 v2, ReorderArrsPres v1 v2 → L v1 → L v2)
    (hok : ReorderOk h vs0) (hL : L vs0)
    (hwl4 : wl4.length = vs0.tarjan_mark.length / 2)
    (hwr4 : wr4.length = vs0.tarjan_reach.length / 2)
    (hm4 : (ReorderFlatMem hp h vs0.values vs0.flags vs0.arena vs0.watch_vec vs0.watch_stk
      vs0.wsort vs0.q_prev vs0.q_next vs0.q_stamp wl4 wr4 vs0.score vs0.heap vs0.pos ⋆
      F hp h ⋆ R) m4)
    (hQ : ∀ (r : BitVec 64) (h' : FullHdr) (vs' : ArrVals) (m' : Mem 64),
      ReorderHdrPres h h' → ReorderArrsPres vs0 vs' →
      (ReorderMem hp h' vs' ⋆ F hp h' ⋆ R) m' → Q (r, ()) m') :
    wp Γ Q X (reorderFocusExpr hp h) m4 := by
  have hcv_lt := hok.cur_vars_lt; have hflags_len := hok.flags_len; have hws_len := hok.wsort_len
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
      c0_hfast_nogrp_nobound
      exact hJa (0#64, 0#64, ()) m4
        ⟨Nat.zero_le _, Nat.zero_le _, vs0.wsort, rfl, wb_zero _ _, hm4⟩)
    (fun Ja ⟨n, av, ⟨⟩⟩ ma ⟨hn_av, hav_cv, ws1, hws1, hwb1, hma⟩ hJa => ?_)
  rw [Blocks.get_here]; dsimp only at hn_av hav_cv hwb1; c0_hfast_nogrp_nobound
  · have hav_lt : av.toNat < h.cur_vars.toNat := hc
    have hav_fl : av.toNat < vs0.flags.length := by omega
    have hn_ws : n.toNat < ws1.length := by omega
    have hav32 := bv64_trunc32_toNat (x := av) (by omega)
    have hma_col := collectMem_of_flatHdr (hHdr := h) hma
    refine wp_join_group (ts := [i64])
      (fun q ma' => q.1.toNat ≤ av.toNat + 1 ∧
        ∃ ws2 : List (BitVec 32), ws2.length = vs0.wsort.length ∧
          WsortBounded ws2 q.1.toNat h.cur_vars.toNat ∧
          (ReorderFlatMem hp h vs0.values vs0.flags vs0.arena vs0.watch_vec vs0.watch_stk
            ws2 vs0.q_prev vs0.q_next vs0.q_stamp wl4 wr4 vs0.score vs0.heap vs0.pos ⋆
            F hp h ⋆ R) ma')
      (fun _ ⟨n', ⟨⟩⟩ ma' ⟨hn', ws2, hws2, hwb2, hma'⟩ => by
        rw [Blocks.get_here]; dsimp only at hn' ⊢; c0_hfast_nogrp_nobound
        have hav1 : (av + 1#64).toNat = av.toNat + 1 := bv64_add1_toNat (by omega)
        exact hJa (n', av + 1#64, ()) ma' (by dsimp only; omega)
          ⟨by dsimp only; omega, by dsimp only; omega, ws2, hws2, hwb2, hma'⟩)
      (fun _ hJn => ?_)
    c0_hfast_nogrp_nobound
    refine wp_ld32 (by fperm hma_col) rfl hav_fl ?_; c0_hfast_nogrp_nobound
    · refine wp_st32 (by fperm hma_col) rfl hn_ws fun ma' hma' => ?_; c0_hfast_nogrp_nobound
      have hn1' : (n + 1#64).toNat = n.toNat + 1 := bv64_add1_toNat (by omega)
      exact hJn (n + 1#64, ()) ma'
        ⟨by rw [hn1']; omega, ws1.set n.toNat (av.setWidth 32), by simp [hws1],
          by rw [hn1']; exact wb_push hwb1 (by omega) (by omega),
          flatHdr_of_collectMem (hHdr := h) (by fperm hma')⟩
    · exact hJn (n, ()) ma ⟨by dsimp only; omega, ws1, hws1, hwb1, hma⟩
  · refine wp_join0 (fun ma' => ∃ ws2 : List (BitVec 32), ws2.length = vs0.wsort.length ∧
        WsortBounded ws2 n.toNat h.cur_vars.toNat ∧
        (ReorderFlatMem hp h vs0.values vs0.flags vs0.arena vs0.watch_vec vs0.watch_stk
          ws2 vs0.q_prev vs0.q_next vs0.q_stamp wl4 wr4 vs0.score vs0.heap vs0.pos ⋆
          F hp h ⋆ R) ma')
      (fun _ ma' ⟨ws2, hws2, hwb2, hma'⟩ => by
        rw [Blocks.get_here]
        exact reorder_focus_relink_wp hMtf hF hL_pres hok hL (by omega)
          hwl4 hwr4 hws2 hwb2 hma' hQ)
      (fun _ hJsort => ?_)
    c0_hfast_nogrp_nobound
    · refine wp_while_state1 (fun s : BitVec 64 => s) (fun s => s.toNat)
        (fun s mb => s.toNat ≤ n.toNat ∧
          ∃ ws2 : List (BitVec 32), ws2.length = vs0.wsort.length ∧
            WsortBounded ws2 n.toNat h.cur_vars.toNat ∧
            (ReorderFlatMem hp h vs0.values vs0.flags vs0.arena vs0.watch_vec vs0.watch_stk
              ws2 vs0.q_prev vs0.q_next vs0.q_stamp wl4 wr4 vs0.score vs0.heap vs0.pos ⋆
              F hp h ⋆ R) mb)
        (fun Jb hJb => by
          c0_hfast_nogrp_nobound
          exact hJb (n >>> (1 : Nat)) ma
            ⟨by rw [BitVec.toNat_ushiftRight]; exact Nat.div_le_self _ _, ws1, hws1, hwb1, hma⟩)
        (fun Jb s mb ⟨hs_le, ws2, hws2, hwb2, hmb⟩ hJb => ?_)
      rw [Blocks.get_here]; c0_hfast_nogrp_nobound
      · have hs_pos : 0 < s.toNat := hc
        have hfl2 : FlatLen vs0 ws2 vs0.q_prev vs0.q_next vs0.q_stamp wl4 wr4 vs0.score
            vs0.heap vs0.pos := ⟨hws2, rfl, rfl, rfl, hwl4, hwr4, rfl, rfl, rfl⟩
        have hs1 : (s - 1#64).toNat = s.toNat - 1 := bv64_sub1_toNat hs_pos
        refine wp_call_of_spec _ _
          (call_reorder_sift (F := F) (R := R) hSift hok hws2 rfl hwl4 hwb2
            (hL_pres _ _ (hfl2.to_pres hok) hL) hmb fun ws3 mb' hws3 hwb3 _ hmb' => ?_)
        rw [wp_jump]
        exact hJb (s - 1#64) mb' (by omega) ⟨by omega, ws3, hws3.trans hws2, hwb3, hmb'⟩
      · refine wp_while_state1 (fun e : BitVec 64 => e) (fun e => e.toNat)
          (fun e me => e.toNat ≤ n.toNat ∧
            ∃ ws3 : List (BitVec 32), ws3.length = vs0.wsort.length ∧
              WsortBounded ws3 n.toNat h.cur_vars.toNat ∧
              (ReorderFlatMem hp h vs0.values vs0.flags vs0.arena vs0.watch_vec vs0.watch_stk
                ws3 vs0.q_prev vs0.q_next vs0.q_stamp wl4 wr4 vs0.score vs0.heap vs0.pos ⋆
                F hp h ⋆ R) me)
          (fun Je hJe => by
            c0_hfast_nogrp_nobound; exact hJe n mb ⟨Nat.le_refl _, ws2, hws2, hwb2, hmb⟩)
          (fun Je e me ⟨he_le, ws3, hws3, hwb3, hme⟩ hJe => ?_)
        rw [Blocks.get_here]; c0_hfast_nogrp_nobound
        · have he_gt1 : 1 < e.toNat := hc
          have he1 := bv64_sub1_toNat (x := e) (by omega)
          have h0_ws : 0 < ws3.length := by rw [hws3]; omega
          have he1_ws : e.toNat - 1 < ws3.length := by rw [hws3]; omega
          have h0_lt : (ws3[0]'h0_ws).toNat < h.cur_vars.toNat := wb_get hwb3 (by omega) h0_ws
          have he_lt : (ws3[e.toNat - 1]'he1_ws).toNat < h.cur_vars.toNat :=
            wb_get hwb3 (by omega) he1_ws
          have hme_s := siftMem_of_flatHdr (hHdr := h) hme
          refine wp_ld32 (idx := 0) (by fperm [SiftMem] hme_s) rfl h0_ws ?_; c0_hfast_nogrp_nobound
          refine wp_ld32 (by fperm [SiftMem] hme_s) he1 he1_ws ?_
          refine wp_st32 (idx := 0) (by fperm [SiftMem] hme_s) rfl h0_ws fun m1 hm1 => ?_
          c0_hfast_nogrp_nobound
          refine wp_st32 hm1 he1 (by simp [he1_ws]) fun m2 hm2 => ?_; c0_hfast_nogrp_nobound
          let ws4 := (ws3.set 0 (ws3[e.toNat - 1]'he1_ws)).set (e.toNat - 1) (ws3[0]'h0_ws)
          have hwb4 : WsortBounded ws4 n.toNat h.cur_vars.toNat := wb_swap hwb3 he_lt h0_lt
          have hfl4 : FlatLen vs0 ws4 vs0.q_prev vs0.q_next vs0.q_stamp wl4 wr4 vs0.score
              vs0.heap vs0.pos := ⟨by simp [ws4, hws3], rfl, rfl, rfl, hwl4, hwr4, rfl, rfl, rfl⟩
          refine wp_call_of_spec _ _
            (call_reorder_sift (ws := ws4) (lim := e - 1#64) (F := F) (R := R) hSift hok
              (by simp [ws4, hws3]) rfl hwl4 (wb_shrink hwb4 (by rw [he1]; omega))
              (hL_pres _ _ (hfl4.to_pres hok) hL)
              (flatHdr_of_siftMem (hHdr := h) (by fperm [SiftMem] hm2))
              fun ws5 me' hws5 hwb4' hpres4 hme' => ?_)
          rw [wp_jump]
          exact hJe (e - 1#64) me' (by omega)
            ⟨by omega, ws5, hws5.trans (by simp [ws4, hws3]), wb_lift hwb4 hwb4' hpres4, hme'⟩
        · exact hJsort me ⟨ws3, hws3, hwb3, hme⟩
    · exact hJsort ma ⟨ws1, hws1, hwb1, hma⟩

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
  fperm [ArenaScanMem, ArenaRestMem, ReorderFlatMem] hm

private theorem flat_of_arenaScanMem {hp : BitVec 64} {h : FullHdr} {vs0 : ArrVals}
    {wl wr : List (BitVec 64)} {F : ReorderExtraFrame} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : ArenaScanMem h.values h.arena h.tarjan_mark h.tarjan_reach vs0.values vs0.arena wl wr
      (ArenaRestMem hp h vs0 F R) m) :
    (ReorderFlatMem hp h vs0.values vs0.flags vs0.arena vs0.watch_vec vs0.watch_stk
      vs0.wsort vs0.q_prev vs0.q_next vs0.q_stamp wl wr vs0.score vs0.heap vs0.pos ⋆
      F hp h ⋆ R) m := by
  fperm [ArenaScanMem, ArenaRestMem, ReorderFlatMem] hm

private def ArenaWInv (valsPtr arenaPtr tmkPtr trcPtr : BitVec 64)
    (vals : List (BitVec 8)) (arena : List (BitVec 32))
    (tmkLen trcLen : Nat) (Ra : Mem 64 → Prop) (mw : Mem 64) : Prop :=
  ∃ wl wr : List (BitVec 64),
    wl.length = tmkLen / 2 ∧ wr.length = trcLen / 2 ∧
    ArenaScanMem valsPtr arenaPtr tmkPtr trcPtr vals arena wl wr Ra mw

private theorem arena_clen_le {p alen csz : Nat} (hp3 : p + 3 ≤ alen) (_hal : alen < 2 ^ 32)
    (hcsz : csz < 2 ^ 32)
    (hc : csz % 2 ^ 64 ≤ (2 ^ 64 - (p + 3) % 2 ^ 64 + alen) % 2 ^ 64) :
    csz ≤ alen - (p + 3) := by omega

private theorem arena_ci_lt {ci clen : Nat} (hcl : clen < 2 ^ 32) (hc : ci < clen % 2 ^ 64) :
    ci < clen := by omega

/-- Independent WP proof of Loop 2 (`while (p < alen)`) in `kissat_reorder_impl`. -/
public theorem reorder_arena_wp {Γ : Env} {Q : Post [i64]} {X : XPost} {F : ReorderExtraFrame}
    {hp : BitVec 64} {h : FullHdr} {vs0 : ArrVals} {R : Mem 64 → Prop}
    {J_after2 : Cont [i64]} {m1 : Mem 64}
    (hAdd : Γ.Has "f64u_add" f64uAddSpec)
    (hArenaNext : Γ.Has "kissat_arena_next" arenaNextSpec)
    (hok : ReorderOk h vs0) (hm1 : ReorderWInv hp h vs0 F R m1)
    (hAfter2 : ∀ (p : BitVec 64) (m2 : Mem 64),
      ReorderWInv hp h vs0 F R m2 → J_after2 (p, ()) m2) :
    wp Γ Q X (reorderArenaExpr hp h J_after2) m1 := by
  have hcv_lt := hok.cur_vars_lt; have halen_lt := hok.arena_len_lt
  have hvals_len := hok.vals_len
  have harena_len : h.arena_len.toNat ≤ vs0.arena.length := by
    have := hok.arena_ok.len_le; have := hok.arena_ok.cap; omega
  have htmk_len := hok.tmk_len; have htrc_len := hok.trc_len
  have hnlits : (h.cur_vars <<< (1 : Nat)).toNat = 2 * h.cur_vars.toNat :=
    bv64_shl1_lt63_toNat (by omega)
  let Ra := ArenaRestMem hp h vs0 F R
  let AWInv := ArenaWInv h.values h.arena h.tarjan_mark h.tarjan_reach vs0.values vs0.arena
    vs0.tarjan_mark.length vs0.tarjan_reach.length Ra
  dsimp only [reorderArenaExpr, reorderArenaSub]
  refine wp_while_state1 (fun p : BitVec 64 => p) (fun p => h.arena_len.toNat - p.toNat)
    (fun _ m2 => ReorderWInv hp h vs0 F R m2)
    (fun Jp hJp => by rw [wp_jump]; exact hJp 0#64 m1 hm1)
    (fun Jp p m2 ⟨wl2, wr2, hwl2, hwr2, hm2⟩ hJp => ?_)
  rw [Blocks.get_here]; c0_hfast_nogrp_nobound
  · have hp_lt : p.toNat < h.arena_len.toNat := by assumption
    exact hAfter2 p m2 ⟨wl2, wr2, hwl2, hwr2, hm2⟩
  · have hp_lt : p.toNat < h.arena_len.toNat := by assumption
    have hp3_le : p.toNat + 3 ≤ h.arena_len.toNat := by
      have h1 : ¬ h.arena_len.toNat < (p.toNat + (3 : BitVec 64).toNat) % 2 ^ 64 := by assumption
      have h3 : (3 : BitVec 64).toNat = 3 := rfl
      rw [h3, Nat.mod_eq_of_lt (by omega)] at h1; omega
    have hm2_a := arenaScanMem_of_flat hm2
    have hp_ar : p.toNat < vs0.arena.length := by omega
    have hp2_eq : (p + 2#64).toNat = p.toNat + 2 := by
      rw [BitVec.toNat_add, Nat.mod_eq_of_lt (by change p.toNat + 2 < _; omega)]; rfl
    have hp2_ar : p.toNat + 2 < vs0.arena.length := by omega
    refine wp_ld32 (by fperm [ArenaScanMem] hm2_a) rfl hp_ar ?_; c0_hfast_nogrp_nobound
    refine wp_ld32 (by fperm [ArenaScanMem] hm2_a) hp2_eq hp2_ar ?_; c0_hfast_nogrp_nobound
    refine wp_join0 (fun m3 => AWInv m3)
      (fun _ m3 ⟨wl3, wr3, hwl3, hwr3, hm3_a⟩ => by
        rw [Blocks.get_here]; c0_hfast_nogrp_nobound
        have hm3 := flat_of_arenaScanMem hm3_a
        refine wp_call_of_spec _ _
          (call_arena_next (F := F) (R := R) hArenaNext hok hm3 fun np => ?_)
        c0_hfast_nogrp_nobound
        · exact hAfter2 p m3 ⟨wl3, wr3, hwl3, hwr3, hm3⟩
        · have hnp := bv32_zext64_toNat np
          exact hJp (np.setWidth 64) m3 (by omega) ⟨wl3, wr3, hwl3, hwr3, hm3⟩)
      (fun _ hJcl => ?_)
    c0_hfast_nogrp_nobound
    · have hcl_le : (vs0.arena[p.toNat + 2]'hp2_ar).toNat ≤ h.arena_len.toNat - (p.toNat + 3) :=
        arena_clen_le hp3_le halen_lt (vs0.arena[p.toNat + 2]'hp2_ar).isLt (by assumption)
      let clen := (vs0.arena[p.toNat + 2]'hp2_ar).toNat
      have hcl_lt : clen < 2 ^ 32 := (vs0.arena[p.toNat + 2]'hp2_ar).isLt
      refine wp_while_break_state
        (fun st : Bool × BitVec 64 × BitVec 64 => (st.1, st.2.1, st.2.2, ()))
        (fun _ ms => m2 = ms)
        (fun st : BitVec 64 × BitVec 64 => (st.1, st.2, ()))
        (fun st => clen - st.2.toNat) (fun st ms => st.2.toNat ≤ clen ∧ m2 = ms) ?_ ?_ ?_
      · rintro B ⟨sat, sz, ci⟩ ms rfl; rw [Blocks.get_here]
        refine wp_join_group (ts := [i64, i64]) (fun _ mw => AWInv mw)
          (fun _ _ mw hmw => by rw [Blocks.get_here]; exact hJcl mw hmw)
          (fun _ hJif => ?_)
        c0_hfast_nogrp_nobound
        · exact hJif _ m2 ⟨wl2, wr2, hwl2, hwr2, hm2_a⟩
        · refine wp_join_group (ts := [i64]) (fun _ ms' => m2 = ms')
            (fun _ ⟨sz', ⟨⟩⟩ ms' hmeq => by
              subst hmeq; rw [Blocks.get_here]; c0_hfast_nogrp_nobound
              refine wp_while_state1 (fun ci : BitVec 64 => ci) (fun ci => clen - ci.toNat)
                (fun ci mw => ci.toNat ≤ clen ∧ AWInv mw)
                (fun Jw hJw => by
                  rw [wp_jump]; exact hJw 0#64 m2 ⟨Nat.zero_le _, wl2, wr2, hwl2, hwr2, hm2_a⟩)
                (fun Jw ci mw ⟨hci_le, wlW, wrW, hwlW, hwrW, hmW⟩ hJw => ?_)
              rw [Blocks.get_here]; c0_hfast_nogrp_nobound
              · have hci_lt : ci.toNat < clen := arena_ci_lt hcl_lt hc
                have hp3 : (p + 3#64).toNat = p.toNat + 3 := by
                  rw [BitVec.toNat_add]; change (p.toNat + 3) % 2 ^ 64 = _
                  exact Nat.mod_eq_of_lt (by omega)
                have hp3ci : (p + 3#64 + ci).toNat = p.toNat + 3 + ci.toNat := by
                  rw [BitVec.toNat_add, hp3, Nat.mod_eq_of_lt (by omega)]
                have hp3ci_ar : p.toNat + 3 + ci.toNat < vs0.arena.length := by omega
                refine wp_ld32 (by fperm [ArenaScanMem] hmW) hp3ci hp3ci_ar ?_
                c0_hfast_nogrp_nobound
                refine wp_join0 (fun mw' => AWInv mw')
                  (fun _ mw' hmw' => by
                    rw [Blocks.get_here, wp_let_add_eq, wp_jump]
                    have hci1 : (ci + 1#64).toNat = ci.toNat + 1 := bv64_add1_toNat (by omega)
                    exact hJw (ci + 1#64) mw' (by omega) ⟨by omega, hmw'⟩)
                  (fun _ hJl => ?_)
                c0_hfast_nogrp_nobound
                · have hlit_lt : (vs0.arena[p.toNat + 3 + ci.toNat]'hp3ci_ar).toNat <
                      2 * h.cur_vars.toNat := by
                    have h1 : (vs0.arena[p.toNat + 3 + ci.toNat]'hp3ci_ar).toNat % 2 ^ 64 <
                        (h.cur_vars <<< (1 : Nat)).toNat := hc
                    rw [hnlits, Nat.mod_eq_of_lt (by
                      have := (vs0.arena[p.toNat + 3 + ci.toNat]'hp3ci_ar).isLt; omega)] at h1
                    exact h1
                  have hav_idx : ((vs0.arena[p.toNat + 3 + ci.toNat]'hp3ci_ar >>> 1#32).setWidth
                      64).toNat = (vs0.arena[p.toNat + 3 + ci.toNat]'hp3ci_ar).toNat / 2 := by
                    rw [bv32_zext64_toNat]; exact Common.bv32_lshr1_toNat _
                  have hav_wl : (vs0.arena[p.toNat + 3 + ci.toNat]'hp3ci_ar).toNat / 2 <
                      wlW.length := by rw [hwlW]; omega
                  have hav_wr : (vs0.arena[p.toNat + 3 + ci.toNat]'hp3ci_ar).toNat / 2 <
                      wrW.length := by rw [hwrW]; omega
                  refine wp_join0 (fun mw' => AWInv mw')
                    (fun _ mw' hmw' => by rw [Blocks.get_here]; exact hJl mw' hmw')
                    (fun _ hJlr => ?_)
                  c0_hfast_nogrp_nobound
                  · refine wp_ld64 (by fperm [ArenaScanMem] hmW) hav_idx hav_wl ?_
                    refine wp_call_of_spec _ _ (hAdd _ mw _ X fun nw => ?_)
                    refine wp_st64 (by fperm [ArenaScanMem] hmW) hav_idx hav_wl
                      fun m_wl hm_wl => ?_; c0_hfast_nogrp_nobound
                    exact hJlr m_wl ⟨_, wrW, (List.length_set ..).trans hwlW, hwrW,
                      by fperm [ArenaScanMem] hm_wl⟩
                  · refine wp_ld64 (by fperm [ArenaScanMem] hmW) hav_idx hav_wr ?_
                    refine wp_call_of_spec _ _ (hAdd _ mw _ X fun nw => ?_)
                    refine wp_st64 (by fperm [ArenaScanMem] hmW) hav_idx hav_wr
                      fun m_wr hm_wr => ?_; c0_hfast_nogrp_nobound
                    exact hJlr m_wr ⟨wlW, _, hwlW, (List.length_set ..).trans hwrW,
                      by fperm [ArenaScanMem] hm_wr⟩
                · exact hJl mw ⟨wlW, wrW, hwlW, hwrW, hmW⟩
              · exact hJif _ mw ⟨wlW, wrW, hwlW, hwrW, hmW⟩)
            (fun _ hJsz => by c0_hfast_nogrp_nobound <;> exact hJsz _ m2 rfl)
        · exact hJif _ m2 ⟨wl2, wr2, hwl2, hwr2, hm2_a⟩
      · rintro B L ⟨sz, ci⟩ ms hB hL ⟨hci_le, rfl⟩
        rw [Blocks.get_here]; dsimp only at hci_le; c0_hfast_nogrp_nobound
        · have hci_lt : ci.toNat < clen := arena_ci_lt hcl_lt hc
          have hp3 : (p + 3#64).toNat = p.toNat + 3 := by
            rw [BitVec.toNat_add]; change (p.toNat + 3) % 2 ^ 64 = _
            exact Nat.mod_eq_of_lt (by omega)
          have hp3ci : (p + 3#64 + ci).toNat = p.toNat + 3 + ci.toNat := by
            rw [BitVec.toNat_add, hp3, Nat.mod_eq_of_lt (by omega)]
          have hp3ci_ar : p.toNat + 3 + ci.toNat < vs0.arena.length := by omega
          refine wp_ld32 (by fperm [ArenaScanMem] hm2_a) hp3ci hp3ci_ar ?_; c0_hfast_nogrp_nobound
          refine wp_join_group (ts := [Ty.bool, i64]) (fun _ ms' => m2 = ms')
            (fun _ ⟨_, sz', ⟨⟩⟩ ms' hmeq => by
              subst hmeq; rw [Blocks.get_here, wp_let_add_eq, wp_jump]
              have hci1 : (ci + 1#64).toNat = ci.toNat + 1 := bv64_add1_toNat (by omega)
              exact hL ⟨sz', ci + 1#64⟩ m2 (by dsimp only; omega) ⟨by dsimp only; omega, rfl⟩)
            (fun _ hJv => ?_)
          c0_hfast_nogrp_nobound
          · have hlit_lt : (vs0.arena[p.toNat + 3 + ci.toNat]'hp3ci_ar).toNat <
                vs0.values.length := by
              have h1 : (vs0.arena[p.toNat + 3 + ci.toNat]'hp3ci_ar).toNat % 2 ^ 64 <
                  (h.cur_vars <<< (1 : Nat)).toNat := hc
              rw [hnlits, Nat.mod_eq_of_lt (by
                have := (vs0.arena[p.toNat + 3 + ci.toNat]'hp3ci_ar).isLt; omega)] at h1
              omega
            refine wp_ld8 (by fperm [ArenaScanMem] hm2_a) (bv32_zext64_toNat _) hlit_lt ?_
            c0_hfast_nogrp_nobound
            · exact hB ⟨true, sz, ci⟩ m2 rfl
            · refine wp_join_group (ts := [i64]) (fun _ ms' => m2 = ms')
                (fun _ ⟨sz', ⟨⟩⟩ ms' hmeq => by
                  subst hmeq; rw [Blocks.get_here]; c0_hfast_nogrp_nobound
                  exact hJv (false, sz', ()) m2 rfl)
                (fun _ hJinc => by c0_hfast_nogrp_nobound <;> exact hJinc _ m2 rfl)
          · exact hJv (false, sz, ()) m2 rfl
        · exact hB ⟨false, sz, ci⟩ m2 rfl
      · intro B L _ hL; exact hL ⟨0#64, 0#64⟩ m2 ⟨Nat.zero_le _, rfl⟩
    · exact hJcl m2 ⟨wl2, wr2, hwl2, hwr2, hm2_a⟩
    · exact hJcl m2 ⟨wl2, wr2, hwl2, hwr2, hm2_a⟩
  · exact hAfter2 p m2 ⟨wl2, wr2, hwl2, hwr2, hm2⟩

end LeanQbe.T.Examples.Kissat.Proofs.Reorder
