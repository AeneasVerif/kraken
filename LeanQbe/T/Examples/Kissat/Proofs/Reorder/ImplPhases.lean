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

namespace LeanQbe.T.Examples.Kissat.Proofs.Reorder
open Std.ExtHashMap LeanQbe.T LeanQbe.T.FC LeanQbe.T.FC.Ext
open scoped LeanQbe.T.FC
open LeanQbe.T.Examples.Kissat.Spec LeanQbe.T.Examples.Kissat.Spec.Arena
open LeanQbe.T.Examples.Kissat.Spec.Float64 LeanQbe.T.Examples.Kissat.Spec.Heap
open LeanQbe.T.Examples.Kissat.Spec.Reorder LeanQbe.T.Examples.Kissat.Src.Reorder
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
private c0_subexpr! reorderFocusRelinkSub from reorderFocusSub at [body 0, to_jnz, jnzF, body 0]
private c0_subexpr! reorderStableBuildSub from reorderStableSub at
  [to_group, body 0, to_jnz, jnzF, entry, to_jnz, jnzT, to_group]
private c0_subexpr! reorderStableExtractSub from reorderStableBuildSub at [body 0, to_jnz, jnzF]
private c0_subexpr! reorderStableExtractSiftSub from reorderStableExtractSub at
  [body 0, to_jnz, jnzT, to_group]
private c0_subexpr! reorderStableSiftBodySub from reorderStableExtractSiftSub at [entry, body 0]
/-- Sub-expression of Loop 2 (`while (p < alen)`), parameterized by break target `J_after2`. -/
public noncomputable abbrev reorderArenaExpr (hp : BitVec 64) (h : FullHdr)
    (J_after2 : Cont [i64]) : Expr Val Cont [i64] :=
  reorderArenaSub hp (h.cur_vars <<< (1 : Nat)) h.arena_len
    h.values h.arena h.tarjan_mark h.tarjan_reach (J_after2, ())
/-- Sub-expression of the `stable != 0` branch. -/
public noncomputable abbrev reorderStableExpr (hp : BitVec 64) (h : FullHdr) :
    Expr Val Cont [i64] := reorderStableSub hp h.cur_vars h.flags h.wsort h.tarjan_mark
/-- Sub-expression of the `stable == 0` (focused) branch. -/
public noncomputable abbrev reorderFocusExpr (hp : BitVec 64) (h : FullHdr) :
    Expr Val Cont [i64] := reorderFocusSub hp h.cur_vars h.flags h.wsort
private noncomputable abbrev reorderFocusRelinkExpr (hp : BitVec 64) (h : FullHdr) (n : BitVec 64) :
    Expr Val Cont [i64] := reorderFocusRelinkSub hp h.wsort n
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
private theorem nat_div2_ge {a b : Nat} (h : 2 * a ≤ b) : a ≤ b / 2 :=
  (Nat.le_div_iff_mul_le (by decide)).mpr (Nat.mul_comm a 2 ▸ h)
private theorem nat_lt_two_mul_add1 (a : Nat) : a < 2 * a + 1 :=
  Nat.lt_succ_of_le (Nat.le_mul_of_pos_left a (by decide))
private theorem nat_sub1_lt {a : Nat} (h : 0 < a) : a - 1 < a := Nat.sub_lt h (by decide)
private theorem nat_sub1_le {a b : Nat} (h : a ≤ b) : a - 1 ≤ b := Nat.le_trans (Nat.sub_le a 1) h
private theorem nat_sub1_lt_of_le {a b : Nat} (hp : 0 < a) (h : a ≤ b) : a - 1 < b :=
  Nat.lt_of_lt_of_le (nat_sub1_lt hp) h
private theorem nat_sub_lt_sub_succ {a b : Nat} (h : a < b) : b - (a + 1) < b - a :=
  Nat.sub_lt_sub_left h (Nat.lt_succ_self a)
private theorem nat_lt63_of_lt29 {a : Nat} (h : a < 2 ^ 29) : a < 2 ^ 63 := Nat.lt_trans h (by
  decide)
private theorem nat_add_lt64_of_lt32 {a b : Nat} (ha : a < 2 ^ 32) (hb : b < 2 ^ 32) :
    a + b < 2 ^ 64 := Nat.lt_trans (Nat.add_lt_add ha hb) (by decide)
private theorem nat_2mul_add2_lt63 {a : Nat} (h : a < 2 ^ 29) : 2 * a + 2 < 2 ^ 63 :=
  Nat.lt_trans (Nat.add_lt_add_right (Nat.mul_lt_mul_of_pos_left h (by decide : 0 < 2)) 2)
    (by decide)
private theorem wp_ld_hdr64 {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64} {h : FullHdr} {p :
    BitVec 64} {R : Mem 64 → Prop} {off : Nat} {val : BitVec 64} {k : Val i64 → Expr Val Cont [i64]}
    (hoff : off + 8 ≤ 1152) (hslice : (h.toBytes.drop off).take 8 = Int.toBytes 8 val.toInt) (hm :
    (Eq (h.At p) ⋆ R) m) (hk : wp Γ Q X (k val) m) : wp Γ Q X (.load i64 (.var (p + BitVec.ofNat 64
    off)) k) m := by
  have hblen := FullHdr.toBytes_length h
  have hsp := bytes_slice p h.toBytes off 8 (hblen.symm ▸ hoff) (hblen.symm ▸ (by decide))
  rw [hslice] at hsp; have hm1 : (bytes p h.toBytes ⋆ R) m := hm
  rw [hsp, sep_assoc] at hm1; exact wp_load_of (loadVal_cell64 hm1) hk
private theorem wp_ld8 {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    {a i : BitVec 64} {xs : List (BitVec 8)} {R : Mem 64 → Prop} {idx : Nat}
    {k : Val i8 → Expr Val Cont [i64]}
    (hm : (array (t := i8) a xs ⋆ R) m) (hidx : i.toNat = idx) (hi : idx < xs.length)
    (hk : wp Γ Q X (k (xs[idx]'hi)) m) :
    wp Γ Q X (.load i8 (.var (a + i)) k) m := by
  have hi' : i.toNat < xs.length := hidx ▸ hi; have hld := c0_load_array8 hm hi'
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
private theorem wp_ld64 {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64} {a i : BitVec 64} {xs :
    List (BitVec 64)} {R : Mem 64 → Prop} {idx : Nat} {k : Val i64 → Expr Val Cont [i64]} (hm :
    (array64 a xs ⋆ R) m) (hidx : i.toNat = idx) (hi : idx < xs.length) (hk : wp Γ Q X (k
    (xs[idx]'hi)) m) : wp Γ Q X (.load i64 (.var (a + i * 8#64)) k) m := by
  have hi' : i.toNat < xs.length := hidx ▸ hi; have hld := c0_load_array64 hm hi'
  have hget : xs[i.toNat]'hi' = xs[idx]'hi := by congr 1
  rw [hget] at hld; exact wp_load_of hld hk
private theorem wp_st32 {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    {a i : BitVec 64} {v : Arg Val i32} {xs : List (BitVec 32)} {R : Mem 64 → Prop} {idx : Nat}
    {k : Expr Val Cont [i64]}
    (hm : (array (t := i32) a xs ⋆ R) m) (hidx : i.toNat = idx) (hi : idx < xs.length)
    (hk : ∀ m', (array (t := i32) a (xs.set idx v.val) ⋆ R) m' → wp Γ Q X k m') :
    wp Γ Q X (.store (t := i32) v (.var (a + i * 4#64)) k) m :=
  let hst := c0_store_array (t := i32) v.val hm (hidx ▸ hi) rfl (by decide)
  ⟨hst.1, hk _ (hidx ▸ hst.2)⟩
private theorem wp_st64 {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64} {a i : BitVec 64} {v :
    Arg Val i64} {xs : List (BitVec 64)} {R : Mem 64 → Prop} {idx : Nat} {k : Expr Val Cont [i64]}
    (hm : (array64 a xs ⋆ R) m) (hidx : i.toNat = idx) (hi : idx < xs.length) (hk : ∀ m', (array64 a
    (xs.set idx v.val) ⋆ R) m' → wp Γ Q X k m') : wp Γ Q X (.store (t := i64) v (.var (a + i *
    8#64)) k) m :=
  let hst := c0_store_array64 v.val hm (hidx ▸ hi)
  ⟨hst.1, hk _ (hidx ▸ hst.2)⟩

/-! ## 2. Compact 3-Array Sift Helper & Stable-Mode Branch (`reorder_stable_wp`) -/
private abbrev SiftMem (wsortPtr tmkPtr scPtr : BitVec 64) (ws : List (BitVec 32))
    (wl sc : List (BitVec 64)) (Rs : Mem 64 → Prop) : Mem 64 → Prop :=
  array (t := i32) wsortPtr ws ⋆ (array64 tmkPtr wl ⋆ (array64 scPtr sc ⋆ Rs))
private def SiftRestMem (hp : BitVec 64) (hHdr h : FullHdr) (vs0 : ArrVals)
    (qp qn qs : List (BitVec 32)) (wr : List (BitVec 64)) (hpA psA : List (BitVec 32))
    (F : ReorderExtraFrame) (R : Mem 64 → Prop) : Mem 64 → Prop :=
  Eq (hHdr.At hp) ⋆ array (t := i8) h.values vs0.values ⋆ array (t := i32) h.flags vs0.flags ⋆
    array (t := i32) h.arena vs0.arena ⋆ array (t := i32) h.watch_vec vs0.watch_vec ⋆
    array (t := i32) h.watch_stk vs0.watch_stk ⋆ array (t := i32) h.q_prev qp ⋆
    array (t := i32) h.q_next qn ⋆ array (t := i32) h.q_stamp qs ⋆
    array64 h.tarjan_reach wr ⋆ array (t := i32) h.heap hpA ⋆ array (t := i32) h.pos psA ⋆
    F hp hHdr ⋆ R
private theorem siftMem_of_flatHdr {hp : BitVec 64} {hHdr h : FullHdr} {vs0 : ArrVals} {ws qp qn qs
    : List (BitVec 32)} {wl wr sc : List (BitVec 64)} {hpA psA : List (BitVec 32)} {F :
    ReorderExtraFrame} {R : Mem 64 → Prop} {m : Mem 64} (hm : (ReorderFlatMemHdr hp hHdr h
    vs0.values vs0.flags vs0.arena vs0.watch_vec vs0.watch_stk ws qp qn qs wl wr sc hpA psA ⋆ F hp
    hHdr ⋆ R) m) : SiftMem h.wsort h.tarjan_mark h.score ws wl sc (SiftRestMem hp hHdr h vs0 qp qn
    qs wr hpA psA F R) m := by
  fperm [SiftMem, SiftRestMem, ReorderFlatMemHdr] hm
private theorem flatHdr_of_siftMem {hp : BitVec 64} {hHdr h : FullHdr} {vs0 : ArrVals} {ws qp qn qs
    : List (BitVec 32)} {wl wr sc : List (BitVec 64)} {hpA psA : List (BitVec 32)} {F :
    ReorderExtraFrame} {R : Mem 64 → Prop} {m : Mem 64} (hm : SiftMem h.wsort h.tarjan_mark h.score
    ws wl sc (SiftRestMem hp hHdr h vs0 qp qn qs wr hpA psA F R) m) : (ReorderFlatMemHdr hp hHdr h
    vs0.values vs0.flags vs0.arena vs0.watch_vec vs0.watch_stk ws qp qn qs wl wr sc hpA psA ⋆ F hp
    hHdr ⋆ R) m := by
  fperm [SiftMem, SiftRestMem, ReorderFlatMemHdr] hm
private def SiftInvB (wsortPtr tmkPtr scPtr : BitVec 64) (wsLen nNat cvNat : Nat) (wl sc : List
    (BitVec 64)) (Rs : Mem 64 → Prop) (st : BitVec 64 × List (BitVec 32)) (m1 : Mem 64) : Prop :=
  st.2.length = wsLen ∧ WsortBounded st.2 nNat cvNat ∧
    SiftMem wsortPtr tmkPtr scPtr st.2 wl sc Rs m1
/-- Shared single-iteration WP proof for the inline max-heap sift loop body used in both
`build_heap` (`bound = n_s`) and `extract_max` (`bound = e1`). Operates purely on the 3-array
`SiftMem` footprint. -/
private theorem reorder_stable_sift_body_wp {Γ : Env} {Q : Post [i64]} {X : XPost} {wsortPtr tmkPtr
    scPtr bound root : BitVec 64} {wsLen nNat cvNat : Nat} {wl sc : List (BitVec 64)} {ws1 : List
    (BitVec 32)} {Rs : Mem 64 → Prop} {B L : Cont [i64]} {m1 : Mem 64} (hcv_lt : cvNat < 2 ^ 29)
    (hws_ge : cvNat ≤ wsLen) (hwl_ge : cvNat ≤ wl.length) (hsc_ge : cvNat ≤ sc.length) (hbound_le :
    bound.toNat ≤ nNat) (hn_le : nNat ≤ cvNat) (hroot : root.toNat < bound.toNat) (hws1 : ws1.length
    = wsLen) (hwb1 : WsortBounded ws1 nNat cvNat) (hm1 : SiftMem wsortPtr tmkPtr scPtr ws1 wl sc Rs
    m1) (hB : ∀ st m', SiftInvB wsortPtr tmkPtr scPtr wsLen nNat cvNat wl sc Rs st m' → B (st.1, ())
    m') (hL : ∀ st m', bound.toNat - st.1.toNat < bound.toNat - root.toNat → (st.1.toNat <
    bound.toNat ∧ SiftInvB wsortPtr tmkPtr scPtr wsLen nNat cvNat wl sc Rs st m') → L (st.1, ()) m')
    : wp Γ Q X (reorderStableSiftBodySub wsortPtr tmkPtr scPtr bound (B, ()) (L, ()) root) m1 := by
  have hbound_cv : bound.toNat ≤ cvNat := Nat.le_trans hbound_le hn_le
  have hroot_cv : root.toNat < cvNat := Nat.lt_of_lt_of_le hroot hbound_cv
  have hroot_29 : root.toNat < 2 ^ 29 := Nat.lt_trans hroot_cv hcv_lt
  have h2r2_63 : 2 * root.toNat + 2 < 2 ^ 63 := nat_2mul_add2_lt63 hroot_29
  have hsh_root : (root <<< BitVec.signExtend 64 1#32).toNat = 2 * root.toNat :=
    bv64_shl1_bv_toNat (Nat.lt_trans (Nat.lt_of_succ_lt (Nat.lt_of_succ_lt h2r2_63)) (by decide))
  have hch_eq : ((root <<< BitVec.signExtend 64 1#32) + 1#64).toNat = 2 * root.toNat + 1 := by
    rw [bv64_add1_toNat (hsh_root.symm ▸ Nat.lt_of_succ_lt (Nat.lt_of_succ_lt h2r2_63)), hsh_root]
  have hrch_eq : ((root <<< BitVec.signExtend 64 1#32) + 1#64 + 1#64).toNat =
      2 * root.toNat + 2 := by
    rw [bv64_add1_toNat (hch_eq.symm ▸ Nat.lt_of_succ_lt h2r2_63), hch_eq]
  have hroot_ws : root.toNat < ws1.length := hws1.symm ▸ Nat.lt_of_lt_of_le hroot_cv hws_ge
  have hbv_lt : (ws1[root.toNat]'hroot_ws).toNat < cvNat :=
    wb_get hwb1 (Nat.lt_of_lt_of_le hroot hbound_le) hroot_ws
  have hmWs : (array (t := i32) wsortPtr ws1 ⋆ (array64 tmkPtr wl ⋆ (array64 scPtr sc ⋆ Rs))) m1 :=
    hm1
  have hmWl : (array64 tmkPtr wl ⋆ (array (t := i32) wsortPtr ws1 ⋆ array64 scPtr sc ⋆ Rs)) m1 := by
    fperm [SiftMem] hm1
  have hmSc : (array64 scPtr sc ⋆ (array (t := i32) wsortPtr ws1 ⋆ array64 tmkPtr wl ⋆ Rs)) m1 := by
    fperm [SiftMem] hm1
  let ch := (root <<< BitVec.signExtend 64 1#32) + 1#64
  dsimp only [reorderStableSiftBodySub]; c0_hfast_nogrp_nobound
  · exact hB ⟨root, ws1⟩ m1 ⟨hws1, hwb1, hm1⟩
  · have hch_lt : 2 * root.toNat + 1 < bound.toNat := by
      have h1 : ¬ bound.toNat ≤ ch.toNat := by assumption
      dsimp only [ch] at h1; rw [hch_eq] at h1; exact Nat.lt_of_not_ge h1
    have hch_ws : 2 * root.toNat + 1 < ws1.length :=
      hws1.symm ▸ Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le hch_lt hbound_cv) hws_ge
    have hcv1_lt : (ws1[2 * root.toNat + 1]'hch_ws).toNat < cvNat :=
      wb_get hwb1 (Nat.lt_of_lt_of_le hch_lt hbound_le) hch_ws
    refine wp_ld32 hmWs rfl hroot_ws ?_; c0_hfast_nogrp_nobound
    refine wp_ld64 hmWl (bv32_zext64_toNat _) (Nat.lt_of_lt_of_le hbv_lt hwl_ge) ?_
    c0_hfast_nogrp_nobound
    refine wp_ld64 hmSc (bv32_zext64_toNat _) (Nat.lt_of_lt_of_le hbv_lt hsc_ge) ?_
    c0_hfast_nogrp_nobound
    refine wp_ld32 hmWs hch_eq hch_ws ?_; c0_hfast_nogrp_nobound
    refine wp_ld64 hmWl (bv32_zext64_toNat _) (Nat.lt_of_lt_of_le hcv1_lt hwl_ge) ?_
    c0_hfast_nogrp_nobound
    refine wp_ld64 hmSc (bv32_zext64_toNat _) (Nat.lt_of_lt_of_le hcv1_lt hsc_ge) ?_
    c0_hfast_nogrp_nobound
    refine wp_join_group (ts := [i64, i32, i64, i64])
      (fun xs m' => m1 = m' ∧ (xs.1 = root ∨ xs.1 = ch) ∧
        xs.1.toNat < bound.toNat ∧ xs.2.1.toNat < cvNat) ?_ ?_
    · intro _ xs m' hxs
      rcases xs with ⟨best1, bv1, bw1, bs1, ⟨⟩⟩; rcases hxs with ⟨rfl, hx_eq, hx_lt, hxv_lt⟩
      rw [Blocks.get_here]; dsimp only at hx_eq hx_lt hxv_lt; c0_hfast_nogrp_nobound
      refine wp_join_group (ts := [i64, i32])
        (fun ys m'' => m1 = m'' ∧ (ys.1 = root ∨ ys.1 = ch ∨ ys.1 = ch + 1#64) ∧
          ys.1.toNat < bound.toNat ∧ ys.2.1.toNat < cvNat) ?_ ?_
      · intro _ ys m'' hys
        rcases ys with ⟨best2, bv2, ⟨⟩⟩; rcases hys with ⟨rfl, hy_eq, hy_lt, hyv_lt⟩
        rw [Blocks.get_here]; dsimp only at hy_eq hy_lt hyv_lt; c0_hfast_nogrp_nobound
        · exact hB ⟨root, ws1⟩ m1 ⟨hws1, hwb1, hm1⟩
        · have hne : best2 ≠ root := hc
          have hgt : root.toNat < best2.toNat := by
            rcases hy_eq with h0 | h0 | h0
            · exact absurd h0 hne
            · subst h0; dsimp only [ch]; rw [hch_eq]; exact nat_lt_two_mul_add1 _
            · subst h0; dsimp only [ch]; rw [hrch_eq]
              exact Nat.lt_succ_of_lt (nat_lt_two_mul_add1 _)
          have hbest2_ws : best2.toNat < ws1.length :=
            hws1.symm ▸ Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le hy_lt hbound_cv) hws_ge
          refine wp_ld32 hmWs rfl hroot_ws ?_; c0_hfast_nogrp_nobound
          refine wp_st32 hmWs rfl hroot_ws fun m2 hm2 => ?_
          c0_hfast_nogrp_nobound
          refine wp_st32 hm2 rfl ((List.length_set ..).symm ▸ hbest2_ws) fun m3 hm3 => ?_
          c0_hfast_nogrp_nobound
          exact hL ⟨best2, (ws1.set root.toNat bv2).set best2.toNat (ws1[root.toNat]'hroot_ws)⟩
            m3 (Nat.sub_lt_sub_left hroot hgt)
            ⟨hy_lt, by simp [hws1], wb_swap hwb1 hyv_lt hbv_lt, hm3⟩
      · intro _ hJ2; c0_hfast_nogrp_nobound
        · have hrch_lt : 2 * root.toNat + 2 < bound.toNat := by
            have h2 : ((root <<< (1 : Nat)).toNat + (1 : BitVec 64).toNat +
                (1 : BitVec 64).toNat) % 2 ^ 64 < bound.toNat := by assumption
            have h1b : (1 : BitVec 64).toNat = 1 := rfl
            have hsh : (root <<< (1 : Nat)).toNat = 2 * root.toNat :=
              bv64_shl1_lt63_toNat (Nat.lt_trans hroot_29 (by decide))
            rw [hsh, h1b, Nat.mod_eq_of_lt (Nat.lt_trans h2r2_63 (by decide))] at h2; exact h2
          have hrch_ws : 2 * root.toNat + 2 < ws1.length :=
            hws1.symm ▸ Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le hrch_lt hbound_cv) hws_ge
          have hrv_lt : (ws1[2 * root.toNat + 2]'hrch_ws).toNat < cvNat :=
            wb_get hwb1 (Nat.lt_of_lt_of_le hrch_lt hbound_le) hrch_ws
          refine wp_ld32 hmWs hrch_eq hrch_ws ?_; c0_hfast_nogrp_nobound
          refine wp_ld64 hmWl (bv32_zext64_toNat _) (Nat.lt_of_lt_of_le hrv_lt hwl_ge) ?_
          c0_hfast_nogrp_nobound
          refine wp_ld64 hmSc (bv32_zext64_toNat _) (Nat.lt_of_lt_of_le hrv_lt hsc_ge) ?_
          c0_hfast_nogrp_nobound
          refine wp_join_group (ts := [i64, i32])
            (fun zs m'' => m1 = m'' ∧ (zs.1 = root ∨ zs.1 = ch ∨ zs.1 = ch + 1#64) ∧
              zs.1.toNat < bound.toNat ∧ zs.2.1.toNat < cvNat)
            (fun _ zs m'' hzs => by
              rcases hzs with ⟨rfl, hz⟩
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
private theorem reorder_stable_extract_sift_wp {Γ : Env} {Q : Post [i64]} {X : XPost} {F :
    ReorderExtraFrame} {hp scinc' n_s e e1 : BitVec 64} {h : FullHdr} {vs0 : ArrVals} {R : Mem 64 →
    Prop} {wl4 wr4 sc1 : List (BitVec 64)} {ws4 : List (BitVec 32)} {Je : Cont [i64]} {m4 : Mem 64}
    (hok : ReorderOk h vs0) (hn_le : n_s.toNat ≤ h.cur_vars.toNat) (he_le : e.toNat ≤ n_s.toNat)
    (he_gt1 : 1 < e.toNat) (he1_eq : e1 = e - 1#64) (hwl4 : wl4.length = vs0.tarjan_mark.length / 2)
    (hsc1 : sc1.length = vs0.score.length) (hws4 : ws4.length = vs0.wsort.length) (hwb4 :
    WsortBounded ws4 n_s.toNat h.cur_vars.toNat) (hm4 : (ReorderFlatMemHdr hp (h.set_scinc scinc') h
    vs0.values vs0.flags vs0.arena vs0.watch_vec vs0.watch_stk ws4 vs0.q_prev vs0.q_next vs0.q_stamp
    wl4 wr4 sc1 vs0.heap vs0.pos ⋆ F hp (h.set_scinc scinc') ⋆ R) m4) (hJe : ∀ (st' : BitVec 64)
    (m'' : Mem 64), st'.toNat < e.toNat → (st'.toNat ≤ n_s.toNat ∧ ∃ ws3 : List (BitVec 32),
    ws3.length = vs0.wsort.length ∧ WsortBounded ws3 n_s.toNat h.cur_vars.toNat ∧ (ReorderFlatMemHdr
    hp (h.set_scinc scinc') h vs0.values vs0.flags vs0.arena vs0.watch_vec vs0.watch_stk ws3
    vs0.q_prev vs0.q_next vs0.q_stamp wl4 wr4 sc1 vs0.heap vs0.pos ⋆ F hp (h.set_scinc scinc') ⋆ R)
    m'') → Je (st', ()) m'') : wp Γ Q X (reorderStableExtractSiftExpr hp h e1 Je) m4 := by
  have hcv_lt := hok.cur_vars_lt; have hws_len := hok.wsort_len
  have htmk_len := hok.tmk_len; have hsc_len := hok.score_len
  have he_pos : 0 < e.toNat := Nat.lt_trans (by decide) he_gt1
  have he1_toNat : e1.toNat = e.toNat - 1 := by subst he1_eq; exact bv64_sub1_toNat he_pos
  have hwl_ge : h.cur_vars.toNat ≤ wl4.length := hwl4.symm ▸ nat_div2_ge htmk_len
  have hsc_ge : h.cur_vars.toNat ≤ sc1.length := hsc1.symm ▸ hsc_len
  let Rs := SiftRestMem hp (h.set_scinc scinc') h vs0 vs0.q_prev vs0.q_next vs0.q_stamp
    wr4 vs0.heap vs0.pos F R
  let InvB := SiftInvB h.wsort h.tarjan_mark h.score vs0.wsort.length n_s.toNat
    h.cur_vars.toNat wl4 sc1 Rs
  dsimp only [reorderStableExtractSiftExpr, reorderStableExtractSiftSub]
  refine wp_while_break_state
    (fun st : BitVec 64 × List (BitVec 32) => (st.1, ())) InvB
    (fun st => (st.1, ())) (fun st => e1.toNat - st.1.toNat)
    (fun st m1 => st.1.toNat < e1.toNat ∧ InvB st m1) ?_ ?_ ?_
  · intro B st m1 hst; rcases st with ⟨_, ws1⟩; rcases hst with ⟨hws1, hwb1, hm1⟩
    rw [Blocks.get_here, wp_jump]
    exact hJe e1 m1 (he1_toNat.symm ▸ nat_sub1_lt he_pos)
      ⟨he1_toNat.symm ▸ nat_sub1_le he_le, ws1, hws1, hwb1, flatHdr_of_siftMem hm1⟩
  · intro B L st m1 hB hL hst
    rcases st with ⟨root, ws1⟩; rcases hst with ⟨hroot, hws1, hwb1, hm1⟩
    rw [Blocks.get_here]
    exact reorder_stable_sift_body_wp hcv_lt hws_len hwl_ge hsc_ge
      (he1_toNat.symm ▸ nat_sub1_le he_le) hn_le hroot hws1 hwb1 hm1 hB hL
  · intro B L _ hL
    exact hL ⟨0#64, ws4⟩ m4
      ⟨by dsimp only; rw [he1_toNat]; exact Nat.sub_pos_of_lt he_gt1, hws4, hwb4,
        siftMem_of_flatHdr hm4⟩
/-- Independent WP proof of the `extract_max` loop inside `stable != 0`. -/
private theorem reorder_stable_extract_wp {Γ : Env} {Q : Post [i64]} {X : XPost} {F :
    ReorderExtraFrame} {hp scinc' n_s : BitVec 64} {h : FullHdr} {vs0 : ArrVals} {R : Mem 64 → Prop}
    {wl4 wr4 sc1 : List (BitVec 64)} {ws2 : List (BitVec 32)} {Jsort : Cont []} {mb : Mem 64} (hok :
    ReorderOk h vs0) (hn_le : n_s.toNat ≤ h.cur_vars.toNat) (hwl4 : wl4.length =
    vs0.tarjan_mark.length / 2) (hsc1 : sc1.length = vs0.score.length) (hws2 : ws2.length =
    vs0.wsort.length) (hwb2 : WsortBounded ws2 n_s.toNat h.cur_vars.toNat) (hmb : (ReorderFlatMemHdr
    hp (h.set_scinc scinc') h vs0.values vs0.flags vs0.arena vs0.watch_vec vs0.watch_stk ws2
    vs0.q_prev vs0.q_next vs0.q_stamp wl4 wr4 sc1 vs0.heap vs0.pos ⋆ F hp (h.set_scinc scinc') ⋆ R)
    mb) (hJsort : ∀ (ws3 : List (BitVec 32)) (me : Mem 64), ws3.length = vs0.wsort.length →
    WsortBounded ws3 n_s.toNat h.cur_vars.toNat → (ReorderFlatMemHdr hp (h.set_scinc scinc') h
    vs0.values vs0.flags vs0.arena vs0.watch_vec vs0.watch_stk ws3 vs0.q_prev vs0.q_next vs0.q_stamp
    wl4 wr4 sc1 vs0.heap vs0.pos ⋆ F hp (h.set_scinc scinc') ⋆ R) me → Jsort () me) : wp Γ Q X
    (reorderStableExtractExpr hp h n_s Jsort) mb := by
  have hws_len := hok.wsort_len; dsimp only [reorderStableExtractExpr, reorderStableExtractSub]
  refine wp_while_state1 (fun e : BitVec 64 => e) (fun e => e.toNat)
    (fun e me => e.toNat ≤ n_s.toNat ∧
      ∃ ws3 : List (BitVec 32), ws3.length = vs0.wsort.length ∧
        WsortBounded ws3 n_s.toNat h.cur_vars.toNat ∧
        (ReorderFlatMemHdr hp (h.set_scinc scinc') h vs0.values vs0.flags vs0.arena
          vs0.watch_vec vs0.watch_stk ws3 vs0.q_prev vs0.q_next vs0.q_stamp
          wl4 wr4 sc1 vs0.heap vs0.pos ⋆ F hp (h.set_scinc scinc') ⋆ R) me)
    (fun Je hJe => by rw [wp_jump]; exact hJe n_s mb ⟨Nat.le_refl _, ws2, hws2, hwb2, hmb⟩)
    (fun Je e me hst hJe => ?_)
  rcases hst with ⟨he_le, ws3, hws3, hwb3, hme⟩
  rw [Blocks.get_here]; c0_hfast_nogrp_nobound
  · have he_gt1 : 1 < e.toNat := hc
    have he_pos : 0 < e.toNat := Nat.lt_trans (by decide) he_gt1; have he1 := bv64_sub1_toNat he_pos
    have hns_ws : n_s.toNat ≤ ws3.length := hws3.symm ▸ Nat.le_trans hn_le hws_len
    have h0_ns : 0 < n_s.toNat := Nat.lt_of_lt_of_le he_pos he_le
    have h0_ws : 0 < ws3.length := Nat.lt_of_lt_of_le h0_ns hns_ws
    have he1_ns : e.toNat - 1 < n_s.toNat := nat_sub1_lt_of_le he_pos he_le
    have he1_ws : e.toNat - 1 < ws3.length := Nat.lt_of_lt_of_le he1_ns hns_ws
    have h0_lt : (ws3[0]'h0_ws).toNat < h.cur_vars.toNat := wb_get hwb3 h0_ns h0_ws
    have he_lt : (ws3[e.toNat - 1]'he1_ws).toNat < h.cur_vars.toNat := wb_get hwb3 he1_ns he1_ws
    have hme_s := siftMem_of_flatHdr hme
    refine wp_ld32 (idx := 0) hme_s rfl h0_ws ?_; c0_hfast_nogrp_nobound
    refine wp_ld32 hme_s he1 he1_ws ?_
    refine wp_st32 (idx := 0) hme_s rfl h0_ws fun m_sw1 hm1 => ?_
    c0_hfast_nogrp_nobound
    refine wp_st32 hm1 he1 ((List.length_set ..).symm ▸ he1_ws) fun m_sw2 hm2 => ?_
    c0_hfast_nogrp_nobound
    exact reorder_stable_extract_sift_wp
      (ws4 := (ws3.set 0 (ws3[e.toNat - 1]'he1_ws)).set (e.toNat - 1) (ws3[0]'h0_ws))
      hok hn_le he_le he_gt1 rfl hwl4 hsc1
      (by simp [hws3]) (wb_swap hwb3 he_lt h0_lt)
      (flatHdr_of_siftMem hm2) hJe
  · exact hJsort ws3 me hws3 hwb3 hme
/-- Independent WP proof of the `build_heap` loop inside `stable != 0` (`n_s > 1`). -/
private theorem reorder_stable_build_wp {Γ : Env} {Q : Post [i64]} {X : XPost} {F :
    ReorderExtraFrame} {hp scinc' n_s : BitVec 64} {h : FullHdr} {vs0 : ArrVals} {R : Mem 64 → Prop}
    {wl4 wr4 sc1 : List (BitVec 64)} {ws1 : List (BitVec 32)} {Jsort : Cont []} {hms : Mem 64} (hok
    : ReorderOk h vs0) (hn_le : n_s.toNat ≤ h.cur_vars.toNat) (hwl4 : wl4.length =
    vs0.tarjan_mark.length / 2) (hsc1 : sc1.length = vs0.score.length) (hws1 : ws1.length =
    vs0.wsort.length) (hwb1 : WsortBounded ws1 n_s.toNat h.cur_vars.toNat) (hms_mem :
    (ReorderFlatMemHdr hp (h.set_scinc scinc') h vs0.values vs0.flags vs0.arena vs0.watch_vec
    vs0.watch_stk ws1 vs0.q_prev vs0.q_next vs0.q_stamp wl4 wr4 sc1 vs0.heap vs0.pos ⋆ F hp
    (h.set_scinc scinc') ⋆ R) hms) (hJsort : ∀ (ws3 : List (BitVec 32)) (me : Mem 64), ws3.length =
    vs0.wsort.length → WsortBounded ws3 n_s.toNat h.cur_vars.toNat → (ReorderFlatMemHdr hp
    (h.set_scinc scinc') h vs0.values vs0.flags vs0.arena vs0.watch_vec vs0.watch_stk ws3 vs0.q_prev
    vs0.q_next vs0.q_stamp wl4 wr4 sc1 vs0.heap vs0.pos ⋆ F hp (h.set_scinc scinc') ⋆ R) me → Jsort
    () me) : wp Γ Q X (reorderStableBuildExpr hp h n_s Jsort) hms := by
  have hcv_lt := hok.cur_vars_lt; have hws_len := hok.wsort_len
  have htmk_len := hok.tmk_len; have hsc_len := hok.score_len
  have hwl_ge : h.cur_vars.toNat ≤ wl4.length := hwl4.symm ▸ nat_div2_ge htmk_len
  have hsc_ge : h.cur_vars.toNat ≤ sc1.length := hsc1.symm ▸ hsc_len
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
    (fun Jb s mb hst hJb => ?_)
  rcases hst with ⟨hs_le, ws2, hws2, hwb2, hmb⟩
  rw [Blocks.get_here]; c0_hfast_nogrp_nobound
  · have hs_pos : 0 < s.toNat := hc
    have hs1_toNat : (s - 1#64).toNat = s.toNat - 1 := bv64_sub1_toNat hs_pos
    refine wp_while_break_state
      (fun st : BitVec 64 × List (BitVec 32) => (st.1, ())) InvB
      (fun st => (st.1, ())) (fun st => n_s.toNat - st.1.toNat)
      (fun st m1 => st.1.toNat < n_s.toNat ∧ InvB st m1) ?_ ?_ ?_
    · intro B st m1 hst; rcases st with ⟨_, ws'⟩; rcases hst with ⟨hws', hwb', hm1⟩
      rw [Blocks.get_here, wp_jump]
      exact hJb (s - 1#64) m1 (hs1_toNat.symm ▸ nat_sub1_lt hs_pos)
        ⟨hs1_toNat.symm ▸ nat_sub1_le hs_le, ws', hws', hwb', flatHdr_of_siftMem hm1⟩
    · intro B L st m1 hB hL hst
      rcases st with ⟨root, ws'⟩; rcases hst with ⟨hroot, hws', hwb', hm1⟩
      rw [Blocks.get_here]
      exact reorder_stable_sift_body_wp hcv_lt hws_len hwl_ge hsc_ge
        (Nat.le_refl _) hn_le hroot hws' hwb' hm1 hB hL
    · intro B L _ hL
      exact hL ⟨s - 1#64, ws2⟩ mb
        ⟨by dsimp only; rw [hs1_toNat]; exact nat_sub1_lt_of_le hs_pos hs_le,
          hws2, hwb2, siftMem_of_flatHdr hmb⟩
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
    (array (t := i32) h.flags vs0.flags ⋆ (array (t := i32) h.wsort ws ⋆
      CollectRestMem hp hHdr h vs0 wl wr sc F R)) m := by
  fperm [CollectRestMem, ReorderFlatMemHdr] hm
private theorem flatHdr_of_collectMem {hp : BitVec 64} {hHdr h : FullHdr} {vs0 : ArrVals}
    {ws : List (BitVec 32)} {wl wr sc : List (BitVec 64)}
    {F : ReorderExtraFrame} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (array (t := i32) h.flags vs0.flags ⋆ (array (t := i32) h.wsort ws ⋆
      CollectRestMem hp hHdr h vs0 wl wr sc F R)) m) :
    (ReorderFlatMemHdr hp hHdr h vs0.values vs0.flags vs0.arena vs0.watch_vec vs0.watch_stk
      ws vs0.q_prev vs0.q_next vs0.q_stamp wl wr sc vs0.heap vs0.pos ⋆ F hp hHdr ⋆ R) m := by
  fperm [CollectRestMem, ReorderFlatMemHdr] hm
/-- Independent WP proof of the `stable != 0` branch of `kissat_reorder_impl`. -/
public theorem reorder_stable_wp {Γ : Env} {Q : Post [i64]} {X : XPost} {F : ReorderExtraFrame} {L :
    ArrVals → Prop} {hp : BitVec 64} {h : FullHdr} {vs0 : ArrVals} {R : Mem 64 → Prop} {wl4 wr4 :
    List (BitVec 64)} {m4 : Mem 64} (hAdd : Γ.Has "f64u_add" f64uAddSpec) (hRescale : Γ.Has
    "kissat_rescale_scores" (rescaleScoresSpecWith F L)) (hHeapUp : Γ.Has "kissat_bubble_up"
    bubbleUpSpec) (hL_pres : ∀ v1 v2, ReorderArrsPres v1 v2 → L v1 → L v2) (hok : ReorderOk h vs0)
    (hL : L vs0) (hwl4 : wl4.length = vs0.tarjan_mark.length / 2) (hwr4 : wr4.length =
    vs0.tarjan_reach.length / 2) (hm4 : (ReorderFlatMem hp h vs0.values vs0.flags vs0.arena
    vs0.watch_vec vs0.watch_stk vs0.wsort vs0.q_prev vs0.q_next vs0.q_stamp wl4 wr4 vs0.score
    vs0.heap vs0.pos ⋆ F hp h ⋆ R) m4) (hQ : ∀ (r : BitVec 64) (h' : FullHdr) (vs' : ArrVals) (m' :
    Mem 64), ReorderHdrPres h h' → ReorderArrsPres vs0 vs' → (ReorderMem hp h' vs' ⋆ F hp h' ⋆ R) m'
    → Q (r, ()) m') : wp Γ Q X (reorderStableExpr hp h) m4 := by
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
    (fun Js p ms hst hJs => ?_)
  rcases p with ⟨n_s, sv, ⟨⟩⟩; rcases hst with ⟨hns_sv, hsv_cv, ws1, hws1, hwb1, hms⟩
  rw [Blocks.get_here]; dsimp only at hns_sv hsv_cv hwb1; c0_hfast_nogrp_nobound
  · have hsv_lt : sv.toNat < h.cur_vars.toNat := hc
    have hsv_fl : sv.toNat < vs0.flags.length := Nat.lt_of_lt_of_le hsv_lt hflags_len
    have hns_lt_cv : n_s.toNat < h.cur_vars.toNat := Nat.lt_of_le_of_lt hns_sv hsv_lt
    have hns_ws : n_s.toNat < ws1.length := hws1.symm ▸ Nat.lt_of_lt_of_le hns_lt_cv hws_len
    have hsv32 := bv64_trunc32_toNat (x := sv) (Nat.lt_trans (Nat.lt_trans hsv_lt hcv_lt) (by
      decide))
    have hms_col := collectMem_of_flatHdr hms
    refine wp_join_group (ts := [i64])
      (fun q ms' => q.1.toNat ≤ sv.toNat + 1 ∧
        ∃ ws2 : List (BitVec 32), ws2.length = vs0.wsort.length ∧
          WsortBounded ws2 q.1.toNat h.cur_vars.toNat ∧
          (ReorderFlatMemHdr hp (h.set_scinc scinc') h vs0.values vs0.flags vs0.arena
            vs0.watch_vec vs0.watch_stk ws2 vs0.q_prev vs0.q_next vs0.q_stamp
            wl4 wr4 sc1 vs0.heap vs0.pos ⋆ F hp (h.set_scinc scinc') ⋆ R) ms')
      (fun _ q ms' hq => by
        rcases q with ⟨n_s', ⟨⟩⟩; rcases hq with ⟨hn', ws2, hws2, hwb2, hms'⟩
        rw [Blocks.get_here]; dsimp only at hn' ⊢; c0_hfast_nogrp_nobound
        have hsv1 : (sv + 1#64).toNat = sv.toNat + 1 :=
          bv64_add1_toNat (nat_lt63_of_lt29 (Nat.lt_trans hsv_lt hcv_lt))
        exact hJs (n_s', sv + 1#64, ()) ms'
          (by dsimp only; rw [hsv1]; exact nat_sub_lt_sub_succ hsv_lt)
          ⟨by dsimp only; rw [hsv1]; exact hn',
           by dsimp only; rw [hsv1]; exact Nat.succ_le_of_lt hsv_lt, ws2, hws2, hwb2, hms'⟩)
      (fun _ hJn => ?_)
    c0_hfast_nogrp_nobound
    refine wp_ld32 hms_col rfl hsv_fl ?_; c0_hfast_nogrp_nobound
    · refine wp_st32 (by fperm hms_col) rfl hns_ws fun ms' hms' => ?_; c0_hfast_nogrp_nobound
      have hns1' : (n_s + 1#64).toNat = n_s.toNat + 1 :=
        bv64_add1_toNat (nat_lt63_of_lt29 (Nat.lt_trans hns_lt_cv hcv_lt))
      exact hJn (n_s + 1#64, ()) ms'
        ⟨hns1'.symm ▸ Nat.succ_le_succ hns_sv, ws1.set n_s.toNat (sv.setWidth 32), by simp [hws1],
          hns1'.symm ▸ wb_push hwb1 hns_ws (hsv32.symm ▸ hsv_lt),
          flatHdr_of_collectMem (by fperm hms')⟩
    · exact hJn (n_s, ()) ms ⟨Nat.le_trans hns_sv (Nat.le_succ _), ws1, hws1, hwb1, hms⟩
  · refine wp_join0 (fun ms' => ∃ ws2 : List (BitVec 32), ws2.length = vs0.wsort.length ∧
        WsortBounded ws2 n_s.toNat h.cur_vars.toNat ∧
        (ReorderFlatMemHdr hp (h.set_scinc scinc') h vs0.values vs0.flags vs0.arena
          vs0.watch_vec vs0.watch_stk ws2 vs0.q_prev vs0.q_next vs0.q_stamp
          wl4 wr4 sc1 vs0.heap vs0.pos ⋆ F hp (h.set_scinc scinc') ⋆ R) ms') ?_ ?_
    · intro _ ms' hms'; rcases hms' with ⟨ws2, hws2, hwb2, hms'⟩; rw [Blocks.get_here]
      have hns_cv : n_s.toNat ≤ h.cur_vars.toNat := Nat.le_trans hns_sv hsv_cv
      have hwl_ge : h.cur_vars.toNat ≤ wl4.length := hwl4.symm ▸ nat_div2_ge htmk_len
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
        (fun Jr rem mr hst hJr => ?_)
      rcases hst with ⟨hrem, sc2, hp2, ps2, hsc2, hhp2, hps2, hmr⟩
      rw [Blocks.get_here]; c0_hfast_nogrp_nobound
      · have hrem_pos : 0 < rem.toNat := hc
        have hrem1 := bv64_sub1_toNat hrem_pos
        have hrem_ns : rem.toNat - 1 < n_s.toNat := nat_sub1_lt_of_le hrem_pos hrem
        have hrem_ws : rem.toNat - 1 < ws2.length :=
          hws2.symm ▸ Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le hrem_ns hns_cv) hws_len
        have hidx_lt : (ws2[rem.toNat - 1]'hrem_ws).toNat < h.cur_vars.toNat :=
          wb_get hwb2 hrem_ns hrem_ws
        have hidx_sc : (ws2[rem.toNat - 1]'hrem_ws).toNat < sc2.length :=
          hsc2.symm ▸ Nat.lt_of_lt_of_le hidx_lt hsc_len
        have hmr_s := siftMem_of_flatHdr hmr
        have hmr_sc : (array64 h.score sc2 ⋆ (array (t := i32) h.wsort ws2 ⋆
            array64 h.tarjan_mark wl4 ⋆ SiftRestMem hp (h.set_scinc scinc') h vs0 vs0.q_prev
              vs0.q_next vs0.q_stamp wr4 hp2 ps2 F R)) mr := by fperm [SiftMem] hmr_s
        refine wp_ld32 hmr_s hrem1 hrem_ws ?_; c0_hfast_nogrp_nobound
        refine wp_ld64 hmr_sc (bv32_zext64_toNat _) hidx_sc ?_; c0_hfast_nogrp_nobound
        refine wp_ld64 (by fperm [SiftMem] hmr_s) (bv32_zext64_toNat _)
          (Nat.lt_of_lt_of_le hidx_lt hwl_ge) ?_; c0_hfast_nogrp_nobound
        refine wp_call_of_spec _ _ (hAdd _ mr _ X fun nsc => ?_)
        refine wp_st64 hmr_sc (bv32_zext64_toNat _) hidx_sc fun m_sc hm_sc => ?_
        c0_hfast_nogrp_nobound
        have hfl3 : FlatLen vs0 ws2 vs0.q_prev vs0.q_next vs0.q_stamp wl4 wr4
            (sc2.set (ws2[rem.toNat - 1]'hrem_ws).toNat nsc) hp2 ps2 :=
          ⟨hws2, rfl, rfl, rfl, hwl4, hwr4, (List.length_set ..).trans hsc2, hhp2, hps2⟩
        refine wp_call_of_spec _ _
          (call_bubble_up (scinc' := scinc') (hp := hp) (F := F) (R := R)
            hHeapUp hok hfl3 (flatHdr_of_siftMem (by fperm [SiftMem] hm_sc))
            fun hp3 ps3 mr' hhp3 hps3 hmr' => ?_)
        rw [wp_jump]
        exact hJr (rem - 1#64) mr' (hrem1.symm ▸ nat_sub1_lt hrem_pos)
          ⟨hrem1.symm ▸ nat_sub1_le hrem, _, hp3, ps3, (List.length_set ..).trans hsc2,
            hhp3.trans hhp2, hps3.trans hps2, hmr'⟩
      · exact close_reorder_ret hok (reorderHdrPres_set_scinc h scinc')
          ⟨hws2, rfl, rfl, rfl, hwl4, hwr4, hsc2, hhp2, hps2⟩ hmr hQ
    · intro Jsort hJsort; c0_hfast_nogrp_nobound
      · exact reorder_stable_build_wp hok (Nat.le_trans hns_sv hsv_cv) hwl4 hsc1 hws1 hwb1 hms
          (fun ws3 me hws3 hwb3 hme => hJsort me ⟨ws3, hws3, hwb3, hme⟩)
      · exact hJsort ms ⟨ws1, hws1, hwb1, hms⟩

/-! ## 3. Focused-Mode Branch (`reorder_focus_wp`) -/
/-- Frame a call to `kissat_reorder_sift(hp, start, lim)` directly out of `ReorderFlatMem`. -/
private theorem call_reorder_sift {Γ : Env} {F : ReorderExtraFrame} {L : ArrVals → Prop} (hSift :
    Γ.Has "kissat_reorder_sift" (reorderSiftSpecWith F L)) {hp start lim : BitVec 64} {h : FullHdr}
    {vs0 : ArrVals} {ws qp qn qs : List (BitVec 32)} {wl wr sc : List (BitVec 64)} {hpA psA : List
    (BitVec 32)} {R : Mem 64 → Prop} {m : Mem 64} {P : Post []} {X : XPost} (hok : ReorderOk h vs0)
    (hws : ws.length = vs0.wsort.length) (hqs : qs.length = vs0.q_stamp.length) (hwl : wl.length =
    vs0.tarjan_mark.length / 2) (hwb : WsortBounded ws lim.toNat h.cur_vars.toNat) (hL : L
    (mkReorderArrVals vs0 ws qp qn qs wl wr sc hpA psA)) (hm : (ReorderFlatMem hp h vs0.values
    vs0.flags vs0.arena vs0.watch_vec vs0.watch_stk ws qp qn qs wl wr sc hpA psA ⋆ F hp h ⋆ R) m)
    (hcont : ∀ (ws' : List (BitVec 32)) (m' : Mem 64), ws'.length = ws.length → WsortBounded ws'
    lim.toNat h.cur_vars.toNat → (∀ j, lim.toNat ≤ j → ws'[j]? = ws[j]?) → (ReorderFlatMem hp h
    vs0.values vs0.flags vs0.arena vs0.watch_vec vs0.watch_stk ws' qp qn qs wl wr sc hpA psA ⋆ F hp
    h ⋆ R) m' → P () m') : Γ "kissat_reorder_sift" [i64, i64, i64] [] (hp, start, lim, ()) m P X :=
    by
  apply hSift
  have hsok : SiftOk h ws wl qs :=
    ⟨Nat.lt_trans hok.cur_vars_lt (by decide), hws.symm ▸ hok.wsort_len,
      hwl.symm ▸ nat_div2_ge hok.tmk_len, hqs.symm ▸ hok.q_stamp_len⟩
  exact ⟨h, vs0, ws, qp, qn, qs, wl, wr, sc, hpA, psA, R, hsok, hwb, hL, hm, hcont⟩
/-- Independent WP proof of the post-sort queue relink phase (`kissat_move_to_front` loop)
of focused mode. -/
private theorem reorder_focus_relink_wp {Γ : Env} {Q : Post [i64]} {X : XPost} {F :
    ReorderExtraFrame} {L : ArrVals → Prop} {hp n : BitVec 64} {h : FullHdr} {vs0 : ArrVals} {R :
    Mem 64 → Prop} {wl4 wr4 : List (BitVec 64)} {ws2 : List (BitVec 32)} {ma' : Mem 64} (hMtf :
    Γ.Has "kissat_move_to_front" (moveToFrontSpecWith F L)) (_hF : ∀ hp h1 h2, ReorderHdrPres h1 h2
    → F hp h1 = F hp h2) (hL_pres : ∀ v1 v2, ReorderArrsPres v1 v2 → L v1 → L v2) (hok : ReorderOk h
    vs0) (hL : L vs0) (hn_le : n.toNat ≤ h.cur_vars.toNat) (hwl4 : wl4.length =
    vs0.tarjan_mark.length / 2) (hwr4 : wr4.length = vs0.tarjan_reach.length / 2) (hws2 : ws2.length
    = vs0.wsort.length) (_hwb2 : WsortBounded ws2 n.toNat h.cur_vars.toNat) (hma' : (ReorderFlatMem
    hp h vs0.values vs0.flags vs0.arena vs0.watch_vec vs0.watch_stk ws2 vs0.q_prev vs0.q_next
    vs0.q_stamp wl4 wr4 vs0.score vs0.heap vs0.pos ⋆ F hp h ⋆ R) ma') (hQ : ∀ (r : BitVec 64) (h' :
    FullHdr) (vs' : ArrVals) (m' : Mem 64), ReorderHdrPres h h' → ReorderArrsPres vs0 vs' →
    (ReorderMem hp h' vs' ⋆ F hp h' ⋆ R) m' → Q (r, ()) m') : wp Γ Q X (reorderFocusRelinkExpr hp h
    n) ma' := by
  have hcv_lt := hok.cur_vars_lt; have hws_len := hok.wsort_len
  dsimp only [reorderFocusRelinkExpr, reorderFocusRelinkSub]; c0_hfast_nogrp_nobound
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
      (fun Jq qi mq hst hJq => ?_)
    rcases hst with ⟨hqi_le, h1, qp1, qn1, qs1, hhp1, hqp1, hqn1, hqs1, hmq⟩
    rw [Blocks.get_here]; c0_hfast_nogrp_nobound
    · have hqi_lt : qi.toNat < n.toNat := hc
      have hqi_cv : qi.toNat < h.cur_vars.toNat := Nat.lt_of_lt_of_le hqi_lt hn_le
      have hqi_ws : qi.toNat < ws2.length := hws2.symm ▸ Nat.lt_of_lt_of_le hqi_cv hws_len
      have hmq_h : (ReorderFlatMemHdr hp h1 h vs0.values vs0.flags vs0.arena vs0.watch_vec
          vs0.watch_stk ws2 qp1 qn1 qs1 wl4 wr4 vs0.score vs0.heap vs0.pos ⋆ F hp h1 ⋆ R) mq := by
        rwa [reorderFlatMem_eq_hdr (reorderHdrPres_cfgEq hhp1)] at hmq
      refine wp_ld32 (by fperm [ReorderFlatMemHdr] hmq_h) rfl hqi_ws ?_; c0_hfast_nogrp_nobound
      have hfl1 : FlatLen vs0 ws2 qp1 qn1 qs1 wl4 wr4 vs0.score vs0.heap vs0.pos :=
        ⟨hws2, hqp1, hqn1, hqs1, hwl4, hwr4, rfl, rfl, rfl⟩
      have hok1 : ReorderOk h1 vs0 := reorderOk_of_hdrPres hhp1 hok
      have hqi1 : (qi + 1#64).toNat = qi.toNat + 1 :=
        bv64_add1_toNat (nat_lt63_of_lt29 (Nat.lt_trans hqi_cv hcv_lt))
      refine wp_call_of_spec _ _
        (call_move_to_front (F := F) (R := R) hMtf hok1 hfl1 (hL_pres _ _ (hfl1.to_pres hok) hL) hmq
          fun qp2 qn2 qs2 qf2 ql2 qcs2 qsi2 qss2 mq' hqp2 hqn2 hqs2 hmq' => ?_)
      rw [wp_let_add_eq, wp_jump]
      exact hJq (qi + 1#64) mq' (hqi1.symm ▸ nat_sub_lt_sub_succ hqi_lt)
        ⟨hqi1.symm ▸ Nat.succ_le_of_lt hqi_lt, Spec.Bump.queueHdrSet h1 qf2 ql2 qcs2 qsi2 qss2,
          qp2, qn2, qs2,
          reorderHdrPres_trans hhp1 (reorderHdrPres_queueHdrSet h1 qf2 ql2 qcs2 qsi2 qss2),
          hqp2.trans hqp1, hqn2.trans hqn1, hqs2.trans hqs1, hmq'⟩
    · have hfl_q : FlatLen vs0 ws2 qp1 qn1 qs1 wl4 wr4 vs0.score vs0.heap vs0.pos :=
        ⟨hws2, hqp1, hqn1, hqs1, hwl4, hwr4, rfl, rfl, rfl⟩
      rw [reorderFlatMem_eq_hdr (reorderHdrPres_cfgEq hhp1)] at hmq
      exact close_reorder_ret (h' := h1) hok hhp1 hfl_q hmq hQ
/-- Independent WP proof of the `stable == 0` (focused) branch of `kissat_reorder_impl`. -/
public theorem reorder_focus_wp {Γ : Env} {Q : Post [i64]} {X : XPost} {F : ReorderExtraFrame} {L :
    ArrVals → Prop} {hp : BitVec 64} {h : FullHdr} {vs0 : ArrVals} {R : Mem 64 → Prop} {wl4 wr4 :
    List (BitVec 64)} {m4 : Mem 64} (hSift : Γ.Has "kissat_reorder_sift" (reorderSiftSpecWith F L))
    (hMtf : Γ.Has "kissat_move_to_front" (moveToFrontSpecWith F L)) (hF : ∀ hp h1 h2, ReorderHdrPres
    h1 h2 → F hp h1 = F hp h2) (hL_pres : ∀ v1 v2, ReorderArrsPres v1 v2 → L v1 → L v2) (hok :
    ReorderOk h vs0) (hL : L vs0) (hwl4 : wl4.length = vs0.tarjan_mark.length / 2) (hwr4 :
    wr4.length = vs0.tarjan_reach.length / 2) (hm4 : (ReorderFlatMem hp h vs0.values vs0.flags
    vs0.arena vs0.watch_vec vs0.watch_stk vs0.wsort vs0.q_prev vs0.q_next vs0.q_stamp wl4 wr4
    vs0.score vs0.heap vs0.pos ⋆ F hp h ⋆ R) m4) (hQ : ∀ (r : BitVec 64) (h' : FullHdr) (vs' :
    ArrVals) (m' : Mem 64), ReorderHdrPres h h' → ReorderArrsPres vs0 vs' → (ReorderMem hp h' vs' ⋆
    F hp h' ⋆ R) m' → Q (r, ()) m') : wp Γ Q X (reorderFocusExpr hp h) m4 := by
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
    (fun Ja p ma hst hJa => ?_)
  rcases p with ⟨n, av, ⟨⟩⟩; rcases hst with ⟨hn_av, hav_cv, ws1, hws1, hwb1, hma⟩
  rw [Blocks.get_here]; dsimp only at hn_av hav_cv hwb1; c0_hfast_nogrp_nobound
  · have hav_lt : av.toNat < h.cur_vars.toNat := hc
    have hav_fl : av.toNat < vs0.flags.length := Nat.lt_of_lt_of_le hav_lt hflags_len
    have hn_lt_cv : n.toNat < h.cur_vars.toNat := Nat.lt_of_le_of_lt hn_av hav_lt
    have hn_ws : n.toNat < ws1.length := hws1.symm ▸ Nat.lt_of_lt_of_le hn_lt_cv hws_len
    have hav32 := bv64_trunc32_toNat (x := av) (Nat.lt_trans (Nat.lt_trans hav_lt hcv_lt) (by
      decide))
    have hma_col := collectMem_of_flatHdr (hHdr := h) hma
    refine wp_join_group (ts := [i64])
      (fun q ma' => q.1.toNat ≤ av.toNat + 1 ∧
        ∃ ws2 : List (BitVec 32), ws2.length = vs0.wsort.length ∧
          WsortBounded ws2 q.1.toNat h.cur_vars.toNat ∧
          (ReorderFlatMem hp h vs0.values vs0.flags vs0.arena vs0.watch_vec vs0.watch_stk
            ws2 vs0.q_prev vs0.q_next vs0.q_stamp wl4 wr4 vs0.score vs0.heap vs0.pos ⋆
            F hp h ⋆ R) ma')
      (fun _ q ma' hq => by
        rcases q with ⟨n', ⟨⟩⟩; rcases hq with ⟨hn', ws2, hws2, hwb2, hma'⟩
        rw [Blocks.get_here]; dsimp only at hn' ⊢; c0_hfast_nogrp_nobound
        have hav1 : (av + 1#64).toNat = av.toNat + 1 :=
          bv64_add1_toNat (nat_lt63_of_lt29 (Nat.lt_trans hav_lt hcv_lt))
        exact hJa (n', av + 1#64, ()) ma'
          (by dsimp only; rw [hav1]; exact nat_sub_lt_sub_succ hav_lt)
          ⟨by dsimp only; rw [hav1]; exact hn',
           by dsimp only; rw [hav1]; exact Nat.succ_le_of_lt hav_lt, ws2, hws2, hwb2, hma'⟩)
      (fun _ hJn => ?_)
    c0_hfast_nogrp_nobound
    refine wp_ld32 hma_col rfl hav_fl ?_; c0_hfast_nogrp_nobound
    · refine wp_st32 (by fperm hma_col) rfl hn_ws fun ma' hma' => ?_; c0_hfast_nogrp_nobound
      have hn1' : (n + 1#64).toNat = n.toNat + 1 :=
        bv64_add1_toNat (nat_lt63_of_lt29 (Nat.lt_trans hn_lt_cv hcv_lt))
      exact hJn (n + 1#64, ()) ma'
        ⟨hn1'.symm ▸ Nat.succ_le_succ hn_av, ws1.set n.toNat (av.setWidth 32), by simp [hws1],
          hn1'.symm ▸ wb_push hwb1 hn_ws (hav32.symm ▸ hav_lt),
          flatHdr_of_collectMem (hHdr := h) (by fperm hma')⟩
    · exact hJn (n, ()) ma ⟨Nat.le_trans hn_av (Nat.le_succ _), ws1, hws1, hwb1, hma⟩
  · have hn_cv : n.toNat ≤ h.cur_vars.toNat := Nat.le_trans hn_av hav_cv
    refine wp_join0 (fun ma' => ∃ ws2 : List (BitVec 32), ws2.length = vs0.wsort.length ∧
        WsortBounded ws2 n.toNat h.cur_vars.toNat ∧
        (ReorderFlatMem hp h vs0.values vs0.flags vs0.arena vs0.watch_vec vs0.watch_stk
          ws2 vs0.q_prev vs0.q_next vs0.q_stamp wl4 wr4 vs0.score vs0.heap vs0.pos ⋆
          F hp h ⋆ R) ma')
      (fun _ ma' hma' => by
        rcases hma' with ⟨ws2, hws2, hwb2, hma'⟩; rw [Blocks.get_here]
        exact reorder_focus_relink_wp hMtf hF hL_pres hok hL hn_cv hwl4 hwr4 hws2 hwb2 hma' hQ)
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
        (fun Jb s mb hst hJb => ?_)
      rcases hst with ⟨hs_le, ws2, hws2, hwb2, hmb⟩
      rw [Blocks.get_here]; c0_hfast_nogrp_nobound
      · have hs_pos : 0 < s.toNat := hc
        have hfl2 : FlatLen vs0 ws2 vs0.q_prev vs0.q_next vs0.q_stamp wl4 wr4 vs0.score
            vs0.heap vs0.pos := ⟨hws2, rfl, rfl, rfl, hwl4, hwr4, rfl, rfl, rfl⟩
        have hs1 : (s - 1#64).toNat = s.toNat - 1 := bv64_sub1_toNat hs_pos
        refine wp_call_of_spec _ _
          (call_reorder_sift (F := F) (R := R) hSift hok hws2 rfl hwl4 hwb2
            (hL_pres _ _ (hfl2.to_pres hok) hL) hmb fun ws3 mb' hws3 hwb3 _ hmb' => ?_)
        rw [wp_jump]
        exact hJb (s - 1#64) mb' (hs1.symm ▸ nat_sub1_lt hs_pos)
          ⟨hs1.symm ▸ nat_sub1_le hs_le, ws3, hws3.trans hws2, hwb3, hmb'⟩
      · refine wp_while_state1 (fun e : BitVec 64 => e) (fun e => e.toNat)
          (fun e me => e.toNat ≤ n.toNat ∧
            ∃ ws3 : List (BitVec 32), ws3.length = vs0.wsort.length ∧
              WsortBounded ws3 n.toNat h.cur_vars.toNat ∧
              (ReorderFlatMem hp h vs0.values vs0.flags vs0.arena vs0.watch_vec vs0.watch_stk
                ws3 vs0.q_prev vs0.q_next vs0.q_stamp wl4 wr4 vs0.score vs0.heap vs0.pos ⋆
                F hp h ⋆ R) me)
          (fun Je hJe => by
            c0_hfast_nogrp_nobound; exact hJe n mb ⟨Nat.le_refl _, ws2, hws2, hwb2, hmb⟩)
          (fun Je e me hst hJe => ?_)
        rcases hst with ⟨he_le, ws3, hws3, hwb3, hme⟩
        rw [Blocks.get_here]; c0_hfast_nogrp_nobound
        · have he_gt1 : 1 < e.toNat := hc
          have he_pos : 0 < e.toNat := Nat.lt_trans (by decide) he_gt1
          have he1 := bv64_sub1_toNat he_pos
          have hn_ws : n.toNat ≤ ws3.length := hws3.symm ▸ Nat.le_trans hn_cv hws_len
          have h0_n : 0 < n.toNat := Nat.lt_of_lt_of_le he_pos he_le
          have h0_ws : 0 < ws3.length := Nat.lt_of_lt_of_le h0_n hn_ws
          have he1_n : e.toNat - 1 < n.toNat := nat_sub1_lt_of_le he_pos he_le
          have he1_ws : e.toNat - 1 < ws3.length := Nat.lt_of_lt_of_le he1_n hn_ws
          have h0_lt : (ws3[0]'h0_ws).toNat < h.cur_vars.toNat := wb_get hwb3 h0_n h0_ws
          have he_lt : (ws3[e.toNat - 1]'he1_ws).toNat < h.cur_vars.toNat := wb_get hwb3 he1_n
            he1_ws
          have hme_s := siftMem_of_flatHdr (hHdr := h) hme
          refine wp_ld32 (idx := 0) hme_s rfl h0_ws ?_; c0_hfast_nogrp_nobound
          refine wp_ld32 hme_s he1 he1_ws ?_
          refine wp_st32 (idx := 0) hme_s rfl h0_ws fun m1 hm1 => ?_
          c0_hfast_nogrp_nobound
          refine wp_st32 hm1 he1 ((List.length_set ..).symm ▸ he1_ws) fun m2 hm2 => ?_
          c0_hfast_nogrp_nobound
          let ws4 := (ws3.set 0 (ws3[e.toNat - 1]'he1_ws)).set (e.toNat - 1) (ws3[0]'h0_ws)
          have hws4_len : ws4.length = vs0.wsort.length := by simp [ws4, hws3]
          have hwb4 : WsortBounded ws4 n.toNat h.cur_vars.toNat := wb_swap hwb3 he_lt h0_lt
          have hfl4 : FlatLen vs0 ws4 vs0.q_prev vs0.q_next vs0.q_stamp wl4 wr4 vs0.score
              vs0.heap vs0.pos := ⟨hws4_len, rfl, rfl, rfl, hwl4, hwr4, rfl, rfl, rfl⟩
          refine wp_call_of_spec _ _
            (call_reorder_sift (ws := ws4) (lim := e - 1#64) (F := F) (R := R) hSift hok
              hws4_len rfl hwl4 (wb_shrink hwb4 (he1.symm ▸ nat_sub1_le he_le))
              (hL_pres _ _ (hfl4.to_pres hok) hL)
              (flatHdr_of_siftMem (hHdr := h) hm2)
              fun ws5 me' hws5 hwb4' hpres4 hme' => ?_)
          rw [wp_jump]
          exact hJe (e - 1#64) me' (he1.symm ▸ nat_sub1_lt he_pos)
            ⟨he1.symm ▸ nat_sub1_le he_le, ws5, hws5.trans hws4_len,
              wb_lift hwb4 hwb4' hpres4, hme'⟩
        · exact hJsort me ⟨ws3, hws3, hwb3, hme⟩
    · exact hJsort ma ⟨ws1, hws1, hwb1, hma⟩

/-! ## 4. Loop 2 Arena Clause-Weight Scan (`reorder_arena_wp`) -/
private abbrev ArenaScanMem (valsPtr arenaPtr tmkPtr trcPtr : BitVec 64) (vals : List (BitVec 8))
    (arena : List (BitVec 32)) (wl wr : List (BitVec 64)) (Ra : Mem 64 → Prop) : Mem 64 → Prop :=
  array (t := i8) valsPtr vals ⋆ (array (t := i32) arenaPtr arena ⋆
    (array64 tmkPtr wl ⋆ (array64 trcPtr wr ⋆ Ra)))
private def ArenaRestMem (hp : BitVec 64) (h : FullHdr) (vs0 : ArrVals)
    (F : ReorderExtraFrame) (R : Mem 64 → Prop) : Mem 64 → Prop :=
  Eq (h.At hp) ⋆ array (t := i32) h.flags vs0.flags ⋆
    array (t := i32) h.watch_vec vs0.watch_vec ⋆ array (t := i32) h.watch_stk vs0.watch_stk ⋆
    array (t := i32) h.wsort vs0.wsort ⋆ array (t := i32) h.q_prev vs0.q_prev ⋆
    array (t := i32) h.q_next vs0.q_next ⋆ array (t := i32) h.q_stamp vs0.q_stamp ⋆
    array64 h.score vs0.score ⋆ array (t := i32) h.heap vs0.heap ⋆
    array (t := i32) h.pos vs0.pos ⋆ F hp h ⋆ R
private theorem arenaScanMem_of_flat {hp : BitVec 64} {h : FullHdr} {vs0 : ArrVals} {wl wr : List
    (BitVec 64)} {F : ReorderExtraFrame} {R : Mem 64 → Prop} {m : Mem 64} (hm : (ReorderFlatMem hp h
    vs0.values vs0.flags vs0.arena vs0.watch_vec vs0.watch_stk vs0.wsort vs0.q_prev vs0.q_next
    vs0.q_stamp wl wr vs0.score vs0.heap vs0.pos ⋆ F hp h ⋆ R) m) : ArenaScanMem h.values h.arena
    h.tarjan_mark h.tarjan_reach vs0.values vs0.arena wl wr (ArenaRestMem hp h vs0 F R) m := by
  fperm [ArenaScanMem, ArenaRestMem, ReorderFlatMem] hm
private theorem flat_of_arenaScanMem {hp : BitVec 64} {h : FullHdr} {vs0 : ArrVals} {wl wr : List
    (BitVec 64)} {F : ReorderExtraFrame} {R : Mem 64 → Prop} {m : Mem 64} (hm : ArenaScanMem
    h.values h.arena h.tarjan_mark h.tarjan_reach vs0.values vs0.arena wl wr (ArenaRestMem hp h vs0
    F R) m) : (ReorderFlatMem hp h vs0.values vs0.flags vs0.arena vs0.watch_vec vs0.watch_stk
    vs0.wsort vs0.q_prev vs0.q_next vs0.q_stamp wl wr vs0.score vs0.heap vs0.pos ⋆ F hp h ⋆ R) m :=
    by
  fperm [ArenaScanMem, ArenaRestMem, ReorderFlatMem] hm
private def ArenaWInv (valsPtr arenaPtr tmkPtr trcPtr : BitVec 64) (vals : List (BitVec 8)) (arena :
    List (BitVec 32)) (tmkLen trcLen : Nat) (Ra : Mem 64 → Prop) (mw : Mem 64) : Prop :=
  ∃ wl wr : List (BitVec 64), wl.length = tmkLen / 2 ∧ wr.length = trcLen / 2 ∧
    ArenaScanMem valsPtr arenaPtr tmkPtr trcPtr vals arena wl wr Ra mw
private theorem arena_clen_le {p alen csz : Nat} (hp3 : p + 3 ≤ alen) (hal : alen < 2 ^ 32)
    (hcsz : csz < 2 ^ 32) (hc : csz % 2 ^ 64 ≤ (2 ^ 64 - (p + 3) % 2 ^ 64 + alen) % 2 ^ 64) :
    csz ≤ alen - (p + 3) := by
  have hp3_64 : p + 3 < 2 ^ 64 :=
    Nat.lt_trans (Nat.lt_of_le_of_lt hp3 hal) (by decide : 2 ^ 32 < 2 ^ 64)
  have hdiff_64 : alen - (p + 3) < 2 ^ 64 :=
    Nat.lt_trans (Nat.lt_of_le_of_lt (Nat.sub_le _ _) hal) (by decide : 2 ^ 32 < 2 ^ 64)
  rw [Nat.mod_eq_of_lt (Nat.lt_trans hcsz (by decide : 2 ^ 32 < 2 ^ 64)),
    Nat.mod_eq_of_lt hp3_64] at hc
  have h1 : 2 ^ 64 - (p + 3) + alen = (alen - (p + 3)) + 2 ^ 64 := by
    rw [Nat.add_comm (alen - (p + 3)), ← Nat.add_sub_assoc hp3,
      Nat.sub_add_comm (Nat.le_of_lt hp3_64)]
  rwa [h1, Nat.add_mod_right, Nat.mod_eq_of_lt hdiff_64] at hc
private theorem arena_ci_lt {ci clen : Nat} (hcl : clen < 2 ^ 32) (hc : ci < clen % 2 ^ 64) :
    ci < clen :=
  Nat.mod_eq_of_lt (Nat.lt_trans hcl (by decide : 2 ^ 32 < 2 ^ 64)) ▸ hc
/-- Independent WP proof of Loop 2 (`while (p < alen)`) in `kissat_reorder_impl`. -/
public theorem reorder_arena_wp {Γ : Env} {Q : Post [i64]} {X : XPost} {F : ReorderExtraFrame} {hp :
    BitVec 64} {h : FullHdr} {vs0 : ArrVals} {R : Mem 64 → Prop} {J_after2 : Cont [i64]} {m1 : Mem
    64} (hAdd : Γ.Has "f64u_add" f64uAddSpec) (hArenaNext : Γ.Has "kissat_arena_next" arenaNextSpec)
    (hok : ReorderOk h vs0) (hm1 : ReorderWInv hp h vs0 F R m1) (hAfter2 : ∀ (p : BitVec 64) (m2 :
    Mem 64), ReorderWInv hp h vs0 F R m2 → J_after2 (p, ()) m2) : wp Γ Q X (reorderArenaExpr hp h
    J_after2) m1 := by
  have hcv_lt := hok.cur_vars_lt; have halen_lt := hok.arena_len_lt; have hvals_len := hok.vals_len
  have harena_len : h.arena_len.toNat ≤ vs0.arena.length := hok.arena_ok.cap ▸ hok.arena_ok.len_le
  have htmk_len := hok.tmk_len; have htrc_len := hok.trc_len
  have hnlits : (h.cur_vars <<< (1 : Nat)).toNat = 2 * h.cur_vars.toNat :=
    bv64_shl1_lt63_toNat (Nat.lt_trans hcv_lt (by decide))
  let Ra := ArenaRestMem hp h vs0 F R
  let AWInv := ArenaWInv h.values h.arena h.tarjan_mark h.tarjan_reach vs0.values vs0.arena
    vs0.tarjan_mark.length vs0.tarjan_reach.length Ra
  dsimp only [reorderArenaExpr, reorderArenaSub]
  refine wp_while_state1 (fun p : BitVec 64 => p) (fun p => h.arena_len.toNat - p.toNat)
    (fun _ m2 => ReorderWInv hp h vs0 F R m2)
    (fun Jp hJp => by rw [wp_jump]; exact hJp 0#64 m1 hm1)
    (fun Jp p m2 hst hJp => ?_)
  rcases hst with ⟨wl2, wr2, hwl2, hwr2, hm2⟩
  rw [Blocks.get_here]; c0_hfast_nogrp_nobound
  · exact hAfter2 p m2 ⟨wl2, wr2, hwl2, hwr2, hm2⟩
  · have hp_lt : p.toNat < h.arena_len.toNat := by assumption
    have hp_lt32 : p.toNat < 2 ^ 32 := Nat.lt_trans hp_lt halen_lt
    have hp3_64 : p.toNat + 3 < 2 ^ 64 := nat_add_lt64_of_lt32 hp_lt32 (by decide)
    have hp3_le : p.toNat + 3 ≤ h.arena_len.toNat := by
      have h1 : ¬ h.arena_len.toNat < (p.toNat + (3 : BitVec 64).toNat) % 2 ^ 64 := by assumption
      have h3 : (3 : BitVec 64).toNat = 3 := rfl
      rw [h3, Nat.mod_eq_of_lt hp3_64] at h1; exact Nat.le_of_not_lt h1
    have hm2_a := arenaScanMem_of_flat hm2
    have hm2_ar : (array (t := i32) h.arena vs0.arena ⋆ (array (t := i8) h.values vs0.values ⋆
        array64 h.tarjan_mark wl2 ⋆ array64 h.tarjan_reach wr2 ⋆ Ra)) m2 := by
      fperm [ArenaScanMem] hm2_a
    have hp_ar : p.toNat < vs0.arena.length := Nat.lt_of_lt_of_le hp_lt harena_len
    have hp2_eq : (p + 2#64).toNat = p.toNat + 2 := by
      rw [BitVec.toNat_add]; change (p.toNat + 2) % 2 ^ 64 = _
      exact Nat.mod_eq_of_lt (Nat.lt_of_succ_lt hp3_64)
    have hp2_ar : p.toNat + 2 < vs0.arena.length :=
      Nat.lt_of_lt_of_le (Nat.lt_of_succ_le hp3_le) harena_len
    refine wp_ld32 hm2_ar rfl hp_ar ?_; c0_hfast_nogrp_nobound
    refine wp_ld32 hm2_ar hp2_eq hp2_ar ?_; c0_hfast_nogrp_nobound
    refine wp_join0 (fun m3 => AWInv m3)
      (fun _ m3 hst3 => by
        rcases hst3 with ⟨wl3, wr3, hwl3, hwr3, hm3_a⟩
        rw [Blocks.get_here]; c0_hfast_nogrp_nobound; have hm3 := flat_of_arenaScanMem hm3_a
        refine wp_call_of_spec _ _
          (call_arena_next (F := F) (R := R) hArenaNext hok hm3 fun np => ?_)
        c0_hfast_nogrp_nobound
        · exact hAfter2 p m3 ⟨wl3, wr3, hwl3, hwr3, hm3⟩
        · have hnp := bv32_zext64_toNat np
          have hgt : p.toNat < (np.setWidth 64).toNat := by
            have h1 : ¬ np.toNat % 2 ^ 64 ≤ p.toNat := hc
            rw [Nat.mod_eq_of_lt (Nat.lt_trans np.isLt (by decide))] at h1
            rw [hnp]; exact Nat.lt_of_not_ge h1
          exact hJp (np.setWidth 64) m3 (Nat.sub_lt_sub_left hp_lt hgt) ⟨wl3, wr3, hwl3, hwr3, hm3⟩)
      (fun _ hJcl => ?_)
    c0_hfast_nogrp_nobound
    · have hcl_le : (vs0.arena[p.toNat + 2]'hp2_ar).toNat ≤ h.arena_len.toNat - (p.toNat + 3) :=
        arena_clen_le hp3_le halen_lt (vs0.arena[p.toNat + 2]'hp2_ar).isLt (by assumption)
      let clen := (vs0.arena[p.toNat + 2]'hp2_ar).toNat
      have hcl_lt : clen < 2 ^ 32 := (vs0.arena[p.toNat + 2]'hp2_ar).isLt
      have hp3_bv : (p + 3#64).toNat = p.toNat + 3 := by
        rw [BitVec.toNat_add]; change (p.toNat + 3) % 2 ^ 64 = _; exact Nat.mod_eq_of_lt hp3_64
      have hcl_add_le : p.toNat + 3 + clen ≤ h.arena_len.toNat :=
        Nat.add_comm clen (p.toNat + 3) ▸ (Nat.le_sub_iff_add_le hp3_le).mp hcl_le
      refine wp_while_break_state
        (fun st : Bool × BitVec 64 × BitVec 64 => (st.1, st.2.1, st.2.2, ()))
        (fun _ ms => m2 = ms)
        (fun st : BitVec 64 × BitVec 64 => (st.1, st.2, ()))
        (fun st => clen - st.2.toNat) (fun st ms => st.2.toNat ≤ clen ∧ m2 = ms) ?_ ?_ ?_
      · intro B st ms hmeq; rcases st with ⟨sat, sz, ci⟩; subst hmeq; rw [Blocks.get_here]
        refine wp_join_group (ts := [i64, i64]) (fun _ mw => AWInv mw)
          (fun _ _ mw hmw => by rw [Blocks.get_here]; exact hJcl mw hmw)
          (fun _ hJif => ?_)
        c0_hfast_nogrp_nobound
        · exact hJif _ m2 ⟨wl2, wr2, hwl2, hwr2, hm2_a⟩
        · refine wp_join_group (ts := [i64]) (fun _ ms' => m2 = ms')
            (fun _ szp ms' hmeq => by
              subst hmeq; rw [Blocks.get_here]; c0_hfast_nogrp_nobound
              refine wp_while_state1 (fun ci : BitVec 64 => ci) (fun ci => clen - ci.toNat)
                (fun ci mw => ci.toNat ≤ clen ∧ AWInv mw)
                (fun Jw hJw => by
                  rw [wp_jump]; exact hJw 0#64 m2 ⟨Nat.zero_le _, wl2, wr2, hwl2, hwr2, hm2_a⟩)
                (fun Jw ci mw hstW hJw => ?_)
              rcases hstW with ⟨hci_le, wlW, wrW, hwlW, hwrW, hmW⟩
              rw [Blocks.get_here]; c0_hfast_nogrp_nobound
              · have hci_lt : ci.toNat < clen := arena_ci_lt hcl_lt hc
                have hp3ci_al : p.toNat + 3 + ci.toNat < h.arena_len.toNat :=
                  Nat.lt_of_lt_of_le (Nat.add_lt_add_left hci_lt _) hcl_add_le
                have hp3ci : (p + 3#64 + ci).toNat = p.toNat + 3 + ci.toNat := by
                  rw [BitVec.toNat_add, hp3_bv,
                    Nat.mod_eq_of_lt (Nat.lt_trans (Nat.lt_trans hp3ci_al halen_lt) (by decide))]
                have hp3ci_ar : p.toNat + 3 + ci.toNat < vs0.arena.length :=
                  Nat.lt_of_lt_of_le hp3ci_al harena_len
                refine wp_ld32 (by fperm [ArenaScanMem] hmW) hp3ci hp3ci_ar ?_
                c0_hfast_nogrp_nobound
                refine wp_join0 (fun mw' => AWInv mw')
                  (fun _ mw' hmw' => by
                    rw [Blocks.get_here, wp_let_add_eq, wp_jump]
                    have hci1 : (ci + 1#64).toNat = ci.toNat + 1 := bv64_add1_toNat
                      (Nat.lt_trans (Nat.lt_trans hci_lt hcl_lt) (by decide))
                    exact hJw (ci + 1#64) mw' (hci1.symm ▸ nat_sub_lt_sub_succ hci_lt)
                      ⟨hci1.symm ▸ Nat.succ_le_of_lt hci_lt, hmw'⟩)
                  (fun _ hJl => ?_)
                c0_hfast_nogrp_nobound
                · have hlit_lt : (vs0.arena[p.toNat + 3 + ci.toNat]'hp3ci_ar).toNat <
                      2 * h.cur_vars.toNat := by
                    have h1 : (vs0.arena[p.toNat + 3 + ci.toNat]'hp3ci_ar).toNat % 2 ^ 64 <
                        (h.cur_vars <<< (1 : Nat)).toNat := hc
                    rwa [hnlits, Nat.mod_eq_of_lt (Nat.lt_trans
                      (vs0.arena[p.toNat + 3 + ci.toNat]'hp3ci_ar).isLt (by decide))] at h1
                  have hav_idx : ((vs0.arena[p.toNat + 3 + ci.toNat]'hp3ci_ar >>> 1#32).setWidth
                      64).toNat = (vs0.arena[p.toNat + 3 + ci.toNat]'hp3ci_ar).toNat / 2 := by
                    rw [bv32_zext64_toNat]; exact Common.bv32_lshr1_toNat _
                  have hav_cv : (vs0.arena[p.toNat + 3 + ci.toNat]'hp3ci_ar).toNat / 2 <
                      h.cur_vars.toNat := Nat.div_lt_of_lt_mul hlit_lt
                  have hav_wl : (vs0.arena[p.toNat + 3 + ci.toNat]'hp3ci_ar).toNat / 2 <
                      wlW.length := hwlW.symm ▸ Nat.lt_of_lt_of_le hav_cv (nat_div2_ge htmk_len)
                  have hav_wr : (vs0.arena[p.toNat + 3 + ci.toNat]'hp3ci_ar).toNat / 2 <
                      wrW.length := hwrW.symm ▸ Nat.lt_of_lt_of_le hav_cv (nat_div2_ge htrc_len)
                  refine wp_join0 (fun mw' => AWInv mw')
                    (fun _ mw' hmw' => by rw [Blocks.get_here]; exact hJl mw' hmw')
                    (fun _ hJlr => ?_)
                  c0_hfast_nogrp_nobound
                  · have hmWl : (array64 h.tarjan_mark wlW ⋆ (array (t := i8) h.values vs0.values ⋆
                        array (t := i32) h.arena vs0.arena ⋆ array64 h.tarjan_reach wrW ⋆ Ra)) mw :=
                      by fperm [ArenaScanMem] hmW
                    refine wp_ld64 hmWl hav_idx hav_wl ?_
                    refine wp_call_of_spec _ _ (hAdd _ mw _ X fun nw => ?_)
                    refine wp_st64 hmWl hav_idx hav_wl fun m_wl hm_wl => ?_; c0_hfast_nogrp_nobound
                    exact hJlr m_wl ⟨_, wrW, (List.length_set ..).trans hwlW, hwrW,
                      by fperm [ArenaScanMem] hm_wl⟩
                  · have hmWr : (array64 h.tarjan_reach wrW ⋆ (array (t := i8) h.values vs0.values ⋆
                        array (t := i32) h.arena vs0.arena ⋆ array64 h.tarjan_mark wlW ⋆ Ra)) mw :=
                      by fperm [ArenaScanMem] hmW
                    refine wp_ld64 hmWr hav_idx hav_wr ?_
                    refine wp_call_of_spec _ _ (hAdd _ mw _ X fun nw => ?_)
                    refine wp_st64 hmWr hav_idx hav_wr fun m_wr hm_wr => ?_; c0_hfast_nogrp_nobound
                    exact hJlr m_wr ⟨wlW, _, hwlW, (List.length_set ..).trans hwrW,
                      by fperm [ArenaScanMem] hm_wr⟩
                · exact hJl mw ⟨wlW, wrW, hwlW, hwrW, hmW⟩
              · exact hJif _ mw ⟨wlW, wrW, hwlW, hwrW, hmW⟩)
            (fun _ hJsz => by c0_hfast_nogrp_nobound <;> exact hJsz _ m2 rfl)
        · exact hJif _ m2 ⟨wl2, wr2, hwl2, hwr2, hm2_a⟩
      · intro B L st ms hB hL hst
        rcases st with ⟨sz, ci⟩; rcases hst with ⟨hci_le, rfl⟩
        rw [Blocks.get_here]; dsimp only at hci_le; c0_hfast_nogrp_nobound
        · have hci_lt : ci.toNat < clen := arena_ci_lt hcl_lt hc
          have hp3ci_al : p.toNat + 3 + ci.toNat < h.arena_len.toNat :=
            Nat.lt_of_lt_of_le (Nat.add_lt_add_left hci_lt _) hcl_add_le
          have hp3ci : (p + 3#64 + ci).toNat = p.toNat + 3 + ci.toNat := by
            rw [BitVec.toNat_add, hp3_bv,
              Nat.mod_eq_of_lt (Nat.lt_trans (Nat.lt_trans hp3ci_al halen_lt) (by decide))]
          have hp3ci_ar : p.toNat + 3 + ci.toNat < vs0.arena.length :=
            Nat.lt_of_lt_of_le hp3ci_al harena_len
          refine wp_ld32 hm2_ar hp3ci hp3ci_ar ?_; c0_hfast_nogrp_nobound
          refine wp_join_group (ts := [Ty.bool, i64]) (fun _ ms' => m2 = ms')
            (fun _ p' ms' hmeq => by
              subst hmeq; rw [Blocks.get_here, wp_let_add_eq, wp_jump]
              have hci1 : (ci + 1#64).toNat = ci.toNat + 1 := bv64_add1_toNat
                (Nat.lt_trans (Nat.lt_trans hci_lt hcl_lt) (by decide))
              exact hL ⟨p'.2.1, ci + 1#64⟩ m2
                (by dsimp only; rw [hci1]; exact nat_sub_lt_sub_succ hci_lt)
                ⟨by dsimp only; rw [hci1]; exact Nat.succ_le_of_lt hci_lt, rfl⟩)
            (fun _ hJv => ?_)
          c0_hfast_nogrp_nobound
          · have hlit_lt : (vs0.arena[p.toNat + 3 + ci.toNat]'hp3ci_ar).toNat <
                vs0.values.length := by
              have h1 : (vs0.arena[p.toNat + 3 + ci.toNat]'hp3ci_ar).toNat % 2 ^ 64 <
                  (h.cur_vars <<< (1 : Nat)).toNat := hc
              rw [hnlits, Nat.mod_eq_of_lt (Nat.lt_trans
                (vs0.arena[p.toNat + 3 + ci.toNat]'hp3ci_ar).isLt (by decide))] at h1
              exact Nat.lt_of_lt_of_le h1 hvals_len
            refine wp_ld8 hm2_a (bv32_zext64_toNat _) hlit_lt ?_
            c0_hfast_nogrp_nobound
            · exact hB ⟨true, sz, ci⟩ m2 rfl
            · refine wp_join_group (ts := [i64]) (fun _ ms' => m2 = ms')
                (fun _ p' ms' hmeq => by
                  subst hmeq; rw [Blocks.get_here]; c0_hfast_nogrp_nobound
                  exact hJv (false, p'.1, ()) m2 rfl)
                (fun _ hJinc => by c0_hfast_nogrp_nobound <;> exact hJinc _ m2 rfl)
          · exact hJv (false, sz, ()) m2 rfl
        · exact hB ⟨false, sz, ci⟩ m2 rfl
      · intro B L _ hL; exact hL ⟨0#64, 0#64⟩ m2 ⟨Nat.zero_le _, rfl⟩
    · exact hJcl m2 ⟨wl2, wr2, hwl2, hwr2, hm2_a⟩
    · exact hJcl m2 ⟨wl2, wr2, hwl2, hwr2, hm2_a⟩
  · exact hAfter2 p m2 ⟨wl2, wr2, hwl2, hwr2, hm2⟩

end LeanQbe.T.Examples.Kissat.Proofs.Reorder
