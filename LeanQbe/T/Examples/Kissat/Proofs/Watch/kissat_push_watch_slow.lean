/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Watch
public import LeanQbe.T.Examples.Kissat.Src.Watch
public import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Examples.Kissat.Proofs.Watch.Basic
import LeanQbe.T.Examples.Kissat.Proofs.Watch.PushDefragHelpers
import LeanQbe.T.Examples.Kissat.Proofs.Common.BitVec
import LeanQbe.T.Logic.FrameCalc.HeadRules
import LeanQbe.T.Logic.FrameCalc.Std.BytesLemmas
import LeanQbe.T.Logic.ControlComb
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.Rules

/-!
# WP Soundness Proof for `kissat_push_watch_slow` (`Proofs.Watch.kissat_push_watch_slow`)

Verifies `Src.Watch.kissat_push_watch_slow_body` against `Spec.Watch.pushWatchSlowSpec`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Kissat.Proofs.Watch

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.FC
open FC.Head
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Dense
open LeanQbe.T.Examples.Kissat.Spec.Watch
open LeanQbe.T.Examples.Kissat.Src.Watch

/-! ## 1. Pure `Nat`, `BitVec`, `List` & `FullHdr` Micro-Kit -/

private theorem pw_cnt_pos {cnt : BitVec 32} (hc : cnt.toNat = 1 ∨ cnt.toNat = 2) :
    1 ≤ cnt.toNat := hc.elim (fun h => by rw [h]; decide) (fun h => by rw [h]; decide)

private theorem pw_add_le_of_le_sub {a b c : Nat} (hab : a ≤ b) (hc : c ≤ b - a) : a + c ≤ b :=
  Nat.add_comm a c ▸ (Nat.le_sub_iff_add_le hab).mp hc

private theorem pw_sub_succ_lt {n k : Nat} (hk : k < n) : n - (k + 1) < n - k :=
  Nat.sub_lt_sub_left hk (Nat.lt_succ_self k)

private theorem pw_lt64_32 {a : Nat} (h : a < 2 ^ 32) : a < 2 ^ 64 := Nat.lt_trans h (by decide)
private theorem pw_lt64_33 {a : Nat} (h : a < 2 ^ 33) : a < 2 ^ 64 := Nat.lt_trans h (by decide)

private theorem pw_bv32_shl1_toNat (x : BitVec 32) :
    (x.setWidth 64 <<< (1 : Nat)).toNat = 2 * x.toNat := by
  have hlt : 2 * (x.setWidth 64).toNat < 2 ^ 64 := by
    rw [wt_bv32_setWidth64]; exact pw_lt64_33 (Nat.two_mul x.toNat ▸ Nat.add_lt_add x.isLt x.isLt)
  rw [Common.bv64_shl1_nat_toNat hlt, wt_bv32_setWidth64]

private theorem pw_bv32_shl1_add1_toNat (x : BitVec 32) :
    (x.setWidth 64 <<< (1 : Nat) + 1#64).toNat = 2 * x.toNat + 1 := by
  have hlt : (x.setWidth 64 <<< (1 : Nat)).toNat + 1 < 2 ^ 64 := by
    rw [pw_bv32_shl1_toNat]
    exact Nat.lt_trans (Nat.succ_lt_succ (Nat.two_mul x.toNat ▸ Nat.add_lt_add x.isLt x.isLt))
      (by decide)
  rw [Common.bv64_add1_toNat hlt, pw_bv32_shl1_toNat]

private theorem pw_bv64_add_trunc32 {a b : BitVec 64} (h : a.toNat + b.toNat < 2 ^ 32) :
    BitVec.setWidth 32 (a + b) = BitVec.ofNat 32 (a.toNat + b.toNat) :=
  BitVec.eq_of_toNat_eq (by
    have hs := Common.bv64_add_toNat (pw_lt64_32 h)
    rw [Common.bv64_trunc32_toNat (hs.symm ▸ h), hs, wt_bv32_ofNat h])

private theorem pw_lit_wv_2 {h0 h : FullHdr} {vs0 vs : ArrVals} {lit : Nat}
    (hst : WatchPushState h0 h vs0 vs) (hlit : lit < 2 * h0.cur_vars.toNat) :
    2 * lit + 2 ≤ vs.watch_vec.length := by
  have h1 : lit + 1 ≤ 2 * h.max_vars.toNat := Nat.succ_le_of_lt (Nat.lt_of_lt_of_le
    (hst.2.1.symm ▸ hlit) (Nat.mul_le_mul_left 2 hst.2.2.1.cur_vars_le))
  rw [wt_arrLensOk_watch_vec hst.2.2.2.1]
  have := Nat.mul_le_mul_left 2 h1
  rwa [Nat.mul_add, Nat.mul_one, ← Nat.mul_assoc] at this

private theorem pw_lit_wv0 {h0 h : FullHdr} {vs0 vs : ArrVals} {lit : Nat}
    (hst : WatchPushState h0 h vs0 vs) (hlit : lit < 2 * h0.cur_vars.toNat) :
    2 * lit < vs.watch_vec.length :=
  Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right (by decide : 0 < 2)) (pw_lit_wv_2 hst hlit)

private theorem pw_lit_wv1 {h0 h : FullHdr} {vs0 vs : ArrVals} {lit : Nat}
    (hst : WatchPushState h0 h vs0 vs) (hlit : lit < 2 * h0.cur_vars.toNat) :
    2 * lit + 1 < vs.watch_vec.length :=
  Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (pw_lit_wv_2 hst hlit)

private theorem pw_wlen_le0 {h0 h : FullHdr} {vs0 vs : ArrVals}
    (hst : WatchPushState h0 h vs0 vs) : h.wlen.toNat ≤ h0.wcap.toNat :=
  congrArg BitVec.toNat (cfgEq_wcap hst.1) ▸ hst.2.2.1.wlen_le

private theorem pw_wstk_cap0 {h0 h : FullHdr} {vs0 vs : ArrVals}
    (hst : WatchPushState h0 h vs0 vs) : vs.watch_stk.length = h0.wcap.toNat :=
  (wt_arrLensOk_watch_stk hst.2.2.2.1).trans (congrArg BitVec.toNat (cfgEq_wcap hst.1))

private theorem watchOff_elem_toNat {wv : List (BitVec 32)} {i : Nat} (hi : 2 * i < wv.length) :
    (wv[2 * i]'hi).toNat = watchOff wv i := by
  unfold watchOff; rw [List.getElem?_eq_getElem hi, Option.getD_some]

private theorem watchSize_elem_toNat {wv : List (BitVec 32)} {i : Nat}
    (hi : 2 * i + 1 < wv.length) : (wv[2 * i + 1]'hi).toNat = watchSize wv i := by
  unfold watchSize; rw [List.getElem?_eq_getElem hi, Option.getD_some]

private theorem pw_sent2 {stk : List (BitVec 32)} {p cnt : Nat} (hcnt2 : cnt = 2)
    (h0 : stk[p]? = some 0xFFFFFFFF#32) (h1 : stk[p + 1]? = some 0xFFFFFFFF#32) :
    ∀ k < cnt, stk[p + k]? = some 0xFFFFFFFF#32 := fun k hk => by
  rw [hcnt2] at hk
  cases k with
  | zero => exact h0
  | succ k' => cases k' with
    | zero => exact h1
    | succ k'' => exact absurd hk (Nat.not_lt.mpr (Nat.le_add_left 2 k''))

private theorem list_splice_self {α : Type _} (xs : List α) (off len : Nat) :
    xs.take off ++ (xs.drop off).take len ++ xs.drop (off + len) = xs := by
  rw [List.append_assoc, ← List.drop_drop, List.take_append_drop, List.take_append_drop]

private theorem fullHdr_set_wlen_self (h : FullHdr) : h.set_wlen h.wlen = h :=
  FullHdr.toBytes_inj (by
    rw [← FullHdr.set_wlen_toBytes, ← FullHdr.slice_wlen]; exact list_splice_self h.toBytes 56 8)

private theorem fullHdr_set_wusable_self (h : FullHdr) : h.set_wusable h.wusable = h :=
  FullHdr.toBytes_inj (by
    rw [← FullHdr.set_wusable_toBytes, ← FullHdr.slice_wusable]
    exact list_splice_self h.toBytes 464 8)

private theorem pushWatchHdr_defrag {h0 h2 : FullHdr} (wlen' : BitVec 64)
    (heq : h2 = pushWatchHdr h0 h2.wlen h2.wusable) :
    defragHdr h2 wlen' =
      pushWatchHdr h0 (defragHdr h2 wlen').wlen (defragHdr h2 wlen').wusable := by
  have hwu : (defragHdr h2 wlen').wusable = 0#64 := (pushWatchHdr_fields h2 wlen' 0#64).2.1
  have hwl : (defragHdr h2 wlen').wlen = wlen' := (pushWatchHdr_fields h2 wlen' 0#64).1
  rw [hwl, hwu, heq, defragHdr_pushWatchHdr]

private theorem pushWatchHdr_setWlen {h0 h2 : FullHdr} (wlen' : BitVec 64)
    (heq : h2 = pushWatchHdr h0 h2.wlen h2.wusable) :
    h2.set_wlen wlen' = pushWatchHdr h0 wlen' h2.wusable := by
  let H := pushWatchHdr h0 h2.wlen h2.wusable
  have hwu : H.wusable = h2.wusable := (pushWatchHdr_fields h0 h2.wlen h2.wusable).2.1
  calc h2.set_wlen wlen' = H.set_wlen wlen' := congrArg (·.set_wlen wlen') heq
    _ = (H.set_wusable H.wusable).set_wlen wlen' := by rw [fullHdr_set_wusable_self]
    _ = pushWatchHdr H wlen' H.wusable := set_wusable_set_wlen_eq _ _ _
    _ = pushWatchHdr h0 wlen' h2.wusable := by rw [pushWatchHdr_comp, hwu]

private theorem pushWatchHdr_setWu {h0 h2 : FullHdr} (wu' : BitVec 64)
    (heq : h2 = pushWatchHdr h0 h2.wlen h2.wusable) :
    h2.set_wusable wu' = pushWatchHdr h0 h2.wlen wu' := by
  let H := pushWatchHdr h0 h2.wlen h2.wusable
  have hwl : H.wlen = h2.wlen := (pushWatchHdr_fields h0 h2.wlen h2.wusable).1
  calc h2.set_wusable wu' = H.set_wusable wu' := congrArg (·.set_wusable wu') heq
    _ = (H.set_wlen H.wlen).set_wusable wu' := by rw [fullHdr_set_wlen_self]
    _ = pushWatchHdr H H.wlen wu' := set_wlen_set_wusable_eq _ _ _
    _ = pushWatchHdr h0 h2.wlen wu' := by rw [pushWatchHdr_comp, hwl]

private theorem pushWatchHdr_setWu_setWlen {h0 h2 : FullHdr} (wu' wlen' : BitVec 64)
    (heq : h2 = pushWatchHdr h0 h2.wlen h2.wusable) :
    (h2.set_wusable wu').set_wlen wlen' = pushWatchHdr h0 wlen' wu' := by
  rw [heq, set_wusable_set_wlen_eq, pushWatchHdr_comp]

private theorem cfgEq_watch_vec {h h' : FullHdr} (hc : h.CfgEq h') : h'.watch_vec = h.watch_vec :=
  congrArg FullHdrCfg.watch_vec hc

private theorem cfgEq_watch_stk {h h' : FullHdr} (hc : h.CfgEq h') : h'.watch_stk = h.watch_stk :=
  congrArg FullHdrCfg.watch_stk hc

/-! ## 2. Opaque `PushMem` / `PwCtx` State & Domain Helpers -/

private def PushMem (hp : BitVec 64) (h0 h : FullHdr)
    (wvec wstk wsort : List (BitVec 32)) (R : Mem 64 → Prop) : Mem 64 → Prop :=
  Eq (h.At hp) ⋆ (array (t := i32) h0.watch_vec wvec ⋆
    (array (t := i32) h0.watch_stk wstk ⋆ (array (t := i32) h0.wsort wsort ⋆ R)))

private def PushSt (h0 : FullHdr) (vs0 : ArrVals) (h : FullHdr) (vs : ArrVals) : Prop :=
  h = pushWatchHdr h0 h.wlen h.wusable ∧ WatchPushState h0 h vs0 vs

private def PwCtx (Γ : Env) (hp : BitVec 64) (h0 : FullHdr) (vs0 : ArrVals)
    (R : Mem 64 → Prop) (lit w0 w1 cnt : BitVec 32) (Q : Post [.bool]) : Prop :=
  Γ.Has "kissat_defrag_vectors_impl" defragVectorsImplSpec ∧
  h0.wcap.toNat < 2 ^ 32 ∧
  lit.toNat < 2 * h0.cur_vars.toNat ∧
  (cnt.toNat = 1 ∨ cnt.toNat = 2) ∧
  (cnt.toNat = 1 → w0 ≠ 0xFFFFFFFF#32) ∧
  (cnt.toNat = 2 → w0 ≠ 0xFFFFFFFF#32 ∧ w1 ≠ 0xFFFFFFFF#32) ∧
  WPushPost hp h0 vs0 R lit w0 w1 cnt Q

private theorem PwCtx.defrag {Γ hp h0 vs0 R lit w0 w1 cnt Q}
    (h : PwCtx Γ hp h0 vs0 R lit w0 w1 cnt Q) :
    Γ.Has "kissat_defrag_vectors_impl" defragVectorsImplSpec := h.1
private theorem PwCtx.wc0 {Γ hp h0 vs0 R lit w0 w1 cnt Q}
    (h : PwCtx Γ hp h0 vs0 R lit w0 w1 cnt Q) : h0.wcap.toNat < 2 ^ 32 := h.2.1
private theorem PwCtx.hlit {Γ hp h0 vs0 R lit w0 w1 cnt Q}
    (h : PwCtx Γ hp h0 vs0 R lit w0 w1 cnt Q) : lit.toNat < 2 * h0.cur_vars.toNat := h.2.2.1
private theorem PwCtx.c12 {Γ hp h0 vs0 R lit w0 w1 cnt Q}
    (h : PwCtx Γ hp h0 vs0 R lit w0 w1 cnt Q) : cnt.toNat = 1 ∨ cnt.toNat = 2 := h.2.2.2.1
private theorem PwCtx.hw0 {Γ hp h0 vs0 R lit w0 w1 cnt Q}
    (h : PwCtx Γ hp h0 vs0 R lit w0 w1 cnt Q) : cnt.toNat = 1 → w0 ≠ 0xFFFFFFFF#32 := h.2.2.2.2.1
private theorem PwCtx.hw1 {Γ hp h0 vs0 R lit w0 w1 cnt Q}
    (h : PwCtx Γ hp h0 vs0 R lit w0 w1 cnt Q) :
    cnt.toNat = 2 → w0 ≠ 0xFFFFFFFF#32 ∧ w1 ≠ 0xFFFFFFFF#32 := h.2.2.2.2.2.1
private theorem PwCtx.post {Γ hp h0 vs0 R lit w0 w1 cnt Q}
    (h : PwCtx Γ hp h0 vs0 R lit w0 w1 cnt Q) : WPushPost hp h0 vs0 R lit w0 w1 cnt Q :=
  h.2.2.2.2.2.2

private theorem PushSt.wsort_len {h0 h : FullHdr} {vs0 vs : ArrVals} (hp : PushSt h0 vs0 h vs) :
    vs.wsort.length = 2 * h0.max_vars.toNat := by
  rw [wt_arrLensOk_wsort hp.2.2.2.2.1, cfgEq_max_vars hp.2.1]

private theorem PushSt.pres_sz {h0 h : FullHdr} {vs0 vs : ArrVals} {lit : Nat}
    (hp : PushSt h0 vs0 h vs) (hlit : lit < 2 * h0.cur_vars.toNat) :
    watchSize vs.watch_vec lit = watchSize vs0.watch_vec lit := (hp.2.2.2.2.2.2.1 lit hlit).1

private theorem PushSt.bounds_lit {h0 h : FullHdr} {vs0 vs : ArrVals} {lit : Nat}
    (hp : PushSt h0 vs0 h vs) (hlit : lit < 2 * h0.cur_vars.toNat) :
    watchOff vs.watch_vec lit + watchSize vs.watch_vec lit ≤ h.wlen.toNat :=
  hp.2.2.2.2.2.1.bounds lit (hp.2.2.1.symm ▸ hlit)

private theorem PushSt.pos_off {h0 h : FullHdr} {vs0 vs : ArrVals} {lit : Nat}
    (hp : PushSt h0 vs0 h vs) (hlit : lit < 2 * h0.cur_vars.toNat)
    (hpos : 0 < watchSize vs.watch_vec lit) : 1 ≤ watchOff vs.watch_vec lit :=
  hp.2.2.2.2.2.1.pos_off lit (hp.2.2.1.symm ▸ hlit) hpos

private theorem pushMem_to_arrSet {hp : BitVec 64} {h0 h : FullHdr} (hc : h0.CfgEq h)
    (vs : ArrVals) {wvec wstk wsort : List (BitVec 32)} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : PushMem hp h0 h wvec wstk wsort R m) :
    (Eq (h.At hp) ⋆ ArrSet h watchPushArrs (wpSet vs wvec wstk wsort) ⋆ R) m := by
  rw [wpArrSet_eq h0 h hc vs]; simp only [sep_assoc]; exact hm

private theorem pushMem_of_arrSet {hp : BitVec 64} {h0 h : FullHdr} (hc : h0.CfgEq h)
    (vs : ArrVals) {wvec wstk wsort : List (BitVec 32)} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (Eq (h.At hp) ⋆ ArrSet h watchPushArrs (wpSet vs wvec wstk wsort) ⋆ R) m) :
    PushMem hp h0 h wvec wstk wsort R m := by
  rw [wpArrSet_eq h0 h hc vs] at hm; simp only [sep_assoc] at hm; exact hm

private theorem sep_rot2 {A B R : Mem 64 → Prop} {m : Mem 64}
    (h : (A ⋆ (B ⋆ R)) m) : (B ⋆ (A ⋆ R)) m := by
  rw [← sep_assoc, sep_comm A B, sep_assoc] at h; exact h

private theorem sep_rot3 {A B C R : Mem 64 → Prop} {m : Mem 64}
    (h : (A ⋆ (B ⋆ (C ⋆ R))) m) : (C ⋆ (A ⋆ (B ⋆ R))) m :=
  sep_rot2 (sep_mono_r (fun _ => sep_rot2) h)

private theorem sep_unrot3 {A B C R : Mem 64 → Prop} {m : Mem 64}
    (h : (C ⋆ (A ⋆ (B ⋆ R))) m) : (A ⋆ (B ⋆ (C ⋆ R))) m :=
  sep_mono_r (fun _ => sep_rot2) (sep_rot2 h)

private theorem pw_addr_mul4 (base idx : BitVec 64) {n : Nat} (hn : idx.toNat = n) :
    base + idx * 4#64 = base + BitVec.ofNat 64 (i32.bytes * n) :=
  hn ▸ congrArg (base + ·) (Common.bv64_mul4_eq idx).symm

private theorem push_slow_defrag_call {hp : BitVec 64} {h0 h2 : FullHdr} {vs0 vs2 : ArrVals}
    {R : Mem 64 → Prop} {m2 : Mem 64} {Q' : Post []} {X : XPost}
    (hp2 : PushSt h0 vs0 h2 vs2)
    (hm2 : PushMem hp h0 h2 vs2.watch_vec vs2.watch_stk vs2.wsort R m2)
    (hk : ∀ (h3 : FullHdr) (vs3 : ArrVals) (m3 : Mem 64),
      PushSt h0 vs0 h3 vs3 → h3.wusable = 0#64 →
      PushMem hp h0 h3 vs3.watch_vec vs3.watch_stk vs3.wsort R m3 → Q' () m3) :
    defragVectorsImplSpec (hp, ()) m2 Q' X := by
  refine ⟨h2, vs2, R, hp2.2.2.2.1, hp2.2.2.2.2.1, hp2.2.2.2.2.2.1, ?_, ?_⟩
  · rw [← ArrSet.congr_hdr hp2.2.1, arrSet_watchPushArrs_unfold]; dsimp only [FullHdr.At]
    simp only [sep_assoc]; exact hm2
  · intro wvec' wstk' wsort' wlen' m' _ _ hb' hl' hlay' hw1' hpres' hm'
    exact hk (defragHdr h2 wlen') (wpSet vs2 wvec' wstk' wsort') m'
      ⟨pushWatchHdr_defrag wlen' hp2.1, wpush_state_defrag hp2.2 hb' hl' hlay' hw1' hpres'⟩
      (pushWatchHdr_fields h2 wlen' 0#64).2.1
      (pushMem_of_arrSet (hp2.2.1.trans (wt_defragHdr_cfgEq h2 wlen')) vs2 hm')

private theorem push_slow_bounds_fail {hp : BitVec 64} {h0 : FullHdr} {vs0 : ArrVals}
    {R : Mem 64 → Prop} {lit w0 w1 cnt : BitVec 32} {Q : Post [.bool]} {m : Mem 64}
    (hQ : WPushPost hp h0 vs0 R lit w0 w1 cnt Q)
    (hb0 : WatchHdrBounds h0) (hl0 : ArrLensOk h0 watchPushArrs vs0)
    (hlay0 : WatchStackLayout h0.cur_vars.toNat h0.wlen.toNat vs0.watch_vec vs0.watch_stk)
    (hwhy : 2 * h0.cur_vars.toNat ≤ lit.toNat ∨ (cnt.toNat ≠ 1 ∧ cnt.toNat ≠ 2) ∨ True)
    (hm : PushMem hp h0 h0 vs0.watch_vec vs0.watch_stk vs0.wsort R m) : Q (false, ()) m :=
  wpush_fail_post hQ vs0.watch_vec vs0.watch_stk vs0.wsort h0.wlen h0.wusable
    (by rw [pushWatchHdr_self]; exact hb0) (by rw [pushWatchHdr_self]; exact hl0)
    (by rw [pushWatchHdr_self]; exact hlay0) (watchPresAll_refl _ _ _)
    (hwhy.elim Or.inl fun h => h.elim (fun h => Or.inr (Or.inl h))
      fun _ => Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl, rfl, rfl⟩)))
    (by rw [pushWatchHdr_self]; exact pushMem_to_arrSet rfl vs0 hm)

private theorem push_slow_state_fail {hp : BitVec 64} {h0 h2 : FullHdr} {vs0 vs2 : ArrVals}
    {R : Mem 64 → Prop} {lit w0 w1 cnt : BitVec 32} {Q : Post [.bool]} {m : Mem 64}
    (hQ : WPushPost hp h0 vs0 R lit w0 w1 cnt Q)
    (hp2 : PushSt h0 vs0 h2 vs2) (hwu : h2.wusable = 0#64)
    (hm : PushMem hp h0 h2 vs2.watch_vec vs2.watch_stk vs2.wsort R m) : Q (false, ()) m :=
  wpush_fail_post hQ vs2.watch_vec vs2.watch_stk vs2.wsort h2.wlen h2.wusable
    (by rw [← hp2.1]; exact hp2.2.2.2.1)
    (by rw [← hp2.1]; exact wpArrLensOk vs0 (wt_arrLensOk_watch_vec hp2.2.2.2.2.1)
          (wt_arrLensOk_watch_stk hp2.2.2.2.2.1) (wt_arrLensOk_wsort hp2.2.2.2.2.1))
    (by rw [← hp2.1]; exact hp2.2.2.2.2.2.1) hp2.2.2.2.2.2.2.1 (Or.inr (Or.inr (Or.inr hwu)))
    (by rw [← hp2.1]; exact pushMem_to_arrSet hp2.2.1 vs0 hm)

private theorem push_slow_reloc_step {hp : BitVec 64} {h0 h3 : FullHdr} {vs0 vs3 : ArrVals}
    {R : Mem 64 → Prop} {lit : BitVec 32} {k : BitVec 64} {wstk' : List (BitVec 32)} {m' : Mem 64}
    (hst : WatchPushState h0 h3 vs0 vs3) (hlit : lit.toNat < 2 * h0.cur_vars.toNat)
    (hk_lt : k.toNat < watchSize vs3.watch_vec lit.toNat) (hws_len : wstk'.length = h0.wcap.toNat)
    (hdst_lt : h3.wlen.toNat + k.toNat < wstk'.length) (hkp1 : (k + 1#64).toNat = k.toNat + 1)
    (hinv : RelocCopyInv h3.cur_vars.toNat h3.wlen.toNat vs3.watch_vec vs3.watch_stk
      lit.toNat k.toNat wstk')
    {hoff_bd : watchOff vs3.watch_vec lit.toNat + k.toNat < wstk'.length}
    (hm' : PushMem hp h0 h3 vs3.watch_vec
      ((wstk'.set (h3.wlen.toNat + k.toNat)
        (wstk'[watchOff vs3.watch_vec lit.toNat + k.toNat]'hoff_bd)).set
        (watchOff vs3.watch_vec lit.toNat + k.toNat) 0xFFFFFFFF#32) vs3.wsort R m') :
    let wstk'' := (wstk'.set (h3.wlen.toNat + k.toNat)
      (wstk'[watchOff vs3.watch_vec lit.toNat + k.toNat]'hoff_bd)).set
      (watchOff vs3.watch_vec lit.toNat + k.toNat) 0xFFFFFFFF#32
    (k + 1#64).toNat ≤ watchSize vs3.watch_vec lit.toNat ∧ wstk''.length = h0.wcap.toNat ∧
    RelocCopyInv h3.cur_vars.toNat h3.wlen.toNat vs3.watch_vec vs3.watch_stk
      lit.toNat (k + 1#64).toNat wstk'' ∧
    PushMem hp h0 h3 vs3.watch_vec wstk'' vs3.wsort R m' := by
  have hstep := wpush_reloc_step hst.2.2.2.2.1
    (by rw [wt_arrLensOk_watch_stk hst.2.2.2.1]; exact hst.2.2.1.wlen_le)
    (hst.2.1 ▸ hlit) hk_lt hinv hdst_lt
  dsimp only at hstep
  rw [List.getElem?_eq_getElem hoff_bd, Option.getD_some] at hstep
  exact ⟨hkp1.symm ▸ Nat.succ_le_of_lt hk_lt,
    by rw [List.length_set, List.length_set, hws_len], hkp1 ▸ hstep, hm'⟩

private theorem push_slow_fill_step {hp : BitVec 64} {h0 h3 : FullHdr} {vs3 : ArrVals}
    {R : Mem 64 → Prop} {lit w0 w1 : BitVec 32} {cnt ncap : Nat}
    {k : BitVec 64} {wstk_cp wstk' : List (BitVec 32)} {m' : Mem 64}
    (hcnt_pos : 1 ≤ cnt) (hlo : watchSize vs3.watch_vec lit.toNat + cnt ≤ k.toNat)
    (hk_lt : k.toNat < ncap) (hkp1 : (k + 1#64).toNat = k.toNat + 1)
    (hws_len : wstk'.length = h0.wcap.toNat)
    (hcp_lt : ∀ i < h3.wlen.toNat + watchSize vs3.watch_vec lit.toNat, wstk'[i]? = wstk_cp[i]?)
    (hat0 : wstk'[h3.wlen.toNat + watchSize vs3.watch_vec lit.toNat]? = some w0)
    (hat1 : cnt = 2 → wstk'[h3.wlen.toNat + watchSize vs3.watch_vec lit.toNat + 1]? = some w1)
    (hm' : PushMem hp h0 h3 vs3.watch_vec
      (wstk'.set (h3.wlen.toNat + k.toNat) 0xFFFFFFFF#32) vs3.wsort R m') :
    let wstk'' := wstk'.set (h3.wlen.toNat + k.toNat) 0xFFFFFFFF#32
    watchSize vs3.watch_vec lit.toNat + cnt ≤ (k + 1#64).toNat ∧ (k + 1#64).toNat ≤ ncap ∧
    wstk''.length = h0.wcap.toNat ∧
    (∀ i < h3.wlen.toNat + watchSize vs3.watch_vec lit.toNat, wstk''[i]? = wstk_cp[i]?) ∧
    wstk''[h3.wlen.toNat + watchSize vs3.watch_vec lit.toNat]? = some w0 ∧
    (cnt = 2 → wstk''[h3.wlen.toNat + watchSize vs3.watch_vec lit.toNat + 1]? = some w1) ∧
    PushMem hp h0 h3 vs3.watch_vec wstk'' vs3.wsort R m' := by
  have hsz_lt_k : watchSize vs3.watch_vec lit.toNat < k.toNat :=
    Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le (Nat.lt_succ_self _)
      (Nat.add_le_add_left hcnt_pos _)) hlo
  refine ⟨hkp1.symm ▸ Nat.le_trans hlo (Nat.le_succ _), hkp1.symm ▸ Nat.succ_le_of_lt hk_lt,
    List.length_set.trans hws_len,
    fun i hi => by
      rw [List.getElem?_set_ne (Nat.ne_of_gt (Nat.lt_trans hi (Nat.add_lt_add_left hsz_lt_k _)))]
      exact hcp_lt i hi,
    by rw [List.getElem?_set_ne (Nat.ne_of_gt (Nat.add_lt_add_left hsz_lt_k _))]; exact hat0,
    fun hc2 => by
      have h1 : watchSize vs3.watch_vec lit.toNat + 1 < k.toNat :=
        Nat.lt_of_lt_of_le (Nat.add_lt_add_left (by decide : 1 < 2) _) (hc2 ▸ hlo)
      rw [List.getElem?_set_ne (Nat.ne_of_gt
        (Nat.add_assoc h3.wlen.toNat (watchSize vs3.watch_vec lit.toNat) 1 ▸
          Nat.add_lt_add_left h1 _))]
      exact hat1 hc2, hm'⟩

/-! ## 3. Compact AST Macros & Monomorphic `FC.Head` Combinators -/

private noncomputable abbrev pwLd (hp off : BitVec 64)
    (k : Val i64 → Expr Val Cont [.bool]) : Expr Val Cont [.bool] :=
  .let_ (Op.mk (.add i64) (.var hp, .imm off, ())) fun p => .load i64 (.var p.fst) k

private noncomputable abbrev pwSt (hp off : BitVec 64) (v : Arg Val i64)
    (k : Expr Val Cont [.bool]) : Expr Val Cont [.bool] :=
  .let_ (Op.mk (.add i64) (.var hp, .imm off, ())) fun p => .store (t := i64) v (.var p.fst) k

private noncomputable abbrev pwCmp {n : Nat} (o : CmpOp)
    (a b : Arg Val (.bits n)) (e₁ e₂ : Expr Val Cont [.bool]) : Expr Val Cont [.bool] :=
  .let_ (Op.mk (.cmp o (.bits n) .bool rfl) (a, b, ())) fun c => .jnz (.var c.fst) e₁ e₂

private noncomputable abbrev pwAr3Addr (ps idx : BitVec 64)
    (k : Tup Val [i64] → Expr Val Cont [.bool]) : Expr Val Cont [.bool] :=
  .let_ (Op.mk (.mul i64) (.var idx, .imm 4, ())) fun p1 =>
  .let_ (Op.mk (.add i64) (.var ps, .var p1.fst, ())) k

private noncomputable abbrev pwVecEven (pv : BitVec 64) (lit : BitVec 32)
    (k : Tup Val [i64] → Expr Val Cont [.bool]) : Expr Val Cont [.bool] :=
  .let_ (Op.mk (.zext 32 64) (.var lit, ())) fun p1 =>
  .let_ (Op.mk (.sext 32 64) (.imm 1, ())) fun p2 =>
  .let_ (Op.mk (.shl i64) (.var p1.fst, .var p2.fst, ())) fun p3 =>
  .let_ (Op.mk (.mul i64) (.var p3.fst, .imm 4, ())) fun p4 =>
  .let_ (Op.mk (.add i64) (.var pv, .var p4.fst, ())) k

private noncomputable abbrev pwVecOdd (pv : BitVec 64) (lit : BitVec 32)
    (k : Tup Val [i64] → Expr Val Cont [.bool]) : Expr Val Cont [.bool] :=
  .let_ (Op.mk (.zext 32 64) (.var lit, ())) fun p1 =>
  .let_ (Op.mk (.sext 32 64) (.imm 1, ())) fun p2 =>
  .let_ (Op.mk (.shl i64) (.var p1.fst, .var p2.fst, ())) fun p3 =>
  .let_ (Op.mk (.add i64) (.var p3.fst, .imm 1, ())) fun p4 =>
  .let_ (Op.mk (.mul i64) (.var p4.fst, .imm 4, ())) fun p5 =>
  .let_ (Op.mk (.add i64) (.var pv, .var p5.fst, ())) k

private noncomputable abbrev pwWlenSubCmp (hp wcap lhs : BitVec 64) (o : CmpOp)
    (e₁ e₂ : Expr Val Cont [.bool]) : Expr Val Cont [.bool] :=
  pwLd hp 56 fun ld => .let_ (Op.mk (.sub i64) (.var wcap, .var ld, ())) fun p2 =>
  pwCmp o (.var lhs) (.var p2.fst) e₁ e₂

private noncomputable abbrev pwWriteW0W1 (ps pos : BitVec 64)
    (w0 w1 cnt : BitVec 32) (b : Tup Val [] → Expr Val Cont [.bool]) : Expr Val Cont [.bool] :=
  pwAr3Addr ps pos fun p => .store (t := i32) (.var w0) (.var p.fst)
    (.group (sig := [[]]) (fun _ => .cons b .nil) fun Js =>
      pwCmp .eq (.var cnt) (.imm 2)
        (.let_ (Op.mk (.add i64) (.var pos, .imm 1, ())) fun q =>
         pwAr3Addr ps q.fst fun r => .store (t := i32) (.var w1) (.var r.fst) (.jump Js.fst ()))
        (.jump Js.fst ()))

section HeadComb
variable {Γ : Env} {Q : Post [.bool]} {X : XPost} {m : Mem 64}

private theorem pw_add_vv {va vb : BitVec 64} {k : Tup Val [i64] → Expr Val Cont [.bool]}
    (h : wp Γ Q X (k (va + vb, ())) m) :
    wp Γ Q X (.let_ (Op.mk (.add i64) (.var va, .var vb, ())) k) m := head_wp_add rfl rfl h

private theorem pw_add_vi {va vb : BitVec 64} {k : Tup Val [i64] → Expr Val Cont [.bool]}
    (h : wp Γ Q X (k (va + vb, ())) m) :
    wp Γ Q X (.let_ (Op.mk (.add i64) (.var va, .imm vb, ())) k) m := head_wp_add rfl rfl h

private theorem pw_sub_vv {va vb : BitVec 64} {k : Tup Val [i64] → Expr Val Cont [.bool]}
    (h : wp Γ Q X (k (va - vb, ())) m) :
    wp Γ Q X (.let_ (Op.mk (.sub i64) (.var va, .var vb, ())) k) m := head_wp_sub rfl rfl h

private theorem pw_mul_vi {va vb : BitVec 64} {k : Tup Val [i64] → Expr Val Cont [.bool]}
    (h : wp Γ Q X (k (va * vb, ())) m) :
    wp Γ Q X (.let_ (Op.mk (.mul i64) (.var va, .imm vb, ())) k) m := head_wp_mul rfl rfl h

private theorem pw_join0 {b : Tup Val [] → Expr Val Cont [.bool]}
    {entry : Tup Cont [[]] → Expr Val Cont [.bool]} (P : Mem 64 → Prop)
    (hentry : ∀ (J : Cont []), (∀ m', P m' → J () m') → wp Γ Q X (entry (J, ())) m)
    (hbody : ∀ m', P m' → wp Γ Q X (b ()) m') :
    wp Γ Q X (.group (sig := [[]]) (fun _ => .cons b .nil) entry) m :=
  wp_join0 P (fun _ m' hp => hbody m' hp) hentry

private theorem pw_join0_pure {b : Tup Val [] → Expr Val Cont [.bool]}
    {entry : Tup Cont [[]] → Expr Val Cont [.bool]} (P : Prop)
    (hentry : ∀ (J : Cont []), (P → J () m) → wp Γ Q X (entry (J, ())) m)
    (hbody : P → wp Γ Q X (b ()) m) :
    wp Γ Q X (.group (sig := [[]]) (fun _ => .cons b .nil) entry) m :=
  wp_join0 (fun m' => m' = m ∧ P) (fun _ _ ⟨he, hp⟩ => he ▸ hbody hp)
    (fun J hJ => hentry J fun hp => hJ m ⟨rfl, hp⟩)

private theorem pw_join0_st {α : Type _} {b : Tup Val [] → Expr Val Cont [.bool]}
    {entry : Tup Cont [[]] → Expr Val Cont [.bool]} (P : α → Mem 64 → Prop)
    (hentry : ∀ (J : Cont []), (∀ st m', P st m' → J () m') → wp Γ Q X (entry (J, ())) m)
    (hbody : ∀ st m', P st m' → wp Γ Q X (b ()) m') :
    wp Γ Q X (.group (sig := [[]]) (fun _ => .cons b .nil) entry) m :=
  wp_join0 (fun m' => ∃ st, P st m') (fun _ m' ⟨st, hp⟩ => hbody st m' hp)
    (fun J hJ => hentry J fun st m' hp => hJ m' ⟨st, hp⟩)

private theorem pw_join_1_st {α : Type _} {t : Ty} {b : Tup Val [t] → Expr Val Cont [.bool]}
    {entry : Tup Cont [[t]] → Expr Val Cont [.bool]} (P : α → Val t → Mem 64 → Prop)
    (hentry : ∀ (J : Cont [t]), (∀ st x m', P st x m' → J (x, ()) m') →
      wp Γ Q X (entry (J, ())) m)
    (hbody : ∀ st x m', P st x m' → wp Γ Q X (b (x, ())) m') :
    wp Γ Q X (.group (sig := [[t]]) (fun _ => .cons b .nil) entry) m :=
  wp_join_group (fun xs m' => ∃ st, P st xs.1 m') (fun _ xs m' ⟨st, hp⟩ => hbody st xs.1 m' hp)
    (fun J hJ => hentry J fun st x m' hp => hJ (x, ()) m' ⟨st, hp⟩)

private theorem pw_join_1_pure {t : Ty} {b : Tup Val [t] → Expr Val Cont [.bool]}
    {entry : Tup Cont [[t]] → Expr Val Cont [.bool]} (P : Val t → Prop)
    (hentry : ∀ (J : Cont [t]), (∀ x, P x → J (x, ()) m) → wp Γ Q X (entry (J, ())) m)
    (hbody : ∀ x, P x → wp Γ Q X (b (x, ())) m) :
    wp Γ Q X (.group (sig := [[t]]) (fun _ => .cons b .nil) entry) m :=
  wp_join_group (fun xs m' => m' = m ∧ P xs.1) (fun _ xs _ ⟨he, hp⟩ => he ▸ hbody xs.1 hp)
    (fun J hJ => hentry J fun x hp => hJ (x, ()) m ⟨rfl, hp⟩)

private theorem pw_join_2_st {α : Type _} {t1 t2 : Ty}
    {b : Tup Val [t1, t2] → Expr Val Cont [.bool]}
    {entry : Tup Cont [[t1, t2]] → Expr Val Cont [.bool]} (P : α → Val t1 → Val t2 → Mem 64 → Prop)
    (hentry : ∀ (J : Cont [t1, t2]), (∀ st x y m', P st x y m' → J (x, y, ()) m') →
      wp Γ Q X (entry (J, ())) m)
    (hbody : ∀ st x y m', P st x y m' → wp Γ Q X (b (x, y, ())) m') :
    wp Γ Q X (.group (sig := [[t1, t2]]) (fun _ => .cons b .nil) entry) m :=
  wp_join_group (fun xs m' => ∃ st, P st xs.1 xs.2.1 m')
    (fun _ xs m' ⟨st, hp⟩ => hbody st xs.1 xs.2.1 m' hp)
    (fun J hJ => hentry J fun st x y m' hp => hJ (x, y, ()) m' ⟨st, hp⟩)

private theorem pw_join_3_st {α : Type _} {t1 t2 t3 : Ty}
    {b : Tup Val [t1, t2, t3] → Expr Val Cont [.bool]}
    {entry : Tup Cont [[t1, t2, t3]] → Expr Val Cont [.bool]}
    (P : α → Val t1 → Val t2 → Val t3 → Mem 64 → Prop)
    (hentry : ∀ (J : Cont [t1, t2, t3]), (∀ st x y z m', P st x y z m' → J (x, y, z, ()) m') →
      wp Γ Q X (entry (J, ())) m)
    (hbody : ∀ st x y z m', P st x y z m' → wp Γ Q X (b (x, y, z, ())) m') :
    wp Γ Q X (.group (sig := [[t1, t2, t3]]) (fun _ => .cons b .nil) entry) m :=
  wp_join_group (fun xs m' => ∃ st, P st xs.1 xs.2.1 xs.2.2.1 m')
    (fun _ xs m' ⟨st, hp⟩ => hbody st xs.1 xs.2.1 xs.2.2.1 m' hp)
    (fun J hJ => hentry J fun st x y z m' hp => hJ (x, y, z, ()) m' ⟨st, hp⟩)

private theorem pw_while1_st {α : Type _} {t : Ty}
    {b : Tup Cont [[t]] → Tup Val [t] → Expr Val Cont [.bool]}
    {entry : Tup Cont [[t]] → Expr Val Cont [.bool]}
    (μ : Val t → Nat) (Inv : Val t → α → Mem 64 → Prop)
    (hentry : ∀ (J : Cont [t]), (∀ x st m', Inv x st m' → J (x, ()) m') →
      wp Γ Q X (entry (J, ())) m)
    (hbody : ∀ (J : Cont [t]) (x : Val t) (st : α) (m' : Mem 64), Inv x st m' →
      (∀ x' st' m'', μ x' < μ x → Inv x' st' m'' → J (x', ()) m'') →
      wp Γ Q X (b (J, ()) (x, ())) m') :
    wp Γ Q X (.group (sig := [[t]]) (fun Js => .cons (b Js) .nil) entry) m :=
  wp_while_state1 (α := Val t × α) Prod.fst (fun p => μ p.1) (fun p m' => Inv p.1 p.2 m')
    (fun J hJ => hentry J fun x st m' hi => hJ (x, st) m' hi)
    (fun J p m' hi ih => hbody J p.1 p.2 m' hi fun x' st' m'' hlt hi' => ih (x', st') m'' hlt hi')

private theorem pw_ld_hdr {h0 h : FullHdr} {hp : BitVec 64} {wv ws wso : List (BitVec 32)}
    {R : Mem 64 → Prop} {off : Nat} {val : BitVec 64} {k : Val i64 → Expr Val Cont [.bool]}
    (hoff : off + 8 ≤ 1152) (hslice : (h.toBytes.drop off).take 8 = Int.toBytes 8 val.toInt)
    (hm : PushMem hp h0 h wv ws wso R m) (hk : wp Γ Q X (k val) m) :
    wp Γ Q X (pwLd hp (BitVec.ofNat 64 off) k) m :=
  pw_add_vi (by
    have hbl := FullHdr.toBytes_length h
    have hsp := bytes_slice hp h.toBytes off 8 (hbl.symm ▸ hoff) (hbl.symm ▸ (by decide))
    rw [hslice] at hsp; have hm1 : (bytes hp h.toBytes ⋆ _) m := hm
    rw [hsp, sep_assoc] at hm1; exact wp_load_cell64 hm1 hk)

private theorem pw_st_hdr {h0 h h' : FullHdr} {hp : BitVec 64} {wv ws wso : List (BitVec 32)}
    {R : Mem 64 → Prop} {off : Nat} {v0 : BitVec 64} {v : Arg Val i64} {k : Expr Val Cont [.bool]}
    (hoff : off + 8 ≤ 1152) (hslice : (h.toBytes.drop off).take 8 = Int.toBytes 8 v0.toInt)
    (hupd : h.toBytes.take off ++ Int.toBytes 8 v.val.toInt ++ h.toBytes.drop (off + 8) =
      h'.toBytes) (hm : PushMem hp h0 h wv ws wso R m)
    (hk : ∀ m', PushMem hp h0 h' wv ws wso R m' → wp Γ Q X k m') :
    wp Γ Q X (pwSt hp (BitVec.ofNat 64 off) v k) m := by
  refine pw_add_vi ?_
  have hlen : off + 8 ≤ h.toBytes.length := (FullHdr.toBytes_length h).symm ▸ hoff
  have hfit : h.toBytes.length ≤ 2 ^ 64 := (FullHdr.toBytes_length h).symm ▸ (by decide)
  have hsp := bytes_slice hp h.toBytes off 8 hlen hfit; rw [hslice] at hsp
  have hm1 : (bytes hp h.toBytes ⋆ _) m := hm; rw [hsp, sep_assoc] at hm1
  refine wp_store_cell64 hm1 fun m' hm' => hk m' ?_
  show (bytes hp h'.toBytes ⋆ _) m'
  rw [← hupd, bytes_slice_replace hp h.toBytes (Int.toBytes 8 v.val.toInt) off 8 hlen
    (Int.toBytes_length _ _) hfit, sep_assoc]; exact hm'

private theorem pw_ld_wlen {h0 h : FullHdr} {hp : BitVec 64} {wv ws wso : List (BitVec 32)}
    {R : Mem 64 → Prop} {k : Val i64 → Expr Val Cont [.bool]}
    (hm : PushMem hp h0 h wv ws wso R m) (hk : wp Γ Q X (k h.wlen) m) :
    wp Γ Q X (pwLd hp 56 k) m := pw_ld_hdr (off := 56) (by decide) (FullHdr.slice_wlen h) hm hk

private theorem pw_st_wlen {h0 h : FullHdr} {hp : BitVec 64} {wv ws wso : List (BitVec 32)}
    {R : Mem 64 → Prop} {v : Arg Val i64} {k : Expr Val Cont [.bool]}
    (hm : PushMem hp h0 h wv ws wso R m)
    (hk : ∀ m', PushMem hp h0 (h.set_wlen v.val) wv ws wso R m' → wp Γ Q X k m') :
    wp Γ Q X (pwSt hp 56 v k) m :=
  pw_st_hdr (off := 56) (by decide) (FullHdr.slice_wlen h) (FullHdr.set_wlen_toBytes h v.val) hm hk

private theorem pw_st_wusable {h0 h : FullHdr} {hp : BitVec 64} {wv ws wso : List (BitVec 32)}
    {R : Mem 64 → Prop} {v : Arg Val i64} {k : Expr Val Cont [.bool]}
    (hm : PushMem hp h0 h wv ws wso R m)
    (hk : ∀ m', PushMem hp h0 (h.set_wusable v.val) wv ws wso R m' → wp Γ Q X k m') :
    wp Γ Q X (pwSt hp 464 v k) m :=
  pw_st_hdr (off := 464) (by decide) (FullHdr.slice_wusable h)
    (FullHdr.set_wusable_toBytes h v.val) hm hk

private theorem pw_jnz_ult {n : Nat} {a b : Arg Val (.bits n)} {e₁ e₂ : Expr Val Cont [.bool]}
    (hT : a.val.toNat < b.val.toNat → wp Γ Q X e₁ m)
    (hF : b.val.toNat ≤ a.val.toNat → wp Γ Q X e₂ m) : wp Γ Q X (pwCmp .ult a b e₁ e₂) m :=
  head_wp_cmp_ult rfl rfl ⟨fun ht => hT (of_decide_eq_true ht),
    fun hf => hF (Nat.le_of_not_lt (of_decide_eq_false hf))⟩

private theorem pw_jnz_ule {n : Nat} {a b : Arg Val (.bits n)} {e₁ e₂ : Expr Val Cont [.bool]}
    (hT : a.val.toNat ≤ b.val.toNat → wp Γ Q X e₁ m)
    (hF : b.val.toNat < a.val.toNat → wp Γ Q X e₂ m) : wp Γ Q X (pwCmp .ule a b e₁ e₂) m :=
  head_wp_cmp_ule rfl rfl ⟨fun ht => hT (of_decide_eq_true ht),
    fun hf => hF (Nat.lt_of_not_le (of_decide_eq_false hf))⟩

private theorem pw_jnz_ugt {n : Nat} {a b : Arg Val (.bits n)} {e₁ e₂ : Expr Val Cont [.bool]}
    (hT : b.val.toNat < a.val.toNat → wp Γ Q X e₁ m)
    (hF : a.val.toNat ≤ b.val.toNat → wp Γ Q X e₂ m) : wp Γ Q X (pwCmp .ugt a b e₁ e₂) m :=
  head_wp_cmp_ugt rfl rfl ⟨fun ht => hT (of_decide_eq_true ht),
    fun hf => hF (Nat.le_of_not_lt (of_decide_eq_false hf))⟩

private theorem pw_jnz_uge {n : Nat} {a b : Arg Val (.bits n)} {e₁ e₂ : Expr Val Cont [.bool]}
    (hT : b.val.toNat ≤ a.val.toNat → wp Γ Q X e₁ m)
    (hF : a.val.toNat < b.val.toNat → wp Γ Q X e₂ m) : wp Γ Q X (pwCmp .uge a b e₁ e₂) m :=
  head_wp_cmp_uge rfl rfl ⟨fun ht => hT (of_decide_eq_true ht),
    fun hf => hF (Nat.lt_of_not_le (of_decide_eq_false hf))⟩

private theorem pw_jnz_eq {n : Nat} {a b : Arg Val (.bits n)} {e₁ e₂ : Expr Val Cont [.bool]}
    (hT : a.val = b.val → wp Γ Q X e₁ m) (hF : a.val ≠ b.val → wp Γ Q X e₂ m) :
    wp Γ Q X (pwCmp .eq a b e₁ e₂) m :=
  head_wp_cmp_eq rfl rfl ⟨fun ht => hT (beq_iff_eq.mp ht),
    fun hf => hF (beq_eq_false_iff_ne.mp hf)⟩

private theorem pw_jnz_ne {n : Nat} {a b : Arg Val (.bits n)} {e₁ e₂ : Expr Val Cont [.bool]}
    (hT : a.val ≠ b.val → wp Γ Q X e₁ m) (hF : a.val = b.val → wp Γ Q X e₂ m) :
    wp Γ Q X (pwCmp .ne a b e₁ e₂) m :=
  head_wp_cmp_ne rfl rfl ⟨fun ht => hT (bne_iff_ne.mp ht),
    fun hf => hF (bne_eq_false_iff_eq.mp hf)⟩

private theorem pw_ld_wlen_sub_jnz_ugt {h0 h : FullHdr} {hp lhs : BitVec 64}
    {wv ws wso : List (BitVec 32)} {R : Mem 64 → Prop} {e₁ e₂ : Expr Val Cont [.bool]}
    (hwl : h.wlen.toNat ≤ h0.wcap.toNat) (hm : PushMem hp h0 h wv ws wso R m)
    (hT : h0.wcap.toNat - h.wlen.toNat < lhs.toNat → wp Γ Q X e₁ m)
    (hF : h.wlen.toNat + lhs.toNat ≤ h0.wcap.toNat → wp Γ Q X e₂ m) :
    wp Γ Q X (pwWlenSubCmp hp h0.wcap lhs .ugt e₁ e₂) m :=
  pw_ld_wlen hm <| pw_sub_vv <| pw_jnz_ugt
    (fun hgt => hT (by dsimp only [Arg.val] at hgt; rwa [Common.bv64_sub_toNat hwl] at hgt))
    (fun hle => hF (pw_add_le_of_le_sub hwl
      (by dsimp only [Arg.val] at hle; rwa [Common.bv64_sub_toNat hwl] at hle)))

private theorem pw_ld_wlen_sub_jnz_ule {h0 h : FullHdr} {hp lhs : BitVec 64}
    {wv ws wso : List (BitVec 32)} {R : Mem 64 → Prop} {e₁ e₂ : Expr Val Cont [.bool]}
    (hwl : h.wlen.toNat ≤ h0.wcap.toNat) (hm : PushMem hp h0 h wv ws wso R m)
    (hT : h.wlen.toNat + lhs.toNat ≤ h0.wcap.toNat → wp Γ Q X e₁ m) (hF : wp Γ Q X e₂ m) :
    wp Γ Q X (pwWlenSubCmp hp h0.wcap lhs .ule e₁ e₂) m :=
  pw_ld_wlen hm <| pw_sub_vv <| pw_jnz_ule
    (fun hle => hT (pw_add_le_of_le_sub hwl
      (by dsimp only [Arg.val] at hle; rwa [Common.bv64_sub_toNat hwl] at hle)))
    (fun _ => hF)

private theorem pw_ld_wusable_jnz_ugt0 {h0 h : FullHdr} {hp : BitVec 64}
    {wv ws wso : List (BitVec 32)} {R : Mem 64 → Prop} {e₁ e₂ : Expr Val Cont [.bool]}
    (hm : PushMem hp h0 h wv ws wso R m)
    (hT : wp Γ Q X e₁ m) (hF : h.wusable = 0#64 → wp Γ Q X e₂ m) :
    wp Γ Q X (pwLd hp 464 fun ld => pwCmp .ugt (.var ld) (.imm 0) e₁ e₂) m :=
  pw_ld_hdr (off := 464) (by decide) (FullHdr.slice_wusable h) hm <|
    pw_jnz_ugt (fun _ => hT) fun hle => hF (BitVec.eq_of_toNat_eq (Nat.eq_zero_of_le_zero hle))

private theorem pw_wvec_even_addr {pv : BitVec 64} {lit : BitVec 32}
    {k : Tup Val [i64] → Expr Val Cont [.bool]}
    (hk : wp Γ Q X (k (pv + BitVec.ofNat 64 (i32.bytes * (2 * lit.toNat)), ())) m) :
    wp Γ Q X (pwVecEven pv lit k) m :=
  head_wp_zext rfl (by decide) <| head_wp_sext rfl (by decide) <|
    head_wp_shl_imm (c := 1) rfl rfl <| pw_mul_vi <| pw_add_vv <|
      (pw_addr_mul4 pv _ (pw_bv32_shl1_toNat lit)).symm ▸ hk

private theorem pw_wvec_odd_addr {pv : BitVec 64} {lit : BitVec 32}
    {k : Tup Val [i64] → Expr Val Cont [.bool]}
    (hk : wp Γ Q X (k (pv + BitVec.ofNat 64 (i32.bytes * (2 * lit.toNat + 1)), ())) m) :
    wp Γ Q X (pwVecOdd pv lit k) m :=
  head_wp_zext rfl (by decide) <| head_wp_sext rfl (by decide) <|
    head_wp_shl_imm (c := 1) rfl rfl <| pw_add_vi <| pw_mul_vi <| pw_add_vv <|
      (pw_addr_mul4 pv _ (pw_bv32_shl1_add1_toNat lit)).symm ▸ hk

private theorem pw_ld_wvec_pair {hp : BitVec 64} {h0 h : FullHdr} {wv ws wso : List (BitVec 32)}
    {R : Mem 64 → Prop} {lit : BitVec 32}
    {k : Tup Val [i64] → Tup Val [i64] → Expr Val Cont [.bool]}
    (h0lt : 2 * lit.toNat < wv.length) (h1lt : 2 * lit.toNat + 1 < wv.length)
    (hm : PushMem hp h0 h wv ws wso R m)
    (hk : ∀ off64 sz64 : BitVec 64,
      off64.toNat = watchOff wv lit.toNat → sz64.toNat = watchSize wv lit.toNat →
      off64.toNat < 2 ^ 32 → sz64.toNat < 2 ^ 32 → wp Γ Q X (k (off64, ()) (sz64, ())) m) :
    wp Γ Q X (pwVecEven h0.watch_vec lit fun a => .load i32 (.var a.fst) fun ld0 =>
      .let_ (Op.mk (.zext 32 64) (.var ld0, ())) fun po =>
      pwVecOdd h0.watch_vec lit fun b => .load i32 (.var b.fst) fun ld1 =>
      .let_ (Op.mk (.zext 32 64) (.var ld1, ())) (k po)) m :=
  pw_wvec_even_addr <| wp_load_array (t := i32) (by decide) rfl h0lt (sep_rot2 hm) <|
  head_wp_zext rfl (by decide) <|
  pw_wvec_odd_addr <| wp_load_array (t := i32) (by decide) rfl h1lt (sep_rot2 hm) <|
  head_wp_zext rfl (by decide) <|
  hk _ _ ((wt_bv32_setWidth64 _).trans (watchOff_elem_toNat h0lt))
    ((wt_bv32_setWidth64 _).trans (watchSize_elem_toNat h1lt))
    (by rw [wt_bv32_setWidth64]; exact (wv[2 * lit.toNat]'h0lt).isLt)
    (by rw [wt_bv32_setWidth64]; exact (wv[2 * lit.toNat + 1]'h1lt).isLt)

private theorem pw_st_wvec_even_trunc {hp x : BitVec 64} {h0 h : FullHdr}
    {wv ws wso : List (BitVec 32)} {R : Mem 64 → Prop} {lit : BitVec 32} {k : Expr Val Cont [.bool]}
    (hlt : 2 * lit.toNat < wv.length) (hm : PushMem hp h0 h wv ws wso R m)
    (hk : ∀ m', PushMem hp h0 h (wv.set (2 * lit.toNat) (x.setWidth 32)) ws wso R m' →
      wp Γ Q X k m') :
    wp Γ Q X (pwVecEven h0.watch_vec lit fun p => .let_ (Op.mk (.trunc 64 32) (.var x, ())) fun q =>
      .store (t := i32) (.var q.fst) (.var p.fst) k) m :=
  pw_wvec_even_addr <| head_wp_trunc rfl (by decide) <|
    wp_store_array (t := i32) (by decide) rfl hlt (sep_rot2 hm) fun m' hm' => hk m' (sep_rot2 hm')

private theorem pw_st_wvec_odd_var {hp : BitVec 64} {h0 h : FullHdr}
    {wv ws wso : List (BitVec 32)} {R : Mem 64 → Prop} {lit v : BitVec 32}
    {k : Expr Val Cont [.bool]}
    (hlt : 2 * lit.toNat + 1 < wv.length) (hm : PushMem hp h0 h wv ws wso R m)
    (hk : ∀ m', PushMem hp h0 h (wv.set (2 * lit.toNat + 1) v) ws wso R m' → wp Γ Q X k m') :
    wp Γ Q X (pwVecOdd h0.watch_vec lit fun p => .store (t := i32) (.var v) (.var p.fst) k) m :=
  pw_wvec_odd_addr <|
    wp_store_array (t := i32) (by decide) rfl hlt (sep_rot2 hm) fun m' hm' => hk m' (sep_rot2 hm')

private theorem pw_st_wvec_odd_add_trunc {hp a b : BitVec 64} {h0 h : FullHdr}
    {wv ws wso : List (BitVec 32)} {R : Mem 64 → Prop} {lit : BitVec 32} {k : Expr Val Cont [.bool]}
    (hlt : 2 * lit.toNat + 1 < wv.length) (hm : PushMem hp h0 h wv ws wso R m)
    (hk : ∀ m', PushMem hp h0 h (wv.set (2 * lit.toNat + 1) ((a + b).setWidth 32)) ws wso R m' →
      wp Γ Q X k m') :
    wp Γ Q X (pwVecOdd h0.watch_vec lit fun p => .let_ (Op.mk (.add i64) (.var a, .var b, ()))
      fun q => .let_ (Op.mk (.trunc 64 32) (.var q.fst, ())) fun r =>
      .store (t := i32) (.var r.fst) (.var p.fst) k) m :=
  pw_wvec_odd_addr <| pw_add_vv <| head_wp_trunc rfl (by decide) <|
    wp_store_array (t := i32) (by decide) rfl hlt (sep_rot2 hm) fun m' hm' => hk m' (sep_rot2 hm')

private theorem pw_ld_ar3 {hp idx : BitVec 64} {h0 h : FullHdr} {wv ws wso : List (BitVec 32)}
    {R : Mem 64 → Prop} {n : Nat} {k : Val i32 → Expr Val Cont [.bool]}
    (hn : idx.toNat = n) (hlt : n < ws.length) (hm : PushMem hp h0 h wv ws wso R m)
    (hk : wp Γ Q X (k (ws[n]'hlt)) m) :
    wp Γ Q X (pwAr3Addr h0.watch_stk idx fun p => .load i32 (.var p.fst) k) m :=
  pw_mul_vi <| pw_add_vv <|
    wp_load_array (t := i32) (by decide) (pw_addr_mul4 h0.watch_stk idx hn) hlt (sep_rot3 hm) hk

private theorem pw_st_ar3 {hp idx : BitVec 64} {h0 h : FullHdr} {wv ws wso : List (BitVec 32)}
    {R : Mem 64 → Prop} {n : Nat} {v : Arg Val i32} {k : Expr Val Cont [.bool]}
    (hn : idx.toNat = n) (hlt : n < ws.length) (hm : PushMem hp h0 h wv ws wso R m)
    (hk : ∀ m', PushMem hp h0 h wv (ws.set n v.val) wso R m' → wp Γ Q X k m') :
    wp Γ Q X (pwAr3Addr h0.watch_stk idx fun p => .store (t := i32) v (.var p.fst) k) m :=
  pw_mul_vi <| pw_add_vv <|
    wp_store_array (t := i32) (by decide) (pw_addr_mul4 h0.watch_stk idx hn) hlt (sep_rot3 hm)
      fun m' hm' => hk m' (sep_unrot3 hm')

private theorem pw_reloc_body_step {hp dst off k : BitVec 64} {h0 h : FullHdr}
    {wv ws wso : List (BitVec 32)} {R : Mem 64 → Prop} {nd no : Nat} {L : Cont [i64]}
    (hdst : (dst + k).toNat = nd) (hoff : (off + k).toNat = no)
    (hdlt : nd < ws.length) (holt : no < ws.length) (hm : PushMem hp h0 h wv ws wso R m)
    (hk : ∀ m', PushMem hp h0 h wv ((ws.set nd (ws[no]'holt)).set no 0xFFFFFFFF#32) wso R m' →
      L (k + 1#64, ()) m') :
    wp Γ Q X (.let_ (Op.mk (.add i64) (.var dst, .var k, ())) fun d1 =>
      pwAr3Addr h0.watch_stk d1.fst fun pd =>
      .let_ (Op.mk (.add i64) (.var off, .var k, ())) fun o1 =>
      pwAr3Addr h0.watch_stk o1.fst fun po =>
      .load i32 (.var po.fst) fun lw => .store (t := i32) (.var lw) (.var pd.fst)
        (.let_ (Op.mk (.add i64) (.var off, .var k, ())) fun o2 =>
         pwAr3Addr h0.watch_stk o2.fst fun po2 =>
         .store (t := i32) (.imm 4294967295) (.var po2.fst)
           (.let_ (Op.mk (.add i64) (.var k, .imm 1, ())) fun pk1 => .jump L (.var pk1.fst, ()))))
      m :=
  pw_add_vv <| pw_mul_vi <| pw_add_vv <| pw_add_vv <| pw_ld_ar3 hoff holt hm <|
  wp_store_array (t := i32) (by decide) (pw_addr_mul4 h0.watch_stk _ hdst) hdlt (sep_rot3 hm)
    fun _ hm1 => pw_add_vv <| pw_st_ar3 hoff (by rw [List.length_set]; exact holt) (sep_unrot3 hm1)
    fun m2 hm2 => pw_add_vi <| hk m2 hm2

private theorem pw_write_w0_w1_pure2 {ws : List (BitVec 32)} {w0 w1 cnt : BitVec 32} {idx : Nat}
    (hfit : idx + 2 ≤ ws.length) (hc2 : cnt.toNat = 2) :
    let ws' := (ws.set idx w0).set (idx + 1) w1
    ws'.length = ws.length ∧
    (∀ i, i < idx ∨ idx + cnt.toNat ≤ i → ws'[i]? = ws[i]?) ∧
    ws'[idx]? = some w0 ∧ (cnt.toNat = 2 → ws'[idx + 1]? = some w1) := by
  refine ⟨by rw [List.length_set, List.length_set], fun i hi => ?_, ?_, ?_⟩
  · rw [hc2] at hi
    have hne1 : idx + 1 ≠ i := hi.elim
      (fun h => Nat.ne_of_gt (Nat.lt_trans h (Nat.lt_succ_self idx)))
      (fun h => Nat.ne_of_lt (Nat.lt_of_lt_of_le (Nat.lt_succ_self (idx + 1)) h))
    have hne0 : idx ≠ i := hi.elim Nat.ne_of_gt
      (fun h => Nat.ne_of_lt (Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right (by decide : 0 < 2)) h))
    rw [List.getElem?_set_ne hne1, List.getElem?_set_ne hne0]
  · rw [List.getElem?_set_ne (Nat.ne_of_gt (Nat.lt_succ_self idx)),
      List.getElem?_set_self (Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right (by decide : 0 < 2))
        hfit)]
  · intro _; exact List.getElem?_set_self
      (by rw [List.length_set]; exact Nat.lt_of_lt_of_le (Nat.lt_succ_self (idx + 1)) hfit)

private theorem pw_write_w0_w1_pure1 {ws : List (BitVec 32)} {w0 cnt : BitVec 32} (w1 : BitVec 32)
    {idx : Nat} (hfit : idx + 1 ≤ ws.length) (hc1 : cnt.toNat = 1) :
    let ws' := ws.set idx w0
    ws'.length = ws.length ∧
    (∀ i, i < idx ∨ idx + cnt.toNat ≤ i → ws'[i]? = ws[i]?) ∧
    ws'[idx]? = some w0 ∧ (cnt.toNat = 2 → ws'[idx + 1]? = some w1) := by
  refine ⟨List.length_set, fun i hi => ?_,
    List.getElem?_set_self (Nat.lt_of_lt_of_le (Nat.lt_succ_self idx) hfit),
    fun h2 => absurd (hc1.symm.trans h2) (by decide)⟩
  rw [hc1] at hi
  exact List.getElem?_set_ne (hi.elim Nat.ne_of_gt
    (fun h => Nat.ne_of_lt (Nat.lt_of_lt_of_le (Nat.lt_succ_self idx) h)))

private theorem pw_write_w0_w1 {hp pos : BitVec 64} {h0 h : FullHdr} {wv ws wso : List (BitVec 32)}
    {R : Mem 64 → Prop} {w0 w1 cnt : BitVec 32} {idx : Nat} {b : Tup Val [] → Expr Val Cont [.bool]}
    (hidx : pos.toNat = idx) (hc12 : cnt.toNat = 1 ∨ cnt.toNat = 2)
    (hfit : idx + cnt.toNat ≤ ws.length) (h64 : idx + 1 < 2 ^ 64)
    (hm : PushMem hp h0 h wv ws wso R m)
    (hk : ∀ (ws' : List (BitVec 32)) (m' : Mem 64),
      ws'.length = ws.length → (∀ i, i < idx ∨ idx + cnt.toNat ≤ i → ws'[i]? = ws[i]?) →
      ws'[idx]? = some w0 → (cnt.toNat = 2 → ws'[idx + 1]? = some w1) →
      PushMem hp h0 h wv ws' wso R m' → wp Γ Q X (b ()) m') :
    wp Γ Q X (pwWriteW0W1 h0.watch_stk pos w0 w1 cnt b) m := by
  have hlt0 : idx < ws.length :=
    Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le (Nat.lt_succ_self idx)
      (Nat.add_le_add_left (pw_cnt_pos hc12) idx)) hfit
  refine pw_st_ar3 hidx hlt0 hm fun m1 hm1 =>
    pw_join0_st (fun (ws' : List (BitVec 32)) m' =>
        (PushMem hp h0 h wv ws' wso R m' ∧ ws'.length = ws.length) ∧
        ((∀ i, i < idx ∨ idx + cnt.toNat ≤ i → ws'[i]? = ws[i]?) ∧
          ws'[idx]? = some w0 ∧ (cnt.toNat = 2 → ws'[idx + 1]? = some w1)))
      (fun J hJ => pw_jnz_eq (fun heq => ?_) (fun hne => ?_))
      fun ws' m' hp => hk ws' m' hp.1.2 hp.2.1 hp.2.2.1 hp.2.2.2 hp.1.1
  · have hc2 : cnt.toNat = 2 := congrArg BitVec.toNat heq
    have hfit2 : idx + 2 ≤ ws.length := hc2 ▸ hfit
    have hlt1 : idx + 1 < (ws.set idx w0).length := by
      rw [List.length_set]; exact Nat.lt_of_lt_of_le (Nat.lt_succ_self (idx + 1)) hfit2
    have hadd1 : (pos + 1#64).toNat = idx + 1 := by
      rw [Common.bv64_add1_toNat (hidx.symm ▸ h64), hidx]
    have hp := pw_write_w0_w1_pure2 (w0 := w0) (w1 := w1) hfit2 hc2
    exact pw_add_vi <| pw_st_ar3 hadd1 hlt1 hm1 fun m2 hm2 =>
      hJ _ m2 ⟨⟨hm2, hp.1⟩, hp.2.1, hp.2.2.1, hp.2.2.2⟩
  · have hc1 : cnt.toNat = 1 := hc12.resolve_right fun h2 => hne (BitVec.eq_of_toNat_eq h2)
    have hp := pw_write_w0_w1_pure1 (w0 := w0) w1 (hc1 ▸ hfit) hc1
    exact hJ _ m1 ⟨⟨hm1, hp.1⟩, hp.2.1, hp.2.2.1, hp.2.2.2⟩

private theorem pw_lit_guard {h0 : FullHdr} {hp : BitVec 64} {wv ws wso : List (BitVec 32)}
    {R : Mem 64 → Prop} {lit : BitVec 32} {e₁ e₂ : Expr Val Cont [.bool]}
    (hb0 : WatchHdrBounds h0) (hm0 : PushMem hp h0 h0 wv ws wso R m)
    (hT : 2 * h0.cur_vars.toNat ≤ lit.toNat → wp Γ Q X e₁ m)
    (hF : lit.toNat < 2 * h0.cur_vars.toNat → wp Γ Q X e₂ m) :
    wp Γ Q X (.let_ (Op.mk (.zext 32 64) (.var lit, ())) fun p1 =>
      pwLd hp 776 fun ld => .let_ (Op.mk (.sext 32 64) (.imm 1, ())) fun p3 =>
      .let_ (Op.mk (.shl i64) (.var ld, .var p3.fst, ())) fun p4 =>
      pwCmp .uge (.var p1.fst) (.var p4.fst) e₁ e₂) m := by
  have hcv : (h0.cur_vars <<< (1 : Nat)).toNat = 2 * h0.cur_vars.toNat :=
    Common.bv64_shl1_nat_toNat (pw_lt64_32 (Nat.lt_trans (Nat.lt_of_le_of_lt
      (Nat.mul_le_mul_left 2 hb0.cur_vars_le) (wt_watchHdrBounds_max_vars_lt32 hb0)) (by decide)))
  exact head_wp_zext rfl (by decide) <|
    pw_ld_hdr (off := 776) (by decide) (FullHdr.slice_cur_vars h0) hm0 <|
    head_wp_sext rfl (by decide) <| head_wp_shl_imm (c := 1) rfl rfl <|
    pw_jnz_uge
      (fun hge => hT (by dsimp only [Arg.val] at hge; rwa [wt_bv32_setWidth64, hcv] at hge))
      (fun hlt => hF (by dsimp only [Arg.val] at hlt; rwa [wt_bv32_setWidth64, hcv] at hlt))

private theorem pw_hdr_mul_uge {h0 h : FullHdr} {hp : BitVec 64} {wv ws wso : List (BitVec 32)}
    {R : Mem 64 → Prop} {o1 o2 : Nat} {v1 v2 c1 c2 : BitVec 64} {e₁ e₂ : Expr Val Cont [.bool]}
    (ho1 : o1 + 8 ≤ 1152) (ho2 : o2 + 8 ≤ 1152)
    (hs1 : (h.toBytes.drop o1).take 8 = Int.toBytes 8 v1.toInt)
    (hs2 : (h.toBytes.drop o2).take 8 = Int.toBytes 8 v2.toInt)
    (hm : PushMem hp h0 h wv ws wso R m) (hT : wp Γ Q X e₁ m) (hF : wp Γ Q X e₂ m) :
    wp Γ Q X (pwLd hp (BitVec.ofNat 64 o1) fun l1 =>
      .let_ (Op.mk (.mul i64) (.var l1, .imm c1, ())) fun p1 =>
      pwLd hp (BitVec.ofNat 64 o2) fun l2 =>
      .let_ (Op.mk (.mul i64) (.var l2, .imm c2, ())) fun p2 =>
      pwCmp .uge (.var p1.fst) (.var p2.fst) e₁ e₂) m :=
  pw_ld_hdr ho1 hs1 hm <| pw_mul_vi <| pw_ld_hdr ho2 hs2 hm <| pw_mul_vi <|
    pw_jnz_uge (fun _ => hT) (fun _ => hF)

private theorem pw_caseD_epilogue {hp sz3 c64 ncap2 : BitVec 64} {h0 h3 : FullHdr}
    {wv ws wso : List (BitVec 32)} {R : Mem 64 → Prop} {lit : BitVec 32}
    (hwv0 : 2 * lit.toNat < wv.length) (hwv1 : 2 * lit.toNat + 1 < wv.length)
    (hm : PushMem hp h0 h3 wv ws wso R m)
    (hk : ∀ m', PushMem hp h0 ((h3.set_wusable (h3.wusable + sz3 + (ncap2 - (sz3 + c64)))).set_wlen
      (h3.wlen + ncap2))
      ((wv.set (2 * lit.toNat) (h3.wlen.setWidth 32)).set (2 * lit.toNat + 1)
        ((sz3 + c64).setWidth 32)) ws wso R m' → Q (true, ()) m') :
    wp Γ Q X (pwVecEven h0.watch_vec lit fun pe => .let_ (Op.mk (.trunc 64 32) (.var h3.wlen, ()))
      fun pt => .store (t := i32) (.var pt.fst) (.var pe.fst)
        (pwVecOdd h0.watch_vec lit fun po =>
         .let_ (Op.mk (.add i64) (.var sz3, .var c64, ())) fun ps =>
         .let_ (Op.mk (.trunc 64 32) (.var ps.fst, ())) fun pt2 =>
         .store (t := i32) (.var pt2.fst) (.var po.fst)
           (pwLd hp 464 fun lu =>
            .let_ (Op.mk (.add i64) (.var lu, .var sz3, ())) fun u2 =>
            .let_ (Op.mk (.add i64) (.var sz3, .var c64, ())) fun u3 =>
            .let_ (Op.mk (.sub i64) (.var ncap2, .var u3.fst, ())) fun u4 =>
            .let_ (Op.mk (.add i64) (.var u2.fst, .var u4.fst, ())) fun u5 =>
            pwSt hp 464 (.var u5.fst)
              (.let_ (Op.mk (.add i64) (.var h3.wlen, .var ncap2, ())) fun wl =>
               pwSt hp 56 (.var wl.fst) (.ret (.imm true, ())))))) m :=
  pw_st_wvec_even_trunc hwv0 hm fun _ hm1 =>
  pw_st_wvec_odd_add_trunc (by rw [List.length_set]; exact hwv1) hm1 fun _ hm2 =>
  pw_ld_hdr (off := 464) (by decide) (FullHdr.slice_wusable h3) hm2 <|
  pw_add_vv <| pw_add_vv <| pw_sub_vv <| pw_add_vv <| pw_st_wusable hm2 fun _ hm3 =>
  pw_add_vv <| pw_st_wlen hm3 fun m4 hm4 => hk m4 hm4

private theorem pw_write_w0_w1_add {hp dst sz : BitVec 64} {h0 h : FullHdr}
    {wv ws wso : List (BitVec 32)} {R : Mem 64 → Prop} {w0 w1 cnt : BitVec 32} {idx : Nat}
    {b : Tup Val [] → Expr Val Cont [.bool]}
    (hidx : (dst + sz).toNat = idx) (hc12 : cnt.toNat = 1 ∨ cnt.toNat = 2)
    (hfit : idx + cnt.toNat ≤ ws.length) (h64 : idx + 1 < 2 ^ 64)
    (hm : PushMem hp h0 h wv ws wso R m)
    (hk : ∀ (ws' : List (BitVec 32)) (m' : Mem 64),
      PushMem hp h0 h wv ws' wso R m' → ws'.length = ws.length →
      (∀ i < idx, ws'[i]? = ws[i]?) → ws'[idx]? = some w0 →
      (cnt.toNat = 2 → ws'[idx + 1]? = some w1) → wp Γ Q X (b ()) m') :
    wp Γ Q X (.let_ (Op.mk (.add i64) (.var dst, .var sz, ())) fun ds =>
      pwAr3Addr h0.watch_stk ds.fst fun pds => .store (t := i32) (.var w0) (.var pds.fst)
        (.group (sig := [[]]) (fun _ => .cons b .nil) fun Jw =>
          pwCmp .eq (.var cnt) (.imm 2)
            (.let_ (Op.mk (.add i64) (.var dst, .var sz, ())) fun q0 =>
             .let_ (Op.mk (.add i64) (.var q0.fst, .imm 1, ())) fun q1 =>
             pwAr3Addr h0.watch_stk q1.fst fun q2 =>
             .store (t := i32) (.var w1) (.var q2.fst) (.jump Jw.fst ()))
            (.jump Jw.fst ()))) m := by
  have hlt0 : idx < ws.length :=
    Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le (Nat.lt_succ_self idx)
      (Nat.add_le_add_left (pw_cnt_pos hc12) idx)) hfit
  refine pw_add_vv <| pw_st_ar3 hidx hlt0 hm fun m1 hm1 =>
    pw_join0_st (fun (ws' : List (BitVec 32)) m' =>
        (PushMem hp h0 h wv ws' wso R m' ∧ ws'.length = ws.length) ∧
        ((∀ i < idx, ws'[i]? = ws[i]?) ∧ ws'[idx]? = some w0 ∧
          (cnt.toNat = 2 → ws'[idx + 1]? = some w1)))
      (fun Jw hJw => pw_jnz_eq (fun heq => ?_) fun hne => ?_)
      fun ws' m' hp => hk ws' m' hp.1.1 hp.1.2 hp.2.1 hp.2.2.1 hp.2.2.2
  · have hc2 : cnt.toNat = 2 := congrArg BitVec.toNat heq
    have hfit2 : idx + 2 ≤ ws.length := hc2 ▸ hfit
    have hlt1 : idx + 1 < (ws.set idx w0).length := by
      rw [List.length_set]; exact Nat.lt_of_lt_of_le (Nat.lt_succ_self (idx + 1)) hfit2
    have hadd1 : (dst + sz + 1#64).toNat = idx + 1 := by
      rw [Common.bv64_add1_toNat (hidx.symm ▸ h64), hidx]
    have hp := pw_write_w0_w1_pure2 (w0 := w0) (w1 := w1) hfit2 hc2
    exact pw_add_vv <| pw_add_vi <| pw_st_ar3 hadd1 hlt1 hm1 fun m2 hm2 =>
      hJw _ m2 ⟨⟨hm2, hp.1⟩, fun i hi => hp.2.1 i (Or.inl hi), hp.2.2.1, hp.2.2.2⟩
  · have hc1 : cnt.toNat = 1 := hc12.resolve_right fun h2 => hne (BitVec.eq_of_toNat_eq h2)
    have hp := pw_write_w0_w1_pure1 (w0 := w0) w1 (hc1 ▸ hfit) hc1
    exact hJw _ m1 ⟨⟨hm1, hp.1⟩, fun i hi => hp.2.1 i (Or.inl hi), hp.2.2.1, hp.2.2.2⟩

end HeadComb

/-! ## 4. Modular Abstract-Continuation Phase Combinators -/

section PhaseComb
variable {Γ : Env} {Q : Post [.bool]} {X : XPost} {m : Mem 64}

private theorem pw_preamble {hp : BitVec 64} {h0 : FullHdr} {vs0 : ArrVals}
    {R : Mem 64 → Prop} {lit w0 w1 cnt : BitVec 32} {b : Tup Val [.bool] → Expr Val Cont [.bool]}
    (hDefrag : Γ.Has "kissat_defrag_vectors_impl" defragVectorsImplSpec)
    (hQ : WPushPost hp h0 vs0 R lit w0 w1 cnt Q)
    (hb0 : WatchHdrBounds h0) (hl0 : ArrLensOk h0 watchPushArrs vs0)
    (hlay0 : WatchStackLayout h0.cur_vars.toNat h0.wlen.toNat vs0.watch_vec vs0.watch_stk)
    (hw0 : cnt.toNat = 1 → w0 ≠ 0xFFFFFFFF#32)
    (hw1 : cnt.toNat = 2 → w0 ≠ 0xFFFFFFFF#32 ∧ w1 ≠ 0xFFFFFFFF#32)
    (hm0 : PushMem hp h0 h0 vs0.watch_vec vs0.watch_stk vs0.wsort R m)
    (hk : PwCtx Γ hp h0 vs0 R lit w0 w1 cnt Q →
      ∀ rf2 h2 vs2 m2, PushSt h0 vs0 h2 vs2 →
        PushMem hp h0 h2 vs2.watch_vec vs2.watch_stk vs2.wsort R m2 → wp Γ Q X (b (rf2, ())) m2) :
    wp Γ Q X (.let_ (Op.mk (.zext 32 64) (.var lit, ())) fun p1 =>
      pwLd hp 776 fun ld => .let_ (Op.mk (.sext 32 64) (.imm 1, ())) fun p3 =>
      .let_ (Op.mk (.shl i64) (.var ld, .var p3.fst, ())) fun p4 =>
      pwCmp .uge (.var p1.fst) (.var p4.fst) (.ret (.imm false, ()))
        (.group (sig := [[]]) (fun _ => .cons (fun _ =>
          .group (sig := [[.bool]]) (fun _ => .cons (fun p_rf =>
            .group (sig := [[.bool]]) (fun _ => .cons b .nil) fun J2 =>
              .group (sig := [[]]) (fun _ => .cons (fun _ =>
                pwLd hp 464 fun ldu => .let_ (Op.mk (.mul i64) (.var ldu, .imm 4, ())) fun u1 =>
                pwLd hp 56 fun ldw => .let_ (Op.mk (.mul i64) (.var ldw, .imm 3, ())) fun u3 =>
                pwCmp .uge (.var u1.fst) (.var u3.fst)
                  (.call (as := [i64]) (bs := []) "kissat_defrag_vectors_impl" (.var hp, ())
                    fun _ => .jump J2.fst (.imm true, ()))
                  (.jump J2.fst (.var p_rf.fst, ()))) .nil) fun J2a =>
                pwLd hp 56 fun lq0 => pwCmp .ugt (.var lq0) (.imm 262144) (.jump J2a.fst ())
                  (pwLd hp 56 fun lq1 => .let_ (Op.mk (.mul i64) (.var lq1, .imm 4, ())) fun q2 =>
                   pwLd hp 40 fun lq2 => .let_ (Op.mk (.mul i64) (.var lq2, .imm 3, ())) fun q4 =>
                   pwCmp .uge (.var q2.fst) (.var q4.fst) (.jump J2a.fst ())
                     (.jump J2.fst (.var p_rf.fst, ())))) .nil) fun J1 =>
            pwLd hp 56 fun ldw0 => pwCmp .eq (.var ldw0) (.imm 0)
              (pwLd hp 40 fun ldc => pwCmp .ult (.var ldc) (.imm 1) (.ret (.imm false, ()))
                (pwLd hp 120 fun lds => .let_ (Op.mk (.sext 32 64) (.imm 0, ())) fun wp3 =>
                 pwAr3Addr lds wp3.fst fun wp4 => .store (t := i32) (.imm 0) (.var wp4.fst)
                   (pwSt hp 56 (.imm 1) (.jump J1.fst (.imm true, ())))))
              (.jump J1.fst (.imm false, ()))) .nil) fun J0 =>
          pwCmp .ne (.var cnt) (.imm 1)
            (pwCmp .ne (.var cnt) (.imm 2) (.ret (.imm false, ())) (.jump J0.fst ()))
            (.jump J0.fst ()))) m := by
  refine pw_lit_guard hb0 hm0
    (fun hge => push_slow_bounds_fail hQ hb0 hl0 hlay0 (Or.inl hge) hm0) fun hlit => ?_
  refine pw_join0_pure (cnt.toNat = 1 ∨ cnt.toNat = 2)
    (fun J0 hJ0 => pw_jnz_ne (fun hne1 => pw_jnz_ne
      (fun hne2 => push_slow_bounds_fail hQ hb0 hl0 hlay0
        (Or.inr (Or.inl ⟨fun h => hne1 (BitVec.eq_of_toNat_eq h),
          fun h => hne2 (BitVec.eq_of_toNat_eq h)⟩)) hm0)
      (fun heq2 => hJ0 (Or.inr (congrArg BitVec.toNat heq2))))
      (fun heq1 => hJ0 (Or.inl (congrArg BitVec.toNat heq1)))) fun hc12 => ?_
  let PSt : FullHdr × ArrVals → Mem 64 → Prop := fun st m' =>
    PushSt h0 vs0 st.1 st.2 ∧ PushMem hp h0 st.1 st.2.watch_vec st.2.watch_stk st.2.wsort R m'
  refine pw_join_1_st (fun st _ m1 => PSt st m1)
    (fun J1 hJ1 => pw_ld_wlen hm0 <| pw_jnz_eq
      (fun hw0_bv => pw_ld_hdr (off := 40) (by decide) (FullHdr.slice_wcap h0) hm0 <|
        pw_jnz_ult (fun _ => push_slow_bounds_fail hQ hb0 hl0 hlay0 (Or.inr (Or.inr trivial)) hm0)
          fun hcap1 =>
          pw_ld_hdr (off := 120) (by decide) (FullHdr.slice_watch_stk h0) hm0 <|
          head_wp_sext rfl (by decide) <|
          pw_st_ar3 (n := 0) rfl (by rw [wt_arrLensOk_watch_stk hl0]; exact hcap1) hm0 fun _ hm1a =>
          pw_st_wlen hm1a fun m1b hm1b => hJ1
            (h0.set_wlen 1#64, wpSet vs0 vs0.watch_vec (vs0.watch_stk.set 0 0#32) vs0.wsort)
            true m1b ⟨⟨pushWatchHdr_setWlen 1#64 (pushWatchHdr_self h0).symm,
              wpush_init_wlen0 hb0 hl0 hlay0 (congrArg BitVec.toNat hw0_bv) hcap1⟩, hm1b⟩)
      fun hne0 => hJ1 (h0, vs0) false m ⟨⟨(pushWatchHdr_self h0).symm,
        ⟨rfl, rfl, hb0, hl0, hlay0, watchPresAll_refl _ _ _,
          Nat.pos_of_ne_zero fun h => hne0 (BitVec.eq_of_toNat_eq h)⟩⟩, hm0⟩) ?_
  intro st1 rf m1 h1
  exact pw_join_1_st (fun st _ m2 => PSt st m2)
    (fun J2 hJ2 => pw_join0_st PSt
      (fun J2a hJ2a => pw_ld_wlen h1.2 <| pw_jnz_ugt (fun _ => hJ2a st1 m1 h1)
        fun _ => pw_hdr_mul_uge (by decide) (by decide) (FullHdr.slice_wlen st1.1)
          (FullHdr.slice_wcap st1.1) h1.2 (hJ2a st1 m1 h1) (hJ2 st1 rf m1 h1))
      fun st2 m2 h2 => pw_hdr_mul_uge (by decide) (by decide) (FullHdr.slice_wusable st2.1)
        (FullHdr.slice_wlen st2.1) h2.2
        (wp_call_of_spec _ _ <| hDefrag _ _ _ _ <|
          push_slow_defrag_call h2.1 h2.2 fun h3 vs3 m3 hp3 _ hm3 =>
            hJ2 (h3, vs3) true m3 ⟨hp3, hm3⟩)
        (hJ2 st2 rf m2 h2))
    fun st2 rf2 m2 h2 =>
      hk ⟨hDefrag, wt_watchHdrBounds_wcap_lt32 hb0, hlit, hc12, hw0, hw1, hQ⟩
        rf2 st2.1 st2.2 m2 h2.1 h2.2

private theorem pw_setup_vars {h0 h2 : FullHdr} {hp : BitVec 64}
    {wv ws wso : List (BitVec 32)} {R : Mem 64 → Prop} {lit cnt : BitVec 32}
    {k : Val i64 → Val i64 → Val i64 → Tup Val [i64] → Tup Val [i64] → Tup Val [i64] →
      Expr Val Cont [.bool]}
    (hcfg : h0.CfgEq h2) (h0lt : 2 * lit.toNat < wv.length) (h1lt : 2 * lit.toNat + 1 < wv.length)
    (hm : PushMem hp h0 h2 wv ws wso R m)
    (hk : ∀ off64 sz64 c64 : BitVec 64,
      off64.toNat = watchOff wv lit.toNat → sz64.toNat = watchSize wv lit.toNat →
      c64.toNat = cnt.toNat → off64.toNat < 2 ^ 32 → sz64.toNat < 2 ^ 32 →
      wp Γ Q X (k h0.watch_vec h0.watch_stk h0.wcap (off64, ()) (sz64, ()) (c64, ())) m) :
    wp Γ Q X (pwLd hp 104 fun ld1 => pwLd hp 120 fun ld2 => pwLd hp 40 fun ld3 =>
      pwVecEven ld1 lit fun a => .load i32 (.var a.fst) fun ld0 =>
      .let_ (Op.mk (.zext 32 64) (.var ld0, ())) fun po =>
      pwVecOdd ld1 lit fun b => .load i32 (.var b.fst) fun ld1' =>
      .let_ (Op.mk (.zext 32 64) (.var ld1', ())) fun ps =>
      .let_ (Op.mk (.zext 32 64) (.var cnt, ())) fun pc => k ld1 ld2 ld3 po ps pc) m :=
  pw_ld_hdr (off := 104) (by decide) (cfgEq_watch_vec hcfg ▸ FullHdr.slice_watch_vec h2) hm <|
  pw_ld_hdr (off := 120) (by decide) (cfgEq_watch_stk hcfg ▸ FullHdr.slice_watch_stk h2) hm <|
  pw_ld_hdr (off := 40) (by decide) (cfgEq_wcap hcfg ▸ FullHdr.slice_wcap h2) hm <|
  pw_ld_wvec_pair h0lt h1lt hm fun off64 sz64 hoff hsz ho32 hs32 =>
  head_wp_zext rfl (by decide) <|
  hk off64 sz64 (cnt.setWidth 64) hoff hsz (wt_bv32_setWidth64 cnt) ho32 hs32

private theorem pw_caseA_group {hp off64 sz64 c64 : BitVec 64} {h0 h2 : FullHdr}
    {vs0 vs2 : ArrVals} {R : Mem 64 → Prop} {lit w0 w1 cnt : BitVec 32}
    {b : Tup Val [] → Expr Val Cont [.bool]}
    (hctx : PwCtx Γ hp h0 vs0 R lit w0 w1 cnt Q)
    (hp2 : PushSt h0 vs0 h2 vs2) (hoff64 : off64.toNat = watchOff vs2.watch_vec lit.toNat)
    (hsz64 : sz64.toNat = watchSize vs2.watch_vec lit.toNat) (hc64 : c64.toNat = cnt.toNat)
    (hm2 : PushMem hp h0 h2 vs2.watch_vec vs2.watch_stk vs2.wsort R m)
    (hk : 1 ≤ watchOff vs2.watch_vec lit.toNat → wp Γ Q X (b ()) m) :
    wp Γ Q X (.group (sig := [[]]) (fun _ => .cons b .nil) fun JD =>
      pwCmp .eq (.var sz64) (.imm 0)
        (pwCmp .eq (.var off64) (.imm 0)
          (.group (sig := [[]]) (fun _ => .cons (fun _ =>
            pwWlenSubCmp hp h0.wcap c64 .ugt (.ret (.imm false, ()))
              (pwLd hp 56 fun pos => pwWriteW0W1 h0.watch_stk pos w0 w1 cnt fun _ =>
               pwVecEven h0.watch_vec lit fun pe => .let_ (Op.mk (.trunc 64 32) (.var pos, ()))
                 fun pt => .store (t := i32) (.var pt.fst) (.var pe.fst)
                   (pwVecOdd h0.watch_vec lit fun po =>
                    .store (t := i32) (.var cnt) (.var po.fst)
                      (.let_ (Op.mk (.add i64) (.var pos, .var c64, ())) fun pa =>
                       pwSt hp 56 (.var pa.fst) (.ret (.imm true, ())))))) .nil) fun JA =>
            pwWlenSubCmp hp h0.wcap c64 .ugt
              (pwLd hp 464 fun ldu => pwCmp .ugt (.var ldu) (.imm 0)
                (.call (as := [i64]) (bs := []) "kissat_defrag_vectors_impl" (.var hp, ())
                  fun _ => .jump JA.fst ()) (.jump JA.fst ()))
              (.jump JA.fst ()))
          (.jump JD.fst ()))
        (.jump JD.fst ())) m := by
  have hwl2_le0 := pw_wlen_le0 hp2.2
  refine pw_join0_pure (1 ≤ watchOff vs2.watch_vec lit.toNat)
    (fun JD hJD => pw_jnz_eq (fun hsz_z => pw_jnz_eq (fun _ => ?_) fun hoff_nz =>
      hJD (Nat.pos_of_ne_zero fun h => hoff_nz (BitVec.eq_of_toNat_eq (hoff64.trans h))))
      fun hsz_nz => hJD (hp2.pos_off hctx.hlit
        (Nat.pos_of_ne_zero fun h => hsz_nz (BitVec.eq_of_toNat_eq (hsz64.trans h))))) hk
  have hsz0 : watchSize vs2.watch_vec lit.toNat = 0 :=
    hsz64.symm.trans (congrArg BitVec.toNat hsz_z)
  refine pw_join0_st (fun (st : FullHdr × ArrVals) m3 =>
      (PushMem hp h0 st.1 st.2.watch_vec st.2.watch_stk st.2.wsort R m3 ∧ PushSt h0 vs0 st.1 st.2) ∧
      (watchSize st.2.watch_vec lit.toNat = 0 ∧
        (h0.wcap.toNat - st.1.wlen.toNat < cnt.toNat → st.1.wusable = 0#64)))
    (fun JA hJA => pw_ld_wlen_sub_jnz_ugt hwl2_le0 hm2
      (fun _ => pw_ld_wusable_jnz_ugt0 hm2
        (wp_call_of_spec _ _ <| hctx.defrag _ _ _ _ <|
          push_slow_defrag_call hp2 hm2 fun h3 vs3 m3 hp3 hwu3 hm3 =>
          hJA (h3, vs3) m3 ⟨⟨hm3, hp3⟩,
            ((hp3.pres_sz hctx.hlit).trans (hp2.pres_sz hctx.hlit).symm).trans hsz0,
            fun _ => hwu3⟩)
        fun hwu0 => hJA (h2, vs2) m ⟨⟨hm2, hp2⟩, hsz0, fun _ => hwu0⟩)
      fun hfit => hJA (h2, vs2) m ⟨⟨hm2, hp2⟩, hsz0, fun hgt =>
        absurd hgt (Nat.not_lt.mpr (by
          rw [hc64] at hfit
          exact (Nat.le_sub_iff_add_le hwl2_le0).mpr (Nat.add_comm cnt.toNat _ ▸ hfit)))⟩) ?_
  intro st m3 hA
  have hwl3_le0 := pw_wlen_le0 hA.1.2.2
  refine pw_ld_wlen_sub_jnz_ugt hwl3_le0 hA.1.1
    (fun hgt => push_slow_state_fail hctx.post hA.1.2 (hA.2.2 (hc64 ▸ hgt)) hA.1.1)
    fun hfit3 => ?_
  rw [hc64] at hfit3
  have hst3_cap := pw_wstk_cap0 hA.1.2.2
  refine pw_ld_wlen hA.1.1 <| pw_write_w0_w1 rfl hctx.c12 (hst3_cap.symm ▸ hfit3)
    (pw_lt64_32 (Nat.lt_of_le_of_lt (Nat.le_trans
      (Nat.add_le_add_left (pw_cnt_pos hctx.c12) _) hfit3) hctx.wc0)) hA.1.1
    fun wstk' _ hlen' hout' ha0 ha1 hm4 =>
    pw_st_wvec_even_trunc (pw_lit_wv0 hA.1.2.2 hctx.hlit) hm4 fun _ hm5 =>
    pw_st_wvec_odd_var (by rw [List.length_set]; exact pw_lit_wv1 hA.1.2.2 hctx.hlit) hm5
      fun _ hm6 => pw_add_vv <| pw_st_wlen hm6 fun _ hm7 => ?_
  have hwl' : (st.1.wlen + c64).toNat = st.1.wlen.toNat + cnt.toNat := by
    rw [Common.bv64_add_toNat (pw_lt64_32 (hc64.symm ▸ Nat.lt_of_le_of_lt hfit3 hctx.wc0)), hc64]
  rw [Common.bv64_trunc32_eq_ofNat (Nat.lt_of_le_of_lt hwl3_le0 hctx.wc0)] at hm7
  exact wpush_caseA_fin hctx.post hA.1.2.2 hctx.hlit hctx.c12 hctx.hw0 hctx.hw1
    (Or.inr hA.2.1) hfit3 hwl' (hlen'.trans hst3_cap) hA.1.2.wsort_len
    (fun i hi => hout' i (Or.inl hi)) ha0 ha1 _ rfl
    (pushMem_to_arrSet (wt_pushWatchHdr_cfgEq h0 _ _) vs0
      (pushWatchHdr_setWlen (st.1.wlen + c64) hA.1.2.1 ▸ hm7))

private theorem pw_caseC_body {hp off64 sz64 c64 : BitVec 64} {h0 h2 : FullHdr}
    {vs0 vs2 : ArrVals} {R : Mem 64 → Prop} {lit w0 w1 cnt : BitVec 32} {JBc : Cont []}
    (hctx : PwCtx Γ hp h0 vs0 R lit w0 w1 cnt Q)
    (hp2 : PushSt h0 vs0 h2 vs2) (hoff64 : off64.toNat = watchOff vs2.watch_vec lit.toNat)
    (hsz64 : sz64.toNat = watchSize vs2.watch_vec lit.toNat) (hc64 : c64.toNat = cnt.toNat)
    (ho32 : off64.toNat < 2 ^ 32) (hs32 : sz64.toNat < 2 ^ 32)
    (hoff1 : 1 ≤ watchOff vs2.watch_vec lit.toNat)
    (hm2 : PushMem hp h0 h2 vs2.watch_vec vs2.watch_stk vs2.wsort R m) (hJBc : JBc () m) :
    wp Γ Q X (.let_ (Op.mk (.add i64) (.var (off64 + sz64), .var c64, ())) fun pec =>
      pwLd hp 56 fun ldw => pwCmp .ule (.var pec.fst) (.var ldw)
        (pwAr3Addr h0.watch_stk (off64 + sz64) fun pa => .load i32 (.var pa.fst) fun ls0 =>
         pwCmp .eq (.var ls0) (.imm 4294967295)
           (.group (sig := [[]]) (fun _ => .cons (fun _ =>
             pwWriteW0W1 h0.watch_stk (off64 + sz64) w0 w1 cnt fun _ =>
             pwVecOdd h0.watch_vec lit fun po =>
               .let_ (Op.mk (.add i64) (.var sz64, .var c64, ())) fun ps =>
               .let_ (Op.mk (.trunc 64 32) (.var ps.fst, ())) fun pt =>
               .store (t := i32) (.var pt.fst) (.var po.fst)
                 (.group (sig := [[]]) (fun _ => .cons (fun _ => .ret (.imm true, ())) .nil)
                   fun JWu =>
                   pwLd hp 464 fun lu1 => pwCmp .uge (.var lu1) (.var c64)
                     (pwLd hp 464 fun lu2 => .let_ (Op.mk (.sub i64) (.var lu2, .var c64, ()))
                        fun pu3 => pwSt hp 464 (.var pu3.fst) (.jump JWu.fst ()))
                     (.jump JWu.fst ()))) .nil) fun JCo =>
             pwCmp .eq (.var cnt) (.imm 1) (.jump JCo.fst ())
               (.let_ (Op.mk (.add i64) (.var (off64 + sz64), .imm 1, ())) fun pe1 =>
                pwAr3Addr h0.watch_stk pe1.fst fun pa1 => .load i32 (.var pa1.fst) fun ls1 =>
                pwCmp .eq (.var ls1) (.imm 4294967295) (.jump JCo.fst ()) (.jump JBc ())))
           (.jump JBc ()))
        (.jump JBc ())) m := by
  have hwl2_le0 := pw_wlen_le0 hp2.2
  have hst2_cap := pw_wstk_cap0 hp2.2
  have hsum33 : off64.toNat + sz64.toNat < 2 ^ 33 := Nat.add_lt_add ho32 hs32
  have hsum64 : off64.toNat + sz64.toNat < 2 ^ 64 := pw_lt64_33 hsum33
  have hend_nat : (off64 + sz64).toNat =
      watchOff vs2.watch_vec lit.toNat + watchSize vs2.watch_vec lit.toNat := by
    rw [Common.bv64_add_toNat hsum64, hoff64, hsz64]
  have hendc_lt64 : (off64 + sz64).toNat + c64.toNat < 2 ^ 64 := by
    rw [Common.bv64_add_toNat hsum64, hc64]
    exact Nat.lt_trans (Nat.add_lt_add hsum33 cnt.isLt) (by decide)
  have hendc_nat : (off64 + sz64 + c64).toNat =
      watchOff vs2.watch_vec lit.toNat + watchSize vs2.watch_vec lit.toNat + cnt.toNat := by
    rw [Common.bv64_add_toNat hendc_lt64, hend_nat, hc64]
  refine pw_add_vv <| pw_ld_wlen hm2 <| pw_jnz_ule (fun hle => ?_) fun _ => hJBc
  have hend_le : watchOff vs2.watch_vec lit.toNat + watchSize vs2.watch_vec lit.toNat +
      cnt.toNat ≤ h2.wlen.toNat := hendc_nat ▸ hle
  have hfitC : watchOff vs2.watch_vec lit.toNat + watchSize vs2.watch_vec lit.toNat +
      cnt.toNat ≤ h0.wcap.toNat := Nat.le_trans hend_le hwl2_le0
  have hend_lt : watchOff vs2.watch_vec lit.toNat + watchSize vs2.watch_vec lit.toNat <
      vs2.watch_stk.length :=
    hst2_cap.symm ▸ Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le (Nat.lt_succ_self _)
      (Nat.add_le_add_left (pw_cnt_pos hctx.c12) _)) hfitC
  refine pw_ld_ar3 hend_nat hend_lt hm2 <| pw_jnz_eq (fun hs0 => ?_) fun _ => hJBc
  have hsent0 : vs2.watch_stk[watchOff vs2.watch_vec lit.toNat +
      watchSize vs2.watch_vec lit.toNat]? = some 0xFFFFFFFF#32 :=
    (List.getElem?_eq_getElem hend_lt).trans (congrArg some hs0)
  refine pw_join0_pure (∀ k < cnt.toNat,
      vs2.watch_stk[watchOff vs2.watch_vec lit.toNat + watchSize vs2.watch_vec lit.toNat + k]? =
        some 0xFFFFFFFF#32)
    (fun JCo hJCo => pw_jnz_eq
      (fun hc1_bv => hJCo fun k hk => by
        have hc1 : cnt.toNat = 1 := congrArg BitVec.toNat hc1_bv; rw [hc1] at hk
        have hk0 : k = 0 := Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ hk); subst hk0; exact hsent0)
      fun hc1_ne => ?_) fun hsent => ?_
  · have hc2 : cnt.toNat = 2 := hctx.c12.resolve_left fun h => hc1_ne (BitVec.eq_of_toNat_eq h)
    have hend1_lt64 : (off64 + sz64).toNat + 1 < 2 ^ 64 := by
      rw [Common.bv64_add_toNat hsum64]; exact Nat.lt_trans (Nat.succ_lt_succ hsum33) (by decide)
    have hend1_nat : (off64 + sz64 + 1#64).toNat =
        watchOff vs2.watch_vec lit.toNat + watchSize vs2.watch_vec lit.toNat + 1 := by
      rw [Common.bv64_add1_toNat hend1_lt64, hend_nat]
    have hfitC2 : watchOff vs2.watch_vec lit.toNat + watchSize vs2.watch_vec lit.toNat + 2 ≤
        h0.wcap.toNat := hc2 ▸ hfitC
    have hend1_lt : watchOff vs2.watch_vec lit.toNat + watchSize vs2.watch_vec lit.toNat + 1 <
        vs2.watch_stk.length := hst2_cap.symm ▸ Nat.lt_of_lt_of_le (Nat.lt_succ_self _) hfitC2
    exact pw_add_vi <| pw_ld_ar3 hend1_nat hend1_lt hm2 <| pw_jnz_eq
      (fun hs1 => hJCo <| pw_sent2 hc2 hsent0
        ((List.getElem?_eq_getElem hend1_lt).trans (congrArg some hs1)))
      fun _ => hJBc
  have hsz_lt32 : sz64.toNat + c64.toNat < 2 ^ 32 := by
    rw [hsz64, hc64]
    exact Nat.lt_of_le_of_lt (Nat.le_trans (Nat.add_le_add_right (Nat.le_add_left _ _) _)
      (Nat.le_trans hend_le hwl2_le0)) hctx.wc0
  refine pw_write_w0_w1 hend_nat hctx.c12 (hst2_cap.symm ▸ hfitC)
    (pw_lt64_32 (Nat.lt_of_le_of_lt (Nat.le_trans
      (Nat.add_le_add_left (pw_cnt_pos hctx.c12) _) hfitC) hctx.wc0)) hm2
    fun wstk' _ hlen' hout' ha0 ha1 hm6 =>
    pw_st_wvec_odd_add_trunc (pw_lit_wv1 hp2.2 hctx.hlit) hm6 fun m7 hm7 => ?_
  have hfin : ∀ (wu' : BitVec 64) m8, PushMem hp h0 (h2.set_wusable wu')
      (vs2.watch_vec.set (2 * lit.toNat + 1) (BitVec.setWidth 32 (sz64 + c64)))
      wstk' vs2.wsort R m8 → Q (true, ()) m8 := fun wu' m8 hm8 => by
    rw [pw_bv64_add_trunc32 hsz_lt32, hsz64, hc64] at hm8
    exact wpush_caseC_fin hctx.post hp2.2 hctx.hlit hctx.c12 hctx.hw0 hctx.hw1 hoff1 hend_le
      hsent (hlen'.trans hst2_cap) hp2.wsort_len hout' ha0 ha1 _ rfl
      (pushMem_to_arrSet (wt_pushWatchHdr_cfgEq h0 _ _) vs0 (pushWatchHdr_setWu wu' hp2.1 ▸ hm8))
  exact pw_join0 (fun m8 => Q (true, ()) m8)
    (fun JWu hJWu => pw_ld_hdr (off := 464) (by decide) (FullHdr.slice_wusable h2) hm7 <|
      pw_jnz_uge
        (fun _ => pw_ld_hdr (off := 464) (by decide) (FullHdr.slice_wusable h2) hm7 <|
          pw_sub_vv <| pw_st_wusable hm7 fun m8 hm8 => hJWu m8 <| hfin _ m8 hm8)
        fun _ => hJWu m7 <| hfin h2.wusable m7 (fullHdr_set_wusable_self h2 ▸ hm7))
    fun _ hq => hq

private theorem pw_caseB_group {hp off64 sz64 c64 : BitVec 64} {rf2 : Bool}
    {h0 h2 : FullHdr} {vs0 vs2 : ArrVals} {R : Mem 64 → Prop} {lit w0 w1 cnt : BitVec 32}
    {bC : Tup Cont [[]] → Tup Val [i64] → Tup Val [] → Expr Val Cont [.bool]}
    {bD : Tup Val [] → Expr Val Cont [.bool]}
    (hctx : PwCtx Γ hp h0 vs0 R lit w0 w1 cnt Q)
    (hp2 : PushSt h0 vs0 h2 vs2) (hoff64 : off64.toNat = watchOff vs2.watch_vec lit.toNat)
    (hsz64 : sz64.toNat = watchSize vs2.watch_vec lit.toNat) (hc64 : c64.toNat = cnt.toNat)
    (ho32 : off64.toNat < 2 ^ 32) (hs32 : sz64.toNat < 2 ^ 32)
    (hoff1 : 1 ≤ watchOff vs2.watch_vec lit.toNat)
    (hm2 : PushMem hp h0 h2 vs2.watch_vec vs2.watch_stk vs2.wsort R m)
    (hkC : ∀ JBc : Cont [], JBc () m → wp Γ Q X (bC (JBc, ()) (off64 + sz64, ()) ()) m)
    (hkD : wp Γ Q X (bD ()) m) :
    wp Γ Q X (.group (sig := [[]]) (fun _ => .cons bD .nil) fun JBc =>
      .jnz (.var rf2)
        (.let_ (Op.mk (.add i64) (.var off64, .var sz64, ())) fun pe =>
         .group (sig := [[]]) (fun _ => .cons (bC JBc pe) .nil) fun JB =>
           pwLd hp 56 fun ldw => pwCmp .eq (.var pe.fst) (.var ldw)
             (pwWlenSubCmp hp h0.wcap c64 .ule
               (pwWriteW0W1 h0.watch_stk pe.fst w0 w1 cnt fun _ =>
                pwVecOdd h0.watch_vec lit fun po =>
                  .let_ (Op.mk (.add i64) (.var sz64, .var c64, ())) fun ps =>
                  .let_ (Op.mk (.trunc 64 32) (.var ps.fst, ())) fun pt =>
                  .store (t := i32) (.var pt.fst) (.var po.fst)
                    (.let_ (Op.mk (.add i64) (.var pe.fst, .var c64, ())) fun pw1 =>
                     pwSt hp 56 (.var pw1.fst) (.ret (.imm true, ()))))
               (.jump JB.fst ()))
             (.jump JB.fst ()))
        (.jump JBc.fst ())) m := by
  have hwl2_le0 := pw_wlen_le0 hp2.2
  have hst2_cap := pw_wstk_cap0 hp2.2
  have hsum64 : off64.toNat + sz64.toNat < 2 ^ 64 := pw_lt64_33 (Nat.add_lt_add ho32 hs32)
  refine pw_join0_pure True (fun JBc hJBc => ⟨fun _ => pw_add_vv ?_, fun _ => hJBc trivial⟩)
    fun _ => hkD
  refine pw_join0_pure True
    (fun JB hJB => pw_ld_wlen hm2 <| pw_jnz_eq
      (fun hend_bv => pw_ld_wlen_sub_jnz_ule hwl2_le0 hm2 (fun hfit2 => ?_) (hJB trivial))
      fun _ => hJB trivial)
    fun _ => hkC JBc (hJBc trivial)
  rw [hc64] at hfit2
  refine pw_write_w0_w1 (congrArg BitVec.toNat hend_bv) hctx.c12 (hst2_cap.symm ▸ hfit2)
    (pw_lt64_32 (Nat.lt_of_le_of_lt (Nat.le_trans
      (Nat.add_le_add_left (pw_cnt_pos hctx.c12) _) hfit2) hctx.wc0)) hm2
    fun wstk' _ hlen' hout' ha0 ha1 hm4 =>
    pw_st_wvec_odd_add_trunc (pw_lit_wv1 hp2.2 hctx.hlit) hm4 fun _ hm5 =>
    pw_add_vv <| pw_st_wlen hm5 fun _ hm6 => ?_
  dsimp only [Arg.val] at hend_bv hm6
  have hend_eq : watchOff vs2.watch_vec lit.toNat + watchSize vs2.watch_vec lit.toNat =
      h2.wlen.toNat := by
    rw [← hoff64, ← hsz64, ← Common.bv64_add_toNat hsum64, hend_bv]
  have hsz_lt32 : sz64.toNat + c64.toNat < 2 ^ 32 := by
    rw [hsz64, hc64]
    exact Nat.lt_of_le_of_lt (Nat.le_trans (Nat.add_le_add_right (Nat.le_add_left _ _) _)
      (hend_eq.symm ▸ hfit2)) hctx.wc0
  have hwl' : (h2.wlen + c64).toNat = h2.wlen.toNat + cnt.toNat := by
    rw [Common.bv64_add_toNat (pw_lt64_32 (hc64.symm ▸ Nat.lt_of_le_of_lt hfit2 hctx.wc0)), hc64]
  rw [hend_bv, pw_bv64_add_trunc32 hsz_lt32, hsz64, hc64] at hm6
  exact wpush_caseB_fin hctx.post hp2.2 hctx.hlit hctx.c12 hctx.hw0 hctx.hw1 hoff1 hend_eq
    hfit2 hwl' (hlen'.trans hst2_cap) hp2.wsort_len
    (fun i hi => hout' i (Or.inl hi)) ha0 ha1 _ rfl
    (pushMem_to_arrSet (wt_pushWatchHdr_cfgEq h0 _ _) vs0
      (pushWatchHdr_setWlen (h2.wlen + c64) hp2.1 ▸ hm6))

private theorem pw_caseD_alloc_group {hp off64 sz64 c64 : BitVec 64} {h0 h2 : FullHdr}
    {vs0 vs2 : ArrVals} {R : Mem 64 → Prop} {lit w0 w1 cnt : BitVec 32}
    {b : Tup Val [i64, i64, i64] → Expr Val Cont [.bool]}
    (hctx : PwCtx Γ hp h0 vs0 R lit w0 w1 cnt Q)
    (hp2 : PushSt h0 vs0 h2 vs2) (hoff64 : off64.toNat = watchOff vs2.watch_vec lit.toNat)
    (hsz64 : sz64.toNat = watchSize vs2.watch_vec lit.toNat) (hc64 : c64.toNat = cnt.toNat)
    (hs32 : sz64.toNat < 2 ^ 32)
    (hm2 : PushMem hp h0 h2 vs2.watch_vec vs2.watch_stk vs2.wsort R m)
    (hk : ∀ off3 sz3 ncap2 m7 h3 vs3, PushSt h0 vs0 h3 vs3 →
      off3.toNat = watchOff vs3.watch_vec lit.toNat →
      sz3.toNat = watchSize vs3.watch_vec lit.toNat →
      watchSize vs3.watch_vec lit.toNat + cnt.toNat ≤ ncap2.toNat →
      h3.wlen.toNat + ncap2.toNat ≤ h0.wcap.toNat →
      PushMem hp h0 h3 vs3.watch_vec vs3.watch_stk vs3.wsort R m7 →
      wp Γ Q X (b (off3, sz3, ncap2, ())) m7) :
    wp Γ Q X (.group (sig := [[i64]]) (fun _ => .cons (fun p0 =>
      .group (sig := [[i64]]) (fun _ => .cons (fun p1 =>
        .group (sig := [[i64, i64, i64]]) (fun _ => .cons b .nil) fun Jfit =>
          pwWlenSubCmp hp h0.wcap p1.fst .ugt
            (.group (sig := [[i64, i64]]) (fun _ => .cons (fun p4 =>
              .group (sig := [[i64]]) (fun _ => .cons (fun p2 =>
                pwWlenSubCmp hp h0.wcap p2.fst .ugt (.ret (.imm false, ()))
                  (.jump Jfit.fst (.var p4.fst, .var p4.snd.fst, .var p2.fst, ()))) .nil) fun Js2 =>
                pwWlenSubCmp hp h0.wcap p1.fst .ugt
                  (.let_ (Op.mk (.add i64) (.var p4.snd.fst, .var c64, ())) fun p2 =>
                   .jump Js2.fst (.var p2.fst, ()))
                  (.jump Js2.fst (.var p1.fst, ()))) .nil) fun Js1 =>
              pwLd hp 464 fun ldu => pwCmp .ugt (.var ldu) (.imm 0)
                (.call (as := [i64]) (bs := []) "kissat_defrag_vectors_impl" (.var hp, ()) fun _ =>
                 pwVecEven h0.watch_vec lit fun pe => .load i32 (.var pe.fst) fun lo =>
                 .let_ (Op.mk (.zext 32 64) (.var lo, ())) fun po =>
                 pwVecOdd h0.watch_vec lit fun ps => .load i32 (.var ps.fst) fun ls =>
                 .let_ (Op.mk (.zext 32 64) (.var ls, ())) fun pss =>
                 .jump Js1.fst (.var po.fst, .var pss.fst, ()))
                (.jump Js1.fst (.var off64, .var sz64, ())))
            (.jump Jfit.fst (.var off64, .var sz64, .var p1.fst, ()))) .nil) fun Js =>
        .let_ (Op.mk (.add i64) (.var sz64, .var c64, ())) fun p_1 =>
        pwCmp .ult (.var p0.fst) (.var p_1.fst)
          (.let_ (Op.mk (.add i64) (.var sz64, .var c64, ())) fun p =>
           .jump Js.fst (.var p.fst, ()))
          (.jump Js.fst (.var p0.fst, ()))) .nil) fun Js =>
      pwCmp .eq (.var sz64) (.imm 0) (.jump Js.fst (.imm 2, ()))
        (.let_ (Op.mk (.sext 32 64) (.imm 1, ())) fun p1 =>
         .let_ (Op.mk (.shl i64) (.var sz64, .var p1.fst, ())) fun p2 =>
         .jump Js.fst (.var p2.fst, ()))) m := by
  have hwl2_le0 := pw_wlen_le0 hp2.2
  have hsz2c_lt33 : watchSize vs2.watch_vec lit.toNat + cnt.toNat < 2 ^ 33 :=
    Nat.add_lt_add (hsz64 ▸ hs32) cnt.isLt
  have hsz2c_nat : (sz64 + c64).toNat = watchSize vs2.watch_vec lit.toNat + cnt.toNat := by
    rw [Common.bv64_add_toNat (pw_lt64_33 (by rw [hsz64, hc64]; exact hsz2c_lt33)), hsz64, hc64]
  refine pw_join_1_pure (fun nc0 => nc0.toNat < 2 ^ 33)
    (fun Jnc0 hJnc0 => pw_jnz_eq (fun _ => hJnc0 2#64 (by decide))
      fun _ => head_wp_sext rfl (by decide) <| head_wp_shl_imm (c := 1) rfl rfl <|
        hJnc0 _ (by
          dsimp only [Arg.val]
          have h2lt : 2 * sz64.toNat < 2 ^ 33 := Nat.two_mul sz64.toNat ▸ Nat.add_lt_add hs32 hs32
          rw [Common.bv64_shl1_nat_toNat (pw_lt64_33 h2lt)]; exact h2lt)) fun nc0 hnc0_lt => ?_
  refine pw_join_1_pure (fun nc1 => watchSize vs2.watch_vec lit.toNat + cnt.toNat ≤ nc1.toNat)
    (fun Jnc1 hJnc1 => pw_add_vv <| pw_jnz_ult
      (fun _ => pw_add_vv <| hJnc1 _ (hsz2c_nat.symm ▸ Nat.le_refl _))
      fun hge => hJnc1 nc0 (hsz2c_nat ▸ hge)) fun nc1 hnc1_sz => ?_
  refine pw_join_3_st (fun (st : FullHdr × ArrVals) off3 sz3 ncap2 m7 =>
      (PushMem hp h0 st.1 st.2.watch_vec st.2.watch_stk st.2.wsort R m7 ∧ PushSt h0 vs0 st.1 st.2) ∧
      ((off3.toNat = watchOff st.2.watch_vec lit.toNat ∧
        sz3.toNat = watchSize st.2.watch_vec lit.toNat) ∧
        (watchSize st.2.watch_vec lit.toNat + cnt.toNat ≤ ncap2.toNat ∧
          st.1.wlen.toNat + ncap2.toNat ≤ h0.wcap.toNat)))
    (fun Jfit hJfit => pw_ld_wlen_sub_jnz_ugt hwl2_le0 hm2 (fun _ => ?_) fun hfit2 =>
      hJfit (h2, vs2) off64 sz64 nc1 m ⟨⟨hm2, hp2⟩, ⟨hoff64, hsz64⟩, hnc1_sz, hfit2⟩)
    fun st off3 sz3 ncap2 m7 hF =>
      hk off3 sz3 ncap2 m7 st.1 st.2 hF.1.2 hF.2.1.1 hF.2.1.2 hF.2.2.1 hF.2.2.2 hF.1.1
  refine pw_join_2_st (fun (st : FullHdr × ArrVals) off3 sz3 m7 =>
      (PushMem hp h0 st.1 st.2.watch_vec st.2.watch_stk st.2.wsort R m7 ∧ PushSt h0 vs0 st.1 st.2) ∧
      ((off3.toNat = watchOff st.2.watch_vec lit.toNat ∧
        sz3.toNat = watchSize st.2.watch_vec lit.toNat) ∧
        (watchSize st.2.watch_vec lit.toNat = watchSize vs2.watch_vec lit.toNat ∧
          st.1.wusable = 0#64)))
    (fun Jopt hJopt => pw_ld_wusable_jnz_ugt0 hm2
      (wp_call_of_spec _ _ <| hctx.defrag _ _ _ _ <|
        push_slow_defrag_call hp2 hm2 fun h3 vs3 m7 hp3 hwu3 hm7 =>
        pw_ld_wvec_pair (pw_lit_wv0 hp3.2 hctx.hlit) (pw_lit_wv1 hp3.2 hctx.hlit) hm7
          fun o3 s3 ho3 hs3 _ _ => hJopt (h3, vs3) o3 s3 m7 ⟨⟨hm7, hp3⟩, ⟨ho3, hs3⟩,
            (hp3.pres_sz hctx.hlit).trans (hp2.pres_sz hctx.hlit).symm, hwu3⟩)
      fun hwu0 => hJopt (h2, vs2) off64 sz64 m ⟨⟨hm2, hp2⟩, ⟨hoff64, hsz64⟩, rfl, hwu0⟩) ?_
  intro st off3 sz3 m7 hO
  have hwl3_le0 := pw_wlen_le0 hO.1.2.2
  refine pw_join_1_pure (fun nc2 => watchSize st.2.watch_vec lit.toNat + cnt.toNat ≤ nc2.toNat)
    (fun Jnc2 hJnc2 => pw_ld_wlen_sub_jnz_ugt hwl3_le0 hO.1.1
      (fun _ => pw_add_vv <| hJnc2 _ (by
        dsimp only [Arg.val]
        rw [Common.bv64_add_toNat
          (pw_lt64_33 (by rw [hO.2.1.2, hc64, hO.2.2.1]; exact hsz2c_lt33)), hO.2.1.2, hc64]
        exact Nat.le_refl _))
      fun _ => hJnc2 nc1 (hO.2.2.1.symm ▸ hnc1_sz)) fun nc2 hnc2_sz => ?_
  exact pw_ld_wlen_sub_jnz_ugt hwl3_le0 hO.1.1
    (fun _ => push_slow_state_fail hctx.post hO.1.2 hO.2.2.2 hO.1.1)
    fun hfit3 => hJfit st off3 sz3 nc2 m7 ⟨hO.1, hO.2.1, hnc2_sz, hfit3⟩

private theorem pw_caseD_fill_epilogue {hp sz3 c64 ncap2 : BitVec 64} {h0 h3 : FullHdr}
    {vs0 vs3 : ArrVals} {R : Mem 64 → Prop} {lit w0 w1 cnt : BitVec 32}
    {wstk_k wstk_d : List (BitVec 32)}
    (hctx : PwCtx Γ hp h0 vs0 R lit w0 w1 cnt Q)
    (hc64 : c64.toNat = cnt.toNat) (hp3 : PushSt h0 vs0 h3 vs3)
    (hsz3 : sz3.toNat = watchSize vs3.watch_vec lit.toNat)
    (hsz_cnt : watchSize vs3.watch_vec lit.toNat + cnt.toNat ≤ ncap2.toNat)
    (hfit3 : h3.wlen.toNat + ncap2.toNat ≤ h0.wcap.toNat)
    (hinv_fin : RelocCopyInv h3.cur_vars.toNat h3.wlen.toNat vs3.watch_vec vs3.watch_stk
      lit.toNat (watchSize vs3.watch_vec lit.toNat) wstk_k)
    (hlen_d : wstk_d.length = h0.wcap.toNat)
    (hlt_d : ∀ i < h3.wlen.toNat + watchSize vs3.watch_vec lit.toNat, wstk_d[i]? = wstk_k[i]?)
    (ha0_d : wstk_d[h3.wlen.toNat + watchSize vs3.watch_vec lit.toNat]? = some w0)
    (ha1_d : cnt.toNat = 2 →
      wstk_d[h3.wlen.toNat + watchSize vs3.watch_vec lit.toNat + 1]? = some w1)
    (hm8 : PushMem hp h0 h3 vs3.watch_vec wstk_d vs3.wsort R m) :
    wp Γ Q X (.let_ (Op.mk (.add i64) (.var sz3, .var c64, ())) fun k0 =>
      .group (sig := [[i64]]) (fun Jf => .cons (fun pf =>
        pwCmp .ult (.var pf.fst) (.var ncap2)
          (.let_ (Op.mk (.add i64) (.var h3.wlen, .var pf.fst, ())) fun fd =>
           pwAr3Addr h0.watch_stk fd.fst fun pfd =>
           .store (t := i32) (.imm 4294967295) (.var pfd.fst)
             (.let_ (Op.mk (.add i64) (.var pf.fst, .imm 1, ())) fun pf1 =>
              .jump Jf.fst (.var pf1.fst, ())))
          (pwVecEven h0.watch_vec lit fun pe => .let_ (Op.mk (.trunc 64 32) (.var h3.wlen, ()))
            fun pt => .store (t := i32) (.var pt.fst) (.var pe.fst)
              (pwVecOdd h0.watch_vec lit fun po =>
               .let_ (Op.mk (.add i64) (.var sz3, .var c64, ())) fun ps =>
               .let_ (Op.mk (.trunc 64 32) (.var ps.fst, ())) fun pt2 =>
               .store (t := i32) (.var pt2.fst) (.var po.fst)
                 (pwLd hp 464 fun lu =>
                  .let_ (Op.mk (.add i64) (.var lu, .var sz3, ())) fun u2 =>
                  .let_ (Op.mk (.add i64) (.var sz3, .var c64, ())) fun u3 =>
                  .let_ (Op.mk (.sub i64) (.var ncap2, .var u3.fst, ())) fun u4 =>
                  .let_ (Op.mk (.add i64) (.var u2.fst, .var u4.fst, ())) fun u5 =>
                  pwSt hp 464 (.var u5.fst)
                    (.let_ (Op.mk (.add i64) (.var h3.wlen, .var ncap2, ())) fun wl =>
                     pwSt hp 56 (.var wl.fst) (.ret (.imm true, ()))))))) .nil)
        fun Jf => .jump Jf.fst (.var k0.fst, ())) m := by
  have hwl3_le0 := pw_wlen_le0 hp3.2
  refine pw_add_vv <| pw_while1_st (fun k2 => ncap2.toNat - k2.toNat)
    (fun k2 (wstk' : List (BitVec 32)) mF =>
      (PushMem hp h0 h3 vs3.watch_vec wstk' vs3.wsort R mF ∧ wstk'.length = h0.wcap.toNat) ∧
      ((watchSize vs3.watch_vec lit.toNat + cnt.toNat ≤ k2.toNat ∧ k2.toNat ≤ ncap2.toNat) ∧
        ((∀ i < h3.wlen.toNat + watchSize vs3.watch_vec lit.toNat, wstk'[i]? = wstk_k[i]?) ∧
          wstk'[h3.wlen.toNat + watchSize vs3.watch_vec lit.toNat]? = some w0 ∧
          (cnt.toNat = 2 →
            wstk'[h3.wlen.toNat + watchSize vs3.watch_vec lit.toNat + 1]? = some w1))))
    (fun _ hJf => by
      have hk2_eq : (sz3 + c64).toNat = watchSize vs3.watch_vec lit.toNat + cnt.toNat := by
        rw [Common.bv64_add_toNat (pw_lt64_32 (by
          rw [hsz3, hc64]
          exact Nat.lt_of_le_of_lt
            (Nat.le_trans hsz_cnt (Nat.le_trans (Nat.le_add_left _ _) hfit3)) hctx.wc0)),
          hsz3, hc64]
      exact hJf (sz3 + c64) wstk_d m
        ⟨⟨hm8, hlen_d⟩, ⟨hk2_eq.symm ▸ Nat.le_refl _, hk2_eq.symm ▸ hsz_cnt⟩,
          hlt_d, ha0_d, ha1_d⟩) ?_
  intro _ k2 wstk_f mF hF ihF
  refine pw_jnz_ult (fun hk2_lt => ?_) fun _ => ?_
  · have hdst2_nat : (h3.wlen + k2).toNat = h3.wlen.toNat + k2.toNat :=
      Common.bv64_add_toNat (pw_lt64_32 (Nat.lt_trans
        (Nat.add_lt_add_left hk2_lt _) (Nat.lt_of_le_of_lt hfit3 hctx.wc0)))
    have hdst2_lt : h3.wlen.toNat + k2.toNat < wstk_f.length :=
      hF.1.2.symm ▸ Nat.lt_of_lt_of_le (Nat.add_lt_add_left hk2_lt _) hfit3
    have hk2p1 : (k2 + 1#64).toNat = k2.toNat + 1 :=
      Common.bv64_add1_toNat (pw_lt64_32 (Nat.lt_of_le_of_lt
        (Nat.le_trans (Nat.succ_le_of_lt hk2_lt) (Nat.le_trans (Nat.le_add_left _ _) hfit3))
        hctx.wc0))
    exact pw_add_vv <| pw_st_ar3 hdst2_nat hdst2_lt hF.1.1 fun mF' hmF' =>
      pw_add_vi <| ihF (k2 + 1#64) _ mF' (hk2p1.symm ▸ pw_sub_succ_lt hk2_lt) <| by
        have hs := push_slow_fill_step (pw_cnt_pos hctx.c12) hF.2.1.1 hk2_lt hk2p1 hF.1.2
          hF.2.2.1 hF.2.2.2.1 hF.2.2.2.2 hmF'
        exact ⟨⟨hs.2.2.2.2.2.2, hs.2.2.1⟩, ⟨hs.1, hs.2.1⟩,
          hs.2.2.2.1, hs.2.2.2.2.1, hs.2.2.2.2.2.1⟩
  refine pw_caseD_epilogue (pw_lit_wv0 hp3.2 hctx.hlit) (pw_lit_wv1 hp3.2 hctx.hlit) hF.1.1
    fun _ hm12 => ?_
  have hsz_lt32 : sz3.toNat + c64.toNat < 2 ^ 32 := by
    rw [hsz3, hc64]
    exact Nat.lt_of_le_of_lt (Nat.le_trans hsz_cnt (Nat.le_trans (Nat.le_add_left _ _) hfit3))
      hctx.wc0
  have hwlen'_eq : (h3.wlen + ncap2).toNat = h3.wlen.toNat + ncap2.toNat :=
    Common.bv64_add_toNat (pw_lt64_32 (Nat.lt_of_le_of_lt hfit3 hctx.wc0))
  rw [Common.bv64_trunc32_eq_ofNat (Nat.lt_of_le_of_lt hwl3_le0 hctx.wc0),
    pw_bv64_add_trunc32 hsz_lt32, hsz3, hc64] at hm12
  exact wpush_reloc_fin hctx.post hp3.2 hctx.hlit hctx.c12 hctx.hw0 hctx.hw1 hsz_cnt hfit3
    hwlen'_eq hinv_fin hF.1.2 hp3.wsort_len hF.2.2.1 hF.2.2.2.1 hF.2.2.2.2 _ rfl
    (pushMem_to_arrSet (wt_pushWatchHdr_cfgEq h0 _ _) vs0
      (pushWatchHdr_setWu_setWlen _ (h3.wlen + ncap2) hp3.1 ▸ hm12))

private theorem pw_caseD_copy_write {hp off3 sz3 ncap2 : BitVec 64} {h0 h3 : FullHdr}
    {vs0 vs3 : ArrVals} {R : Mem 64 → Prop} {lit w0 w1 cnt : BitVec 32}
    {bFill : Val i64 → Tup Val [] → Expr Val Cont [.bool]}
    (hctx : PwCtx Γ hp h0 vs0 R lit w0 w1 cnt Q)
    (hp3 : PushSt h0 vs0 h3 vs3) (hoff3 : off3.toNat = watchOff vs3.watch_vec lit.toNat)
    (hsz3 : sz3.toNat = watchSize vs3.watch_vec lit.toNat)
    (hsz_cnt : watchSize vs3.watch_vec lit.toNat + cnt.toNat ≤ ncap2.toNat)
    (hfit3 : h3.wlen.toNat + ncap2.toNat ≤ h0.wcap.toNat)
    (hm7 : PushMem hp h0 h3 vs3.watch_vec vs3.watch_stk vs3.wsort R m)
    (hk : ∀ wstk_k wstk_d m8,
      RelocCopyInv h3.cur_vars.toNat h3.wlen.toNat vs3.watch_vec vs3.watch_stk
        lit.toNat (watchSize vs3.watch_vec lit.toNat) wstk_k →
      wstk_d.length = h0.wcap.toNat →
      (∀ i < h3.wlen.toNat + watchSize vs3.watch_vec lit.toNat, wstk_d[i]? = wstk_k[i]?) →
      wstk_d[h3.wlen.toNat + watchSize vs3.watch_vec lit.toNat]? = some w0 →
      (cnt.toNat = 2 →
        wstk_d[h3.wlen.toNat + watchSize vs3.watch_vec lit.toNat + 1]? = some w1) →
      PushMem hp h0 h3 vs3.watch_vec wstk_d vs3.wsort R m8 → wp Γ Q X (bFill h3.wlen ()) m8) :
    wp Γ Q X (pwLd hp 56 fun dst =>
      .group (sig := [[i64]]) (fun Js => .cons (fun pk =>
        pwCmp .ult (.var pk.fst) (.var sz3)
          (.let_ (Op.mk (.add i64) (.var dst, .var pk.fst, ())) fun d1 =>
           pwAr3Addr h0.watch_stk d1.fst fun pd =>
           .let_ (Op.mk (.add i64) (.var off3, .var pk.fst, ())) fun o1 =>
           pwAr3Addr h0.watch_stk o1.fst fun po =>
           .load i32 (.var po.fst) fun lw => .store (t := i32) (.var lw) (.var pd.fst)
             (.let_ (Op.mk (.add i64) (.var off3, .var pk.fst, ())) fun o2 =>
              pwAr3Addr h0.watch_stk o2.fst fun po2 =>
              .store (t := i32) (.imm 4294967295) (.var po2.fst)
                (.let_ (Op.mk (.add i64) (.var pk.fst, .imm 1, ())) fun pk1 =>
                 .jump Js.fst (.var pk1.fst, ()))))
          (.let_ (Op.mk (.add i64) (.var dst, .var sz3, ())) fun ds =>
           pwAr3Addr h0.watch_stk ds.fst fun pds =>
           .store (t := i32) (.var w0) (.var pds.fst)
             (.group (sig := [[]]) (fun _ => .cons (bFill dst) .nil) fun Jw =>
              pwCmp .eq (.var cnt) (.imm 2)
                (.let_ (Op.mk (.add i64) (.var dst, .var sz3, ())) fun q0 =>
                 .let_ (Op.mk (.add i64) (.var q0.fst, .imm 1, ())) fun q1 =>
                 pwAr3Addr h0.watch_stk q1.fst fun q2 =>
                 .store (t := i32) (.var w1) (.var q2.fst) (.jump Jw.fst ()))
                (.jump Jw.fst ())))) .nil) fun Js => .jump Js.fst (.imm 0, ())) m := by
  have hlay_b3 := hp3.bounds_lit hctx.hlit
  have hwl3_le0 := pw_wlen_le0 hp3.2
  refine pw_ld_wlen hm7 <| pw_while1_st (fun k => watchSize vs3.watch_vec lit.toNat - k.toNat)
    (fun k (wstk' : List (BitVec 32)) mK => k.toNat ≤ watchSize vs3.watch_vec lit.toNat ∧
      wstk'.length = h0.wcap.toNat ∧
      RelocCopyInv h3.cur_vars.toNat h3.wlen.toNat vs3.watch_vec vs3.watch_stk lit.toNat k.toNat
        wstk' ∧ PushMem hp h0 h3 vs3.watch_vec wstk' vs3.wsort R mK)
    (fun _ hJ => hJ 0#64 vs3.watch_stk m ⟨Nat.zero_le _, pw_wstk_cap0 hp3.2,
      wpush_reloc_init _ _ _ _ _, hm7⟩) ?_
  intro _ k wstk_k mK hK ihK
  refine pw_jnz_ult (fun hk_lt_raw => ?_) fun hk_ge_raw => ?_
  · have hk_lt : k.toNat < watchSize vs3.watch_vec lit.toNat := hsz3 ▸ hk_lt_raw
    have hsz_lt_ncap : watchSize vs3.watch_vec lit.toNat < ncap2.toNat :=
      Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le (Nat.lt_succ_self _)
        (Nat.add_le_add_left (pw_cnt_pos hctx.c12) _)) hsz_cnt
    have hdst_nat : (h3.wlen + k).toNat = h3.wlen.toNat + k.toNat :=
      Common.bv64_add_toNat (pw_lt64_32 (Nat.lt_trans
        (Nat.add_lt_add_left (Nat.lt_trans hk_lt hsz_lt_ncap) _)
        (Nat.lt_of_le_of_lt hfit3 hctx.wc0)))
    have hoff_nat : (off3 + k).toNat = watchOff vs3.watch_vec lit.toNat + k.toNat := by
      rw [Common.bv64_add_toNat (pw_lt64_32 (by
        rw [hoff3]
        exact Nat.lt_trans (Nat.add_lt_add_left hk_lt _)
          (Nat.lt_of_le_of_lt (Nat.le_trans hlay_b3 hwl3_le0) hctx.wc0))), hoff3]
    have hdst_lt : h3.wlen.toNat + k.toNat < wstk_k.length :=
      hK.2.1.symm ▸ Nat.lt_of_lt_of_le (Nat.add_lt_add_left (Nat.lt_trans hk_lt hsz_lt_ncap) _)
        hfit3
    have hoff_lt : watchOff vs3.watch_vec lit.toNat + k.toNat < wstk_k.length :=
      hK.2.1.symm ▸ Nat.lt_of_lt_of_le (Nat.add_lt_add_left hk_lt _) (Nat.le_trans hlay_b3 hwl3_le0)
    have hkp1 : (k + 1#64).toNat = k.toNat + 1 :=
      Common.bv64_add1_toNat (pw_lt64_32 (Nat.lt_of_le_of_lt
        (Nat.le_trans (Nat.succ_le_of_lt (Nat.lt_trans hk_lt hsz_lt_ncap))
          (Nat.le_trans (Nat.le_add_left _ _) hfit3)) hctx.wc0))
    exact pw_reloc_body_step hdst_nat hoff_nat hdst_lt hoff_lt hK.2.2.2 fun mK2 hmK2 =>
      ihK (k + 1#64) _ mK2 (hkp1.symm ▸ pw_sub_succ_lt hk_lt)
        (push_slow_reloc_step hp3.2 hctx.hlit hk_lt hK.2.1 hdst_lt hkp1 hK.2.2.1 hmK2)
  have hinv_fin := (Nat.le_antisymm hK.1 (hsz3 ▸ hk_ge_raw)) ▸ hK.2.2.1
  have hdsz_nat : (h3.wlen + sz3).toNat = h3.wlen.toNat + watchSize vs3.watch_vec lit.toNat := by
    rw [Common.bv64_add_toNat (pw_lt64_32 (by
      rw [hsz3]
      exact Nat.lt_of_le_of_lt
        (Nat.le_trans (Nat.add_le_add_left (Nat.le_trans (Nat.le_add_right _ _) hsz_cnt) _)
          hfit3) hctx.wc0)), hsz3]
  have hfit_w : h3.wlen.toNat + watchSize vs3.watch_vec lit.toNat + cnt.toNat ≤ wstk_k.length :=
    hK.2.1.symm ▸ Nat.le_trans
      (Nat.add_assoc h3.wlen.toNat (watchSize vs3.watch_vec lit.toNat) cnt.toNat ▸
        Nat.add_le_add_left hsz_cnt _) hfit3
  exact pw_write_w0_w1_add hdsz_nat hctx.c12 hfit_w
    (pw_lt64_32 (Nat.lt_of_le_of_lt (Nat.le_trans
      (Nat.add_le_add_left (pw_cnt_pos hctx.c12) _) (hK.2.1 ▸ hfit_w)) hctx.wc0)) hK.2.2.2
    fun wstk_d m8 hm8 hlen_d hlt_d ha0_d ha1_d =>
      hk wstk_k wstk_d m8 hinv_fin (hlen_d.trans hK.2.1) hlt_d ha0_d ha1_d hm8

end PhaseComb

/-! ## 5. Main WP Proof (`kissat_push_watch_slow_wp`) -/

/-- FrameCalc WP soundness proof for `kissat_push_watch_slow`. -/
public theorem kissat_push_watch_slow_wp (Γ : Env)
    (hDefrag : Γ.Has "kissat_defrag_vectors_impl" defragVectorsImplSpec) :
    ∀ a m Q X, pushWatchSlowSpec a m Q X → Func.wp Γ kissat_push_watch_slow_body a m Q X := by
  rintro ⟨hp, lit, w0, w1, cnt, ⟨⟩⟩ m Q X ⟨h0, vs0, R, hb0, hl0, hlay0, hw0, hw1, hm0, hQ⟩
  rw [arrSet_watchPushArrs_unfold] at hm0; dsimp only [FullHdr.At] at hm0
  simp only [sep_assoc] at hm0
  dsimp only [Func.wp, kissat_push_watch_slow_body]
  exact pw_preamble hDefrag hQ hb0 hl0 hlay0 hw0 hw1 hm0 fun hctx _ _ _ _ hp2 hm2 =>
    pw_setup_vars hp2.2.1 (pw_lit_wv0 hp2.2 hctx.hlit) (pw_lit_wv1 hp2.2 hctx.hlit) hm2
      fun off64 sz64 c64 hoff64 hsz64 hc64 ho32 hs32 =>
    pw_caseA_group hctx hp2 hoff64 hsz64 hc64 hm2 fun hoff1 =>
    pw_caseB_group hctx hp2 hoff64 hsz64 hc64 ho32 hs32 hoff1 hm2
      (fun _ hJBc => pw_caseC_body hctx hp2 hoff64 hsz64 hc64 ho32 hs32 hoff1 hm2 hJBc) <|
    pw_caseD_alloc_group hctx hp2 hoff64 hsz64 hc64 hs32 hm2
      fun _ _ _ _ _ _ hp3 hoff3 hsz3 hsz_cnt hfit3 hm7 =>
    pw_caseD_copy_write hctx hp3 hoff3 hsz3 hsz_cnt hfit3 hm7
      fun _ _ _ hinv_fin hlen_d hlt_d ha0_d ha1_d hm8 =>
    pw_caseD_fill_epilogue hctx hc64 hp3 hsz3 hsz_cnt hfit3 hinv_fin hlen_d hlt_d ha0_d ha1_d hm8

end LeanQbe.T.Examples.Kissat.Proofs.Watch
