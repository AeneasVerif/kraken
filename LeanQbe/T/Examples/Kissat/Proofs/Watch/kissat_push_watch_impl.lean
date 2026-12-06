/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Watch.kissat_push_watch_slow
public import LeanQbe.T.Examples.Kissat.Spec.Watch.kissat_push_watch_impl
public import LeanQbe.T.Examples.Kissat.Src.Watch
public import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Examples.Kissat.Proofs.Watch.Basic
import LeanQbe.T.Examples.Kissat.Proofs.Watch.PushDefragHelpers
import LeanQbe.T.Examples.Kissat.Proofs.Lib.ProofPrelude

/-!
# FrameCalc WP Soundness Proof for `kissat_push_watch_impl`
(`Proofs.Watch.kissat_push_watch_impl`)

Verifies `Src.Watch.kissat_push_watch_impl_body` against
`Spec.Watch.pushWatchImplSpec`.
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.canonAddr true
set_option framecalc.normIdx true

namespace LeanQbe.T.Examples.Kissat.Proofs.Watch

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.FC
open scoped LeanQbe.T.FC LeanQbe.T.FC.Wnf LeanQbe.T.Examples.Kissat.Proofs.Lib.ArrSetAuto
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Dense
open LeanQbe.T.Examples.Kissat.Spec.Watch
open LeanQbe.T.Examples.Kissat.Src.Watch

private abbrev PushFullMem (hp : BitVec 64) (h : FullHdr)
    (wvec wstk wsort : List (BitVec 32)) (R : Mem 64 → Prop) : Mem 64 → Prop :=
  Eq (h.At hp) ⋆ (array (t := i32) h.watch_vec wvec ⋆
    (array (t := i32) h.watch_stk wstk ⋆ (array (t := i32) h.wsort wsort ⋆ R)))

private theorem fullHdr_setWlen_arrs (h : FullHdr) (wlen' : BitVec 64) :
    (h.set_wlen wlen').watch_vec = h.watch_vec ∧
    (h.set_wlen wlen').watch_stk = h.watch_stk ∧
    (h.set_wlen wlen').wsort = h.wsort := by
  rcases h with ⟨⟨⟩⟩; exact ⟨rfl, rfl, rfl⟩

private theorem fullHdr_setWusable_arrs (h : FullHdr) (wu' : BitVec 64) :
    (h.set_wusable wu').watch_vec = h.watch_vec ∧
    (h.set_wusable wu').watch_stk = h.watch_stk ∧
    (h.set_wusable wu').wsort = h.wsort := by
  rcases h with ⟨⟨⟩⟩; exact ⟨rfl, rfl, rfl⟩

private theorem pushWatchHdr_setWlen_self (h : FullHdr) (wlen' : BitVec 64) :
    h.set_wlen wlen' = pushWatchHdr h wlen' h.wusable := by
  rcases h with ⟨⟨⟩⟩; rfl

private theorem pushWatchHdr_setWu_self (h : FullHdr) (wu' : BitVec 64) :
    h.set_wusable wu' = pushWatchHdr h h.wlen wu' := by
  rcases h with ⟨⟨⟩⟩; rfl

private theorem getElem?_eq_some_of_nat_eq {α : Type} {xs : List α} (i : Nat) {j : Nat} {v : α}
    {hlt : i < xs.length} (hv : xs[i]'hlt = v) (heq : i = j) : xs[j]? = some v := by
  subst heq; rw [List.getElem?_eq_getElem hlt, hv]

private theorem watchOff_elem_toNat {wv : List (BitVec 32)} {i : Nat} (hi : 2 * i < wv.length) :
    (wv[2 * i]'hi).toNat = watchOff wv i := by
  unfold watchOff; rw [List.getElem?_eq_getElem hi, Option.getD_some]

private theorem watchSize_elem_toNat {wv : List (BitVec 32)} {i : Nat}
    (hi : 2 * i + 1 < wv.length) : (wv[2 * i + 1]'hi).toNat = watchSize wv i := by
  unfold watchSize; rw [List.getElem?_eq_getElem hi, Option.getD_some]

private theorem bv32_set64_sum_toNat {a b : BitVec 32} (h : a.toNat + b.toNat < 2 ^ 64) :
    (a.setWidth 64 + b.setWidth 64).toNat = a.toNat + b.toNat := by bv_omega

private theorem bv32_sum64_eq_wlen {a b : BitVec 32} {w : BitVec 64}
    (heq : a.setWidth 64 + b.setWidth 64 = w) : b.toNat + a.toNat = w.toNat := by
  have := congrArg BitVec.toNat heq; bv_omega

private theorem bv32_sum64_lt_stk {a b : BitVec 32} {w : BitVec 64} {n : Nat}
    (heq : a.setWidth 64 + b.setWidth 64 = w) (hw : w.toNat < n) :
    (a.setWidth 64 + b.setWidth 64).toNat < n := by rw [heq]; exact hw

private theorem push_impl_bounds_fail {hp : BitVec 64} {h0 : FullHdr} {vs0 : ArrVals}
    {R : Mem 64 → Prop} {lit w0 w1 cnt : BitVec 32} {Q : Post [.bool]} {m : Mem 64}
    (hQ : WPushPost hp h0 vs0 R lit w0 w1 cnt Q)
    (hb0 : WatchHdrBounds h0) (hl0 : ArrLensOk h0 watchPushArrs vs0)
    (hlay0 : WatchStackLayout h0.cur_vars.toNat h0.wlen.toNat vs0.watch_vec vs0.watch_stk)
    (hwhy : 2 * h0.cur_vars.toNat ≤ lit.toNat ∨ (cnt.toNat ≠ 1 ∧ cnt.toNat ≠ 2))
    (hm : PushFullMem hp h0 vs0.watch_vec vs0.watch_stk vs0.wsort R m) :
    Q (false, ()) m := by
  have hm' : (Eq ((pushWatchHdr h0 h0.wlen h0.wusable).At hp) ⋆
      ArrSet (pushWatchHdr h0 h0.wlen h0.wusable) watchPushArrs
        (wpSet vs0 vs0.watch_vec vs0.watch_stk vs0.wsort) ⋆ R) m := by
    rw [pushWatchHdr_self, arrSet_watchPushArrs_unfold]
    dsimp only [FullHdr.At]; simp only [sep_assoc]; exact hm
  have hwhy' : 2 * h0.cur_vars.toNat ≤ lit.toNat ∨ (cnt.toNat ≠ 1 ∧ cnt.toNat ≠ 2) ∨
      (vs0.watch_vec = vs0.watch_vec ∧ vs0.watch_stk = vs0.watch_stk ∧
        h0.wlen = h0.wlen ∧ h0.wusable = h0.wusable ∧ vs0.wsort = vs0.wsort) ∨
      h0.wusable = 0#64 := by
    rcases hwhy with h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
  exact wpush_fail_post hQ vs0.watch_vec vs0.watch_stk vs0.wsort h0.wlen h0.wusable
    (by rw [pushWatchHdr_self]; exact hb0)
    (by rw [pushWatchHdr_self]; exact hl0)
    (by rw [pushWatchHdr_self]; exact hlay0)
    (watchPresAll_refl _ _ _) hwhy' hm'

private theorem push_impl_write2_witness {hp : BitVec 64} {h : FullHdr} {vh sh soh : BitVec 64}
    {wvec wstk0 wsort : List (BitVec 32)} {R : Mem 64 → Prop} {m : Mem 64}
    {wcap : Nat} {w0 w1 cnt : BitVec 32} {idx p0 p1 : Nat}
    (hlen : wstk0.length = wcap) (hfit : idx + 2 ≤ wcap)
    (hp0 : p0 = idx) (hp1 : p1 = idx + 1) (_hc2 : cnt.toNat = 2)
    (hm : (Eq (h.At hp) ⋆ (array (t := i32) vh wvec ⋆
      (array (t := i32) sh ((wstk0.set p0 w0).set p1 w1) ⋆
      (array (t := i32) soh wsort ⋆ R)))) m) :
    ∃ wstk' : List (BitVec 32), wstk'.length = wcap ∧
      (∀ i < idx, wstk'[i]? = wstk0[i]?) ∧
      wstk'[idx]? = some w0 ∧ (cnt.toNat = 2 → wstk'[idx + 1]? = some w1) ∧
      (Eq (h.At hp) ⋆ (array (t := i32) vh wvec ⋆
        (array (t := i32) sh wstk' ⋆ (array (t := i32) soh wsort ⋆ R)))) m := by
  rcases hp0, hp1 with ⟨rfl, rfl⟩
  refine ⟨(wstk0.set p0 w0).set (p0 + 1) w1, by simp [hlen],
    fun i hi => by rw [List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega)],
    by rw [List.getElem?_set_ne (by omega), List.getElem?_set_self (by omega)],
    fun _ => List.getElem?_set_self (by simp [hlen]; omega), hm⟩

private theorem push_impl_write1_witness {hp : BitVec 64} {h : FullHdr} {vh sh soh : BitVec 64}
    {wvec wstk0 wsort : List (BitVec 32)} {R : Mem 64 → Prop} {m : Mem 64}
    {wcap : Nat} {w0 cnt : BitVec 32} (w1 : BitVec 32) {idx p0 : Nat}
    (hlen : wstk0.length = wcap) (hfit : idx + 1 ≤ wcap)
    (hp0 : p0 = idx) (hc2 : cnt.toNat ≠ 2)
    (hm : (Eq (h.At hp) ⋆ (array (t := i32) vh wvec ⋆
      (array (t := i32) sh (wstk0.set p0 w0) ⋆
      (array (t := i32) soh wsort ⋆ R)))) m) :
    ∃ wstk' : List (BitVec 32), wstk'.length = wcap ∧
      (∀ i < idx, wstk'[i]? = wstk0[i]?) ∧
      wstk'[idx]? = some w0 ∧ (cnt.toNat = 2 → wstk'[idx + 1]? = some w1) ∧
      (Eq (h.At hp) ⋆ (array (t := i32) vh wvec ⋆
        (array (t := i32) sh wstk' ⋆ (array (t := i32) soh wsort ⋆ R)))) m := by
  rcases hp0 with rfl
  refine ⟨wstk0.set p0 w0, by simp [hlen],
    fun i hi => List.getElem?_set_ne (by omega),
    List.getElem?_set_self (by omega), fun h => absurd h hc2, hm⟩

private theorem push_impl_caseC_write2_witness {hp : BitVec 64} {h : FullHdr}
    {vh sh soh : BitVec 64} {wvec wstk0 wsort : List (BitVec 32)} {R : Mem 64 → Prop}
    {m : Mem 64} {wcap : Nat} {w0 w1 cnt : BitVec 32} {idx p0 p1 : Nat}
    (hlen : wstk0.length = wcap) (hfit : idx + 2 ≤ wcap)
    (hp0 : p0 = idx) (hp1 : p1 = idx + 1) (hc2 : cnt.toNat = 2)
    (hm : (Eq (h.toBytes.At hp) ⋆ (array (t := i32) vh wvec ⋆
      (array (t := i32) sh ((wstk0.set p0 w0).set p1 w1) ⋆
      (array (t := i32) soh wsort ⋆ R)))) m) :
    ∃ wstk' : List (BitVec 32), wstk'.length = wcap ∧
      (∀ i, i < idx ∨ idx + cnt.toNat ≤ i → wstk'[i]? = wstk0[i]?) ∧
      wstk'[idx]? = some w0 ∧ (cnt.toNat = 2 → wstk'[idx + 1]? = some w1) ∧
      (Eq (h.toBytes.At hp) ⋆ (array (t := i32) vh wvec ⋆
        (array (t := i32) sh wstk' ⋆ (array (t := i32) soh wsort ⋆ R)))) m := by
  rcases hp0, hp1 with ⟨rfl, rfl⟩
  refine ⟨(wstk0.set p0 w0).set (p0 + 1) w1, by simp [hlen],
    fun i hi => by
      rw [hc2] at hi
      rw [List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega)],
    by rw [List.getElem?_set_ne (by omega), List.getElem?_set_self (by omega)],
    fun _ => List.getElem?_set_self (by simp [hlen]; omega), hm⟩

private theorem push_impl_caseC_write1_witness {hp : BitVec 64} {h : FullHdr}
    {vh sh soh : BitVec 64} {wvec wstk0 wsort : List (BitVec 32)} {R : Mem 64 → Prop}
    {m : Mem 64} {wcap : Nat} {w0 cnt : BitVec 32} (w1 : BitVec 32) {idx p0 : Nat}
    (hlen : wstk0.length = wcap) (hfit : idx + 1 ≤ wcap)
    (hp0 : p0 = idx) (hc1 : cnt.toNat = 1)
    (hm : (Eq (h.toBytes.At hp) ⋆ (array (t := i32) vh wvec ⋆
      (array (t := i32) sh (wstk0.set p0 w0) ⋆
      (array (t := i32) soh wsort ⋆ R)))) m) :
    ∃ wstk' : List (BitVec 32), wstk'.length = wcap ∧
      (∀ i, i < idx ∨ idx + cnt.toNat ≤ i → wstk'[i]? = wstk0[i]?) ∧
      wstk'[idx]? = some w0 ∧ (cnt.toNat = 2 → wstk'[idx + 1]? = some w1) ∧
      (Eq (h.toBytes.At hp) ⋆ (array (t := i32) vh wvec ⋆
        (array (t := i32) sh wstk' ⋆ (array (t := i32) soh wsort ⋆ R)))) m := by
  rcases hp0 with rfl
  refine ⟨wstk0.set p0 w0, by simp [hlen],
    fun i hi => by rw [hc1] at hi; exact List.getElem?_set_ne (by omega),
    List.getElem?_set_self (by omega), fun h => absurd h (by omega), hm⟩

private theorem push_impl_sent2 {stk : List (BitVec 32)} {off sz cnt : Nat}
    (hcnt2 : cnt = 2) (h0 : stk[off + sz]? = some 0xFFFFFFFF#32)
    (h1 : stk[off + sz + 1]? = some 0xFFFFFFFF#32) :
    ∀ k < cnt, stk[off + sz + k]? = some 0xFFFFFFFF#32 := by
  intro k hk
  rcases Nat.lt_or_eq_of_le (by omega : k ≤ 1) with hk0 | rfl
  · have : k = 0 := (by omega)
    subst this; exact h0
  · exact h1

private theorem push_impl_caseA_fin {hp : BitVec 64} {h0 : FullHdr} {vs0 : ArrVals}
    {R : Mem 64 → Prop} {lit w0 w1 cnt : BitVec 32} {Q : Post [.bool]}
    {wstk' : List (BitVec 32)} {v : BitVec 32} {m' : Mem 64}
    (hQ : WPushPost hp h0 vs0 R lit w0 w1 cnt Q)
    (hb0 : WatchHdrBounds h0) (hl0 : ArrLensOk h0 watchPushArrs vs0)
    (hlay0 : WatchStackLayout h0.cur_vars.toNat h0.wlen.toNat vs0.watch_vec vs0.watch_stk)
    (hw1_pos : 1 ≤ h0.wlen.toNat) (hlit : lit.toNat < 2 * h0.cur_vars.toNat)
    (hc12 : cnt.toNat = 1 ∨ cnt.toNat = 2)
    (hw0 : cnt.toNat = 1 → w0 ≠ 0xFFFFFFFF#32)
    (hw1 : cnt.toNat = 2 → w0 ≠ 0xFFFFFFFF#32 ∧ w1 ≠ 0xFFFFFFFF#32)
    (hsz0 : watchSize vs0.watch_vec lit.toNat = 0)
    (hfit : h0.wlen.toNat + cnt.toNat ≤ h0.wcap.toNat)
    (hws_len : wstk'.length = h0.wcap.toNat)
    (hws_lt : ∀ i < h0.wlen.toNat, wstk'[i]? = vs0.watch_stk[i]?)
    (hat0 : wstk'[h0.wlen.toNat]? = some w0)
    (hat1 : cnt.toNat = 2 → wstk'[h0.wlen.toNat + 1]? = some w1)
    (hv_eq : v = cnt)
    (hm' : (Eq ((h0.set_wlen (h0.wlen + cnt.setWidth 64)).toBytes.At hp) ⋆
      (array (t := i32) h0.watch_vec ((vs0.watch_vec.set (2 * lit.toNat)
        (BitVec.setWidth 32 h0.wlen)).set (2 * lit.toNat + 1) v) ⋆
      (array (t := i32) h0.watch_stk wstk' ⋆ (array (t := i32) h0.wsort vs0.wsort ⋆ R)))) m') :
    Q (true, ()) m' := by
  have hwc_lt32 := wt_watchHdrBounds_wcap_lt32 hb0
  have hso_len := wt_arrLensOk_wsort hl0
  have hwl_le := hb0.wlen_le
  have hw32 : BitVec.setWidth 32 h0.wlen = BitVec.ofNat 32 h0.wlen.toNat := by
    have : h0.wlen.toNat < 2 ^ 32 := by omega
    exact BitVec.eq_of_toNat_eq (by rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by omega),
      wt_bv32_ofNat (by omega)])
  have hwl' : (h0.wlen + cnt.setWidth 64).toNat = h0.wlen.toNat + cnt.toNat := by
    have : cnt.toNat ≤ 2 := by rcases hc12 with h | h <;> omega
    bv_omega
  have hfa := fullHdr_setWlen_arrs h0 (h0.wlen + cnt.setWidth 64)
  have hst : WatchPushState h0 h0 vs0 vs0 :=
    ⟨rfl, rfl, hb0, hl0, hlay0, watchPresAll_refl _ _ _, hw1_pos⟩
  refine wpush_caseA_fin hQ hst hlit hc12 hw0 hw1 (Or.inr hsz0) hfit hwl' hws_len hso_len
    hws_lt hat0 hat1 (wu' := h0.wusable) _ rfl ?_
  subst hv_eq
  rw [← pushWatchHdr_setWlen_self, arrSet_watchPushArrs_unfold]
  dsimp only [FullHdr.At]; simp only [sep_assoc]
  rw [hfa.1, hfa.2.1, hfa.2.2, ← hw32]
  simp only [wpSet_watch_vec, wpSet_watch_stk, wpSet_wsort]
  exact hm'

private theorem push_impl_caseB_fin {hp : BitVec 64} {h0 : FullHdr} {vs0 : ArrVals}
    {R : Mem 64 → Prop} {lit w0 w1 cnt : BitVec 32} {Q : Post [.bool]}
    {wstk' : List (BitVec 32)} {v : BitVec 32} {m' : Mem 64}
    (hQ : WPushPost hp h0 vs0 R lit w0 w1 cnt Q)
    (hb0 : WatchHdrBounds h0) (hl0 : ArrLensOk h0 watchPushArrs vs0)
    (hlay0 : WatchStackLayout h0.cur_vars.toNat h0.wlen.toNat vs0.watch_vec vs0.watch_stk)
    (hw1_pos : 1 ≤ h0.wlen.toNat) (hlit : lit.toNat < 2 * h0.cur_vars.toNat)
    (hc12 : cnt.toNat = 1 ∨ cnt.toNat = 2)
    (hw0 : cnt.toNat = 1 → w0 ≠ 0xFFFFFFFF#32)
    (hw1 : cnt.toNat = 2 → w0 ≠ 0xFFFFFFFF#32 ∧ w1 ≠ 0xFFFFFFFF#32)
    (hoff1 : 1 ≤ watchOff vs0.watch_vec lit.toNat)
    {hbd0 : 2 * lit.toNat < vs0.watch_vec.length}
    {hbd1 : 2 * lit.toNat + 1 < vs0.watch_vec.length}
    (hend_bv : (vs0.watch_vec[2 * lit.toNat]'hbd0).setWidth 64 +
      (vs0.watch_vec[2 * lit.toNat + 1]'hbd1).setWidth 64 = h0.wlen)
    (hfit : h0.wlen.toNat + cnt.toNat ≤ h0.wcap.toNat)
    (hws_len : wstk'.length = h0.wcap.toNat)
    (hws_lt : ∀ i < h0.wlen.toNat, wstk'[i]? = vs0.watch_stk[i]?)
    (hat0 : wstk'[h0.wlen.toNat]? = some w0)
    (hat1 : cnt.toNat = 2 → wstk'[h0.wlen.toNat + 1]? = some w1)
    (hv_eq : v = BitVec.ofNat 32 (watchSize vs0.watch_vec lit.toNat + cnt.toNat))
    (hm' : (Eq ((h0.set_wlen ((vs0.watch_vec[2 * lit.toNat]'hbd0).setWidth 64 +
        (vs0.watch_vec[2 * lit.toNat + 1]'hbd1).setWidth 64 + cnt.setWidth 64)).toBytes.At hp) ⋆
      (array (t := i32) h0.watch_vec (vs0.watch_vec.set (2 * lit.toNat + 1) v) ⋆
      (array (t := i32) h0.watch_stk wstk' ⋆ (array (t := i32) h0.wsort vs0.wsort ⋆ R)))) m') :
    Q (true, ()) m' := by
  have hwc_lt32 := wt_watchHdrBounds_wcap_lt32 hb0
  have hso_len := wt_arrLensOk_wsort hl0
  have hwl_le := hb0.wlen_le
  have hoff := watchOff_elem_toNat hbd0
  have hsz := watchSize_elem_toNat hbd1
  have hend_eq : watchOff vs0.watch_vec lit.toNat + watchSize vs0.watch_vec lit.toNat =
      h0.wlen.toNat := by
    have := congrArg BitVec.toNat hend_bv; bv_omega
  have hwl' : (h0.wlen + cnt.setWidth 64).toNat = h0.wlen.toNat + cnt.toNat := by
    have : cnt.toNat ≤ 2 := by rcases hc12 with h | h <;> omega
    bv_omega
  have hfa := fullHdr_setWlen_arrs h0 (h0.wlen + cnt.setWidth 64)
  have hst : WatchPushState h0 h0 vs0 vs0 :=
    ⟨rfl, rfl, hb0, hl0, hlay0, watchPresAll_refl _ _ _, hw1_pos⟩
  refine wpush_caseB_fin hQ hst hlit hc12 hw0 hw1 hoff1 hend_eq hfit hwl' hws_len hso_len
    hws_lt hat0 hat1 (wu' := h0.wusable) _ rfl ?_
  rw [← pushWatchHdr_setWlen_self, arrSet_watchPushArrs_unfold]
  dsimp only [FullHdr.At]; simp only [sep_assoc]
  rw [hfa.1, hfa.2.1, hfa.2.2, ← hv_eq, ← hend_bv]
  simp only [wpSet_watch_vec, wpSet_watch_stk, wpSet_wsort]
  exact hm'

private theorem push_impl_caseC_fin {hp : BitVec 64} {h0 h_fin : FullHdr} {vs0 : ArrVals}
    {R : Mem 64 → Prop} {lit w0 w1 cnt : BitVec 32} {Q : Post [.bool]}
    {wu' : BitVec 64} {wstk' : List (BitVec 32)} {v : BitVec 32} {m' : Mem 64}
    (hQ : WPushPost hp h0 vs0 R lit w0 w1 cnt Q)
    (hb0 : WatchHdrBounds h0) (hl0 : ArrLensOk h0 watchPushArrs vs0)
    (hlay0 : WatchStackLayout h0.cur_vars.toNat h0.wlen.toNat vs0.watch_vec vs0.watch_stk)
    (hw1_pos : 1 ≤ h0.wlen.toNat)
    (hfin_eq : h_fin = h0.set_wusable wu')
    (hlit : lit.toNat < 2 * h0.cur_vars.toNat) (hc12 : cnt.toNat = 1 ∨ cnt.toNat = 2)
    (hw0 : cnt.toNat = 1 → w0 ≠ 0xFFFFFFFF#32)
    (hw1 : cnt.toNat = 2 → w0 ≠ 0xFFFFFFFF#32 ∧ w1 ≠ 0xFFFFFFFF#32)
    (hoff1 : 1 ≤ watchOff vs0.watch_vec lit.toNat)
    (hend_le : watchOff vs0.watch_vec lit.toNat + watchSize vs0.watch_vec lit.toNat + cnt.toNat ≤
      h0.wlen.toNat)
    (hsent : ∀ k < cnt.toNat,
      vs0.watch_stk[watchOff vs0.watch_vec lit.toNat + watchSize vs0.watch_vec lit.toNat + k]? =
        some 0xFFFFFFFF#32)
    (hws_len : wstk'.length = h0.wcap.toNat)
    (hws_out : ∀ i, i < watchOff vs0.watch_vec lit.toNat + watchSize vs0.watch_vec lit.toNat ∨
      watchOff vs0.watch_vec lit.toNat + watchSize vs0.watch_vec lit.toNat + cnt.toNat ≤ i →
      wstk'[i]? = vs0.watch_stk[i]?)
    (hat0 : wstk'[watchOff vs0.watch_vec lit.toNat + watchSize vs0.watch_vec lit.toNat]? = some w0)
    (hat1 : cnt.toNat = 2 →
      wstk'[watchOff vs0.watch_vec lit.toNat + watchSize vs0.watch_vec lit.toNat + 1]? = some w1)
    (hv_eq : v = BitVec.ofNat 32 (watchSize vs0.watch_vec lit.toNat + cnt.toNat))
    (hm' : (Eq (h_fin.toBytes.At hp) ⋆
      (array (t := i32) h0.watch_vec (vs0.watch_vec.set (2 * lit.toNat + 1) v) ⋆
      (array (t := i32) h0.watch_stk wstk' ⋆ (array (t := i32) h0.wsort vs0.wsort ⋆ R)))) m') :
    Q (true, ()) m' := by
  have hso_len := wt_arrLensOk_wsort hl0
  have hfa := fullHdr_setWusable_arrs h0 wu'
  have hst : WatchPushState h0 h0 vs0 vs0 :=
    ⟨rfl, rfl, hb0, hl0, hlay0, watchPresAll_refl _ _ _, hw1_pos⟩
  refine wpush_caseC_fin hQ hst hlit hc12 hw0 hw1 hoff1 hend_le hsent hws_len hso_len hws_out
    hat0 hat1 (wu' := wu') _ rfl ?_
  rw [← pushWatchHdr_setWu_self, arrSet_watchPushArrs_unfold]
  dsimp only [FullHdr.At]; simp only [sep_assoc]
  rw [hfa.1, hfa.2.1, hfa.2.2, ← hv_eq, ← hfin_eq]
  simp only [wpSet_watch_vec, wpSet_watch_stk, wpSet_wsort]
  exact hm'

private abbrev ImplCWriteInv (hp : BitVec 64) (h0 : FullHdr) (vs0 : ArrVals)
    (R : Mem 64 → Prop) (lit : Nat) (w0 w1 cnt : BitVec 32) : Tup Val [] → Mem 64 → Prop
  | (), m6 => ∃ wstk' : List (BitVec 32), wstk'.length = h0.wcap.toNat ∧
    (∀ i, i < watchOff vs0.watch_vec lit + watchSize vs0.watch_vec lit ∨
      watchOff vs0.watch_vec lit + watchSize vs0.watch_vec lit + cnt.toNat ≤ i →
      wstk'[i]? = vs0.watch_stk[i]?) ∧
    wstk'[watchOff vs0.watch_vec lit + watchSize vs0.watch_vec lit]? = some w0 ∧
    (cnt.toNat = 2 →
      wstk'[watchOff vs0.watch_vec lit + watchSize vs0.watch_vec lit + 1]? = some w1) ∧
    PushFullMem hp h0 vs0.watch_vec wstk' vs0.wsort R m6

private abbrev ImplCWuInv (hp : BitVec 64) (h0 : FullHdr) (vs0 : ArrVals)
    (wstk' : List (BitVec 32)) (R : Mem 64 → Prop) (lit : Nat) (v : BitVec 32) :
    Tup Val [] → Mem 64 → Prop
  | (), m7 => ∃ wu' : BitVec 64,
    (Eq ((h0.set_wusable wu').toBytes.At hp) ⋆
      (array (t := i32) h0.watch_vec (vs0.watch_vec.set (2 * lit + 1) v) ⋆
      (array (t := i32) h0.watch_stk wstk' ⋆ (array (t := i32) h0.wsort vs0.wsort ⋆ R)))) m7

private abbrev ImplABWriteInv (hp : BitVec 64) (h0 : FullHdr) (vs0 : ArrVals)
    (R : Mem 64 → Prop) (w0 w1 cnt : BitVec 32) : Tup Val [] → Mem 64 → Prop
  | (), m4 => ∃ wstk' : List (BitVec 32), wstk'.length = h0.wcap.toNat ∧
    (∀ i < h0.wlen.toNat, wstk'[i]? = vs0.watch_stk[i]?) ∧
    wstk'[h0.wlen.toNat]? = some w0 ∧ (cnt.toNat = 2 → wstk'[h0.wlen.toNat + 1]? = some w1) ∧
    PushFullMem hp h0 vs0.watch_vec wstk' vs0.wsort R m4

private theorem push_impl_slow_call {hp : BitVec 64} {h0 : FullHdr} {vs0 : ArrVals}
    {R : Mem 64 → Prop} {lit w0 w1 cnt : BitVec 32} {Q : Post [.bool]} {X : XPost} {m : Mem 64}
    (hb0 : WatchHdrBounds h0) (hl0 : ArrLensOk h0 watchPushArrs vs0)
    (hlay0 : WatchStackLayout h0.cur_vars.toNat h0.wlen.toNat vs0.watch_vec vs0.watch_stk)
    (hw0 : cnt.toNat = 1 → w0 ≠ 0xFFFFFFFF#32)
    (hw1 : cnt.toNat = 2 → w0 ≠ 0xFFFFFFFF#32 ∧ w1 ≠ 0xFFFFFFFF#32)
    (hm : PushFullMem hp h0 vs0.watch_vec vs0.watch_stk vs0.wsort R m)
    (hQ : WPushPost hp h0 vs0 R lit w0 w1 cnt Q) :
    pushWatchSlowSpec (hp, lit, w0, w1, cnt, ()) m Q X := by
  refine ⟨h0, vs0, R, hb0, hl0, hlay0, hw0, hw1, ?_, hQ⟩
  rw [arrSet_watchPushArrs_unfold]; dsimp only [FullHdr.At]; simp only [sep_assoc]; exact hm

/-- FrameCalc WP soundness proof for `kissat_push_watch_impl`. -/
public theorem kissat_push_watch_impl_wp (Γ : Env)
    (hSlow : Γ.Has "kissat_push_watch_slow" pushWatchSlowSpec) :
    ∀ a m Q X, pushWatchImplSpec a m Q X → Func.wp Γ kissat_push_watch_impl_body a m Q X := by
  rintro ⟨hp, lit, w0, w1, cnt, ⟨⟩⟩ m Q X ⟨h0, vs0, R, hb0, hl0, hlay0, hw0, hw1, hm0, hQ⟩
  rw [arrSet_watchPushArrs_unfold] at hm0
  dsimp only [FullHdr.At] at hm0; simp only [sep_assoc] at hm0
  have hmv_lt32 := wt_watchHdrBounds_max_vars_lt32 hb0
  have hwc_lt32 := wt_watchHdrBounds_wcap_lt32 hb0
  have hwv_len0 := wt_arrLensOk_watch_vec hl0; have hst_len0 := wt_arrLensOk_watch_stk hl0
  have hso_len0 := wt_arrLensOk_wsort hl0
  have hcv_le := hb0.cur_vars_le; have hwl_le := hb0.wlen_le
  have hsh_cv : (h0.cur_vars <<< 1#64).toNat = 2 * h0.cur_vars.toNat := wt_bv64_shl1_bv (by omega)
  have hsh_lit := wt_bv64_shl1_lit lit
  unfold Func.wp kissat_push_watch_impl_body
  sym =>
    fsteps_nogrp
    · ftactic =>
        exact push_impl_bounds_fail hQ hb0 hl0 hlay0 (Or.inl (by omega)) (by assumption)
    · ftactic =>
        have hlit : lit.toNat < 2 * h0.cur_vars.toNat := (by omega)
        have hlay_b0 := hlay0.bounds lit.toNat hlit
        have hpos_off0 := hlay0.pos_off lit.toNat hlit
        refine wp_join_group (ts := []) (fun _ m' => m' = m ∧ (cnt.toNat = 1 ∨ cnt.toNat = 2))
          ?_ ?_; rotate_left
        · intro J0 hJ0
          sym =>
            fsteps_nogrp
            · ftactic =>
                exact push_impl_bounds_fail hQ hb0 hl0 hlay0
                  (Or.inr ⟨by clear hQ hm0; bv_omega, by clear hQ hm0; bv_omega⟩)
                  (by assumption)
            · ftactic => exact ⟨rfl, Or.inr (by clear hQ hm0; bv_omega)⟩
            · ftactic => exact ⟨rfl, Or.inl (by clear hQ hm0; bv_omega)⟩
        rintro _ ⟨⟩ m' ⟨rfl, hc12⟩
        sym =>
          fsteps_nogrp
          · ftactic =>
              refine wp_join_group (ts := []) (fun _ m1 => m1 = m') ?_ ?_
              · rintro _ ⟨⟩ m1 rfl
                sym =>
                  fsteps_nogrp
                  · ftactic =>
                      refine wp_call_of_spec _ _ ?_
                      dsimp only [LeanQbe.T.vals, Arg.val]
                      apply hSlow
                      have hcnt_eq : BitVec.setWidth 32 (cnt.setWidth 64) = cnt :=
                        BitVec.eq_of_toNat_eq (by clear hQ hm0; bv_omega)
                      rw [hcnt_eq]
                      exact push_impl_slow_call hb0 hl0 hlay0 hw0 hw1 hm0 hQ
              intro JF hJF
              sym =>
                fsteps_nogrp
                · ftactic =>
                    refine wp_join_group (ts := []) (fun _ m2 => m2 = m' ∧ 1 ≤ h0.wlen.toNat)
                      ?_ ?_; rotate_left
                    · intro Jfast hJfast
                      sym =>
                        fsteps_nogrp
                        · ftactic =>
                            have hw1_pos : 1 ≤ h0.wlen.toNat := by
                              have : h0.wlen ≠ 0#64 := (by assumption); bv_omega
                            refine wp_join_group (ts := []) (fun _ m2 => m2 = m') ?_ ?_; rotate_left
                            · intro Js2 hJs2
                              sym =>
                                fsteps_nogrp
                                · ftactic => exact ⟨rfl, hw1_pos⟩
                                · ftactic => exact rfl
                                · ftactic => exact rfl
                            rintro _ ⟨⟩ m2 rfl
                            sym =>
                              fsteps_nogrp
                              · ftactic => exact ⟨rfl, hw1_pos⟩
                              · ftactic => exact rfl
                    rintro _ ⟨⟩ m2 ⟨hm2_eq, hw1_pos⟩
                    subst m2
                    have hoff_0 : (vs0.watch_vec[2 * lit.toNat]'(by omega)).toNat =
                        watchOff vs0.watch_vec lit.toNat := watchOff_elem_toNat (by omega)
                    have hsz_0 : (vs0.watch_vec[2 * lit.toNat + 1]'(by omega)).toNat =
                        watchSize vs0.watch_vec lit.toNat := watchSize_elem_toNat (by omega)
                    sym => fsteps_nogrp; ftactic => {
  refine wp_join_group (ts := []) (fun _ m3 => m3 = m') ?_ ?_
  · rintro _ ⟨⟩ m3 rfl
    sym => fsteps_nogrp; ftactic => exact rfl
  intro Jbr hJbr
  sym =>
    fsteps_nogrp
    · ftactic =>
        have hnz : watchOff vs0.watch_vec lit.toNat ≠ 0 ∨
            watchSize vs0.watch_vec lit.toNat ≠ 0 := by omega
        have hoff1 : 1 ≤ watchOff vs0.watch_vec lit.toNat := by
          rcases hnz with h | h
          · omega
          · exact hpos_off0 (Nat.pos_of_ne_zero h)
        refine wp_join_group (ts := []) (fun _ m4 => m4 = m') ?_ ?_; rotate_left
        · intro JB hJB
          sym =>
            fsteps_nogrp
            · ftactic =>
                have hend_le : watchOff vs0.watch_vec lit.toNat +
                    watchSize vs0.watch_vec lit.toNat + cnt.toNat ≤ h0.wlen.toNat := by omega
                have hsent0 : vs0.watch_stk[watchOff vs0.watch_vec lit.toNat +
                    watchSize vs0.watch_vec lit.toNat]? = some 0xFFFFFFFF#32 :=
                  getElem?_eq_some_of_nat_eq _ (by assumption) (by omega)
                refine wp_join_group (ts := []) (fun _ m5 => m5 = m' ∧ ∀ k < cnt.toNat,
                  vs0.watch_stk[watchOff vs0.watch_vec lit.toNat +
                    watchSize vs0.watch_vec lit.toNat + k]? = some 0xFFFFFFFF#32)
                  ?_ ?_; rotate_left
                · intro JC_ok hJC_ok
                  sym =>
                    fsteps_nogrp
                    · ftactic =>
                        have hcnt1 : cnt.toNat = 1 := (by clear hQ hm0; bv_omega)
                        exact ⟨rfl, fun k hk => by obtain rfl : k = 0 := (by omega); exact hsent0⟩
                    · ftactic =>
                        have hcnt2 : cnt.toNat = 2 := by
                          rcases hc12 with h | h
                          · exact absurd (BitVec.eq_of_toNat_eq h) (by assumption)
                          · exact h
                        exact ⟨rfl, push_impl_sent2 hcnt2 hsent0
                          (getElem?_eq_some_of_nat_eq _ (by assumption) (by omega))⟩
                    · ftactic => exact rfl
                rintro _ ⟨⟩ m5 ⟨hm5_eq, hsent⟩
                subst m5
                sym => fsteps_nogrp; ftactic => {
  refine wp_join_group (ts := []) (ImplCWriteInv hp h0 vs0 R lit.toNat w0 w1 cnt) ?_ ?_; rotate_left
  · intro JCw hJCw
    sym =>
      fsteps_nogrp
      · ftactic =>
          have hcnt2 : cnt.toNat = 2 := (by clear hQ hm0; bv_omega)
          have hp0 : (vs0.watch_vec[2 * lit.toNat + 1]'(by omega)).toNat +
              (vs0.watch_vec[2 * lit.toNat]'(by omega)).toNat =
              watchOff vs0.watch_vec lit.toNat + watchSize vs0.watch_vec lit.toNat := (by omega)
          have hp1 := congrArg (· + 1) hp0
          (try subst_vars); exact push_impl_caseC_write2_witness hst_len0 (by omega) hp0 hp1 hcnt2
            (by assumption)
      · ftactic =>
          have hc1 : cnt.toNat = 1 := (by clear hQ hm0; bv_omega)
          have hp0 : (vs0.watch_vec[2 * lit.toNat + 1]'(by omega)).toNat +
              (vs0.watch_vec[2 * lit.toNat]'(by omega)).toNat =
              watchOff vs0.watch_vec lit.toNat + watchSize vs0.watch_vec lit.toNat := (by omega)
          (try subst_vars); exact push_impl_caseC_write1_witness w1 hst_len0 (by omega) hp0 hc1
            (by assumption)
  rintro _ ⟨⟩ m6 ⟨wstk', hlen', hout, ha0, ha1, hm6⟩; rw [Blocks.get_here]
  sym => fsteps_nogrp; ftactic => {
  refine wp_join_group (ts := []) (ImplCWuInv hp h0 vs0 wstk' R lit.toNat
    (BitVec.setWidth 32 (BitVec.setWidth 64 (vs0.watch_vec[2 * lit.toNat + 1]'(by omega))) +
      BitVec.setWidth 32 (BitVec.setWidth 64 cnt)))
    ?_ ?_; rotate_left
  · intro JWu hJWu
    sym =>
      fsteps_nogrp
      · ftactic => (try subst_vars); exact ⟨h0.wusable - cnt.setWidth 64, by assumption⟩
      · ftactic =>
          (try subst_vars); refine ⟨h0.wusable, ?_⟩
          rw [show h0.set_wusable h0.wusable = h0 by cases h0; rfl]; assumption
  rintro _ ⟨⟩ m7 ⟨wu', hm7⟩
  sym => fsteps_nogrp; ftactic => {
  refine push_impl_caseC_fin hQ hb0 hl0 hlay0 hw1_pos rfl hlit hc12 hw0 hw1 hoff1 hend_le hsent
    hlen' hout ha0 ha1 (BitVec.eq_of_toNat_eq ?_) hm7
  have : cnt.toNat ≤ 2 := (by rcases hc12 with h | h <;> omega)
  clear hQ hm0; bv_omega } } }
            · ftactic => exact rfl
            · ftactic => exact rfl
        rintro _ ⟨⟩ m4 hm4_eq
        subst m4
        sym =>
          fsteps_nogrp
          · ftactic =>
              have hend_bv : (vs0.watch_vec[2 * lit.toNat]'(by omega)).setWidth 64 +
                  (vs0.watch_vec[2 * lit.toNat + 1]'(by omega)).setWidth 64 = h0.wlen :=
                (by assumption)
              have hfit : h0.wlen.toNat + cnt.toNat ≤ h0.wcap.toNat :=
                (by clear hQ hm0; bv_omega)
              have hwlen_lt := bv32_sum64_lt_stk hend_bv
                (by omega : h0.wlen.toNat < vs0.watch_stk.length)
              sym => fsteps_nogrp; ftactic => {
  refine wp_join_group (ts := []) (ImplABWriteInv hp h0 vs0 R w0 w1 cnt) ?_ ?_; rotate_left
  · intro JBw hJBw
    sym =>
      fsteps_nogrp
      · ftactic =>
          have hcnt2 : cnt.toNat = 2 := (by clear hQ hm0; bv_omega)
          have hend_idx := bv32_sum64_eq_wlen hend_bv; have hadd1 := congrArg (· + 1) hend_idx
          (try subst_vars); exact push_impl_write2_witness hst_len0 (by omega) hend_idx hadd1 hcnt2
            (by dsimp only [FullHdr.At]; assumption)
      · ftactic =>
          have hne2 : cnt.toNat ≠ 2 := (by clear hQ hm0; bv_omega)
          have hend_idx := bv32_sum64_eq_wlen hend_bv
          (try subst_vars); exact push_impl_write1_witness w1 hst_len0 (by omega) hend_idx hne2
            (by dsimp only [FullHdr.At]; assumption)
  rintro _ ⟨⟩ m4 ⟨wstk', hlen', hpre', ha0, ha1, hm4⟩
  sym => fsteps_nogrp; ftactic => {
  (try subst_vars)
  refine push_impl_caseB_fin hQ hb0 hl0 hlay0 hw1_pos hlit hc12 hw0 hw1 hoff1 hend_bv hfit
    hlen' hpre' ha0 ha1 (v := BitVec.setWidth 32 (BitVec.setWidth 64
      (vs0.watch_vec[2 * lit.toNat + 1]'(by omega))) +
      BitVec.setWidth 32 (BitVec.setWidth 64 cnt))
    (BitVec.eq_of_toNat_eq ?_) ?_
  · have : cnt.toNat ≤ 2 := (by rcases hc12 with h | h <;> omega)
    clear hQ hm0; bv_omega
  · assumption } }
          · ftactic => exact rfl
          · ftactic => exact rfl
    · ftactic =>
        have hfit : h0.wlen.toNat + cnt.toNat ≤ h0.wcap.toNat := (by clear hQ hm0; bv_omega)
        have hsz0 : watchSize vs0.watch_vec lit.toNat = 0 := by omega
        refine wp_join_group (ts := []) (ImplABWriteInv hp h0 vs0 R w0 w1 cnt) ?_ ?_; rotate_left
        · intro JAw hJAw
          sym =>
            fsteps_nogrp
            · ftactic =>
                have hcnt2 : cnt.toNat = 2 := (by clear hQ hm0; bv_omega)
                (try subst_vars); exact push_impl_write2_witness hst_len0 (by omega) rfl rfl hcnt2
                  (by dsimp only [FullHdr.At]; assumption)
            · ftactic =>
                have hne2 : cnt.toNat ≠ 2 := (by clear hQ hm0; bv_omega)
                (try subst_vars); exact push_impl_write1_witness w1 hst_len0 (by omega) rfl hne2
                  (by dsimp only [FullHdr.At]; assumption)
        rintro _ ⟨⟩ m4 ⟨wstk', hlen', hpre', ha0, ha1, hm4⟩
        sym => fsteps_nogrp; ftactic => {
  (try subst_vars)
  refine push_impl_caseA_fin hQ hb0 hl0 hlay0 hw1_pos hlit hc12 hw0 hw1 hsz0 hfit hlen' hpre' ha0
    ha1 (v := BitVec.setWidth 32 (BitVec.setWidth 64 cnt)) (BitVec.eq_of_toNat_eq ?_) ?_
  · have : cnt.toNat ≤ 2 := (by rcases hc12 with h | h <;> omega)
    clear hQ hm0; bv_omega
  · assumption }
    · ftactic => exact rfl }
                · ftactic => exact rfl

end LeanQbe.T.Examples.Kissat.Proofs.Watch
