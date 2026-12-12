/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Watch.kissat_vector_sift
public import LeanQbe.T.Examples.Kissat.Spec.Watch.kissat_vector_radix_sort
public import LeanQbe.T.Examples.Kissat.Spec.Watch.kissat_defrag_vectors_impl
public import LeanQbe.T.Examples.Kissat.Src.Watch
public import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Examples.Kissat.Proofs.Watch.Basic
import LeanQbe.T.Examples.Kissat.Proofs.Watch.PushDefragHelpers
import LeanQbe.T.Examples.Kissat.Proofs.Lib.ProofPrelude
import LeanQbe.T.Logic.ControlComb

/-!
# FrameCalc WP Soundness Proof for `kissat_defrag_vectors_impl`
(`Proofs.Watch.kissat_defrag_vectors_impl`)

Verifies `Src.Watch.kissat_defrag_vectors_impl_body` against
`Spec.Watch.defragVectorsImplSpec`.
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.canonAddr true
set_option framecalc.normIdx true
set_option framecalc.foldPk true

namespace LeanQbe.T.Examples.Kissat.Proofs.Watch

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.FC
open scoped LeanQbe.T.FC LeanQbe.T.FC.Wnf LeanQbe.T.Examples.Kissat.Proofs.Lib.ArrSetAuto
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Dense
open LeanQbe.T.Examples.Kissat.Spec.Watch
open LeanQbe.T.Examples.Kissat.Src.Watch

private abbrev DefragFullMem (hp : BitVec 64) (h : FullHdr)
    (wvec wstk wsort : List (BitVec 32)) (R : Mem 64 → Prop) : Mem 64 → Prop :=
  Eq (h.toBytes.At hp) ⋆ (array (t := i32) h.watch_vec wvec ⋆
    (array (t := i32) h.watch_stk wstk ⋆ (array (t := i32) h.wsort wsort ⋆ R)))

private abbrev DefragScanInv (hp : BitVec 64) (h : FullHdr) (vs : ArrVals)
    (R : Mem 64 → Prop) : Tup Val [i64, i64, i64, i64, .bool] → Mem 64 → Prop
  | (n, l, max_off, prev_off, sorted, ()), m1 =>
    l.toNat ≤ 2 * h.cur_vars.toNat ∧ n.toNat ≤ l.toNat ∧
    max_off.toNat ≤ h.wcap.toNat ∧ prev_off.toNat ≤ max_off.toNat ∧
    ∃ (wvec1 wsort1 : List (BitVec 32)),
      wvec1.length = 4 * h.max_vars.toNat ∧ wsort1.length = 2 * h.max_vars.toNat ∧
      (∀ j < 2 * h.cur_vars.toNat, wvec1[2 * j + 1]? = vs.watch_vec[2 * j + 1]?) ∧
      (∀ j < 2 * h.cur_vars.toNat,
        0 < watchSize vs.watch_vec j → wvec1[2 * j]? = vs.watch_vec[2 * j]?) ∧
      (∀ j < l.toNat, watchSize vs.watch_vec j = 0 → wvec1[2 * j]? = some 0#32) ∧
      WsCovers wsort1 n.toNat l.toNat (watchSize vs.watch_vec) ∧
      (∀ j < n.toNat, watchOff vs.watch_vec (wsVal wsort1 j) ≤ max_off.toNat) ∧
      (sorted = true → SortedRange (watchOff vs.watch_vec) wsort1 0 n.toNat ∧
        ∀ j < n.toNat, watchOff vs.watch_vec (wsVal wsort1 j) ≤ prev_off.toNat) ∧
      DefragFullMem hp h wvec1 vs.watch_stk wsort1 R m1

private def DefragHdrTail (hp : BitVec 64) (h : FullHdr) (R : Mem 64 → Prop) : Mem 64 → Prop :=
  Eq (h.toBytes.At hp) ⋆ R

private abbrev DefragNoHdrMem (hp : BitVec 64) (h : FullHdr)
    (wvec wstk wsort : List (BitVec 32)) (R : Mem 64 → Prop) : Mem 64 → Prop :=
  array (t := i32) h.watch_vec wvec ⋆
    (array (t := i32) h.watch_stk wstk ⋆
      (array (t := i32) h.wsort wsort ⋆ DefragHdrTail hp h R))

private theorem defragNoHdr_of_full {hp : BitVec 64} {h : FullHdr}
    {wvec wstk wsort : List (BitVec 32)} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : DefragFullMem hp h wvec wstk wsort R m) :
    DefragNoHdrMem hp h wvec wstk wsort R m := by
  dsimp only [DefragFullMem] at hm; unfold DefragNoHdrMem DefragHdrTail
  exact by framecalc using hm

private theorem defragFull_of_noHdr {hp : BitVec 64} {h : FullHdr}
    {wvec wstk wsort : List (BitVec 32)} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : DefragNoHdrMem hp h wvec wstk wsort R m) :
    DefragFullMem hp h wvec wstk wsort R m := by
  unfold DefragNoHdrMem DefragHdrTail at hm; dsimp only [DefragFullMem]
  exact by framecalc using hm

private abbrev DefragSortPost (hp : BitVec 64) (h : FullHdr) (vs : ArrVals)
    (R : Mem 64 → Prop) (wvec1 : List (BitVec 32)) (n : Nat)
    (_ : Tup Val []) (m2 : Mem 64) : Prop :=
  ∃ wstk2 wsort2 : List (BitVec 32),
    wstk2.length = h.wcap.toNat ∧ wsort2.length = 2 * h.max_vars.toNat ∧
    (∀ i < h.wlen.toNat, wstk2[i]? = vs.watch_stk[i]?) ∧
    WsCovers wsort2 n (2 * h.cur_vars.toNat) (watchSize vs.watch_vec) ∧
    SortedRange (watchOff vs.watch_vec) wsort2 0 n ∧
    DefragNoHdrMem hp h wvec1 wstk2 wsort2 R m2

private abbrev DefragHeapInv (hp : BitVec 64) (h : FullHdr) (vs : ArrVals)
    (R : Mem 64 → Prop) (wvec1 : List (BitVec 32)) (n : Nat) :
    Tup Val [i64] → Mem 64 → Prop
  | (st, ()), mB =>
    st.toNat ≤ n ∧ ∃ wsB : List (BitVec 32),
      wsB.length = 2 * h.max_vars.toNat ∧
      WsCovers wsB n (2 * h.cur_vars.toNat) (watchSize vs.watch_vec) ∧
      WsortMaxHeap wvec1 wsB st.toNat n ∧
      DefragNoHdrMem hp h wvec1 vs.watch_stk wsB R mB

private abbrev DefragExtractInv (hp : BitVec 64) (h : FullHdr) (vs : ArrVals)
    (R : Mem 64 → Prop) (wvec1 : List (BitVec 32)) (n : Nat) :
    Tup Val [i64] → Mem 64 → Prop
  | (e, ()), mE =>
    e.toNat < n ∧ ∃ wsE : List (BitVec 32),
      wsE.length = 2 * h.max_vars.toNat ∧
      WsCovers wsE n (2 * h.cur_vars.toNat) (watchSize vs.watch_vec) ∧
      WsortMaxHeap wvec1 wsE 0 (e.toNat + 1) ∧
      SplitLe (watchOff wvec1) wsE (e.toNat + 1) n ∧
      SortedRange (watchOff wvec1) wsE (e.toNat + 1) n ∧
      DefragNoHdrMem hp h wvec1 vs.watch_stk wsE R mE

private abbrev DefragCompactInv (hp : BitVec 64) (h : FullHdr) (vs : ArrVals)
    (R : Mem 64 → Prop) (n : Nat) (wsort2 : List (BitVec 32)) :
    Tup Val [i64, i64] → Mem 64 → Prop
  | (p, i, ()), mC =>
    1 ≤ p.toNat ∧ p.toNat ≤ h.wlen.toNat ∧ i.toNat ≤ n ∧
    (i.toNat < n → p.toNat ≤ watchOff vs.watch_vec (wsVal wsort2 i.toNat)) ∧
    ∃ wvecC wstkC : List (BitVec 32),
      wvecC.length = 4 * h.max_vars.toNat ∧ wstkC.length = h.wcap.toNat ∧
      DefragCopied h.cur_vars.toNat vs.watch_vec vs.watch_stk wvecC wstkC wsort2
        p.toNat i.toNat n ∧
      DefragNoHdrMem hp h wvecC wstkC wsort2 R mC

private abbrev DefragCopyPost (hp : BitVec 64) (h : FullHdr) (vs : ArrVals)
    (R : Mem 64 → Prop) (wsort2 : List (BitVec 32)) (i p n : Nat)
    (_ : Tup Val []) (mD : Mem 64) : Prop :=
  ∃ wvecD wstkD : List (BitVec 32),
    wvecD.length = 4 * h.max_vars.toNat ∧ wstkD.length = h.wcap.toNat ∧
    DefragCopied h.cur_vars.toNat vs.watch_vec vs.watch_stk wvecD wstkD wsort2
      (p + watchSize vs.watch_vec (wsVal wsort2 i)) (i + 1) n ∧
    DefragNoHdrMem hp h wvecD wstkD wsort2 R mD

private abbrev DefragKInv (hp : BitVec 64) (h : FullHdr) (vs : ArrVals)
    (R : Mem 64 → Prop) (wvecC wstkC wsort2 : List (BitVec 32)) (i p : Nat) :
    Tup Val [i64] → Mem 64 → Prop
  | (k, ()), mK => k.toNat ≤ watchSize vs.watch_vec (wsVal wsort2 i) ∧
    ∃ wstkK : List (BitVec 32), wstkK.length = h.wcap.toNat ∧
      (∀ idx < p, wstkK[idx]? = wstkC[idx]?) ∧
      (∀ idx, watchOff vs.watch_vec (wsVal wsort2 i) + k.toNat ≤ idx →
        wstkK[idx]? = wstkC[idx]?) ∧
      (∀ r < k.toNat, wstkK[p + r]? =
        vs.watch_stk[watchOff vs.watch_vec (wsVal wsort2 i) + r]?) ∧
      (∀ r, k.toNat ≤ r → r < watchSize vs.watch_vec (wsVal wsort2 i) →
        wstkK[watchOff vs.watch_vec (wsVal wsort2 i) + r]? =
          vs.watch_stk[watchOff vs.watch_vec (wsVal wsort2 i) + r]?) ∧
      DefragNoHdrMem hp h wvecC wstkK wsort2 R mK

private theorem defrag_scan_zero_inv {hp : BitVec 64} {h : FullHdr} {vs : ArrVals}
    {R : Mem 64 → Prop} {n l max_off prev_off : BitVec 64} {sorted : Bool}
    {wvec1 wsort1 : List (BitVec 32)} {m : Mem 64}
    (hcv_le : h.cur_vars.toNat ≤ h.max_vars.toNat)
    (hl_lt : l.toNat < 2 * h.cur_vars.toNat) (hn_le : n.toNat ≤ l.toNat)
    (hmax_le : max_off.toNat ≤ h.wcap.toNat) (hprev_le : prev_off.toNat ≤ max_off.toNat)
    (hwv1 : wvec1.length = 4 * h.max_vars.toNat) (hws1 : wsort1.length = 2 * h.max_vars.toNat)
    (hsz1 : ∀ j < 2 * h.cur_vars.toNat, wvec1[2 * j + 1]? = vs.watch_vec[2 * j + 1]?)
    (hoff1 : ∀ j < 2 * h.cur_vars.toNat,
      0 < watchSize vs.watch_vec j → wvec1[2 * j]? = vs.watch_vec[2 * j]?)
    (hzero1 : ∀ j < l.toNat, watchSize vs.watch_vec j = 0 → wvec1[2 * j]? = some 0#32)
    (hcov1 : WsCovers wsort1 n.toNat l.toNat (watchSize vs.watch_vec))
    (hmax_elt : ∀ j < n.toNat, watchOff vs.watch_vec (wsVal wsort1 j) ≤ max_off.toNat)
    (hsrt1 : sorted = true → SortedRange (watchOff vs.watch_vec) wsort1 0 n.toNat ∧
      ∀ j < n.toNat, watchOff vs.watch_vec (wsVal wsort1 j) ≤ prev_off.toNat)
    (hsz0 : watchSize vs.watch_vec l.toNat = 0)
    (hl2 : (l <<< 1#64).toNat = 2 * l.toNat) (hlp1 : (l + 1#64).toNat = l.toNat + 1)
    (hm : DefragFullMem hp h (wvec1.set (l <<< 1#64).toNat 0#32) vs.watch_stk wsort1 R m) :
    DefragScanInv hp h vs R (n, l + 1#64, max_off, prev_off, sorted, ()) m := by
  have h2l_lt : 2 * l.toNat < wvec1.length := by omega
  have hset := wvec_set_even_eq (wvec := wvec1) (l := l.toNat) (v := 0#32) h2l_lt
  refine ⟨by omega, by omega, hmax_le, hprev_le, wvec1.set (l <<< 1#64).toNat 0#32, wsort1,
    by rw [List.length_set, hwv1], hws1,
    fun j hj => by rw [hl2]; exact (hset j).1.trans (hsz1 j hj),
    fun j hj hp => by
      rw [hl2]
      exact ((hset j).2.1 fun heq => by subst heq; omega).trans (hoff1 j hj hp),
    fun j hj hzj => by
      rw [hl2]; by_cases hjl : j = l.toNat
      · subst hjl; exact (hset l.toNat).2.2
      · exact ((hset j).2.1 hjl).trans (hzero1 j (by omega) hzj),
    by rw [hlp1]; exact ⟨fun i hi => ⟨by have := (hcov1.1 i hi).1; omega, (hcov1.1 i hi).2⟩,
      hcov1.2.1, fun j hj hzj => hcov1.2.2 j
        (if hjl : j = l.toNat then by subst hjl; omega else by omega) hzj⟩,
    hmax_elt, hsrt1, hm⟩

private theorem defrag_scan_pos_inv {hp : BitVec 64} {h : FullHdr} {vs : ArrVals}
    {R : Mem 64 → Prop} {n l max_off prev_off new_max off64 : BitVec 64}
    {sorted new_sorted : Bool} {wvec1 wsort1 : List (BitVec 32)} {m : Mem 64}
    (hl_lt : l.toNat < 2 * h.cur_vars.toNat) (hn_le : n.toNat ≤ l.toNat)
    (_hmax_le : max_off.toNat ≤ h.wcap.toNat)
    (hwv1 : wvec1.length = 4 * h.max_vars.toNat) (hws1 : wsort1.length = 2 * h.max_vars.toNat)
    (hn_ws_len : n.toNat < wsort1.length)
    (hsz1 : ∀ j < 2 * h.cur_vars.toNat, wvec1[2 * j + 1]? = vs.watch_vec[2 * j + 1]?)
    (hoff1 : ∀ j < 2 * h.cur_vars.toNat,
      0 < watchSize vs.watch_vec j → wvec1[2 * j]? = vs.watch_vec[2 * j]?)
    (hzero1 : ∀ j < l.toNat, watchSize vs.watch_vec j = 0 → wvec1[2 * j]? = some 0#32)
    (hcov1 : WsCovers wsort1 n.toNat l.toNat (watchSize vs.watch_vec))
    (hmax_elt : ∀ j < n.toNat, watchOff vs.watch_vec (wsVal wsort1 j) ≤ max_off.toNat)
    (hsrt1 : sorted = true → SortedRange (watchOff vs.watch_vec) wsort1 0 n.toNat ∧
      ∀ j < n.toNat, watchOff vs.watch_vec (wsVal wsort1 j) ≤ prev_off.toNat)
    (hszp : 0 < watchSize vs.watch_vec l.toNat)
    (hoff64_nat : off64.toNat = watchOff vs.watch_vec l.toNat)
    (hlp1 : (l + 1#64).toNat = l.toNat + 1) (hnp1 : (n + 1#64).toNat = n.toNat + 1)
    (htr : (l.setWidth 32).toNat = l.toNat)
    (hnew_max : max_off.toNat ≤ new_max.toNat ∧ off64.toNat ≤ new_max.toNat ∧
      new_max.toNat ≤ h.wcap.toNat)
    (hnew_srt : new_sorted = true → sorted = true ∧ prev_off.toNat ≤ off64.toNat)
    (hm : DefragFullMem hp h wvec1 vs.watch_stk (wsort1.set n.toNat (l.setWidth 32)) R m) :
    DefragScanInv hp h vs R (n + 1#64, l + 1#64, new_max, off64, new_sorted, ()) m := by
  have hws_at : ∀ k, wsVal (wsort1.set n.toNat (l.setWidth 32)) k =
      if k = n.toNat then l.toNat else wsVal wsort1 k := fun k => by
    unfold wsVal; by_cases hk : k = n.toNat
    · subst hk; rw [List.getElem?_set_self hn_ws_len, Option.getD_some, htr]; simp
    · rw [List.getElem?_set_ne (Ne.symm hk)]; simp [hk]
  refine ⟨by omega, by omega, hnew_max.2.2, hnew_max.2.1, wvec1,
    wsort1.set n.toNat (l.setWidth 32), hwv1, by rw [List.length_set, hws1], hsz1, hoff1,
    fun j hj hzj => hzero1 j (if hjl : j = l.toNat then by subst hjl; omega else by omega) hzj,
    by rw [hlp1, hnp1]; exact defrag_scan_step_cov htr hcov1 hn_ws_len hszp,
    fun j hj => ?_, fun hns => ?_, hm⟩
  · rw [hws_at]
    by_cases hjn : j = n.toNat
    · subst hjn; simp only [↓reduceIte]; omega
    · simp only [hjn, ↓reduceIte]; have := hmax_elt j (by omega); omega
  · obtain ⟨hs_old, hge_prev⟩ := hnew_srt hns
    rw [hnp1, hoff64_nat]
    exact defrag_scan_step_sorted htr hn_ws_len hsrt1 (by rw [← hoff64_nat]; exact hge_prev)
      hs_old

private theorem defrag_radix1_call {hp : BitVec 64} {h : FullHdr} {vs : ArrVals}
    {R : Mem 64 → Prop} {wvec1 wsort1 : List (BitVec 32)} {n max_off : BitVec 64}
    {m1 : Mem 64} {Q' : Post []} {X : XPost}
    (hb : WatchHdrBounds h) (hl : ArrLensOk h watchPushArrs vs)
    (hwv1 : wvec1.length = 4 * h.max_vars.toNat) (hws1 : wsort1.length = 2 * h.max_vars.toNat)
    (hoff1 : ∀ j < 2 * h.cur_vars.toNat,
      0 < watchSize vs.watch_vec j → wvec1[2 * j]? = vs.watch_vec[2 * j]?)
    (hcov1 : WsCovers wsort1 n.toNat (2 * h.cur_vars.toNat) (watchSize vs.watch_vec))
    (hmax_le : max_off.toNat ≤ h.wcap.toNat)
    (hkeys_m : ∀ j < n.toNat, watchOff vs.watch_vec (wsVal wsort1 j) ≤ max_off.toNat)
    (h2n_le : 2 * n.toNat + 256 ≤ 2 * h.max_vars.toNat) (hn_lt : n.toNat ≤ 2 * h.max_vars.toNat)
    (hm1 : DefragNoHdrMem hp h wvec1 vs.watch_stk wsort1 R m1)
    (hk : ∀ m', DefragSortPost hp h vs R wvec1 n.toNat () m' → Q' () m') :
    vectorRadixSortSpec (h.watch_vec, h.wsort, h.wsort + n * 4#64,
      h.wsort + (n <<< 1#64) * 4#64, n, max_off, ()) m1 Q' X := by
  have hmv_lt32 := wt_watchHdrBounds_max_vars_lt32 hb
  have hwc_lt32 := wt_watchHdrBounds_wcap_lt32 hb
  have hst_len := wt_arrLensOk_watch_stk hl
  have hlen_w : (wsort1.take n.toNat).length = n.toNat := by rw [List.length_take, hws1]; omega
  have hp1 : h.wsort + n * 4#64 = h.wsort + BitVec.ofNat 64 (4 * n.toNat) :=
    ptr_add_mul4_bv (by omega)
  have hp2 : h.wsort + (n <<< 1#64) * 4#64 = h.wsort + BitVec.ofNat 64 (4 * (2 * n.toNat)) :=
    ptr_add_shl1_mul4_bv (by omega)
  refine ⟨wvec1, wsort1.take n.toNat, (wsort1.drop n.toNat).take n.toNat,
    (wsort1.drop (2 * n.toNat)).take 256,
    (array (t := i32) h.watch_stk vs.watch_stk ⋆
      (array (t := i32) (h.wsort + BitVec.ofNat 64 (4 * (2 * n.toNat + 256)))
        (wsort1.drop (2 * n.toNat + 256)) ⋆ DefragHdrTail hp h R)),
    Nat.le_of_eq hlen_w.symm, by rw [List.length_take, List.length_drop, hws1]; omega,
    by rw [List.length_take, List.length_drop, hws1]; omega, by omega, by omega,
    defrag_radix_keys hwv1 hb.cur_vars_le hoff1 hcov1 hkeys_m, ?_, ?_⟩
  · dsimp only [DefragNoHdrMem] at hm1
    rw [defrag_wsort_split4 (ws := wsort1) (by rw [hws1]; exact h2n_le)] at hm1
    rw [hp1, hp2]
    framecalc
  · intro ws' tmp' cnt' m' hws' htmp' hcnt' hperm' hsrt' _ hm'
    rw [hp1, hp2] at hm'
    have hperm1 := hperm'
    rw [List.take_of_length_le (Nat.le_of_eq (hws'.trans hlen_w)),
      List.take_of_length_le (Nat.le_of_eq hlen_w)] at hperm1
    have huns := defrag_wsort_unsplit4 (p := h.wsort) hws1 h2n_le (hws'.trans hlen_w)
      (htmp'.trans (by rw [List.length_take, List.length_drop, hws1]; omega))
      (hcnt'.trans (by rw [List.length_take, List.length_drop, hws1]; omega))
    have hpost := defrag_sort_post_perm hoff1 hcov1 (by omega) (by rw [huns.1]; omega)
      huns.2.1 (by omega) hperm1.symm hsrt'
    refine hk m' ⟨vs.watch_stk, ws' ++ tmp' ++ cnt' ++ wsort1.drop (2 * n.toNat + 256),
      hst_len, huns.1, fun _ _ => rfl, hpost.1, hpost.2, ?_⟩
    dsimp only [DefragNoHdrMem]
    rw [huns.2.2]
    framecalc

private theorem defrag_radix2_call {hp : BitVec 64} {h : FullHdr} {vs : ArrVals}
    {R : Mem 64 → Prop} {wvec1 wsort1 : List (BitVec 32)} {n max_off : BitVec 64}
    {m1 : Mem 64} {Q' : Post []} {X : XPost}
    (hb : WatchHdrBounds h) (hl : ArrLensOk h watchPushArrs vs)
    (hwv1 : wvec1.length = 4 * h.max_vars.toNat) (hws1 : wsort1.length = 2 * h.max_vars.toNat)
    (hoff1 : ∀ j < 2 * h.cur_vars.toNat,
      0 < watchSize vs.watch_vec j → wvec1[2 * j]? = vs.watch_vec[2 * j]?)
    (hcov1 : WsCovers wsort1 n.toNat (2 * h.cur_vars.toNat) (watchSize vs.watch_vec))
    (hmax_le : max_off.toNat ≤ h.wcap.toNat)
    (hkeys_m : ∀ j < n.toNat, watchOff vs.watch_vec (wsVal wsort1 j) ≤ max_off.toNat)
    (hn_lt : n.toNat ≤ 2 * h.max_vars.toNat)
    (hcap_le : h.wlen.toNat + n.toNat + 256 ≤ h.wcap.toNat)
    (hm1 : DefragNoHdrMem hp h wvec1 vs.watch_stk wsort1 R m1)
    (hk : ∀ m', DefragSortPost hp h vs R wvec1 n.toNat () m' → Q' () m') :
    vectorRadixSortSpec (h.watch_vec, h.wsort, h.watch_stk + h.wlen * 4#64,
      h.watch_stk + h.wlen * 4#64 + n * 4#64, n, max_off, ()) m1 Q' X := by
  have hmv_lt32 := wt_watchHdrBounds_max_vars_lt32 hb
  have hwc_lt32 := wt_watchHdrBounds_wcap_lt32 hb
  have hst_len := wt_arrLensOk_watch_stk hl
  have hwle := hb.wlen_le
  have hlen_w : (wsort1.take n.toNat).length = n.toNat := by rw [List.length_take, hws1]; omega
  have hq1 : h.watch_stk + h.wlen * 4#64 = h.watch_stk + BitVec.ofNat 64 (4 * h.wlen.toNat) :=
    ptr_add_mul4_bv (by omega)
  have hq2 : h.watch_stk + h.wlen * 4#64 + n * 4#64 =
      h.watch_stk + BitVec.ofNat 64 (4 * (h.wlen.toNat + n.toNat)) := by
    rw [hq1]; apply BitVec.eq_of_toNat_eq; bv_omega
  refine ⟨wvec1, wsort1.take n.toNat, (vs.watch_stk.drop h.wlen.toNat).take n.toNat,
    (vs.watch_stk.drop (h.wlen.toNat + n.toNat)).take 256,
    (array (t := i32) (h.wsort + BitVec.ofNat 64 (4 * n.toNat)) (wsort1.drop n.toNat) ⋆
      (array (t := i32) h.watch_stk (vs.watch_stk.take h.wlen.toNat) ⋆
      (array (t := i32) (h.watch_stk + BitVec.ofNat 64 (4 * (h.wlen.toNat + n.toNat + 256)))
        (vs.watch_stk.drop (h.wlen.toNat + n.toNat + 256)) ⋆ DefragHdrTail hp h R))),
    Nat.le_of_eq hlen_w.symm, by rw [List.length_take, List.length_drop, hst_len]; omega,
    by rw [List.length_take, List.length_drop, hst_len]; omega, by omega, by omega,
    defrag_radix_keys hwv1 hb.cur_vars_le hoff1 hcov1 hkeys_m, ?_, ?_⟩
  · dsimp only [DefragNoHdrMem] at hm1
    rw [defrag_wstk_split4 (p := h.watch_stk) (wstk := vs.watch_stk)
        (by rw [hst_len]; exact hcap_le),
      array_i32_split_at (a := h.wsort) (xs := wsort1) n.toNat, hlen_w] at hm1
    rw [hq2, hq1]
    framecalc
  · intro ws' tmp' cnt' m' hws' htmp' hcnt' hperm' hsrt' _ hm'
    rw [hq2, hq1] at hm'
    have hperm2 := hperm'
    rw [List.take_of_length_le (Nat.le_of_eq (hws'.trans hlen_w)),
      List.take_of_length_le (Nat.le_of_eq hlen_w)] at hperm2
    have huns_st := defrag_wstk_unsplit4 (p := h.watch_stk) hst_len hcap_le
      (htmp'.trans (by rw [List.length_take, List.length_drop, hst_len]; omega))
      (hcnt'.trans (by rw [List.length_take, List.length_drop, hst_len]; omega))
    let wsortNew := ws' ++ wsort1.drop n.toNat
    have hws'_eq : ws'.length = n.toNat := hws'.trans hlen_w
    have hwso_len : wsortNew.length = 2 * h.max_vars.toNat := by
      simp only [wsortNew, List.length_append, List.length_drop, hws'_eq, hws1]; omega
    have htk_ws : wsortNew.take n.toNat = ws' := by
      dsimp only [wsortNew]
      rw [List.take_append_of_le_length (by omega), List.take_of_length_le (by omega)]
    have hpost := defrag_sort_post_perm hoff1 hcov1 (by omega) (by rw [hwso_len]; omega)
      htk_ws hws'_eq hperm2.symm hsrt'
    refine hk m' ⟨_, wsortNew, huns_st.1, hwso_len, huns_st.2.1, hpost.1, hpost.2, ?_⟩
    dsimp only [DefragNoHdrMem]
    have harr_ws : array (t := i32) h.wsort wsortNew =
        (array (t := i32) h.wsort ws' ⋆
          array (t := i32) (h.wsort + BitVec.ofNat 64 (4 * n.toNat)) (wsort1.drop n.toNat)) := by
      dsimp only [wsortNew]
      have hb4 : i32.bytes = 4 := rfl
      rw [array_append, hb4, hws'_eq]
    rw [harr_ws, huns_st.2.2]
    framecalc

private theorem defrag_extract_step_inv {hp : BitVec 64} {h : FullHdr} {vs : ArrVals}
    {R : Mem 64 → Prop} {wvec1 wsE wsSwap ws' : List (BitVec 32)} {n : Nat} {e : BitVec 64}
    {m' : Mem 64} (he_pos : 0 < e.toNat) (he_lt : e.toNat < n) (hn_le : n ≤ 2 * h.max_vars.toNat)
    (hwsE : wsE.length = 2 * h.max_vars.toNat) (hsw_eq : wsSwap = swapIdx wsE 0 e.toNat)
    (hws' : ws'.length = wsSwap.length) (hperm' : ws'.Perm wsSwap)
    (hsuf' : ∀ i, i < 0 ∨ e.toNat ≤ i → ws'[i]? = wsSwap[i]?)
    (hsw_cov : WsCovers wsSwap n (2 * h.cur_vars.toNat) (watchSize vs.watch_vec))
    (hsp : SplitLe (watchOff wvec1) wsSwap e.toNat n)
    (hsrt : SortedRange (watchOff wvec1) wsSwap e.toNat n)
    (hmax' : WsortMaxHeap wvec1 ws' 0 e.toNat)
    (hm' : DefragNoHdrMem hp h wvec1 vs.watch_stk ws' R m') :
    DefragExtractInv hp h vs R wvec1 n (e - 1#64, ()) m' := by
  have hem1 : (e - 1#64).toNat = e.toNat - 1 := by bv_omega
  have hlen_sw : wsSwap.length = 2 * h.max_vars.toNat := by rw [hsw_eq, swapIdx_length, hwsE]
  have hpt : (ws'.take e.toNat).Perm (wsSwap.take e.toNat) :=
    list_perm_take_of_drop_eq hperm' (List.ext_getElem? fun i => by
      rw [List.getElem?_drop, List.getElem?_drop]
      exact hsuf' (e.toNat + i) (Or.inr (Nat.le_add_right _ _)))
  have hpt_n : (ws'.take n).Perm (wsSwap.take n) :=
    list_perm_take_of_drop_eq hperm' (List.ext_getElem? fun i => by
      rw [List.getElem?_drop, List.getElem?_drop]
      exact hsuf' (n + i) (Or.inr (by omega)))
  have hcov' := wsCovers_of_perm_suffix hsw_cov hpt_n (by omega) (by rw [hws', hlen_sw]; omega)
  have hex_post := wsort_extract_perm_post (fun i hi => hsuf' i (Or.inr hi)) hsp hsrt hpt
    (by rw [hws', hlen_sw]; omega) (by omega)
  exact ⟨by omega, ws', by rw [hws', hlen_sw], hcov',
    by rw [hem1, show e.toNat - 1 + 1 = e.toNat by omega]; exact hmax',
    by rw [hem1, show e.toNat - 1 + 1 = e.toNat by omega]; exact hex_post.1,
    by rw [hem1, show e.toNat - 1 + 1 = e.toNat by omega]; exact hex_post.2, hm'⟩

private theorem defrag_early_exit {hp : BitVec 64} {h : FullHdr} {vs : ArrVals}
    {R : Mem 64 → Prop} {Q : Post []} {m' : Mem 64}
    (hb : WatchHdrBounds h) (hl : ArrLensOk h watchPushArrs vs)
    (hlay : WatchStackLayout h.cur_vars.toNat h.wlen.toNat vs.watch_vec vs.watch_stk)
    (hQ : ∀ (wvec' wstk' wsort' : List (BitVec 32)) (wlen' : BitVec 64) (m' : Mem 64),
      have h' := defragHdr h wlen';
      have vs' := ((vs.set ArrayFieldTag.watch_vec wvec').set
        ArrayFieldTag.watch_stk wstk').set ArrayFieldTag.wsort wsort';
      WatchHdrBounds h' → ArrLensOk h' watchPushArrs vs' →
        WatchStackLayout h'.cur_vars.toNat h'.wlen.toNat wvec' wstk' →
        (1 ≤ h.wlen.toNat → 1 ≤ wlen'.toNat) →
        (∀ l < 2 * h.cur_vars.toNat, watchSize wvec' l = watchSize vs.watch_vec l ∧
          ∀ k < watchSize vs.watch_vec l,
            wstk'[watchOff wvec' l + k]? = vs.watch_stk[watchOff vs.watch_vec l + k]?) →
        (Eq (h'.toBytes.At hp) ⋆ ArrSet h' watchPushArrs vs' ⋆ R) m' → Q PUnit.unit m')
    (hm' : (Eq ((h.set_wusable 0#64).toBytes.At hp) ⋆
      (array (t := i32) h.watch_vec vs.watch_vec ⋆
        (array (t := i32) h.watch_stk vs.watch_stk ⋆
          (array (t := i32) h.wsort vs.wsort ⋆ R)))) m') :
    Q PUnit.unit m' := by
  have hdefrag_self : defragHdr h h.wlen = h.set_wusable 0#64 := by rcases h with ⟨⟨⟩⟩; rfl
  have hm'' : (Eq ((defragHdr h h.wlen).At hp) ⋆ ArrSet (defragHdr h h.wlen) watchPushArrs
      (wpSet vs vs.watch_vec vs.watch_stk vs.wsort) ⋆ R) m' := by
    rw [wpArrSet_eq h (defragHdr h h.wlen) (wt_defragHdr_cfgEq h h.wlen) vs, hdefrag_self]
    dsimp only [FullHdr.At]; simp only [sep_assoc]; exact hm'
  exact hQ vs.watch_vec vs.watch_stk vs.wsort h.wlen m'
    (wt_watchHdrBounds_upd (wt_defragHdr_cfgEq h h.wlen) rfl hb hb.wlen_le)
    (wpArrLensOk vs (wt_arrLensOk_watch_vec hl) (wt_arrLensOk_watch_stk hl)
      (wt_arrLensOk_wsort hl))
    hlay (fun hw1 => hw1) (fun _ _ => ⟨rfl, fun _ _ => rfl⟩) hm''

private theorem defrag_n0_post {hp : BitVec 64} {h : FullHdr} {vs : ArrVals}
    {R : Mem 64 → Prop} {Q : Post []} {wvec1 wsort1 : List (BitVec 32)} {m' : Mem 64}
    (hb : WatchHdrBounds h) (hl : ArrLensOk h watchPushArrs vs)
    (hQ : ∀ (wvec' wstk' wsort' : List (BitVec 32)) (wlen' : BitVec 64) (m' : Mem 64),
      have h' := defragHdr h wlen';
      have vs' := ((vs.set ArrayFieldTag.watch_vec wvec').set
        ArrayFieldTag.watch_stk wstk').set ArrayFieldTag.wsort wsort';
      WatchHdrBounds h' → ArrLensOk h' watchPushArrs vs' →
        WatchStackLayout h'.cur_vars.toNat h'.wlen.toNat wvec' wstk' →
        (1 ≤ h.wlen.toNat → 1 ≤ wlen'.toNat) →
        (∀ l < 2 * h.cur_vars.toNat, watchSize wvec' l = watchSize vs.watch_vec l ∧
          ∀ k < watchSize vs.watch_vec l,
            wstk'[watchOff wvec' l + k]? = vs.watch_stk[watchOff vs.watch_vec l + k]?) →
        (Eq (h'.toBytes.At hp) ⋆ ArrSet h' watchPushArrs vs' ⋆ R) m' → Q PUnit.unit m')
    (hwlen_gt1 : 1 < h.wlen.toNat)
    (hwv1 : wvec1.length = 4 * h.max_vars.toNat) (hws1 : wsort1.length = 2 * h.max_vars.toNat)
    (hsz1 : ∀ j < 2 * h.cur_vars.toNat, wvec1[2 * j + 1]? = vs.watch_vec[2 * j + 1]?)
    (hzero1 : ∀ j < 2 * h.cur_vars.toNat,
      watchSize vs.watch_vec j = 0 → wvec1[2 * j]? = some 0#32)
    (hcov1 : WsCovers wsort1 0 (2 * h.cur_vars.toNat) (watchSize vs.watch_vec))
    (hm' : (Eq (((h.set_wlen 1#64).set_wusable 0#64).toBytes.At hp) ⋆
      (array (t := i32) h.watch_vec wvec1 ⋆
        (array (t := i32) h.watch_stk (vs.watch_stk.set 0 0#32) ⋆
          (array (t := i32) h.wsort wsort1 ⋆ R)))) m') :
    Q PUnit.unit m' := by
  have hst_len0 := wt_arrLensOk_watch_stk hl
  have hwl_le := hb.wlen_le
  have hwc1 : 1 ≤ h.wcap.toNat := by omega
  have hwc_def : (defragHdr h 1#64).wcap = h.wcap := by rcases h with ⟨⟨⟩⟩; rfl
  have hsz0 : ∀ j < 2 * h.cur_vars.toNat, watchSize vs.watch_vec j = 0 := fun j hj => by
    refine Classical.byContradiction fun hne => ?_
    obtain ⟨i, hi, _⟩ := hcov1.2.2 j hj (Nat.pos_of_ne_zero hne); omega
  have hzero_wv : ∀ j < 2 * h.cur_vars.toNat,
      watchOff wvec1 j = 0 ∧ watchSize wvec1 j = 0 := fun j hj =>
    ⟨by unfold watchOff; rw [hzero1 j hj (hsz0 j hj)]; rfl,
     by unfold watchSize; rw [hsz1 j hj]; exact hsz0 j hj⟩
  have hpres : ∀ j < 2 * h.cur_vars.toNat,
      watchSize wvec1 j = watchSize vs.watch_vec j ∧
      ∀ k < watchSize vs.watch_vec j,
        (vs.watch_stk.set 0 0#32)[watchOff wvec1 j + k]? =
          vs.watch_stk[watchOff vs.watch_vec j + k]? := fun j hj =>
    ⟨(hzero_wv j hj).2.trans (hsz0 j hj).symm,
     fun _ hk => absurd hk (by rw [hsz0 j hj]; omega)⟩
  have hm'' : (Eq ((defragHdr h 1#64).toBytes.At hp) ⋆ ArrSet (defragHdr h 1#64)
      watchPushArrs (wpSet vs wvec1 (vs.watch_stk.set 0 0#32) wsort1) ⋆ R) m' := by
    rw [wpArrSet_eq h (defragHdr h 1#64) (wt_defragHdr_cfgEq h 1#64) vs]
    rw [show defragHdr h 1#64 = (h.set_wlen 1#64).set_wusable 0#64 from rfl]
    simp only [sep_assoc]; exact hm'
  exact hQ wvec1 (vs.watch_stk.set 0 0#32) wsort1 1#64 m'
    (wt_watchHdrBounds_upd (wt_defragHdr_cfgEq h 1#64) rfl hb (by rw [hwc_def]; exact hwc1))
    (wpArrLensOk vs hwv1 (by rw [hwc_def, List.length_set, hst_len0]) hws1)
    (watchStackLayout_reset_empty hzero_wv) (fun _ => Nat.le_refl 1) hpres hm''

private theorem defrag_k_lt_of_bv {sz32 : BitVec 32} {k : BitVec 64} {sz : Nat}
    (hsz : sz32.toNat = sz) (hlt : k.toNat < sz32.toNat % 2 ^ 64) : k.toNat < sz := by
  rw [Nat.mod_eq_of_lt (by have := sz32.isLt; omega), hsz] at hlt; exact hlt

private theorem defrag_k_eq_of_bv {sz32 : BitVec 32} {k : BitVec 64} {sz : Nat}
    (hsz : sz32.toNat = sz) (hk_le : k.toNat ≤ sz)
    (hnlt : ¬ k.toNat < sz32.toNat % 2 ^ 64) : k.toNat = sz := by
  rw [Nat.mod_eq_of_lt (by have := sz32.isLt; omega), hsz] at hnlt; omega

private theorem defrag_compact_next_inv {hp : BitVec 64} {h : FullHdr} {vs : ArrVals}
    {R : Mem 64 → Prop} {wsort2 wvecC wvecD wstkD : List (BitVec 32)}
    {p i : BitVec 64} {n : Nat} {mD : Mem 64}
    (hb : WatchHdrBounds h)
    (hlay : WatchStackLayout h.cur_vars.toNat h.wlen.toNat vs.watch_vec vs.watch_stk)
    (hcov2 : WsCovers wsort2 n (2 * h.cur_vars.toNat) (watchSize vs.watch_vec))
    (hsrt2 : SortedRange (watchOff vs.watch_vec) wsort2 0 n)
    (hi_lt : i.toNat < n) (hn_le : n ≤ 2 * h.cur_vars.toNat)
    (hp1 : 1 ≤ p.toNat) (hp_off : p.toNat ≤ watchOff vs.watch_vec (wsVal wsort2 i.toNat))
    (hwl_lt64 : h.wlen.toNat < 2 ^ 64) {h_i : i.toNat < wsort2.length}
    (hwi_eq : (wsort2[i.toNat]'h_i).toNat = wsVal wsort2 i.toNat)
    {hbd : 2 * (wsort2[i.toNat]'h_i).toNat + 1 < wvecC.length}
    (hsz_i : (wvecC[2 * wsVal wsort2 i.toNat + 1]'(by rw [← hwi_eq]; exact hbd)).toNat =
      watchSize vs.watch_vec (wsVal wsort2 i.toNat))
    (hwvD : wvecD.length = 4 * h.max_vars.toNat) (hwsD : wstkD.length = h.wcap.toNat)
    (hcopD : DefragCopied h.cur_vars.toNat vs.watch_vec vs.watch_stk wvecD wstkD wsort2
      (p.toNat + watchSize vs.watch_vec (wsVal wsort2 i.toNat)) (i.toNat + 1) n)
    (hmD : DefragNoHdrMem hp h wvecD wstkD wsort2 R mD) :
    DefragCompactInv hp h vs R n wsort2
      (p + (wvecC[2 * (wsort2[i.toNat]'h_i).toNat + 1]'hbd).setWidth 64, i + 1#64, ()) mD := by
  have hcov_i := hcov2.1 i.toNat hi_lt
  have hlay_b := hlay.bounds _ hcov_i.1
  have hps_le : p.toNat + watchSize vs.watch_vec (wsVal wsort2 i.toNat) ≤ h.wlen.toNat := by
    omega
  have hmv_lt32 := wt_watchHdrBounds_max_vars_lt32 hb
  have hcv_le := hb.cur_vars_le
  have hip1 : (i + 1#64).toNat = i.toNat + 1 := by bv_omega
  have hpnxt :
      (p + (wvecC[2 * (wsort2[i.toNat]'h_i).toNat + 1]'hbd).setWidth 64).toNat =
        p.toNat + watchSize vs.watch_vec (wsVal wsort2 i.toNat) := by
    rw [BitVec.toNat_add, wt_bv32_setWidth64]
    simp only [hwi_eq, hsz_i]; rw [Nat.mod_eq_of_lt (by omega)]
  refine ⟨by rw [hpnxt]; omega, by rw [hpnxt]; exact hps_le, by rw [hip1]; omega, fun hi1 => ?_,
    wvecD, wstkD, hwvD, hwsD, by rw [hpnxt, hip1]; exact hcopD, hmD⟩
  rw [hpnxt]; rw [hip1] at hi1
  exact Nat.le_trans (Nat.add_le_add_left (Nat.le_refl _) _)
    (Nat.le_trans (Nat.add_le_add_right hp_off _)
      (defrag_sorted_gap hlay hcov2 hsrt2 (by omega) (hip1 ▸ hi1)))

private theorem defrag_k_step_inv {hp : BitVec 64} {h : FullHdr} {vs : ArrVals}
    {R : Mem 64 → Prop} {wvecC wstkC wstkK wsort2 : List (BitVec 32)}
    {i p k : BitVec 64} {m' : Mem 64}
    (hb : WatchHdrBounds h) (hlay : WatchStackLayout h.cur_vars.toNat h.wlen.toNat vs.watch_vec
      vs.watch_stk)
    (hcov_i : wsVal wsort2 i.toNat < 2 * h.cur_vars.toNat ∧
      0 < watchSize vs.watch_vec (wsVal wsort2 i.toNat))
    (hp1 : 1 ≤ p.toNat) (hp_le : p.toNat ≤ h.wlen.toNat)
    (hp_off : p.toNat ≤ watchOff vs.watch_vec (wsVal wsort2 i.toNat))
    (hne : watchOff vs.watch_vec (wsVal wsort2 i.toNat) ≠ p.toNat)
    {h_i : i.toNat < wsort2.length}
    (hwi_eq : (wsort2[i.toNat]'h_i).toNat = wsVal wsort2 i.toNat)
    {hbd0 : 2 * (wsort2[i.toNat]'h_i).toNat < wvecC.length}
    (hoff_i : (wvecC[2 * wsVal wsort2 i.toNat]'(by rw [← hwi_eq]; exact hbd0)).toNat =
      watchOff vs.watch_vec (wsVal wsort2 i.toNat))
    (hk_lt : k.toNat < watchSize vs.watch_vec (wsVal wsort2 i.toNat))
    (hwsK : wstkK.length = h.wcap.toNat)
    (hpreK : ∀ idx < p.toNat, wstkK[idx]? = wstkC[idx]?)
    (hpostK : ∀ idx, watchOff vs.watch_vec (wsVal wsort2 i.toNat) + k.toNat ≤ idx →
      wstkK[idx]? = wstkC[idx]?)
    (hcopK : ∀ r < k.toNat, wstkK[p.toNat + r]? =
      vs.watch_stk[watchOff vs.watch_vec (wsVal wsort2 i.toNat) + r]?)
    (hsrcK : ∀ r, k.toNat ≤ r → r < watchSize vs.watch_vec (wsVal wsort2 i.toNat) →
      wstkK[watchOff vs.watch_vec (wsVal wsort2 i.toNat) + r]? =
        vs.watch_stk[watchOff vs.watch_vec (wsVal wsort2 i.toNat) + r]?)
    {hbd_src : k.toNat + (wvecC[2 * (wsort2[i.toNat]'h_i).toNat]'hbd0).toNat < wstkK.length}
    (hm' : (array (t := i32) h.watch_vec wvecC ⋆
      (array (t := i32) h.watch_stk (wstkK.set (p.toNat + k.toNat)
        (wstkK[k.toNat + (wvecC[2 * (wsort2[i.toNat]'h_i).toNat]'hbd0).toNat]'hbd_src)) ⋆
        (array (t := i32) h.wsort wsort2 ⋆ DefragHdrTail hp h R))) m') :
    DefragKInv hp h vs R wvecC wstkC wsort2 i.toNat p.toNat (k + 1#64, ()) m' := by
  have hwc_lt32 := wt_watchHdrBounds_wcap_lt32 hb
  have hwl_le := hb.wlen_le
  have hlay_b := hlay.bounds _ hcov_i.1
  have hkp1 : (k + 1#64).toNat = k.toNat + 1 := by bv_omega
  have hpk_nat : (p + k).toNat = p.toNat + k.toNat := by bv_omega
  have hp_lt_off : p.toNat < watchOff vs.watch_vec (wsVal wsort2 i.toNat) := by omega
  have hstep := defrag_k_loop_step_inv hk_lt hp_lt_off hpk_nat hkp1 (by omega) (by omega) rfl
    hpreK hpostK hcopK hsrcK
  refine ⟨by omega, _, by rw [List.length_set, hwsK],
    hstep.1, hstep.2.1, hstep.2.2.1, hstep.2.2.2, ?_⟩
  dsimp only [DefragNoHdrMem]
  have h_koff : k.toNat + (wvecC[2 * (wsort2[i.toNat]'h_i).toNat]'hbd0).toNat =
      watchOff vs.watch_vec (wsVal wsort2 i.toNat) + k.toNat := by
    simp only [hwi_eq, hoff_i]; omega
  simp only [h_koff] at hm'; rw [hpk_nat]; exact hm'

private theorem defrag_k_exit_post {hp : BitVec 64} {h : FullHdr} {vs : ArrVals}
    {R : Mem 64 → Prop} {wvecC wstkC wstkK wsort2 : List (BitVec 32)}
    {i p : BitVec 64} {n : Nat} {m' : Mem 64}
    (hb : WatchHdrBounds h)
    (hlay : WatchStackLayout h.cur_vars.toNat h.wlen.toNat vs.watch_vec vs.watch_stk)
    (hcov2 : WsCovers wsort2 n (2 * h.cur_vars.toNat) (watchSize vs.watch_vec))
    (hsrt2 : SortedRange (watchOff vs.watch_vec) wsort2 0 n)
    (hi_lt : i.toNat < n) (_hn_le : n ≤ 2 * h.cur_vars.toNat)
    (hp1 : 1 ≤ p.toNat) (hp_le : p.toNat ≤ h.wlen.toNat)
    (hp_off : p.toNat ≤ watchOff vs.watch_vec (wsVal wsort2 i.toNat))
    (hne : watchOff vs.watch_vec (wsVal wsort2 i.toNat) ≠ p.toNat)
    (hwvC : wvecC.length = 4 * h.max_vars.toNat) (hwsK : wstkK.length = h.wcap.toNat)
    (hcopC : DefragCopied h.cur_vars.toNat vs.watch_vec vs.watch_stk wvecC wstkC wsort2
      p.toNat i.toNat n)
    (hpreK : ∀ idx < p.toNat, wstkK[idx]? = wstkC[idx]?)
    (hpostK : ∀ idx, watchOff vs.watch_vec (wsVal wsort2 i.toNat) +
        watchSize vs.watch_vec (wsVal wsort2 i.toNat) ≤ idx → wstkK[idx]? = wstkC[idx]?)
    (hcopK : ∀ r < watchSize vs.watch_vec (wsVal wsort2 i.toNat),
      wstkK[p.toNat + r]? = vs.watch_stk[watchOff vs.watch_vec (wsVal wsort2 i.toNat) + r]?)
    {h_i : i.toNat < wsort2.length}
    (hwi_eq : (wsort2[i.toNat]'h_i).toNat = wsVal wsort2 i.toNat)
    (hm' : (array (t := i32) h.watch_vec (wvecC.set (2 * (wsort2[i.toNat]'h_i).toNat)
          (p.setWidth 32)) ⋆
        (array (t := i32) h.watch_stk wstkK ⋆
          (array (t := i32) h.wsort wsort2 ⋆ DefragHdrTail hp h R))) m') :
    DefragCopyPost hp h vs R wsort2 i.toNat p.toNat n () m' := by
  have hwc_lt32 := wt_watchHdrBounds_wcap_lt32 hb
  have hwl_le := hb.wlen_le
  have hp32 : (p.setWidth 32).toNat = p.toNat := by bv_omega
  have hcopD := defrag_compact_copy_inv hi_lt hp1 hp32 hcov2 hlay hsrt2 (by omega) hcopC
    hpreK hpostK hcopK
  refine ⟨_, wstkK, by rw [List.length_set, hwvC], hwsK, hcopD, ?_⟩
  dsimp only [DefragNoHdrMem]; simp only [hwi_eq] at hm'; exact hm'

private theorem defrag_compact_fin_post {hp : BitVec 64} {h : FullHdr} {vs : ArrVals}
    {R : Mem 64 → Prop} {Q : Post []} {wvecC wstkC wsort2 : List (BitVec 32)}
    {p : BitVec 64} {n : Nat} {m_fin : Mem 64}
    (hb : WatchHdrBounds h) (hl : ArrLensOk h watchPushArrs vs)
    (hlay : WatchStackLayout h.cur_vars.toNat h.wlen.toNat vs.watch_vec vs.watch_stk)
    (hQ : ∀ (wvec' wstk' wsort' : List (BitVec 32)) (wlen' : BitVec 64) (m' : Mem 64),
      have h' := defragHdr h wlen';
      have vs' := ((vs.set ArrayFieldTag.watch_vec wvec').set
        ArrayFieldTag.watch_stk wstk').set ArrayFieldTag.wsort wsort';
      WatchHdrBounds h' → ArrLensOk h' watchPushArrs vs' →
        WatchStackLayout h'.cur_vars.toNat h'.wlen.toNat wvec' wstk' →
        (1 ≤ h.wlen.toNat → 1 ≤ wlen'.toNat) →
        (∀ l < 2 * h.cur_vars.toNat, watchSize wvec' l = watchSize vs.watch_vec l ∧
          ∀ k < watchSize vs.watch_vec l,
            wstk'[watchOff wvec' l + k]? = vs.watch_stk[watchOff vs.watch_vec l + k]?) →
        (Eq (h'.toBytes.At hp) ⋆ ArrSet h' watchPushArrs vs' ⋆ R) m' → Q PUnit.unit m')
    (hcov2 : WsCovers wsort2 n (2 * h.cur_vars.toNat) (watchSize vs.watch_vec))
    (hp1 : 1 ≤ p.toNat) (hp_le : p.toNat ≤ h.wlen.toNat)
    (hwvC : wvecC.length = 4 * h.max_vars.toNat) (hwsC : wstkC.length = h.wcap.toNat)
    (hwso2 : wsort2.length = 2 * h.max_vars.toNat)
    (hcopC : DefragCopied h.cur_vars.toNat vs.watch_vec vs.watch_stk wvecC wstkC wsort2
      p.toNat n n)
    (hm_fin : (Eq (((h.set_wlen p).set_wusable 0#64).toBytes.At hp) ⋆
      (array (t := i32) h.watch_vec wvecC ⋆
        (array (t := i32) h.watch_stk wstkC ⋆ (array (t := i32) h.wsort wsort2 ⋆ R)))) m_fin) :
    Q PUnit.unit m_fin := by
  have hwl_le := hb.wlen_le
  have hfin := defrag_finalize hlay hcov2 hcopC
  have hdefrag_fin : defragHdr h p = (h.set_wlen p).set_wusable 0#64 := rfl
  have hm'' : (Eq ((defragHdr h p).At hp) ⋆ ArrSet (defragHdr h p) watchPushArrs
      (wpSet vs wvecC wstkC wsort2) ⋆ R) m_fin := by
    rw [wpArrSet_eq h (defragHdr h p) (wt_defragHdr_cfgEq h p) vs, hdefrag_fin]
    dsimp only [FullHdr.At]; simp only [sep_assoc]; exact hm_fin
  have hwld_def : (defragHdr h p).wlen = p := by rcases h with ⟨⟨⟩⟩; rfl
  have hwc_def : (defragHdr h p).wcap = h.wcap := by rcases h with ⟨⟨⟩⟩; rfl
  exact hQ wvecC wstkC wsort2 p m_fin
    (wt_watchHdrBounds_upd (wt_defragHdr_cfgEq h p) rfl hb (by rw [hwld_def, hwc_def]; omega))
    (wpArrLensOk vs hwvC hwsC hwso2) hfin.1 (fun _ => hp1) hfin.2 hm''

private theorem defrag_heap_sift_call {hp : BitVec 64} {h : FullHdr} {vs : ArrVals}
    {R : Mem 64 → Prop} {wvec1 wsB : List (BitVec 32)} {n st : BitVec 64}
    {mB : Mem 64} {Q' : Post []} {X : XPost}
    (hb : WatchHdrBounds h) (hwv1 : wvec1.length = 4 * h.max_vars.toNat)
    (hwsB : wsB.length = 2 * h.max_vars.toNat)
    (hst_le : st.toNat ≤ n.toNat) (hst_pos : 0 < st.toNat) (hn_le : n.toNat ≤ 2 * h.cur_vars.toNat)
    (hcovB : WsCovers wsB n.toNat (2 * h.cur_vars.toNat) (watchSize vs.watch_vec))
    (hmaxB : WsortMaxHeap wvec1 wsB st.toNat n.toNat)
    (hmB : DefragNoHdrMem hp h wvec1 vs.watch_stk wsB R mB)
    (hk : ∀ m', DefragHeapInv hp h vs R wvec1 n.toNat (st - 1#64, ()) m' → Q' () m') :
    vectorSiftSpec (h.watch_vec, h.wsort, st - 1#64, n, ()) mB Q' X := by
  have hmv_lt32 := wt_watchHdrBounds_max_vars_lt32 hb
  have hcv_le := hb.cur_vars_le
  have hstm1 : (st - 1#64).toNat = st.toNat - 1 := by bv_omega
  refine ⟨2 * h.cur_vars.toNat, wvec1, wsB,
    (array (t := i32) h.watch_stk vs.watch_stk ⋆ DefragHdrTail hp h R),
    by omega, by omega, by omega, by omega, fun i hi => (hcovB.1 i hi).1,
    by rw [hstm1, show st.toNat - 1 + 1 = st.toNat by omega]; exact hmaxB,
    by dsimp only [DefragNoHdrMem] at hmB; framecalc, ?_⟩
  intro ws' m' hws' hperm' hsuf' hmax' hm'
  have hcov' := wsCovers_of_perm_suffix hcovB
    (list_perm_take_of_drop_eq hperm' (List.ext_getElem? fun i => by
      rw [List.getElem?_drop, List.getElem?_drop]
      exact hsuf' (n.toNat + i) (Or.inr (by omega))))
    (by omega) (by rw [hws']; omega)
  refine hk m' ⟨by rw [hstm1]; omega, ws', hws'.trans hwsB, hcov', hstm1 ▸ hmax', ?_⟩
  dsimp only [DefragNoHdrMem]; framecalc

private theorem defrag_extract_sift_call {hp : BitVec 64} {h : FullHdr} {vs : ArrVals}
    {R : Mem 64 → Prop} {wvec1 wsE : List (BitVec 32)} {n : Nat} {e : BitVec 64}
    {mSwap : Mem 64} {Q' : Post []} {X : XPost}
    (hb : WatchHdrBounds h) (hwv1 : wvec1.length = 4 * h.max_vars.toNat)
    (hwsE : wsE.length = 2 * h.max_vars.toNat)
    (he_pos : 0 < e.toNat) (he_lt : e.toNat < n) (hn_le : n ≤ 2 * h.cur_vars.toNat)
    (hcovE : WsCovers wsE n (2 * h.cur_vars.toNat) (watchSize vs.watch_vec))
    (hmaxE : WsortMaxHeap wvec1 wsE 0 (e.toNat + 1))
    (hspE : SplitLe (watchOff wvec1) wsE (e.toNat + 1) n)
    (hsrtE : SortedRange (watchOff wvec1) wsE (e.toNat + 1) n)
    (hmSwap : (array (t := i32) h.watch_vec wvec1 ⋆
      (array (t := i32) h.watch_stk vs.watch_stk ⋆
        (array (t := i32) h.wsort
          ((wsE.set 0 (wsE[e.toNat]'(by have := hb.cur_vars_le; omega))).set
            e.toNat (wsE[0]'(by have := hb.cur_vars_le; omega))) ⋆ DefragHdrTail hp h R))) mSwap)
    (hk : ∀ m', DefragExtractInv hp h vs R wvec1 n (e - 1#64, ()) m' → Q' () m') :
    vectorSiftSpec (h.watch_vec, h.wsort, 0#64, e, ()) mSwap Q' X := by
  have hmv_lt32 := wt_watchHdrBounds_max_vars_lt32 hb
  have hcv_le := hb.cur_vars_le
  have hem1 : (e - 1#64).toNat = e.toNat - 1 := by bv_omega
  have h0_lt : 0 < wsE.length := by omega
  have he_len : e.toNat < wsE.length := by omega
  have hsw_step := wsort_extract_swap_step hmaxE hspE hsrtE he_pos he_lt (by omega)
  have hsw_cov := wsCovers_swap hcovE (i := 0) (j := e.toNat) (by omega) he_lt h0_lt he_len
  have hsw_idx : swapIdx wsE 0 e.toNat =
      (wsE.set 0 (wsE[e.toNat]'he_len)).set e.toNat (wsE[0]'h0_lt) := by
    unfold swapIdx; split; rfl; omega
  refine ⟨2 * h.cur_vars.toNat, wvec1, swapIdx wsE 0 e.toNat,
    (array (t := i32) h.watch_stk vs.watch_stk ⋆ DefragHdrTail hp h R),
    by omega, by bv_omega, by omega, by rw [swapIdx_length, hwsE]; omega,
    fun i hi => (hsw_cov.1 i (by omega)).1, hsw_step.1,
    by rw [hsw_idx]; framecalc, ?_⟩
  intro ws' m' hws' hperm' hsuf' hmax' hm'
  refine hk m' (defrag_extract_step_inv he_pos he_lt (by omega) hwsE rfl
    hws' hperm' hsuf' hsw_cov hsw_step.2.1 hsw_step.2.2 hmax'
    (by dsimp only [DefragNoHdrMem]; framecalc))

/-- FrameCalc WP soundness proof for `kissat_defrag_vectors_impl`. -/
public theorem kissat_defrag_vectors_impl_wp (Γ : Env)
    (hSift : Γ.Has "kissat_vector_sift" vectorSiftSpec)
    (hRadix : Γ.Has "kissat_vector_radix_sort" vectorRadixSortSpec) :
    ∀ a m Q X, defragVectorsImplSpec a m Q X →
      Func.wp Γ kissat_defrag_vectors_impl_body a m Q X := by
  rintro ⟨hp, ⟨⟩⟩ m Q X ⟨h, vs, R, hb, hl, hlay, hm, hQ⟩
  rw [arrSet_watchPushArrs_unfold] at hm
  dsimp only [FullHdr.At] at hm
  simp only [sep_assoc] at hm
  have hmv_lt32 := wt_watchHdrBounds_max_vars_lt32 hb
  have hwc_lt32 := wt_watchHdrBounds_wcap_lt32 hb
  have hwv_len0 := wt_arrLensOk_watch_vec hl
  have hst_len0 := wt_arrLensOk_watch_stk hl
  have hso_len0 := wt_arrLensOk_wsort hl
  have hcv_le := hb.cur_vars_le
  have hwl_le := hb.wlen_le
  unfold Func.wp kissat_defrag_vectors_impl_body
  sym =>
    fsteps_nogrp
    · ftactic =>
        have hwl1 : h.wlen.toNat ≤ 1 := by bv_omega
        exact defrag_early_exit hb hl hlay hQ ‹_›
    · ftactic =>
        have hwlen_gt1 : 1 < h.wlen.toNat := by bv_omega
        refine wp_while_state (ts := [i64, i64, i64, i64, .bool])
          (fun (n, l, max_off, prev_off, sorted, _) => (n, l, max_off, prev_off, sorted, ()))
          (fun (_, l, _, _, _, _) => 2 * h.cur_vars.toNat - l.toNat)
          (DefragScanInv hp h vs R)
          (fun J1 hJ1 => by
            sym => fsteps_nogrp; ftactic =>
              exact hJ1 (0#64, 0#64, 0#64, 0#64, true, ()) m
                ⟨Nat.zero_le _, Nat.zero_le _, Nat.zero_le _, Nat.zero_le _,
                 vs.watch_vec, vs.wsort, hwv_len0, hso_len0,
                 fun _ _ => rfl, fun _ _ _ => rfl, fun _ h => by simp at h,
                 ⟨fun _ h => by simp at h, fun _ h => by simp at h,
                  fun j hj hzp => absurd hj (by simp)⟩,
                 fun _ h => by simp at h,
                 fun _ => ⟨fun _ _ _ _ h => by simp at h, fun _ h => by simp at h⟩, hm⟩)
          (fun J1 (n, l, max_off, prev_off, sorted, ⟨⟩) m1
              ⟨hl_le, hn_le, hmax_le, hprev_le, wvec1, wsort1, hwv1, hws1,
               hsz1, hoff1, hzero1, hcov1, hmax_elt, hsrt1, hm1⟩ ih1 => ?_)
        rw [Blocks.get_here]
        sym =>
          fsteps_nogrp
          · ftactic =>
              refine wp_join_group (ts := [i64, i64, i64, .bool])
                (fun (n', max', prev', sorted', _) m' =>
                  DefragScanInv hp h vs R (n', l + 1#64, max', prev', sorted', ()) m') ?_ ?_
              · rintro _ ⟨n', max', prev', sorted', ⟨⟩⟩ m' hPost
                sym => fsteps_nogrp; ftactic =>
                  exact ih1 (n', l + 1#64, max', prev', sorted', ()) m' (by bv_omega) hPost
              · intro Js hJs
                have hl_lt : l.toNat < 2 * h.cur_vars.toNat := by bv_omega
                have hl2 : (l <<< 1#64).toNat = 2 * l.toNat := by
                  have hsh : l <<< 1#64 = l <<< 1 := rfl
                  rw [hsh, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]; bv_omega
                sym =>
                  fsteps_nogrp
                  · ftactic =>
                      have hsz0 : watchSize vs.watch_vec l.toNat = 0 := by
                        unfold watchSize
                        rw [← hsz1 l.toNat hl_lt, List.getElem?_eq_getElem (by omega),
                          Option.getD_some] at *
                        bv_omega
                      refine defrag_scan_zero_inv hcv_le hl_lt hn_le hmax_le hprev_le hwv1 hws1
                        hsz1 hoff1 hzero1 hcov1 hmax_elt hsrt1 hsz0 hl2 (by bv_omega) ?_
                      rw [hl2]; try subst_vars; dsimp only [DefragFullMem]; framecalc
                  · ftactic =>
                      have hszp : 0 < watchSize vs.watch_vec l.toNat := by
                        unfold watchSize
                        rw [← hsz1 l.toNat hl_lt, List.getElem?_eq_getElem (by omega),
                          Option.getD_some]
                        bv_omega
                      have hoff64_nat :
                          ((wvec1[2 * l.toNat]'(by omega)).setWidth 64).toNat =
                            watchOff vs.watch_vec l.toNat := by
                        rw [wt_bv32_setWidth64]
                        unfold watchOff
                        rw [← hoff1 l.toNat hl_lt hszp,
                          List.getElem?_eq_getElem (by omega), Option.getD_some]
                      have hoff_cap :
                          ((wvec1[2 * l.toNat]'(by omega)).setWidth 64).toNat ≤ h.wcap.toNat := by
                        rw [hoff64_nat]; have := hlay.bounds l.toNat hl_lt; omega
                      refine wp_join_group (ts := [.bool])
                        (fun (b, _) m_s => m_s = m1 ∧
                          (b = true → sorted = true ∧
                            prev_off.toNat ≤ watchOff vs.watch_vec l.toNat)) ?_ ?_
                      · rintro _ ⟨b, ⟨⟩⟩ m_s ⟨hm_s, hb_srt⟩
                        refine wp_join_group (ts := [i64])
                          (fun (nm, _) m_n => m_n = m1 ∧ max_off.toNat ≤ nm.toNat ∧
                            watchOff vs.watch_vec l.toNat ≤ nm.toNat ∧ nm.toNat ≤ h.wcap.toNat)
                          ?_ ?_
                        · rintro _ ⟨nm, ⟨⟩⟩ m_n ⟨hm_n, hnm⟩
                          sym => fsteps_nogrp; ftactic =>
                            refine defrag_scan_pos_inv hl_lt hn_le hmax_le hwv1 hws1 (by omega) hsz1
                              hoff1 hzero1 hcov1 hmax_elt hsrt1 hszp hoff64_nat
                              (by bv_omega) (by bv_omega) (by bv_omega)
                              ⟨hnm.1, hoff64_nat ▸ hnm.2.1, hnm.2.2⟩
                              (fun h => by have := hb_srt h; exact ⟨this.1, hoff64_nat ▸ this.2⟩)
                              ?_
                            try subst hm_n
                            try subst_vars
                            dsimp only [DefragFullMem]; framecalc
                        · intro Js2 hJs2
                          sym =>
                            fsteps_nogrp
                            · ftactic =>
                                refine ⟨hm_s, by bv_omega, by rw [← hoff64_nat]; bv_omega, hoff_cap⟩
                            · ftactic =>
                                refine ⟨hm_s, Nat.le_refl _,
                                  by rw [← hoff64_nat]; bv_omega, hmax_le⟩
                      · intro Js1 hJs1
                        sym =>
                          fsteps_nogrp
                          · ftactic =>
                              exact ⟨rfl, fun h => by cases h⟩
                          · ftactic =>
                              exact ⟨rfl, fun hs => ⟨hs, by rw [← hoff64_nat]; bv_omega⟩⟩
          · ftactic =>
              have hl_eq : l.toNat = 2 * h.cur_vars.toNat := by bv_omega
              rw [hl_eq] at hzero1 hcov1
              clear ih1 J1
              have hn0 : n.toNat = 0 := by bv_omega
              rw [hn0] at hcov1
              try subst_vars
              exact defrag_n0_post hb hl hQ hwlen_gt1 hwv1 hws1 hsz1 hzero1 hcov1 ‹_›
          · ftactic =>
              have hl_eq : l.toNat = 2 * h.cur_vars.toNat := by bv_omega
              rw [hl_eq] at hzero1 hcov1
              clear ih1 J1
              have hn_pos : 0 < n.toNat := by bv_omega
              have hn_le_nlits : n.toNat ≤ 2 * h.cur_vars.toNat := by bv_omega
              refine wp_join_group (ts := [])
                (DefragSortPost hp h vs R wvec1 n.toNat) ?_ ?_
              · rintro JS ⟨⟩ m2 ⟨wstk2, wsort2, hws2, hwso2, hpre_stk, hcov2, hsrt2, hm2⟩
                refine wp_while_state (ts := [i64, i64])
                  (fun (p, i, _) => (p, i, ()))
                  (fun (_, i, _) => n.toNat - i.toNat)
                  (DefragCompactInv hp h vs R n.toNat wsort2)
                  (fun JC hJC => by
                    sym => fsteps_nogrp; ftactic =>
                      have h0_64 : (0#64 : BitVec 64).toNat = 0 := rfl
                      have h1_64 : (1#64 : BitVec 64).toNat = 1 := rfl
                      exact hJC (1#64, 0#64, ()) m2 ⟨by rw [h1_64]; exact Nat.le_refl 1,
                        by rw [h1_64]; omega, by rw [h0_64]; exact Nat.zero_le _,
                        fun h0 => by
                          rw [h0_64] at h0
                          exact hlay.pos_off _ (hcov2.1 0 h0).1 (hcov2.1 0 h0).2,
                        wvec1, wstk2, hwv1, hws2,
                        defrag_compact_init hlay hsz1 hoff1 hzero1 hpre_stk hcov2, hm2⟩)
                  (fun JC (p, i, ⟨⟩) mC ⟨hp1, hp_le, hi_le, hp_off, wvecC, wstkC, hwvC,
                      hwsC, hcopC, hmC⟩ ihC => ?_)
                rw [Blocks.get_here]
                sym =>
                  fsteps_nogrp
                  · ftactic =>
                      have hi_lt : i.toNat < n.toNat := by bv_omega
                      have hco := hcopC.2.2.2.2 i.toNat (Nat.le_refl _) hi_lt
                      have hcov_i := hcov2.1 i.toNat hi_lt
                      have hwi_lt : (wsort2[i.toNat]'(by omega)).toNat <
                          2 * h.cur_vars.toNat := by
                        rw [← wsVal_getElem (by omega)]; exact hcov_i.1
                      have hwi_eq : (wsort2[i.toNat]'(by omega)).toNat = wsVal wsort2 i.toNat :=
                        (wsVal_getElem (by omega)).symm
                      have hoff_i : (wvecC[2 * wsVal wsort2 i.toNat]'(by omega)).toNat =
                          watchOff vs.watch_vec (wsVal wsort2 i.toNat) := by
                        have := hco.1
                        unfold watchOff at this
                        rw [List.getElem?_eq_getElem (by omega), Option.getD_some] at this
                        exact this
                      have hsz_i : (wvecC[2 * wsVal wsort2 i.toNat + 1]'(by omega)).toNat =
                          watchSize vs.watch_vec (wsVal wsort2 i.toNat) := by
                        have := hcopC.1 (wsVal wsort2 i.toNat) hcov_i.1
                        unfold watchSize at this
                        rwa [List.getElem?_eq_getElem (by omega), Option.getD_some] at this
                      have hp_le_off : p.toNat ≤
                          watchOff vs.watch_vec (wsVal wsort2 i.toNat) := hp_off hi_lt
                      have hlay_b := hlay.bounds _ hcov_i.1
                      have hps_le : p.toNat + watchSize vs.watch_vec (wsVal wsort2 i.toNat) ≤
                          h.wlen.toNat := by omega
                      have hsh2_i :
                          ((wsort2[i.toNat]'(by omega)).setWidth 64 <<< 1#64).toNat =
                            2 * wsVal wsort2 i.toNat := by
                        have hsh : (wsort2[i.toNat]'(by omega)).setWidth 64 <<< 1#64 =
                            (wsort2[i.toNat]'(by omega)).setWidth 64 <<< 1 := rfl
                        rw [hsh, BitVec.toNat_shiftLeft, wt_bv32_setWidth64, Nat.shiftLeft_eq,
                          hwi_eq]
                        bv_omega
                      sym => fsteps_nogrp; ftactic =>
                      refine wp_join_group (ts := [])
                        (DefragCopyPost hp h vs R wsort2 i.toNat p.toNat n.toNat) ?_ ?_
                      · rintro _ ⟨⟩ mD ⟨wvecD, wstkD, hwvD, hwsD, hcopD, hmD⟩
                        sym => fsteps_nogrp; ftactic =>
                          dsimp only
                          refine ihC (_, _, ()) mD ?_
                            (defrag_compact_next_inv hb hlay hcov2 hsrt2 hi_lt hn_le_nlits hp1
                              hp_le_off (by omega) hwi_eq hsz_i
                              hwvD hwsD hcopD hmD)
                          dsimp only
                          have := wt_watchHdrBounds_max_vars_lt32 hb
                          have := hb.cur_vars_le
                          have hip1 : (i + 1#64).toNat = i.toNat + 1 := by bv_omega
                          change n.toNat - (i + 1#64).toNat < n.toNat - i.toNat
                          rw [hip1]; omega
                      · intro JD hJD
                        sym =>
                          fsteps_nogrp
                          · ftactic =>
                              have hne : watchOff vs.watch_vec (wsVal wsort2 i.toNat) ≠
                                  p.toNat := by
                                intro heq; apply ‹¬ BitVec.setWidth 64 _ = p›
                                apply BitVec.eq_of_toNat_eq
                                simp only [hwi_eq, wt_bv32_setWidth64, hoff_i]; exact heq
                              refine wp_while_state1 (t := i64) (fun k : BitVec 64 => k)
                                (fun k => watchSize vs.watch_vec (wsVal wsort2 i.toNat) - k.toNat)
                                (fun k => DefragKInv hp h vs R wvecC wstkC wsort2 i.toNat p.toNat
                                  (k, ()))
                                (fun JK hJK => by
                                  sym => fsteps_nogrp; ftactic =>
                                    exact ⟨Nat.zero_le _, wstkC, hwsC,
                                      fun _ _ => rfl, fun _ _ => rfl,
                                      fun _ hr => by simp at hr,
                                      fun r _ hr => hco.2 r hr, hmC⟩)
                                (fun JK k mK ⟨hk_le, wstkK, hwsK, hpreK, hpostK, hcopK,
                                    hsrcK, hmK⟩ ihK => ?_)
                              rw [Blocks.get_here]
                              sym =>
                                fsteps_nogrp
                                · ftactic =>
                                    have hk_lt := defrag_k_lt_of_bv
                                      (sz32 := wvecC[2 * (wsort2[i.toNat]'(by omega)).toNat + 1]'(by
                                        rw [hwi_eq]; omega))
                                      (by simp only [hwi_eq]; exact hsz_i) ‹_›
                                    bv_omega
                                · ftactic =>
                                    have hk_lt := defrag_k_lt_of_bv
                                      (sz32 := wvecC[2 * (wsort2[i.toNat]'(by omega)).toNat + 1]'(by
                                        rw [hwi_eq]; omega))
                                      (by simp only [hwi_eq]; exact hsz_i) ‹_›
                                    try subst_vars
                                    exact defrag_k_step_inv hb hlay hcov_i hp1 hp_le hp_le_off hne
                                      hwi_eq hoff_i hk_lt hwsK hpreK hpostK hcopK hsrcK ‹_›
                                · ftactic =>
                                    have hk_eq := defrag_k_eq_of_bv
                                      (sz32 := wvecC[2 * (wsort2[i.toNat]'(by omega)).toNat + 1]'(by
                                        rw [hwi_eq]; omega))
                                      (by simp only [hwi_eq]; exact hsz_i) hk_le ‹_›
                                    rw [hk_eq] at hcopK hpostK
                                    try subst_vars
                                    exact defrag_k_exit_post hb hlay hcov2 hsrt2 hi_lt hn_le_nlits
                                      hp1 hp_le hp_le_off hne hwvC hwsK hcopC hpreK hpostK hcopK
                                      hwi_eq ‹_›
                          · ftactic =>
                              have hoff_eq_p : watchOff vs.watch_vec (wsVal wsort2 i.toNat) =
                                  p.toNat := by
                                have h1 : ((wvecC[2 * (wsort2[i.toNat]'(by omega)).toNat]'(by
                                    rw [hwi_eq]; omega)).setWidth 64).toNat = p.toNat :=
                                  congrArg BitVec.toNat ‹BitVec.setWidth 64 _ = p›
                                simp only [hwi_eq, wt_bv32_setWidth64, hoff_i] at h1
                                exact h1
                              exact ⟨wvecC, wstkC, hwvC, hwsC,
                                defrag_compact_keep_inv hp1 hi_lt hcopC hoff_eq_p, hmC⟩
                  · ftactic =>
                      have hi_eq : i.toNat = n.toNat := by bv_omega
                      have hmC_f := defragFull_of_noHdr hmC
                      clear hmC hm2 hm1
                      sym => fsteps_nogrp; ftactic =>
                        exact defrag_compact_fin_post hb hl hlay hQ hcov2 hp1 hp_le hwvC hwsC hwso2
                          (hi_eq ▸ hcopC) ‹_›
              · intro JS hJS
                have hm1_nh := defragNoHdr_of_full hm1
                clear hQ hlay hsz1 hzero1 hm hwlen_gt1 hm1
                sym =>
                  fsteps_nogrp
                  · ftactic =>
                      have hs_t : sorted = true := by bv_omega
                      exact ⟨vs.watch_stk, wsort1, hst_len0, hws1, fun _ _ => rfl, hcov1,
                        (hsrt1 hs_t).1, hm1_nh⟩
                  · ftactic =>
                      refine wp_join_group (ts := [])
                        (DefragSortPost hp h vs R wvec1 n.toNat) ?_ ?_
                      · rintro _ ⟨⟩ m2 hPost
                        sym => fsteps_nogrp; ftactic => exact hPost
                      · intro JS2 hJS2
                        clear hJS
                        have hm1_full := hm1_nh
                        unfold DefragHdrTail at hm1_full
                        sym =>
                          fsteps_nogrp
                          · ftactic =>
                              clear hm1_full
                              have h2n_le : 2 * n.toNat + 256 ≤ 2 * h.max_vars.toNat := by
                                bv_omega
                              refine wp_call_of_spec _ _ ?_
                              dsimp only [LeanQbe.T.vals, Arg.val]
                              apply hRadix
                              exact defrag_radix1_call hb hl hwv1 hws1 hoff1 hcov1 hmax_le
                                (fun j hj => hmax_elt j hj) h2n_le (by omega) hm1_nh
                                (hJS2 ())
                          · ftactic =>
                              refine wp_join_group (ts := [])
                                (DefragSortPost hp h vs R wvec1 n.toNat) ?_ ?_
                              · rintro _ ⟨⟩ m2 hPost
                                clear hm1_full
                                sym => fsteps_nogrp; ftactic => exact hPost
                              · intro JS3 hJS3
                                clear hJS2
                                sym =>
                                  fsteps_nogrp
                                  · ftactic =>
                                      clear hm1_full
                                      have hcap_le :
                                          h.wlen.toNat + n.toNat + 256 ≤ h.wcap.toNat := by
                                        bv_omega
                                      refine wp_call_of_spec _ _ ?_
                                      dsimp only [LeanQbe.T.vals, Arg.val]
                                      apply hRadix
                                      exact defrag_radix2_call hb hl hwv1 hws1 hoff1 hcov1 hmax_le
                                        (fun j hj => hmax_elt j hj) (by omega)
                                        hcap_le hm1_nh (hJS3 ())
                                  · ftactic =>
                                      clear hm1_full hl hmax_le hmax_elt hsrt1
                                      refine wp_while_state1 (t := i64) (fun st : BitVec 64 => st)
                                        (fun st => st.toNat)
                                        (fun st => DefragHeapInv hp h vs R wvec1 n.toNat (st, ()))
                                        (fun JB hJB => by
                                          sym => fsteps_nogrp; ftactic =>
                                            have hnsh : (n >>> 1#64).toNat = n.toNat / 2 := by
                                              have hsh : n >>> 1#64 = n >>> (1 : Nat) := rfl
                                              rw [hsh, BitVec.toNat_ushiftRight,
                                                Nat.shiftRight_eq_div_pow]
                                            refine ⟨?_, wsort1, hws1, hcov1, ?_, hm1_nh⟩
                                            · change (n >>> 1#64).toNat ≤ n.toNat
                                              rw [hnsh]; omega
                                            · intro i hi1 hi2
                                              change (n >>> 1#64).toNat ≤ i at hi1
                                              rw [hnsh] at hi1; omega)
                                        (fun JB st mB ⟨hst_le, wsB, hwsB, hcovB, hmaxB, hmB⟩
                                            ihB => ?_)
                                      rw [Blocks.get_here]
                                      sym =>
                                        fsteps_nogrp
                                        · ftactic =>
                                            have hst_pos : 0 < st.toNat := by bv_omega
                                            have hstm1 : (st - 1#64).toNat = st.toNat - 1 := by
                                              bv_omega
                                            refine wp_call_of_spec _ _ ?_
                                            dsimp only [LeanQbe.T.vals, Arg.val]
                                            apply hSift
                                            exact defrag_heap_sift_call hb hwv1 hwsB hst_le
                                              hst_pos hn_le_nlits hcovB hmaxB hmB fun m' hinv =>
                                              ihB (st - 1#64) m' (by rw [hstm1]; omega) hinv
                                        · ftactic =>
                                            have hst0 : st.toNat = 0 := by bv_omega
                                            rw [hst0] at hmaxB
                                            refine wp_while_state1 (t := i64)
                                              (fun e : BitVec 64 => e) (fun e => e.toNat)
                                              (fun e => DefragExtractInv hp h vs R wvec1 n.toNat
                                                (e, ()))
                                              (fun JE hJE => by
                                                sym => fsteps_nogrp; ftactic =>
                                                  have hnm1 : (n - (1 : BitVec 64)).toNat =
                                                      n.toNat - 1 := by bv_omega
                                                  have hnm1p1 : (n - (1 : BitVec 64)).toNat + 1 =
                                                      n.toNat := by omega
                                                  exact ⟨by rw [hnm1]; omega, wsB, hwsB, hcovB,
                                                    hnm1p1 ▸ hmaxB,
                                                    fun _ _ _ _ _ => by rw [hnm1p1] at *; omega,
                                                    fun _ _ _ _ _ => by rw [hnm1p1] at *; omega,
                                                    hmB⟩)
                                              (fun JE e mE ⟨he_lt, wsE, hwsE, hcovE, hmaxE, hspE,
                                                  hsrtE, hmE⟩ ihE => ?_)
                                            rw [Blocks.get_here]
                                            sym =>
                                              fsteps_nogrp
                                              · ftactic =>
                                                  have he_pos : 0 < e.toNat := by bv_omega
                                                  have hem1 : (e - 1#64).toNat = e.toNat - 1 := by
                                                    bv_omega
                                                  try subst_vars
                                                  refine wp_call_of_spec _ _ ?_
                                                  dsimp only [LeanQbe.T.vals, Arg.val]
                                                  apply hSift
                                                  exact defrag_extract_sift_call hb hwv1 hwsE
                                                    he_pos he_lt hn_le_nlits hcovE hmaxE hspE
                                                    hsrtE ‹_› fun m' hinv =>
                                                    ihE (e - 1#64) m' (by rw [hem1]; omega) hinv
                                              · ftactic =>
                                                  have he0 : e.toNat = 0 := by bv_omega
                                                  rw [he0] at hspE hsrtE
                                                  exact ⟨vs.watch_stk, wsE, hst_len0, hwsE,
                                                    fun _ _ => rfl, hcovE,
                                                    defrag_extract_done hoff1 hcovE hspE hsrtE, hmE⟩
                  · ftactic =>
                      have hn1 : n.toNat ≤ 1 := by bv_omega
                      exact ⟨vs.watch_stk, wsort1, hst_len0, hws1, fun _ _ => rfl, hcov1,
                        fun i j _ hij hj => by
                          have : i = j := by omega
                          subst this; exact Nat.le_refl _, hm1_nh⟩

end LeanQbe.T.Examples.Kissat.Proofs.Watch
