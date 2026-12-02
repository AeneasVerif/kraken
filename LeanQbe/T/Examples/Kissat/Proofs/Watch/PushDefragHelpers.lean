/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Watch.Base
public import LeanQbe.T.Examples.Kissat.Spec.Watch.kissat_defrag_vectors_impl
public import LeanQbe.T.Examples.Kissat.Spec.Watch.kissat_push_watch_slow
public import LeanQbe.T.Examples.Kissat.Proofs.Watch.Basic
public import LeanQbe.T.Examples.Kissat.Proofs.Watch.SortHelpers

/-!
# Shared Pure Helpers for Defragmentation and Slow Push (`Proofs.Watch.PushDefragHelpers`)

Pure invariant, array-splitting, and finalization helpers shared across:
- `kissat_defrag_vectors_impl`
- `kissat_push_watch_slow`
- `kissat_push_watch_impl`

Zero `Proof.*` imports, zero `FullMem`, zero `public section`.
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.canonAddr true
set_option framecalc.normIdx true

namespace LeanQbe.T.Examples.Kissat.Proofs.Watch

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Dense
open LeanQbe.T.Examples.Kissat.Spec.Watch

/-! ## 1. `ArrVals`, `ArrSet`, Header Updates & Pointer Arithmetic -/

/-- Canonical 3-array update for `watchPushArrs` (`watch_vec`, `watch_stk`, `wsort`). -/
@[expose] public def wpSet (vs : ArrVals) (wvec wstk wsort : List (BitVec 32)) : ArrVals :=
  ((vs.set .watch_vec wvec).set .watch_stk wstk).set .wsort wsort

public theorem wpSet_watch_vec (vs : ArrVals) (wv ws wso : List (BitVec 32)) :
    (wpSet vs wv ws wso).watch_vec = wv := rfl

public theorem wpSet_watch_stk (vs : ArrVals) (wv ws wso : List (BitVec 32)) :
    (wpSet vs wv ws wso).watch_stk = ws := rfl

public theorem wpSet_wsort (vs : ArrVals) (wv ws wso : List (BitVec 32)) :
    (wpSet vs wv ws wso).wsort = wso := rfl

public theorem cfgEq_max_vars {h h' : FullHdr} (hc : h.CfgEq h') : h'.max_vars = h.max_vars :=
  congrArg FullHdrCfg.max_vars hc

public theorem cfgEq_wcap {h h' : FullHdr} (hc : h.CfgEq h') : h'.wcap = h.wcap :=
  congrArg FullHdrCfg.wcap hc

public theorem wt_arrLensOk_watch_vec {h : FullHdr} {vs : ArrVals}
    (hl : ArrLensOk h watchPushArrs vs) : vs.watch_vec.length = 4 * h.max_vars.toNat :=
  hl .watch_vec (by decide)

public theorem wt_arrLensOk_watch_stk {h : FullHdr} {vs : ArrVals}
    (hl : ArrLensOk h watchPushArrs vs) : vs.watch_stk.length = h.wcap.toNat :=
  hl .watch_stk (by decide)

public theorem wt_arrLensOk_wsort {h : FullHdr} {vs : ArrVals}
    (hl : ArrLensOk h watchPushArrs vs) : vs.wsort.length = 2 * h.max_vars.toNat :=
  hl .wsort (by decide)

/-- Unfolded heap form of `ArrSet h watchPushArrs (wpSet vs wvec wstk wsort)` relative to `h0`. -/
public theorem wpArrSet_eq (h0 h : FullHdr) (hc : h0.CfgEq h) (vs : ArrVals)
    (wvec wstk wsort : List (BitVec 32)) :
    ArrSet h watchPushArrs (wpSet vs wvec wstk wsort) =
      (array (t := i32) h0.watch_vec wvec ⋆
        array (t := i32) h0.watch_stk wstk ⋆
        array (t := i32) h0.wsort wsort) := by
  rw [← ArrSet.congr_hdr hc]
  dsimp only [watchPushArrs, ArrSet.cons, ArrSet.nil, arrAtom]
  simp only [wpSet_watch_vec, wpSet_watch_stk, wpSet_wsort, sep_emp, sep_assoc]

/-- Initial `ArrSet` unfolding for `watchPushArrs`. -/
public theorem arrSet_watchPushArrs_unfold (h : FullHdr) (vs : ArrVals) :
    ArrSet h watchPushArrs vs =
      (array (t := i32) h.watch_vec vs.watch_vec ⋆
        array (t := i32) h.watch_stk vs.watch_stk ⋆
        array (t := i32) h.wsort vs.wsort) := by
  dsimp only [watchPushArrs, ArrSet.cons, ArrSet.nil, arrAtom]
  simp only [sep_emp, sep_assoc]

/-- Direct `ArrLensOk h' watchPushArrs (wpSet vs wvec wstk wsort)` from explicit lengths. -/
public theorem wpArrLensOk {h' : FullHdr} (vs : ArrVals)
    {wvec wstk wsort : List (BitVec 32)}
    (hwv : wvec.length = 4 * h'.max_vars.toNat)
    (hws : wstk.length = h'.wcap.toNat)
    (hwso : wsort.length = 2 * h'.max_vars.toNat) :
    ArrLensOk h' watchPushArrs (wpSet vs wvec wstk wsort) := by
  intro a ha
  rcases List.mem_cons.mp ha with rfl | ha
  · exact hwv
  · rcases List.mem_cons.mp ha with rfl | ha
    · exact hws
    · rcases List.mem_cons.mp ha with rfl | ha
      · exact hwso
      · cases ha

/-- Preserve `WatchHdrBounds` across `CfgEq` + matching `cur_vars` when `wlen ≤ wcap`. -/
public theorem wt_watchHdrBounds_upd {h h' : FullHdr} (hc : h.CfgEq h')
    (hcv : h'.cur_vars = h.cur_vars) (hb : WatchHdrBounds h)
    (hwl : h'.wlen.toNat ≤ h'.wcap.toNat) : WatchHdrBounds h' :=
  { max_vars_lt := by rw [cfgEq_max_vars hc]; exact hb.max_vars_lt
    wcap_lt := by rw [cfgEq_wcap hc]; exact hb.wcap_lt
    cur_vars_le := by rw [hcv, cfgEq_max_vars hc]; exact hb.cur_vars_le
    wlen_le := hwl }

public theorem pushWatchHdr_self (h : FullHdr) :
    pushWatchHdr h h.wlen h.wusable = h := by
  rcases h with ⟨⟨⟩⟩; rfl

public theorem defragHdr_eq_pushWatchHdr (h : FullHdr) (wlen' : BitVec 64) :
    defragHdr h wlen' = pushWatchHdr h wlen' 0#64 := rfl

public theorem defragHdr_pushWatchHdr (h : FullHdr) (w1 u1 w2 : BitVec 64) :
    defragHdr (pushWatchHdr h w1 u1) w2 = pushWatchHdr h w2 0#64 := by
  rcases h with ⟨⟨⟩⟩; rfl

public theorem pushWatchHdr_comp (h : FullHdr) (w1 u1 w2 u2 : BitVec 64) :
    pushWatchHdr (pushWatchHdr h w1 u1) w2 u2 = pushWatchHdr h w2 u2 := by
  rcases h with ⟨⟨⟩⟩; rfl

public theorem set_wlen_set_wusable_eq (h : FullHdr) (w u : BitVec 64) :
    (h.set_wlen w).set_wusable u = pushWatchHdr h w u := rfl

public theorem set_wusable_set_wlen_eq (h : FullHdr) (w u : BitVec 64) :
    (h.set_wusable u).set_wlen w = pushWatchHdr h w u := by
  rcases h with ⟨⟨⟩⟩; rfl

public theorem pushWatchHdr_fields (h : FullHdr) (w u : BitVec 64) :
    (pushWatchHdr h w u).wlen = w ∧ (pushWatchHdr h w u).wusable = u ∧
    (pushWatchHdr h w u).cur_vars = h.cur_vars ∧
    (pushWatchHdr h w u).max_vars = h.max_vars ∧
    (pushWatchHdr h w u).wcap = h.wcap := by
  rcases h with ⟨⟨⟩⟩; exact ⟨rfl, rfl, rfl, rfl, rfl⟩

public theorem ptr_add_mul4 {p : BitVec 64} {a b : Nat}
    (_ha : a < 2 ^ 62) (_hb : b < 2 ^ 62) :
    p + BitVec.ofNat 64 a * 4#64 + BitVec.ofNat 64 b * 4#64 =
      p + BitVec.ofNat 64 (4 * (a + b)) := by
  apply BitVec.eq_of_toNat_eq; bv_omega

public theorem ptr_add_mul4_bv {p a : BitVec 64} (_ha : a.toNat < 2 ^ 62) :
    p + a * 4#64 = p + BitVec.ofNat 64 (4 * a.toNat) := by
  apply BitVec.eq_of_toNat_eq; bv_omega

public theorem ptr_add_shl1_mul4_bv {p a : BitVec 64} (ha : a.toNat < 2 ^ 61) :
    p + (a <<< 1#64) * 4#64 = p + BitVec.ofNat 64 (4 * (2 * a.toNat)) := by
  rw [show a <<< 1#64 = BitVec.ofNat 64 (2 * a.toNat) from BitVec.eq_of_toNat_eq (by
    rw [wt_bv64_shl1_bv (by omega), wt_bv64_ofNat (by omega)])]
  rw [ptr_add_mul4_bv (by rw [wt_bv64_ofNat (by omega)]; omega), wt_bv64_ofNat (by omega)]

/-! ## 2. Defragmentation Array-Splitting & Loop Helpers -/

public theorem defrag_wsort_split4 {p : BitVec 64} {ws : List (BitVec 32)} {n : Nat}
    (h2n : 2 * n + 256 ≤ ws.length) :
    array (t := i32) p ws =
      (array (t := i32) p (ws.take n) ⋆
        array (t := i32) (p + BitVec.ofNat 64 (4 * n)) ((ws.drop n).take n) ⋆
        array (t := i32) (p + BitVec.ofNat 64 (4 * (2 * n))) ((ws.drop (2 * n)).take 256) ⋆
        array (t := i32) (p + BitVec.ofNat 64 (4 * (2 * n + 256))) (ws.drop (2 * n + 256))) := by
  have h := array_i32_split_4 (a := p) (xs := ws) (k1 := n) (k2 := 2 * n)
    (k3 := 2 * n + 256) (by omega) (by omega) h2n
  rw [show 2 * n - n = n by omega, show 2 * n + 256 - 2 * n = 256 by omega] at h
  exact h

public theorem defrag_wsort_unsplit4 {p : BitVec 64}
    {ws ws' tmp' cnt' : List (BitVec 32)} {n max_vars : Nat}
    (hws_len : ws.length = 2 * max_vars) (h2n : 2 * n + 256 ≤ 2 * max_vars)
    (hws' : ws'.length = n) (htmp' : tmp'.length = n) (hcnt' : cnt'.length = 256) :
    let wsNew := ws' ++ tmp' ++ cnt' ++ ws.drop (2 * n + 256)
    wsNew.length = 2 * max_vars ∧
    wsNew.take n = ws' ∧
    array (t := i32) p wsNew =
      (array (t := i32) p ws' ⋆
        array (t := i32) (p + BitVec.ofNat 64 (4 * n)) tmp' ⋆
        array (t := i32) (p + BitVec.ofNat 64 (4 * (2 * n))) cnt' ⋆
        array (t := i32) (p + BitVec.ofNat 64 (4 * (2 * n + 256))) (ws.drop (2 * n + 256))) := by
  intro wsNew
  have hlen : wsNew.length = 2 * max_vars := by
    simp only [wsNew, List.length_append, List.length_drop, hws', htmp', hcnt', hws_len]; omega
  have htk : wsNew.take n = ws' := by
    dsimp only [wsNew]
    rw [List.append_assoc, List.append_assoc,
      List.take_append_of_le_length (by omega), List.take_of_length_le (by omega)]
  have harr : array (t := i32) p wsNew =
      (array (t := i32) p ws' ⋆
        array (t := i32) (p + BitVec.ofNat 64 (4 * n)) tmp' ⋆
        array (t := i32) (p + BitVec.ofNat 64 (4 * (2 * n))) cnt' ⋆
        array (t := i32) (p + BitVec.ofNat 64 (4 * (2 * n + 256))) (ws.drop (2 * n + 256))) := by
    dsimp only [wsNew]
    have hb4 : i32.bytes = 4 := rfl
    rw [array_append, array_append, array_append, hb4]
    simp only [List.length_append, hws', htmp', hcnt']
    rw [show n + n = 2 * n by omega, sep_assoc, sep_assoc]
  exact ⟨hlen, htk, harr⟩

public theorem defrag_wstk_split4 {p : BitVec 64} {wstk : List (BitVec 32)} {wlen n : Nat}
    (hlen : wlen + n + 256 ≤ wstk.length) :
    array (t := i32) p wstk =
      (array (t := i32) p (wstk.take wlen) ⋆
        array (t := i32) (p + BitVec.ofNat 64 (4 * wlen)) ((wstk.drop wlen).take n) ⋆
        array (t := i32) (p + BitVec.ofNat 64 (4 * (wlen + n)))
          ((wstk.drop (wlen + n)).take 256) ⋆
        array (t := i32) (p + BitVec.ofNat 64 (4 * (wlen + n + 256)))
          (wstk.drop (wlen + n + 256))) := by
  have h := array_i32_split_4 (a := p) (xs := wstk) (k1 := wlen) (k2 := wlen + n)
    (k3 := wlen + n + 256) (by omega) (by omega) hlen
  rw [show wlen + n - wlen = n by omega, show wlen + n + 256 - (wlen + n) = 256 by omega] at h
  exact h

public theorem defrag_wstk_unsplit4 {p : BitVec 64}
    {wstk tmp' cnt' : List (BitVec 32)} {wlen n wcap : Nat}
    (hst_len : wstk.length = wcap) (hcap : wlen + n + 256 ≤ wcap)
    (htmp' : tmp'.length = n) (hcnt' : cnt'.length = 256) :
    let wstkNew := wstk.take wlen ++ tmp' ++ cnt' ++ wstk.drop (wlen + n + 256)
    wstkNew.length = wcap ∧
    (∀ i < wlen, wstkNew[i]? = wstk[i]?) ∧
    array (t := i32) p wstkNew =
      (array (t := i32) p (wstk.take wlen) ⋆
        array (t := i32) (p + BitVec.ofNat 64 (4 * wlen)) tmp' ⋆
        array (t := i32) (p + BitVec.ofNat 64 (4 * (wlen + n))) cnt' ⋆
        array (t := i32) (p + BitVec.ofNat 64 (4 * (wlen + n + 256)))
          (wstk.drop (wlen + n + 256))) := by
  intro wstkNew
  have htk_len : (wstk.take wlen).length = wlen := by rw [List.length_take]; omega
  have hlen : wstkNew.length = wcap := by
    simp only [wstkNew, List.length_append, List.length_drop, htk_len, htmp', hcnt', hst_len]
    omega
  have hpre : ∀ i < wlen, wstkNew[i]? = wstk[i]? := fun i hi => by
    have hi1 : i < (wstk.take wlen).length := by rw [htk_len]; exact hi
    dsimp only [wstkNew]
    rw [List.append_assoc, List.append_assoc, List.getElem?_append_left hi1,
      List.getElem?_eq_getElem hi1, List.getElem_take, List.getElem?_eq_getElem (by omega)]
  have harr : array (t := i32) p wstkNew =
      (array (t := i32) p (wstk.take wlen) ⋆
        array (t := i32) (p + BitVec.ofNat 64 (4 * wlen)) tmp' ⋆
        array (t := i32) (p + BitVec.ofNat 64 (4 * (wlen + n))) cnt' ⋆
        array (t := i32) (p + BitVec.ofNat 64 (4 * (wlen + n + 256)))
          (wstk.drop (wlen + n + 256))) := by
    dsimp only [wstkNew]
    have hb4 : i32.bytes = 4 := rfl
    rw [array_append, array_append, array_append, hb4]
    simp only [List.length_append, htk_len, htmp', hcnt']
  exact ⟨hlen, hpre, harr⟩

public theorem defrag_scan_step_cov {ws1 : List (BitVec 32)} {n l : Nat} {sz : Nat → Nat}
    {w : BitVec 32} (hw : w.toNat = l) (hcov1 : WsCovers ws1 n l sz)
    (hn_lt : n < ws1.length) (hszp : 0 < sz l) :
    WsCovers (ws1.set n w) (n + 1) (l + 1) sz := by
  have hws_at : ∀ k, wsVal (ws1.set n w) k = if k = n then l else wsVal ws1 k := fun k => by
    unfold wsVal; by_cases hk : k = n
    · subst hk; rw [List.getElem?_set_self hn_lt, Option.getD_some, hw]; simp
    · rw [List.getElem?_set_ne (Ne.symm hk)]; simp [hk]
  refine ⟨fun i hi => by
      rw [hws_at]; split
      · exact ⟨Nat.lt_succ_self l, hszp⟩
      · have := hcov1.1 i (by omega); exact ⟨by omega, this.2⟩,
    fun a ha b hb hab => by
      rw [hws_at, hws_at]; split <;> split
      · omega
      · have := (hcov1.1 b (by omega)).1; omega
      · have := (hcov1.1 a (by omega)).1; omega
      · exact hcov1.2.1 a (by omega) b (by omega) hab,
    fun j hj hzj => by
      by_cases hjl : j = l
      · subst hjl; exact ⟨n, by omega, by rw [hws_at]; simp⟩
      · obtain ⟨i, hi, hij⟩ := hcov1.2.2 j (by omega) hzj
        exact ⟨i, by omega, by rw [hws_at]; simp [show i ≠ n by omega]; exact hij⟩⟩

public theorem defrag_scan_step_sorted {ws1 : List (BitVec 32)} {key : Nat → Nat}
    {n l prev_off : Nat} {w : BitVec 32} (hw : w.toNat = l) (hn_lt : n < ws1.length)
    {sorted : Bool}
    (hsrt1 : sorted = true → SortedRange key ws1 0 n ∧
      ∀ j < n, key (wsVal ws1 j) ≤ prev_off)
    (hge_prev : prev_off ≤ key l) (hs_old : sorted = true) :
    SortedRange key (ws1.set n w) 0 (n + 1) ∧
      ∀ j < n + 1, key (wsVal (ws1.set n w) j) ≤ key l := by
  have hws_at : ∀ k, wsVal (ws1.set n w) k = if k = n then l else wsVal ws1 k := fun k => by
    unfold wsVal; by_cases hk : k = n
    · subst hk; rw [List.getElem?_set_self hn_lt, Option.getD_some, hw]; simp
    · rw [List.getElem?_set_ne (Ne.symm hk)]; simp [hk]
  obtain ⟨hsrt_old, hprev_old⟩ := hsrt1 hs_old
  refine ⟨fun a b ha hab hb => ?_, fun j hj => ?_⟩
  · rw [hws_at, hws_at]
    by_cases han : a = n <;> by_cases hbn : b = n
    · subst han hbn; simp
    · omega
    · subst hbn; simp only [han, ↓reduceIte]
      exact Nat.le_trans (hprev_old a (by omega)) hge_prev
    · simp only [han, hbn, ↓reduceIte]; exact hsrt_old a b ha hab (by omega)
  · rw [hws_at]; by_cases hjn : j = n
    · subst hjn; simp only [↓reduceIte]; exact Nat.le_refl _
    · simp only [hjn, ↓reduceIte]; exact Nat.le_trans (hprev_old j (by omega)) hge_prev

public theorem defrag_radix_keys {cur_vars max_vars : Nat} {wvec0 wvec1 wsort1 : List (BitVec 32)}
    {n max_off : Nat} (hwv1 : wvec1.length = 4 * max_vars) (hcv_le : cur_vars ≤ max_vars)
    (hoff1 : ∀ j < 2 * cur_vars, 0 < watchSize wvec0 j → wvec1[2 * j]? = wvec0[2 * j]?)
    (hcov1 : WsCovers wsort1 n (2 * cur_vars) (watchSize wvec0))
    (hkeys_m : ∀ j < n, watchOff wvec0 (wsVal wsort1 j) ≤ max_off) :
    ∀ j < n, 2 * wsVal (wsort1.take n) j + 1 < wvec1.length ∧
      watchOff wvec1 (wsVal (wsort1.take n) j) ≤ max_off := by
  intro j hj
  have hi := hcov1.1 j hj
  have hwv_k : wsVal (wsort1.take n) j = wsVal wsort1 j := by
    unfold wsVal; simp [hj]
  rw [hwv_k]; refine ⟨by omega, ?_⟩
  unfold watchOff; rw [hoff1 _ hi.1 hi.2]; exact hkeys_m j hj

public theorem defrag_sort_post_perm {cur_vars : Nat}
    {wvec0 wvec1 wsort1 ws' wsortNew : List (BitVec 32)} {n : Nat}
    (hoff1 : ∀ j < 2 * cur_vars, 0 < watchSize wvec0 j → wvec1[2 * j]? = wvec0[2 * j]?)
    (hcov1 : WsCovers wsort1 n (2 * cur_vars) (watchSize wvec0))
    (hn_ws : n ≤ wsort1.length) (hn_new : n ≤ wsortNew.length)
    (htk : wsortNew.take n = ws') (hws' : ws'.length = n)
    (hperm' : (wsort1.take n).Perm ws')
    (hsrt' : SortedRange (watchOff wvec1) ws' 0 n) :
    WsCovers wsortNew n (2 * cur_vars) (watchSize wvec0) ∧
    SortedRange (watchOff wvec0) wsortNew 0 n := by
  have hcov' : WsCovers wsortNew n (2 * cur_vars) (watchSize wvec0) :=
    wsCovers_of_perm_suffix hcov1 (by rw [htk]; exact hperm'.symm) hn_ws hn_new
  refine ⟨hcov', fun i j hi hij hj => ?_⟩
  have hki := hcov'.1 i (by omega); have hkj := hcov'.1 j hj
  have hv (k : Nat) (hk : k < n) : wsVal wsortNew k = wsVal ws' k := by
    unfold wsVal; rw [← htk, List.getElem?_take_of_lt (by omega)]
  have hoff_i : watchOff wvec0 (wsVal wsortNew i) = watchOff wvec1 (wsVal ws' i) := by
    unfold watchOff; rw [← hoff1 _ hki.1 hki.2, hv i (by omega)]
  have hoff_j : watchOff wvec0 (wsVal wsortNew j) = watchOff wvec1 (wsVal ws' j) := by
    unfold watchOff; rw [← hoff1 _ hkj.1 hkj.2, hv j hj]
  rw [hoff_i, hoff_j]; exact hsrt' i j hi hij hj

public theorem wsort_extract_swap_step {wvec ws : List (BitVec 32)} {e n : Nat}
    (hmax : WsortMaxHeap wvec ws 0 (e + 1))
    (hsp : SplitLe (watchOff wvec) ws (e + 1) n)
    (hsrt : SortedRange (watchOff wvec) ws (e + 1) n)
    (he_pos : 0 < e) (he_lt : e < n) (hn_len : n ≤ ws.length) :
    WsortMaxHeap wvec (swapIdx ws 0 e) 1 e ∧
    SplitLe (watchOff wvec) (swapIdx ws 0 e) e n ∧
    SortedRange (watchOff wvec) (swapIdx ws 0 e) e n := by
  let ws' := swapIdx ws 0 e
  have hsw (k : Nat) : wsVal ws' k =
      if k = 0 then wsVal ws e else if k = e then wsVal ws 0 else wsVal ws k :=
    wsVal_swap (by omega) (by omega)
  have hroot := wsortMaxHeap_root_ge hmax (Nat.succ_pos e)
  refine ⟨fun i hi1 hi2 => ?_, fun i hi j hj1 hj2 => ?_, fun i j hi hij hj => ?_⟩
  · have hhi := hmax i (by omega) (by omega)
    change (2 * i + 1 < e → watchOff wvec (wsVal ws' (2 * i + 1)) ≤
        watchOff wvec (wsVal ws' i)) ∧
      (2 * i + 2 < e → watchOff wvec (wsVal ws' (2 * i + 2)) ≤
        watchOff wvec (wsVal ws' i))
    rw [hsw i, ite_eq_right (by omega), ite_eq_right (by omega)]
    exact ⟨fun hc1 => by
        rw [hsw _, ite_eq_right (by omega), ite_eq_right (by omega)]; exact hhi.1 (by omega),
      fun hc2 => by
        rw [hsw _, ite_eq_right (by omega), ite_eq_right (by omega)]; exact hhi.2 (by omega)⟩
  · by_cases hje : j = e
    · rw [hje, hsw e, ite_eq_right (by omega), ite_eq_left rfl, hsw i]
      by_cases hi0 : i = 0
      · simp [hi0, hroot e (by omega)]
      · rw [ite_eq_right hi0, ite_eq_right (by omega)]; exact hroot i (by omega)
    · rw [hsw j, ite_eq_right (by omega), ite_eq_right hje, hsw i]
      split
      · exact hsp e (by omega) j (by omega) hj2
      · rw [ite_eq_right (by omega)]; exact hsp i (by omega) j (by omega) hj2
  · by_cases hie : i = e
    · by_cases hje : j = e
      · rw [hie, hje]; exact Nat.le_refl _
      · rw [hie, hsw e, ite_eq_right (by omega), ite_eq_left rfl,
          hsw j, ite_eq_right (by omega), ite_eq_right hje]
        exact hsp 0 (Nat.succ_pos e) j (by omega) hj
    · rw [hsw i, ite_eq_right (by omega), ite_eq_right hie,
        hsw j, ite_eq_right (by omega), ite_eq_right (by omega)]
      exact hsrt i j (by omega) hij hj

public theorem wsort_extract_perm_post {key : Nat → Nat} {ws' wsSwap : List (BitVec 32)}
    {e n : Nat} (hsuf : ∀ i, e ≤ i → ws'[i]? = wsSwap[i]?)
    (hsp : SplitLe key wsSwap e n) (hsrt : SortedRange key wsSwap e n)
    (hperm : (ws'.take e).Perm (wsSwap.take e)) (he_le : e ≤ ws'.length)
    (he_le_sw : e ≤ wsSwap.length) :
    SplitLe key ws' e n ∧ SortedRange key ws' e n := by
  have hval_eq (i : Nat) (hi : e ≤ i) : wsVal ws' i = wsVal wsSwap i := by
    unfold wsVal; rw [hsuf i hi]
  refine ⟨fun i hi j hj1 hj2 => ?_, fun i j hi hij hj => ?_⟩
  · have hin : ws'[i]'(by omega) ∈ wsSwap.take e :=
      hperm.mem_iff.mp (by
        have hmem := List.getElem_mem (l := ws'.take e)
          (by rw [List.length_take]; omega : i < (ws'.take e).length)
        simpa [List.getElem_take] using hmem)
    obtain ⟨k, hk, hkeq⟩ := List.getElem_of_mem hin
    have hke : k < e := by simp [he_le_sw] at hk; exact hk
    rw [List.getElem_take] at hkeq
    have hvk : wsVal ws' i = wsVal wsSwap k := by
      unfold wsVal
      rw [List.getElem?_eq_getElem (by omega), List.getElem?_eq_getElem (by omega), hkeq]
    rw [hvk, hval_eq j hj1]; exact hsp k hke j hj1 hj2
  · rw [hval_eq i hi, hval_eq j (by omega)]; exact hsrt i j hi hij hj

public theorem defrag_extract_done {cur_vars : Nat} {wvec0 wvec1 wsE : List (BitVec 32)}
    {n : Nat}
    (hoff1 : ∀ j < 2 * cur_vars, 0 < watchSize wvec0 j → wvec1[2 * j]? = wvec0[2 * j]?)
    (hcovE : WsCovers wsE n (2 * cur_vars) (watchSize wvec0))
    (hspE : SplitLe (watchOff wvec1) wsE 1 n)
    (hsrtE : SortedRange (watchOff wvec1) wsE 1 n) :
    SortedRange (watchOff wvec0) wsE 0 n := by
  intro i j _ hij hj
  have hi_c := hcovE.1 i (by omega); have hj_c := hcovE.1 j hj
  have hwi : watchOff wvec0 (wsVal wsE i) = watchOff wvec1 (wsVal wsE i) := by
    unfold watchOff; rw [← hoff1 _ hi_c.1 hi_c.2]
  have hwj : watchOff wvec0 (wsVal wsE j) = watchOff wvec1 (wsVal wsE j) := by
    unfold watchOff; rw [← hoff1 _ hj_c.1 hj_c.2]
  rw [hwi, hwj]
  rcases Nat.eq_zero_or_pos i with rfl | hi_pos
  · rcases Nat.eq_zero_or_pos j with rfl | hj_pos
    · exact Nat.le_refl _
    · exact hspE 0 Nat.one_pos j hj_pos hj
  · exact hsrtE i j hi_pos hij hj

public theorem defrag_sorted_gap {cur_vars wlen : Nat} {wvec0 wstk0 wsort2 : List (BitVec 32)}
    {i j n : Nat}
    (hlay : WatchStackLayout cur_vars wlen wvec0 wstk0)
    (hcov : WsCovers wsort2 n (2 * cur_vars) (watchSize wvec0))
    (hsrt : SortedRange (watchOff wvec0) wsort2 0 n) (hij : i < j) (hjn : j < n) :
    watchOff wvec0 (wsVal wsort2 i) + watchSize wvec0 (wsVal wsort2 i) ≤
      watchOff wvec0 (wsVal wsort2 j) := by
  have hi_cov := hcov.1 i (by omega); have hj_cov := hcov.1 j hjn
  have hle := hsrt i j (Nat.zero_le _) (by omega) hjn
  have hdisj := hlay.disjoint _ _ hi_cov.1 hj_cov.1
    (hcov.2.1 i (by omega) j hjn (by omega)) hi_cov.2 hj_cov.2
  rcases hdisj with h | h
  · exact h
  · have := hj_cov.2; omega

@[expose] public def DefragCopied (cur_vars : Nat) (wvec0 wstk0 wvec wstk wsort2 : List (BitVec 32))
    (p i n : Nat) : Prop :=
  (∀ j < 2 * cur_vars, (wvec[2 * j + 1]?.getD 0#32).toNat = watchSize wvec0 j) ∧
  (∀ j < 2 * cur_vars, watchSize wvec0 j = 0 → (wvec[2 * j]?.getD 0#32).toNat = 0) ∧
  (∀ j < i, let l := wsVal wsort2 j; let off := (wvec[2 * l]?.getD 0#32).toNat
    1 ≤ off ∧ off + watchSize wvec0 l ≤ p ∧
    ∀ k < watchSize wvec0 l, wstk[off + k]? = wstk0[watchOff wvec0 l + k]?) ∧
  (∀ a < i, ∀ b < i, a ≠ b →
    let la := wsVal wsort2 a; let lb := wsVal wsort2 b
    (wvec[2 * la]?.getD 0#32).toNat + watchSize wvec0 la ≤ (wvec[2 * lb]?.getD 0#32).toNat ∨
    (wvec[2 * lb]?.getD 0#32).toNat + watchSize wvec0 lb ≤ (wvec[2 * la]?.getD 0#32).toNat) ∧
  (∀ j, i ≤ j → j < n → let l := wsVal wsort2 j
    (wvec[2 * l]?.getD 0#32).toNat = watchOff wvec0 l ∧
    ∀ k < watchSize wvec0 l, wstk[watchOff wvec0 l + k]? = wstk0[watchOff wvec0 l + k]?)

public theorem defrag_compact_init {cur_vars wlen : Nat}
    {wvec0 wstk0 wvec1 wstk2 wsort2 : List (BitVec 32)} {n : Nat}
    (hlay : WatchStackLayout cur_vars wlen wvec0 wstk0)
    (hsz1 : ∀ j < 2 * cur_vars, wvec1[2 * j + 1]? = wvec0[2 * j + 1]?)
    (hoff1 : ∀ j < 2 * cur_vars, 0 < watchSize wvec0 j → wvec1[2 * j]? = wvec0[2 * j]?)
    (hzero1 : ∀ j < 2 * cur_vars, watchSize wvec0 j = 0 → wvec1[2 * j]? = some 0#32)
    (hwstk_pre : ∀ i < wlen, wstk2[i]? = wstk0[i]?)
    (hcov2 : WsCovers wsort2 n (2 * cur_vars) (watchSize wvec0)) :
    DefragCopied cur_vars wvec0 wstk0 wvec1 wstk2 wsort2 1 0 n :=
  ⟨fun j hj => by unfold watchSize; rw [hsz1 j hj],
   fun j hj hz => by rw [hzero1 j hj hz]; rfl,
   fun _ hj => by omega,
   fun _ ha => by omega,
   fun j _ hjn => ⟨by have := hcov2.1 j hjn; unfold watchOff; rw [hoff1 _ this.1 this.2],
     fun k hk => hwstk_pre _ (by
       have := hcov2.1 j hjn; have := hlay.bounds _ this.1; omega)⟩⟩

public theorem defrag_compact_keep_inv {cur_vars : Nat}
    {wvec0 wstk0 wvecC wstkC wsort2 : List (BitVec 32)} {i p n : Nat}
    (hp1 : 1 ≤ p) (hi_lt : i < n)
    (hcop : DefragCopied cur_vars wvec0 wstk0 wvecC wstkC wsort2 p i n)
    (hoff_eq : watchOff wvec0 (wsVal wsort2 i) = p) :
    DefragCopied cur_vars wvec0 wstk0 wvecC wstkC wsort2
      (p + watchSize wvec0 (wsVal wsort2 i)) (i + 1) n := by
  obtain ⟨hszC, hzeroC, hdoneC, hdisjC, hremC⟩ := hcop
  have hcur := hremC i (Nat.le_refl i) hi_lt
  refine ⟨hszC, hzeroC, fun j hj => ?_, fun a ha b hb hab => ?_, fun j hj1 hj2 => ?_⟩
  · by_cases hji : j = i
    · subst hji; refine ⟨by rw [hcur.1, hoff_eq]; exact hp1,
        by rw [hcur.1, hoff_eq]; exact Nat.le_refl _,
        fun k hk => by rw [hcur.1]; exact hcur.2 k hk⟩
    · have h1 := hdoneC j (by omega); exact ⟨h1.1, by omega, h1.2.2⟩
  · by_cases hai : a = i
    · subst hai
      have hb := hdoneC b (by omega)
      dsimp only; rw [hcur.1, hoff_eq]; exact Or.inr hb.2.1
    · by_cases hbi : b = i
      · subst hbi
        have ha := hdoneC a (by omega)
        dsimp only; rw [hcur.1, hoff_eq]; exact Or.inl ha.2.1
      · exact hdisjC a (by omega) b (by omega) hab
  · have hr := hremC j (by omega) hj2; exact ⟨hr.1, hr.2⟩

public theorem defrag_compact_copy_inv {cur_vars wlen : Nat}
    {wvec0 wstk0 wvecC wstkC wstkK wsort2 : List (BitVec 32)} {i p n : Nat} {p32 : BitVec 32}
    (hi_lt : i < n) (hp1 : 1 ≤ p) (hp32 : p32.toNat = p)
    (hcov : WsCovers wsort2 n (2 * cur_vars) (watchSize wvec0))
    (hlay : WatchStackLayout cur_vars wlen wvec0 wstk0)
    (hsrt : SortedRange (watchOff wvec0) wsort2 0 n)
    (_hp_lt : p < watchOff wvec0 (wsVal wsort2 i))
    (hcop : DefragCopied cur_vars wvec0 wstk0 wvecC wstkC wsort2 p i n)
    (hpreK : ∀ idx < p, wstkK[idx]? = wstkC[idx]?)
    (hpostK : ∀ idx, watchOff wvec0 (wsVal wsort2 i) + watchSize wvec0 (wsVal wsort2 i) ≤ idx →
      wstkK[idx]? = wstkC[idx]?)
    (hcopK : ∀ r < watchSize wvec0 (wsVal wsort2 i),
      wstkK[p + r]? = wstk0[watchOff wvec0 (wsVal wsort2 i) + r]?) :
    let l := wsVal wsort2 i
    DefragCopied cur_vars wvec0 wstk0 (wvecC.set (2 * l) p32) wstkK wsort2
      (p + watchSize wvec0 l) (i + 1) n := by
  intro l
  have hl_cov := hcov.1 i hi_lt
  obtain ⟨hszC, hzeroC, hdoneC, hdisjC, hremC⟩ := hcop
  have hwv_lt : 2 * l < wvecC.length := by
    refine Classical.byContradiction fun hge => ?_
    have hge' : wvecC.length ≤ 2 * l := Nat.le_of_not_lt hge
    have heq0 : (wvecC[2 * l + 1]?.getD 0#32).toNat = 0 := by
      simp [List.getElem?_eq_none (by omega : wvecC.length ≤ 2 * l + 1)]
    have hszl := hszC l hl_cov.1
    dsimp only [l] at heq0
    rw [heq0] at hszl
    exact Nat.ne_of_gt hl_cov.2 hszl.symm
  have hw := wvec_set_even_eq (wvec := wvecC) (l := l) (v := p32) hwv_lt
  have hoff_new (j : Nat) (hjl : j ≠ l) :
      ((wvecC.set (2 * l) p32)[2 * j]?.getD 0#32).toNat = (wvecC[2 * j]?.getD 0#32).toNat := by
    rw [(hw j).2.1 hjl]
  have hoff_l : ((wvecC.set (2 * l) p32)[2 * l]?.getD 0#32).toNat = p := by
    rw [(hw l).2.2, Option.getD_some, hp32]
  have hoff_i : ((wvecC.set (2 * l) p32)[2 * wsVal wsort2 i]?.getD 0#32).toNat = p := hoff_l
  refine ⟨fun j hj => by rw [← hszC j hj, (hw j).1],
    fun j hj hz => by
      have hne : j ≠ l := fun heq => by
        dsimp only [l] at heq; rw [← heq] at hl_cov
        exact Nat.ne_of_gt hl_cov.2 hz
      rw [(hw j).2.1 hne]; exact hzeroC j hj hz,
    fun j hj => ?_, fun a ha b hb hab => ?_, fun j hj1 hj2 => ?_⟩
  · by_cases hji : j = i
    · rw [hji]
      refine ⟨by rw [hoff_i]; exact hp1, by rw [hoff_i]; exact Nat.le_refl _,
        fun k hk => by rw [hoff_i]; exact hcopK k hk⟩
    · have hne : wsVal wsort2 j ≠ l := hcov.2.1 j (by omega) i hi_lt hji
      have hd := hdoneC j (by omega); dsimp only at hd
      refine ⟨by rw [hoff_new _ hne]; exact hd.1,
        by rw [hoff_new _ hne]; exact Nat.le_trans hd.2.1 (Nat.le_add_right _ _),
        fun k hk => by
          rw [hoff_new _ hne]
          have := hd.2.1
          rw [hpreK _ (by omega)]
          exact hd.2.2 k hk⟩
  · dsimp only
    by_cases hai : a = i
    · rw [hai]
      have hne : wsVal wsort2 b ≠ l := hcov.2.1 b (by omega) i hi_lt (hai ▸ Ne.symm hab)
      have hb1 := hdoneC b (by omega); dsimp only at hb1
      rw [hoff_i, hoff_new _ hne]; exact Or.inr hb1.2.1
    · by_cases hbi : b = i
      · rw [hbi]
        have hne : wsVal wsort2 a ≠ l := hcov.2.1 a (by omega) i hi_lt hai
        have ha1 := hdoneC a (by omega); dsimp only at ha1
        rw [hoff_i, hoff_new _ hne]; exact Or.inl ha1.2.1
      · have hne_a : wsVal wsort2 a ≠ l := hcov.2.1 a (by omega) i hi_lt hai
        have hne_b : wsVal wsort2 b ≠ l := hcov.2.1 b (by omega) i hi_lt hbi
        rw [hoff_new _ hne_a, hoff_new _ hne_b]; exact hdisjC a (by omega) b (by omega) hab
  · have hne : wsVal wsort2 j ≠ l := hcov.2.1 j (by omega) i hi_lt (by omega)
    have hr := hremC j (by omega) hj2; dsimp only at hr
    refine ⟨by rw [hoff_new _ hne]; exact hr.1, fun k hk => ?_⟩
    have hgap := defrag_sorted_gap hlay hcov hsrt (by omega : i < j) hj2
    rw [hpostK _ (by omega)]; exact hr.2 k hk

public theorem defrag_k_loop_step_inv
    {wvec0 wstk0 wstkC wstkK wsort2 : List (BitVec 32)} {i : Nat} {p k kNxt : BitVec 64}
    {srcIdx : Nat}
    (hk_lt : k.toNat < watchSize wvec0 (wsVal wsort2 i))
    (hp_lt_off : p.toNat < watchOff wvec0 (wsVal wsort2 i))
    (hpk : (p + k).toNat = p.toNat + k.toNat)
    (hkp1 : kNxt.toNat = k.toNat + 1)
    (hpk_lt : (p + k).toNat < wstkK.length) (hok_lt : srcIdx < wstkK.length)
    (hsrc_eq : srcIdx = watchOff wvec0 (wsVal wsort2 i) + k.toNat)
    (hpreK : ∀ idx < p.toNat, wstkK[idx]? = wstkC[idx]?)
    (hpostK : ∀ idx,
      watchOff wvec0 (wsVal wsort2 i) + k.toNat ≤ idx → wstkK[idx]? = wstkC[idx]?)
    (hcopK : ∀ r < k.toNat,
      wstkK[p.toNat + r]? = wstk0[watchOff wvec0 (wsVal wsort2 i) + r]?)
    (hsrcK : ∀ r, k.toNat ≤ r → r < watchSize wvec0 (wsVal wsort2 i) →
      wstkK[watchOff wvec0 (wsVal wsort2 i) + r]? =
        wstk0[watchOff wvec0 (wsVal wsort2 i) + r]?) :
    let wstk' := wstkK.set (p + k).toNat (wstkK[srcIdx]'hok_lt)
    (∀ idx < p.toNat, wstk'[idx]? = wstkC[idx]?) ∧
    (∀ idx, watchOff wvec0 (wsVal wsort2 i) + kNxt.toNat ≤ idx → wstk'[idx]? = wstkC[idx]?) ∧
    (∀ r < kNxt.toNat, wstk'[p.toNat + r]? = wstk0[watchOff wvec0 (wsVal wsort2 i) + r]?) ∧
    (∀ r, kNxt.toNat ≤ r → r < watchSize wvec0 (wsVal wsort2 i) →
      wstk'[watchOff wvec0 (wsVal wsort2 i) + r]? =
        wstk0[watchOff wvec0 (wsVal wsort2 i) + r]?) := by
  refine ⟨fun idx hidx => by rw [List.getElem?_set_ne (by omega)]; exact hpreK idx hidx,
    fun idx hidx => by rw [List.getElem?_set_ne (by omega)]; exact hpostK idx (by omega),
    fun r hr => ?_, fun r hr1 hr2 => by
      have hr1' : k.toNat ≤ r := by rw [hkp1] at hr1; exact Nat.le_of_succ_le hr1
      rw [List.getElem?_set_ne (by
        rw [hpk]; exact Nat.ne_of_lt (Nat.lt_of_lt_of_le
          (Nat.add_lt_add_right hp_lt_off k.toNat) (Nat.add_le_add_left hr1' _)))]
      exact hsrcK r hr1' hr2⟩
  rw [hkp1] at hr
  by_cases hrk : r = k.toNat
  · subst hrk
    rw [← hpk, List.getElem?_set_self hpk_lt, ← List.getElem?_eq_getElem hok_lt, hsrc_eq]
    exact hsrcK k.toNat (Nat.le_refl _) hk_lt
  · rw [List.getElem?_set_ne (by omega)]; exact hcopK r (by omega)

public theorem defrag_finalize {cur_vars wlen : Nat}
    {wvec0 wstk0 wvecC wstkC wsort2 : List (BitVec 32)} {n p : Nat}
    (hlay : WatchStackLayout cur_vars wlen wvec0 wstk0)
    (hcov : WsCovers wsort2 n (2 * cur_vars) (watchSize wvec0))
    (hcop : DefragCopied cur_vars wvec0 wstk0 wvecC wstkC wsort2 p n n) :
    WatchStackLayout cur_vars p wvecC wstkC ∧
    ∀ l < 2 * cur_vars, watchSize wvecC l = watchSize wvec0 l ∧
      ∀ k < watchSize wvec0 l, wstkC[watchOff wvecC l + k]? = wstk0[watchOff wvec0 l + k]? := by
  obtain ⟨hszC, hzeroC, hdoneC, hdisjC, _⟩ := hcop
  have hof_done := hcov.2.2
  have hslice_eq : ∀ l < 2 * cur_vars,
      ∀ k < watchSize wvec0 l, wstkC[watchOff wvecC l + k]? = wstk0[watchOff wvec0 l + k]? :=
    fun l hl k hk => by
      obtain ⟨j, hj, rfl⟩ := hof_done l hl (by omega); exact (hdoneC j hj).2.2 k hk
  refine ⟨⟨fun l hl => ?_, fun l hl hp => ?_, fun l1 l2 h1 h2 hne hp1' hp2' => ?_,
    fun l hl idx hidx => ?_⟩, fun l hl => ⟨hszC l hl, hslice_eq l hl⟩⟩
  · rw [show watchSize wvecC l = watchSize wvec0 l from hszC l hl]
    by_cases hzp : watchSize wvec0 l = 0
    · rw [hzp, Nat.add_zero]; unfold watchOff; rw [hzeroC l hl hzp]; omega
    · obtain ⟨j, hj, rfl⟩ := hof_done l hl (by omega); exact (hdoneC j hj).2.1
  · rw [show watchSize wvecC l = watchSize wvec0 l from hszC l hl] at hp
    obtain ⟨j, hj, rfl⟩ := hof_done l hl hp; exact (hdoneC j hj).1
  · rw [show watchSize wvecC l1 = watchSize wvec0 l1 from hszC l1 h1] at hp1' ⊢
    rw [show watchSize wvecC l2 = watchSize wvec0 l2 from hszC l2 h2] at hp2' ⊢
    obtain ⟨ja, hja, rfl⟩ := hof_done l1 h1 hp1'
    obtain ⟨jb, hjb, rfl⟩ := hof_done l2 h2 hp2'
    exact hdisjC ja hja jb hjb (fun h => hne (by rw [h]))
  · rw [show watchSize wvecC l = watchSize wvec0 l from hszC l hl] at hidx
    rw [hslice_eq l hl idx hidx]; exact hlay.no_sentinel l hl idx hidx

/-! ## 3. Slow/Impl Watch Push Pure Invariants & Finalizers -/

/-- Watch-slice preservation relation over `0 ..< 2 * cv`. -/
@[expose] public def WatchPresAll (cv : Nat) (wvec0 wstk0 wvec1 wstk1 : List (BitVec 32)) :
    Prop :=
  ∀ l < 2 * cv,
    watchSize wvec1 l = watchSize wvec0 l ∧
    ∀ k < watchSize wvec0 l, wstk1[watchOff wvec1 l + k]? = wstk0[watchOff wvec0 l + k]?

public theorem watchPresAll_refl (cv : Nat) (wvec wstk : List (BitVec 32)) :
    WatchPresAll cv wvec wstk wvec wstk :=
  fun _ _ => ⟨rfl, fun _ _ => rfl⟩

public theorem watchPresAll_trans {cv : Nat}
    {wvec0 wstk0 wvec1 wstk1 wvec2 wstk2 : List (BitVec 32)}
    (h12 : WatchPresAll cv wvec0 wstk0 wvec1 wstk1)
    (h23 : WatchPresAll cv wvec1 wstk1 wvec2 wstk2) :
    WatchPresAll cv wvec0 wstk0 wvec2 wstk2 := fun l hl => by
  have ⟨hs12, hst12⟩ := h12 l hl
  have ⟨hs23, hst23⟩ := h23 l hl
  exact ⟨hs23.trans hs12, fun k hk => (hst23 k (hs12 ▸ hk)).trans (hst12 k hk)⟩

/-- Unified intermediate invariant for `kissat_push_watch_slow` after `wlen ≥ 1`. -/
@[expose] public def WatchPushState (h0 h : FullHdr) (vs0 vs : ArrVals) : Prop :=
  h0.CfgEq h ∧ h.cur_vars = h0.cur_vars ∧ WatchHdrBounds h ∧
  ArrLensOk h watchPushArrs vs ∧
  WatchStackLayout h.cur_vars.toNat h.wlen.toNat vs.watch_vec vs.watch_stk ∧
  WatchPresAll h0.cur_vars.toNat vs0.watch_vec vs0.watch_stk vs.watch_vec vs.watch_stk ∧
  1 ≤ h.wlen.toNat

public theorem wpush_state_defrag {h0 h2 : FullHdr} {vs0 vs2 : ArrVals}
    (hst : WatchPushState h0 h2 vs0 vs2)
    {wvec' wstk' wsort' : List (BitVec 32)} {wlen' : BitVec 64}
    (hb' : WatchHdrBounds (defragHdr h2 wlen'))
    (hl' : ArrLensOk (defragHdr h2 wlen') watchPushArrs (wpSet vs2 wvec' wstk' wsort'))
    (hlay' : WatchStackLayout (defragHdr h2 wlen').cur_vars.toNat
      (defragHdr h2 wlen').wlen.toNat wvec' wstk')
    (hw1' : 1 ≤ h2.wlen.toNat → 1 ≤ wlen'.toNat)
    (hpres' : ∀ l < 2 * h2.cur_vars.toNat,
      watchSize wvec' l = watchSize vs2.watch_vec l ∧
      ∀ k < watchSize vs2.watch_vec l,
        wstk'[watchOff wvec' l + k]? = vs2.watch_stk[watchOff vs2.watch_vec l + k]?) :
    WatchPushState h0 (defragHdr h2 wlen') vs0 (wpSet vs2 wvec' wstk' wsort') := by
  have h1 : 1 ≤ (defragHdr h2 wlen').wlen.toNat := hw1' hst.2.2.2.2.2.2
  have hws : WatchPresAll h0.cur_vars.toNat vs2.watch_vec vs2.watch_stk wvec' wstk' :=
    fun l hl => hpres' l (hst.2.1 ▸ hl)
  refine ⟨hst.1.trans (wt_defragHdr_cfgEq h2 wlen'), ?_, hb', hl', ?_,
    watchPresAll_trans hst.2.2.2.2.2.1 hws, h1⟩
  · rw [defragHdr_eq_pushWatchHdr, (pushWatchHdr_fields h2 wlen' 0#64).2.2.1, hst.2.1]
  · simp only [wpSet_watch_vec, wpSet_watch_stk]; exact hlay'

public theorem wpush_init_wlen0 {h : FullHdr} {vs : ArrVals}
    (hb : WatchHdrBounds h) (hl : ArrLensOk h watchPushArrs vs)
    (hlay : WatchStackLayout h.cur_vars.toNat h.wlen.toNat vs.watch_vec vs.watch_stk)
    (hw0 : h.wlen.toNat = 0) (hcap : 1 ≤ h.wcap.toNat) :
    let h1 := h.set_wlen 1#64
    let vs1 := wpSet vs vs.watch_vec (vs.watch_stk.set 0 0#32) vs.wsort
    WatchPushState h h1 vs vs1 := by
  intro h1 vs1
  have hsz0 : ∀ l < 2 * h.cur_vars.toNat, watchSize vs.watch_vec l = 0 := fun l hl => by
    have hbd := hlay.bounds l hl; rw [hw0] at hbd; omega
  have hcfg1 : h.CfgEq h1 := by rcases h with ⟨⟨⟩⟩; rfl
  have hcv1 : h1.cur_vars = h.cur_vars := by rcases h with ⟨⟨⟩⟩; rfl
  have hwl1 : h1.wlen = 1#64 := by rcases h with ⟨⟨⟩⟩; rfl
  have hwc1 : h1.wcap = h.wcap := by rcases h with ⟨⟨⟩⟩; rfl
  have hmv1 : h1.max_vars = h.max_vars := cfgEq_max_vars hcfg1
  have hb1 : WatchHdrBounds h1 :=
    wt_watchHdrBounds_upd hcfg1 hcv1 hb (by rw [hwl1, hwc1]; exact hcap)
  have hl1 : ArrLensOk h1 watchPushArrs vs1 := wpArrLensOk vs
    (by rw [hmv1]; exact wt_arrLensOk_watch_vec hl)
    (by rw [List.length_set, hwc1]; exact wt_arrLensOk_watch_stk hl)
    (by rw [hmv1]; exact wt_arrLensOk_wsort hl)
  have hlay1 : WatchStackLayout h1.cur_vars.toNat h1.wlen.toNat vs1.watch_vec vs1.watch_stk := by
    rw [hcv1, hwl1]; dsimp only [vs1]; simp only [wpSet_watch_vec, wpSet_watch_stk]
    exact ⟨fun l hl => by have := hlay.bounds l hl; omega,
      fun l hl hp => absurd hp (by rw [hsz0 l hl]; omega),
      fun l1 _ h1 _ _ hp1 _ => absurd hp1 (by rw [hsz0 l1 h1]; omega),
      fun l hl _ hidx => absurd hidx (by rw [hsz0 l hl]; omega)⟩
  have hpres : WatchPresAll h.cur_vars.toNat vs.watch_vec vs.watch_stk
      vs1.watch_vec vs1.watch_stk := by
    dsimp only [vs1]; simp only [wpSet_watch_vec, wpSet_watch_stk]
    exact fun l hl => ⟨rfl, fun k hk => absurd hk (by rw [hsz0 l hl]; omega)⟩
  refine ⟨hcfg1, hcv1, hb1, hl1, hlay1, hpres, by rw [hwl1]; decide⟩

public theorem wpush_sentinel_range_disjoint {cv wlen dst len : Nat}
    {wvec wstk : List (BitVec 32)}
    (hlay : WatchStackLayout cv wlen wvec wstk) (hlen : 0 < len)
    (hnil : ∀ off, dst ≤ off → off < dst + len → wstk[off]? = some 0xFFFFFFFF#32) :
    ∀ j < 2 * cv, 0 < watchSize wvec j →
      watchOff wvec j + watchSize wvec j ≤ dst ∨ dst + len ≤ watchOff wvec j := by
  intro j hj hpos
  by_cases h1 : watchOff wvec j + watchSize wvec j ≤ dst
  · exact Or.inl h1
  · exact Or.inr (Nat.le_of_not_lt fun hlt => by
      by_cases h3 : dst ≤ watchOff wvec j
      · exact hlay.no_sentinel j hj 0 hpos (by simpa using hnil (watchOff wvec j) h3 hlt)
      · have hlt2 : watchOff wvec j < dst := Nat.lt_of_not_le h3
        have hns := hlay.no_sentinel j hj (dst - watchOff wvec j) (by omega)
        rw [show watchOff wvec j + (dst - watchOff wvec j) = dst by omega] at hns
        exact hns (hnil dst (Nat.le_refl dst) (by omega)))

/-- Unified postcondition helper for `pushWatchSlowSpec` (shared by `slow` and `impl`). -/
public abbrev WPushPost (hp : BitVec 64) (h : FullHdr) (vs : ArrVals)
    (R : Mem 64 → Prop) (lit w0 w1 cnt : BitVec 32) (Q : Post [.bool]) : Prop :=
  ∀ (ok : Bool) (wvec' wstk' wsort' : List (BitVec 32)) (wlen' wu' : BitVec 64) (m' : Mem 64),
    let h' := pushWatchHdr h wlen' wu'
    let vs' := ((vs.set .watch_vec wvec').set .watch_stk wstk').set .wsort wsort'
    WatchHdrBounds h' → ArrLensOk h' watchPushArrs vs' →
    WatchStackLayout h'.cur_vars.toNat h'.wlen.toNat wvec' wstk' →
    (∀ l < 2 * h.cur_vars.toNat, l ≠ lit.toNat →
      watchSize wvec' l = watchSize vs.watch_vec l ∧
      ∀ k < watchSize vs.watch_vec l,
        wstk'[watchOff wvec' l + k]? = vs.watch_stk[watchOff vs.watch_vec l + k]?) →
    (ok = true →
      lit.toNat < 2 * h.cur_vars.toNat ∧ (cnt.toNat = 1 ∨ cnt.toNat = 2) ∧
      watchSize wvec' lit.toNat = watchSize vs.watch_vec lit.toNat + cnt.toNat ∧
      (∀ k < watchSize vs.watch_vec lit.toNat,
        wstk'[watchOff wvec' lit.toNat + k]? =
          vs.watch_stk[watchOff vs.watch_vec lit.toNat + k]?) ∧
      wstk'[watchOff wvec' lit.toNat + watchSize vs.watch_vec lit.toNat]? = some w0 ∧
      (cnt.toNat = 2 →
        wstk'[watchOff wvec' lit.toNat + watchSize vs.watch_vec lit.toNat + 1]? = some w1)) →
    (ok = false →
      (lit.toNat < 2 * h.cur_vars.toNat →
        watchSize wvec' lit.toNat = watchSize vs.watch_vec lit.toNat ∧
        ∀ k < watchSize vs.watch_vec lit.toNat,
          wstk'[watchOff wvec' lit.toNat + k]? =
            vs.watch_stk[watchOff vs.watch_vec lit.toNat + k]?) ∧
      (2 * h.cur_vars.toNat ≤ lit.toNat ∨ (cnt.toNat ≠ 1 ∧ cnt.toNat ≠ 2) ∨
        (wvec' = vs.watch_vec ∧ wstk' = vs.watch_stk ∧ wlen' = h.wlen ∧
          wu' = h.wusable ∧ wsort' = vs.wsort) ∨ wu' = 0#64)) →
    (Eq (h'.At hp) ⋆ ArrSet h' watchPushArrs vs' ⋆ R) m' → Q (ok, ()) m'

public theorem wpush_ok_post {hp : BitVec 64} {h0 h2 : FullHdr} {vs0 vs2 : ArrVals}
    {R : Mem 64 → Prop} {lit w0 w1 cnt : BitVec 32} {Q : Post [.bool]}
    (hQ : WPushPost hp h0 vs0 R lit w0 w1 cnt Q)
    (hst : WatchPushState h0 h2 vs0 vs2)
    (hlit : lit.toNat < 2 * h0.cur_vars.toNat) (hc12 : cnt.toNat = 1 ∨ cnt.toNat = 2)
    (hw0 : cnt.toNat = 1 → w0 ≠ 0xFFFFFFFF#32)
    (hw1 : cnt.toNat = 2 → w0 ≠ 0xFFFFFFFF#32 ∧ w1 ≠ 0xFFFFFFFF#32)
    {dst : Nat} {wlen' wu' : BitVec 64} {wvec' wstk' wsort' : List (BitVec 32)} {m' : Mem 64}
    (hwlen'_bd : h2.wlen.toNat ≤ wlen'.toNat ∧ wlen'.toNat ≤ h0.wcap.toNat)
    (hdst1 : 1 ≤ dst)
    (hdst_le : dst + (watchSize vs2.watch_vec lit.toNat + cnt.toNat) ≤ wlen'.toNat)
    (hwv_len : wvec'.length = 4 * h0.max_vars.toNat)
    (hws_len : wstk'.length = h0.wcap.toNat) (hwso_len : wsort'.length = 2 * h0.max_vars.toNat)
    (hother_wv : ∀ j < 2 * h0.cur_vars.toNat, j ≠ lit.toNat →
      watchOff wvec' j = watchOff vs2.watch_vec j ∧
      watchSize wvec' j = watchSize vs2.watch_vec j)
    (hlit_off : watchOff wvec' lit.toNat = dst)
    (hlit_sz : watchSize wvec' lit.toNat = watchSize vs2.watch_vec lit.toNat + cnt.toNat)
    (hdisj : ∀ j < 2 * h0.cur_vars.toNat, j ≠ lit.toNat → 0 < watchSize vs2.watch_vec j →
      watchOff vs2.watch_vec j + watchSize vs2.watch_vec j ≤ dst ∨
      dst + (watchSize vs2.watch_vec lit.toNat + cnt.toNat) ≤ watchOff vs2.watch_vec j)
    (hother_st : ∀ j < 2 * h0.cur_vars.toNat, j ≠ lit.toNat →
      ∀ k < watchSize vs2.watch_vec j,
      wstk'[watchOff vs2.watch_vec j + k]? = vs2.watch_stk[watchOff vs2.watch_vec j + k]?)
    (hcopy : ∀ k < watchSize vs2.watch_vec lit.toNat,
      wstk'[dst + k]? = vs2.watch_stk[watchOff vs2.watch_vec lit.toNat + k]?)
    (hat0 : wstk'[dst + watchSize vs2.watch_vec lit.toNat]? = some w0)
    (hat1 : cnt.toNat = 2 → wstk'[dst + watchSize vs2.watch_vec lit.toNat + 1]? = some w1)
    (hm' : (Eq ((pushWatchHdr h0 wlen' wu').At hp) ⋆
      ArrSet (pushWatchHdr h0 wlen' wu') watchPushArrs (wpSet vs0 wvec' wstk' wsort') ⋆ R) m') :
    Q (true, ()) m' := by
  have hcv2 := hst.2.1; have hlit2 : lit.toNat < 2 * h2.cur_vars.toNat := hcv2 ▸ hlit
  have hlay2 := hst.2.2.2.2.1; have hpres := hst.2.2.2.2.2.1
  have hsz2 : watchSize vs2.watch_vec lit.toNat = watchSize vs0.watch_vec lit.toNat :=
    (hpres lit.toNat hlit).1
  have hne0 : w0 ≠ 0xFFFFFFFF#32 := by rcases hc12 with h | h; exact hw0 h; exact (hw1 h).1
  let h' := pushWatchHdr h0 wlen' wu'
  have hfields := pushWatchHdr_fields h0 wlen' wu'
  have hb' : WatchHdrBounds h' :=
    wt_watchHdrBounds_upd ((hst.1.symm).trans (wt_pushWatchHdr_cfgEq h0 wlen' wu'))
      (hfields.2.2.1.trans hcv2.symm) hst.2.2.1
      (by rw [hfields.1, hfields.2.2.2.2]; exact hwlen'_bd.2)
  have hl' : ArrLensOk h' watchPushArrs (wpSet vs0 wvec' wstk' wsort') :=
    wpArrLensOk vs0 (by rw [hfields.2.2.2.1]; exact hwv_len)
      (by rw [hfields.2.2.2.2]; exact hws_len) (by rw [hfields.2.2.2.1]; exact hwso_len)
  have hlay' : WatchStackLayout h'.cur_vars.toNat h'.wlen.toNat wvec' wstk' := by
    rw [hfields.2.2.1, hfields.1]
    refine ⟨fun l hl => ?_, fun l hl hp => ?_, fun l1 l2 h1 h2 hne hp1 hp2 => ?_,
      fun l hl k hk => ?_⟩
    · by_cases hll : l = lit.toNat
      · subst hll; rw [hlit_off, hlit_sz]; exact hdst_le
      · rw [(hother_wv l hl hll).1, (hother_wv l hl hll).2]
        exact Nat.le_trans (hlay2.bounds l (hcv2 ▸ hl)) hwlen'_bd.1
    · by_cases hll : l = lit.toNat
      · subst hll; rw [hlit_off]; exact hdst1
      · rw [(hother_wv l hl hll).2] at hp; rw [(hother_wv l hl hll).1]
        exact hlay2.pos_off l (hcv2 ▸ hl) hp
    · by_cases hl1 : l1 = lit.toNat
      · subst hl1; rw [(hother_wv l2 h2 hne.symm).2] at hp2
        rw [hlit_off, hlit_sz, (hother_wv l2 h2 hne.symm).1, (hother_wv l2 h2 hne.symm).2]
        exact (hdisj l2 h2 hne.symm hp2).symm
      · by_cases hl2 : l2 = lit.toNat
        · subst hl2; rw [(hother_wv l1 h1 hl1).2] at hp1
          rw [(hother_wv l1 h1 hl1).1, (hother_wv l1 h1 hl1).2, hlit_off, hlit_sz]
          exact hdisj l1 h1 hl1 hp1
        · rw [(hother_wv l1 h1 hl1).2] at hp1; rw [(hother_wv l2 h2 hl2).2] at hp2
          rw [(hother_wv l1 h1 hl1).1, (hother_wv l1 h1 hl1).2,
            (hother_wv l2 h2 hl2).1, (hother_wv l2 h2 hl2).2]
          exact hlay2.disjoint l1 l2 (hcv2 ▸ h1) (hcv2 ▸ h2) hne hp1 hp2
    · by_cases hll : l = lit.toNat
      · subst hll; rw [hlit_sz] at hk; rw [hlit_off]
        by_cases hks : k < watchSize vs2.watch_vec lit.toNat
        · rw [hcopy k hks]; exact hlay2.no_sentinel lit.toNat hlit2 k hks
        · by_cases hk0 : k = watchSize vs2.watch_vec lit.toNat
          · subst hk0; rw [hat0]; exact fun heq => hne0 (Option.some.inj heq)
          · have hc2 : cnt.toNat = 2 := by omega
            have hk1 : k = watchSize vs2.watch_vec lit.toNat + 1 := by omega
            subst hk1; rw [← Nat.add_assoc, hat1 hc2]
            exact fun heq => (hw1 hc2).2 (Option.some.inj heq)
      · rw [(hother_wv l hl hll).2] at hk; rw [(hother_wv l hl hll).1]
        rw [hother_st l hl hll k hk]; exact hlay2.no_sentinel l (hcv2 ▸ hl) k hk
  refine hQ true wvec' wstk' wsort' wlen' wu' m' hb' hl' hlay' (fun l hl hne => ?_)
    (fun _ => ⟨hlit, hc12, (by rw [hlit_sz, hsz2]),
      (fun k hk => by
        rw [hlit_off]; exact (hcopy k (hsz2 ▸ hk)).trans ((hpres lit.toNat hlit).2 k hk)),
      (by rw [hlit_off, ← hsz2]; exact hat0),
      (fun hc2 => by rw [hlit_off, ← hsz2]; exact hat1 hc2)⟩)
    (fun h => absurd h (by decide)) hm'
  have ⟨hp1, hp2⟩ := hpres l hl
  refine ⟨(hother_wv l hl hne).2.trans hp1, fun k hk => ?_⟩
  rw [(hother_wv l hl hne).1]; exact (hother_st l hl hne k (hp1 ▸ hk)).trans (hp2 k hk)

public theorem wpush_fail_post {hp : BitVec 64} {h0 : FullHdr} {vs0 : ArrVals}
    {R : Mem 64 → Prop} {lit w0 w1 cnt : BitVec 32} {Q : Post [.bool]}
    (hQ : WPushPost hp h0 vs0 R lit w0 w1 cnt Q)
    (wvec' wstk' wsort' : List (BitVec 32)) (wlen' wu' : BitVec 64) {m' : Mem 64}
    (hb' : WatchHdrBounds (pushWatchHdr h0 wlen' wu'))
    (hl' : ArrLensOk (pushWatchHdr h0 wlen' wu') watchPushArrs (wpSet vs0 wvec' wstk' wsort'))
    (hlay' : WatchStackLayout (pushWatchHdr h0 wlen' wu').cur_vars.toNat
      (pushWatchHdr h0 wlen' wu').wlen.toNat wvec' wstk')
    (hpres : WatchPresAll h0.cur_vars.toNat vs0.watch_vec vs0.watch_stk wvec' wstk')
    (hwhy : 2 * h0.cur_vars.toNat ≤ lit.toNat ∨ (cnt.toNat ≠ 1 ∧ cnt.toNat ≠ 2) ∨
      (wvec' = vs0.watch_vec ∧ wstk' = vs0.watch_stk ∧ wlen' = h0.wlen ∧
        wu' = h0.wusable ∧ wsort' = vs0.wsort) ∨ wu' = 0#64)
    (hm' : (Eq ((pushWatchHdr h0 wlen' wu').At hp) ⋆
      ArrSet (pushWatchHdr h0 wlen' wu') watchPushArrs (wpSet vs0 wvec' wstk' wsort') ⋆ R) m') :
    Q (false, ()) m' :=
  hQ false wvec' wstk' wsort' wlen' wu' m' hb' hl' hlay' (fun l hl _ => hpres l hl)
    (fun h => absurd h (by decide)) (fun _ => ⟨fun hlt => hpres lit.toNat hlt, hwhy⟩) hm'

private theorem wpush_wvec_set_sz {wv : List (BitVec 32)} {lit : Nat} (sz' : BitVec 32)
    (hwv2 : 2 * lit + 1 < wv.length) :
    let wv' := wv.set (2 * lit + 1) sz'
    wv'.length = wv.length ∧
    (∀ j, j ≠ lit → watchOff wv' j = watchOff wv j ∧ watchSize wv' j = watchSize wv j) ∧
    watchOff wv' lit = watchOff wv lit ∧ watchSize wv' lit = sz'.toNat :=
  ⟨List.length_set,
    fun _ hne => ⟨watchOff_set_size_other hne sz', watchSize_set_size_other hne sz'⟩,
    watchOff_set_size_self sz', watchSize_set_size_self hwv2 sz'⟩

private theorem wpush_wvec_set_off_sz {wv : List (BitVec 32)} {lit : Nat}
    (off' sz' : BitVec 32) (hwv1 : 2 * lit < wv.length) (hwv2 : 2 * lit + 1 < wv.length) :
    let wv' := (wv.set (2 * lit) off').set (2 * lit + 1) sz'
    wv'.length = wv.length ∧
    (∀ j, j ≠ lit → watchOff wv' j = watchOff wv j ∧ watchSize wv' j = watchSize wv j) ∧
    watchOff wv' lit = off'.toNat ∧ watchSize wv' lit = sz'.toNat := by
  have h1 := wvec_set_even_eq (wvec := wv) (l := lit) (v := off') hwv1
  have h2 := wvec_set_odd_eq (wvec := wv.set (2 * lit) off') (l := lit) (v := sz')
    (by simp [hwv2])
  exact ⟨by simp, fun j hne => ⟨by simp [watchOff, (h2 j).1, (h1 j).2.1 hne],
    by simp [watchSize, (h2 j).2.1 hne, (h1 j).1]⟩,
    by simp [watchOff, (h2 lit).1, (h1 lit).2.2], by simp [watchSize, (h2 lit).2.2]⟩

public theorem wpush_caseA_fin {hp : BitVec 64} {h0 h2 : FullHdr} {vs0 vs2 : ArrVals}
    {R : Mem 64 → Prop} {lit w0 w1 cnt : BitVec 32} {Q : Post [.bool]}
    (hQ : WPushPost hp h0 vs0 R lit w0 w1 cnt Q)
    (hst : WatchPushState h0 h2 vs0 vs2)
    (hlit : lit.toNat < 2 * h0.cur_vars.toNat) (hc12 : cnt.toNat = 1 ∨ cnt.toNat = 2)
    (hw0 : cnt.toNat = 1 → w0 ≠ 0xFFFFFFFF#32)
    (hw1 : cnt.toNat = 2 → w0 ≠ 0xFFFFFFFF#32 ∧ w1 ≠ 0xFFFFFFFF#32)
    (hs2_so : watchOff vs2.watch_vec lit.toNat = 0 ∨ watchSize vs2.watch_vec lit.toNat = 0)
    (hfit : h2.wlen.toNat + cnt.toNat ≤ h0.wcap.toNat)
    {wstk' wsort' : List (BitVec 32)} {wlen' wu' : BitVec 64} {m' : Mem 64}
    (hwlen'_eq : wlen'.toNat = h2.wlen.toNat + cnt.toNat)
    (hws_len : wstk'.length = h0.wcap.toNat) (hwso_len : wsort'.length = 2 * h0.max_vars.toNat)
    (hws_lt : ∀ i < h2.wlen.toNat, wstk'[i]? = vs2.watch_stk[i]?)
    (hat0 : wstk'[h2.wlen.toNat]? = some w0)
    (hat1 : cnt.toNat = 2 → wstk'[h2.wlen.toNat + 1]? = some w1)
    (wvec' : List (BitVec 32))
    (hwvec'_eq : wvec' = (vs2.watch_vec.set (2 * lit.toNat) (BitVec.ofNat 32 h2.wlen.toNat)).set
      (2 * lit.toNat + 1) cnt)
    (hm' : (Eq ((pushWatchHdr h0 wlen' wu').At hp) ⋆
      ArrSet (pushWatchHdr h0 wlen' wu') watchPushArrs (wpSet vs0 wvec' wstk' wsort') ⋆ R) m') :
    Q (true, ()) m' := by
  have hcv2 := hst.2.1; have hlit2 : lit.toNat < 2 * h2.cur_vars.toNat := hcv2 ▸ hlit
  have hlay2 := hst.2.2.2.2.1; have hb2 := hst.2.2.1
  have hl2 := hst.2.2.2.1
  have hsz0 : watchSize vs2.watch_vec lit.toNat = 0 := by
    rcases hs2_so with h0 | h0
    · by_cases hne : watchSize vs2.watch_vec lit.toNat = 0; exact hne
      have hp := hlay2.pos_off lit.toNat hlit2 (Nat.pos_of_ne_zero hne); omega
    · exact h0
  have hwv_len2 := wt_arrLensOk_watch_vec hl2
  have hcv_le2 := hb2.cur_vars_le
  have hwc_lt32 := wt_watchHdrBounds_wcap_lt32 hb2
  have hwc_eq := cfgEq_wcap hst.1; have hmv_eq := cfgEq_max_vars hst.1
  have hwlen_le2 : h2.wlen.toNat ≤ h0.wcap.toNat := by rw [← hwc_eq]; exact hb2.wlen_le
  have hwlen2_32 : h2.wlen.toNat < 2 ^ 32 := by have := hb2.wlen_le; omega
  have hwv1 : 2 * lit.toNat < vs2.watch_vec.length := by omega
  have hwv2 : 2 * lit.toNat + 1 < vs2.watch_vec.length := by omega
  obtain ⟨hwv'_len, hoth_w, hoff_w, hsz_w⟩ :=
    wpush_wvec_set_off_sz (BitVec.ofNat 32 h2.wlen.toNat) cnt hwv1 hwv2
  subst hwvec'_eq
  refine wpush_ok_post hQ hst hlit hc12 hw0 hw1
    ⟨by rw [hwlen'_eq]; omega, by rw [hwlen'_eq]; exact hfit⟩
    hst.2.2.2.2.2.2 (by rw [hwlen'_eq, hsz0]; omega)
    (by rw [hwv'_len, hwv_len2, hmv_eq])
    hws_len hwso_len (fun j _ hne => hoth_w j hne)
    (by rw [hoff_w, wt_bv32_ofNat hwlen2_32]) (by rw [hsz_w, hsz0, Nat.zero_add])
    (fun j hj _ _ => Or.inl (hlay2.bounds j (hcv2 ▸ hj)))
    (fun j hj _ k hk => hws_lt _
      (Nat.lt_of_lt_of_le (Nat.add_lt_add_left hk _) (hlay2.bounds j (hcv2 ▸ hj))))
    (fun k hk => absurd hk (by omega)) (by rwa [hsz0, Nat.add_zero])
    (fun hc2 => by rw [hsz0, Nat.add_zero]; exact hat1 hc2) hm'

public theorem wpush_caseB_fin {hp : BitVec 64} {h0 h2 : FullHdr} {vs0 vs2 : ArrVals}
    {R : Mem 64 → Prop} {lit w0 w1 cnt : BitVec 32} {Q : Post [.bool]}
    (hQ : WPushPost hp h0 vs0 R lit w0 w1 cnt Q)
    (hst : WatchPushState h0 h2 vs0 vs2)
    (hlit : lit.toNat < 2 * h0.cur_vars.toNat) (hc12 : cnt.toNat = 1 ∨ cnt.toNat = 2)
    (hw0 : cnt.toNat = 1 → w0 ≠ 0xFFFFFFFF#32)
    (hw1 : cnt.toNat = 2 → w0 ≠ 0xFFFFFFFF#32 ∧ w1 ≠ 0xFFFFFFFF#32)
    (hoff1 : 1 ≤ watchOff vs2.watch_vec lit.toNat)
    (hend : watchOff vs2.watch_vec lit.toNat + watchSize vs2.watch_vec lit.toNat = h2.wlen.toNat)
    (hfit : h2.wlen.toNat + cnt.toNat ≤ h0.wcap.toNat)
    {wstk' wsort' : List (BitVec 32)} {wlen' wu' : BitVec 64} {m' : Mem 64}
    (hwlen'_eq : wlen'.toNat = h2.wlen.toNat + cnt.toNat)
    (hws_len : wstk'.length = h0.wcap.toNat) (hwso_len : wsort'.length = 2 * h0.max_vars.toNat)
    (hws_lt : ∀ i < h2.wlen.toNat, wstk'[i]? = vs2.watch_stk[i]?)
    (hat0 : wstk'[h2.wlen.toNat]? = some w0)
    (hat1 : cnt.toNat = 2 → wstk'[h2.wlen.toNat + 1]? = some w1)
    (wvec' : List (BitVec 32))
    (hwvec'_eq : wvec' = vs2.watch_vec.set (2 * lit.toNat + 1)
      (BitVec.ofNat 32 (watchSize vs2.watch_vec lit.toNat + cnt.toNat)))
    (hm' : (Eq ((pushWatchHdr h0 wlen' wu').At hp) ⋆
      ArrSet (pushWatchHdr h0 wlen' wu') watchPushArrs (wpSet vs0 wvec' wstk' wsort') ⋆ R) m') :
    Q (true, ()) m' := by
  have hcv2 := hst.2.1; have hlit2 : lit.toNat < 2 * h2.cur_vars.toNat := hcv2 ▸ hlit
  have hlay2 := hst.2.2.2.2.1; have hb2 := hst.2.2.1; have hl2 := hst.2.2.2.1
  have hwv_len2 := wt_arrLensOk_watch_vec hl2
  have hcv_le2 := hb2.cur_vars_le; have hwc_lt32 := wt_watchHdrBounds_wcap_lt32 hb2
  have hwc_eq := cfgEq_wcap hst.1; have hmv_eq := cfgEq_max_vars hst.1
  have hb_lit := hlay2.bounds lit.toNat hlit2
  have hcnt_le2 : cnt.toNat ≤ 2 := by rcases hc12 with h | h <;> omega
  have hwv2 : 2 * lit.toNat + 1 < vs2.watch_vec.length := by omega
  have hsz32 : watchSize vs2.watch_vec lit.toNat + cnt.toNat < 2 ^ 32 := by
    have hwc0 : h0.wcap.toNat < 2 ^ 32 := hwc_eq ▸ hwc_lt32; omega
  obtain ⟨hwv'_len, hoth_w, hoff_w, hsz_w⟩ :=
    wpush_wvec_set_sz (BitVec.ofNat 32 (watchSize vs2.watch_vec lit.toNat + cnt.toNat)) hwv2
  subst hwvec'_eq
  refine wpush_ok_post hQ hst hlit hc12 hw0 hw1
    ⟨by rw [hwlen'_eq]; omega, by rw [hwlen'_eq]; exact hfit⟩
    hoff1 (by rw [hwlen'_eq]; omega)
    (by rw [hwv'_len, hwv_len2, hmv_eq])
    hws_len hwso_len (fun j _ hne => hoth_w j hne) hoff_w
    (by rw [hsz_w, wt_bv32_ofNat hsz32]) ?_
    (fun j hj _ k hk => hws_lt _
      (Nat.lt_of_lt_of_le (Nat.add_lt_add_left hk _) (hlay2.bounds j (hcv2 ▸ hj))))
    (fun k hk => hws_lt _ (by omega)) (by rw [hend]; exact hat0)
    (fun hc2 => by rw [hend]; exact hat1 hc2) hm'
  · intro j hj hne hpj; have hb := hlay2.bounds j (hcv2 ▸ hj)
    by_cases hszp : 0 < watchSize vs2.watch_vec lit.toNat
    · rcases hlay2.disjoint j lit.toNat (hcv2 ▸ hj) hlit2 hne hpj hszp with h | h
      · exact Or.inl h
      · omega
    · exact Or.inl (by omega)

public theorem wpush_caseC_fin {hp : BitVec 64} {h0 h2 : FullHdr} {vs0 vs2 : ArrVals}
    {R : Mem 64 → Prop} {lit w0 w1 cnt : BitVec 32} {Q : Post [.bool]}
    (hQ : WPushPost hp h0 vs0 R lit w0 w1 cnt Q)
    (hst : WatchPushState h0 h2 vs0 vs2)
    (hlit : lit.toNat < 2 * h0.cur_vars.toNat) (hc12 : cnt.toNat = 1 ∨ cnt.toNat = 2)
    (hw0 : cnt.toNat = 1 → w0 ≠ 0xFFFFFFFF#32)
    (hw1 : cnt.toNat = 2 → w0 ≠ 0xFFFFFFFF#32 ∧ w1 ≠ 0xFFFFFFFF#32)
    (hoff1 : 1 ≤ watchOff vs2.watch_vec lit.toNat)
    (hend_le : watchOff vs2.watch_vec lit.toNat + watchSize vs2.watch_vec lit.toNat + cnt.toNat ≤
      h2.wlen.toNat)
    (hsent : ∀ k < cnt.toNat,
      vs2.watch_stk[watchOff vs2.watch_vec lit.toNat + watchSize vs2.watch_vec lit.toNat + k]? =
        some 0xFFFFFFFF#32)
    {wstk' wsort' : List (BitVec 32)} {wu' : BitVec 64} {m' : Mem 64}
    (hws_len : wstk'.length = h0.wcap.toNat) (hwso_len : wsort'.length = 2 * h0.max_vars.toNat)
    (hws_out : ∀ i, i < watchOff vs2.watch_vec lit.toNat + watchSize vs2.watch_vec lit.toNat ∨
      watchOff vs2.watch_vec lit.toNat + watchSize vs2.watch_vec lit.toNat + cnt.toNat ≤ i →
      wstk'[i]? = vs2.watch_stk[i]?)
    (hat0 : wstk'[watchOff vs2.watch_vec lit.toNat + watchSize vs2.watch_vec lit.toNat]? = some w0)
    (hat1 : cnt.toNat = 2 →
      wstk'[watchOff vs2.watch_vec lit.toNat + watchSize vs2.watch_vec lit.toNat + 1]? = some w1)
    (wvec' : List (BitVec 32))
    (hwvec'_eq : wvec' = vs2.watch_vec.set (2 * lit.toNat + 1)
      (BitVec.ofNat 32 (watchSize vs2.watch_vec lit.toNat + cnt.toNat)))
    (hm' : (Eq ((pushWatchHdr h0 h2.wlen wu').At hp) ⋆
      ArrSet (pushWatchHdr h0 h2.wlen wu') watchPushArrs (wpSet vs0 wvec' wstk' wsort') ⋆ R) m') :
    Q (true, ()) m' := by
  have hcv2 := hst.2.1; have hlit2 : lit.toNat < 2 * h2.cur_vars.toNat := hcv2 ▸ hlit
  have hlay2 := hst.2.2.2.2.1; have hb2 := hst.2.2.1; have hl2 := hst.2.2.2.1
  have hwv_len2 := wt_arrLensOk_watch_vec hl2
  have hcv_le2 := hb2.cur_vars_le; have hwc_lt32 := wt_watchHdrBounds_wcap_lt32 hb2
  have hwc_eq := cfgEq_wcap hst.1; have hmv_eq := cfgEq_max_vars hst.1
  have hwlen_le2 : h2.wlen.toNat ≤ h0.wcap.toNat := by rw [← hwc_eq]; exact hb2.wlen_le
  have hb_lit := hlay2.bounds lit.toNat hlit2
  have hcnt_le2 : cnt.toNat ≤ 2 := by rcases hc12 with h | h <;> omega
  have hwv2 : 2 * lit.toNat + 1 < vs2.watch_vec.length := by omega
  have hsz32 : watchSize vs2.watch_vec lit.toNat + cnt.toNat < 2 ^ 32 := by
    have hwc0 : h0.wcap.toNat < 2 ^ 32 := hwc_eq ▸ hwc_lt32; omega
  obtain ⟨hwv'_len, hoth_w, hoff_w, hsz_w⟩ :=
    wpush_wvec_set_sz (BitVec.ofNat 32 (watchSize vs2.watch_vec lit.toNat + cnt.toNat)) hwv2
  subst hwvec'_eq
  have hdisj_sent := wpush_sentinel_range_disjoint hlay2
    (dst := watchOff vs2.watch_vec lit.toNat + watchSize vs2.watch_vec lit.toNat) (len := cnt.toNat)
    (by omega) (fun off hlo hhi => by
      have := hsent (off - (watchOff vs2.watch_vec lit.toNat + watchSize vs2.watch_vec lit.toNat))
        (by omega)
      rwa [show watchOff vs2.watch_vec lit.toNat + watchSize vs2.watch_vec lit.toNat +
        (off - (watchOff vs2.watch_vec lit.toNat + watchSize vs2.watch_vec lit.toNat)) =
        off by omega] at this)
  have hdisj : ∀ j < 2 * h0.cur_vars.toNat, j ≠ lit.toNat → 0 < watchSize vs2.watch_vec j →
      watchOff vs2.watch_vec j + watchSize vs2.watch_vec j ≤ watchOff vs2.watch_vec lit.toNat ∨
      watchOff vs2.watch_vec lit.toNat + (watchSize vs2.watch_vec lit.toNat + cnt.toNat) ≤
        watchOff vs2.watch_vec j := by
    intro j hj hne hpj
    rcases hdisj_sent j (hcv2 ▸ hj) hpj with hs1 | hs2
    · by_cases hszp : 0 < watchSize vs2.watch_vec lit.toNat
      · rcases hlay2.disjoint j lit.toNat (hcv2 ▸ hj) hlit2 hne hpj hszp with h1 | h2
        · exact Or.inl h1
        · omega
      · have hsz0 : watchSize vs2.watch_vec lit.toNat = 0 := Nat.eq_zero_of_not_pos hszp
        exact Or.inl (by omega)
    · exact Or.inr (by omega)
  refine wpush_ok_post hQ hst hlit hc12 hw0 hw1
    ⟨Nat.le_refl _, hwlen_le2⟩ hoff1 (by omega)
    (by rw [hwv'_len, hwv_len2, hmv_eq])
    hws_len hwso_len (fun j _ hne => hoth_w j hne) hoff_w
    (by rw [hsz_w, wt_bv32_ofNat hsz32]) hdisj
    (fun j hj hne k hk => by
      by_cases hpj : 0 < watchSize vs2.watch_vec j
      · rcases hdisj j hj hne hpj with h1 | h2 <;> exact hws_out _ (by omega)
      · exact absurd hk (by omega))
    (fun k hk => hws_out _ (Or.inl (by omega))) hat0 hat1 hm'

/-- Loop invariant for relocating `lit`'s existing watch slice from `off` to `dst = wlen`. -/
@[expose] public def RelocCopyInv (cv wlen : Nat) (wvec0 wstk0 : List (BitVec 32))
    (lit k : Nat) (wstk : List (BitVec 32)) : Prop :=
  let off := watchOff wvec0 lit
  let sz := watchSize wvec0 lit
  wstk.length = wstk0.length ∧
  (∀ j < 2 * cv, j ≠ lit → ∀ i < watchSize wvec0 j,
    wstk[watchOff wvec0 j + i]? = wstk0[watchOff wvec0 j + i]?) ∧
  (∀ i < k, wstk[wlen + i]? = wstk0[off + i]?) ∧
  (∀ i, k ≤ i → i < sz → wstk[off + i]? = wstk0[off + i]?) ∧
  (∀ i < k, wstk[off + i]? = some 0xFFFFFFFF#32)

public theorem wpush_reloc_init (cv wlen : Nat) (wvec0 wstk0 : List (BitVec 32)) (lit : Nat) :
    RelocCopyInv cv wlen wvec0 wstk0 lit 0 wstk0 :=
  ⟨rfl, fun _ _ _ _ _ => rfl, fun _ h => absurd h (Nat.not_lt_zero _),
    fun _ _ _ => rfl, fun _ h => absurd h (Nat.not_lt_zero _)⟩

public theorem wpush_reloc_step {cv wlen lit k : Nat} {wvec0 wstk0 wstk : List (BitVec 32)}
    (hlay : WatchStackLayout cv wlen wvec0 wstk0) (hwlen_le : wlen ≤ wstk0.length)
    (hlit : lit < 2 * cv) (hk : k < watchSize wvec0 lit)
    (hinv : RelocCopyInv cv wlen wvec0 wstk0 lit k wstk)
    (hfit : wlen + k < wstk.length) :
    let off := watchOff wvec0 lit
    let v := (wstk[off + k]?).getD 0#32
    let wstk' := (wstk.set (wlen + k) v).set (off + k) 0xFFFFFFFF#32
    RelocCopyInv cv wlen wvec0 wstk0 lit (k + 1) wstk' := by
  intro off v wstk'
  obtain ⟨hlen, hoth, hcp, hrem, hclr⟩ := hinv
  have hb_lit := hlay.bounds lit hlit
  have hoff_lt : off + k < wstk.length := by change watchOff wvec0 lit + k < wstk.length; omega
  have hne_idx : wlen + k ≠ off + k := by change wlen + k ≠ watchOff wvec0 lit + k; omega
  have hv_eq : some v = wstk0[off + k]? := by
    dsimp only [v]
    rw [List.getElem?_eq_getElem hoff_lt, Option.getD_some,
      ← hrem k (Nat.le_refl k) hk, List.getElem?_eq_getElem hoff_lt]
  have hcomm : wstk' = (wstk.set (off + k) 0xFFFFFFFF#32).set (wlen + k) v := by
    rw [List.set_comm]; omega
  rw [hcomm]
  have hlen1 : (wstk.set (off + k) 0xFFFFFFFF#32).length = wstk.length := List.length_set
  refine ⟨by simp [hlen], ?_, ?_, ?_, ?_⟩
  · intro j hj hne i hi
    have hb_j := hlay.bounds j hj
    have hd := hlay.disjoint j lit hj hlit hne (by omega) (by omega)
    have hne1 : watchOff wvec0 j + i ≠ wlen + k := by omega
    have hne2 : watchOff wvec0 j + i ≠ off + k := by
      change watchOff wvec0 j + i ≠ watchOff wvec0 lit + k; rcases hd with h | h <;> omega
    rw [List.getElem?_set_ne (Ne.symm hne1), List.getElem?_set_ne (Ne.symm hne2)]
    exact hoth j hj hne i hi
  · intro i hi; by_cases hik : i = k
    · subst hik; rw [List.getElem?_set_self (by rw [hlen1]; exact hfit), ← hv_eq]
    · have hne1 : wlen + i ≠ wlen + k := by omega
      have hne2 : wlen + i ≠ off + k := by change wlen + i ≠ watchOff wvec0 lit + k; omega
      rw [List.getElem?_set_ne (Ne.symm hne1), List.getElem?_set_ne (Ne.symm hne2)]
      exact hcp i (by omega)
  · intro i hlo hhi
    have hne1 : off + i ≠ wlen + k := by change watchOff wvec0 lit + i ≠ wlen + k; omega
    have hne2 : off + i ≠ off + k := by
      change watchOff wvec0 lit + i ≠ watchOff wvec0 lit + k; omega
    rw [List.getElem?_set_ne (Ne.symm hne1), List.getElem?_set_ne (Ne.symm hne2)]
    exact hrem i (by omega) hhi
  · intro i hi; by_cases hik : i = k
    · subst hik; rw [List.getElem?_set_ne hne_idx, List.getElem?_set_self hoff_lt]
    · have hne1 : off + i ≠ wlen + k := by change watchOff wvec0 lit + i ≠ wlen + k; omega
      have hne2 : off + i ≠ off + k := by
        change watchOff wvec0 lit + i ≠ watchOff wvec0 lit + k; omega
      rw [List.getElem?_set_ne (Ne.symm hne1), List.getElem?_set_ne (Ne.symm hne2)]
      exact hclr i (by omega)

public theorem wpush_reloc_fin {hp : BitVec 64} {h0 h2 : FullHdr} {vs0 vs2 : ArrVals}
    {R : Mem 64 → Prop} {lit w0 w1 cnt : BitVec 32} {Q : Post [.bool]}
    (hQ : WPushPost hp h0 vs0 R lit w0 w1 cnt Q)
    (hst : WatchPushState h0 h2 vs0 vs2)
    (hlit : lit.toNat < 2 * h0.cur_vars.toNat) (hc12 : cnt.toNat = 1 ∨ cnt.toNat = 2)
    (hw0 : cnt.toNat = 1 → w0 ≠ 0xFFFFFFFF#32)
    (hw1 : cnt.toNat = 2 → w0 ≠ 0xFFFFFFFF#32 ∧ w1 ≠ 0xFFFFFFFF#32)
    {ncap : Nat} (hsz_cnt : watchSize vs2.watch_vec lit.toNat + cnt.toNat ≤ ncap)
    (hfit : h2.wlen.toNat + ncap ≤ h0.wcap.toNat)
    {wstk_cp wstk' wsort' : List (BitVec 32)} {wlen' wu' : BitVec 64} {m' : Mem 64}
    (hwlen'_eq : wlen'.toNat = h2.wlen.toNat + ncap)
    (hinv : RelocCopyInv h2.cur_vars.toNat h2.wlen.toNat vs2.watch_vec vs2.watch_stk
      lit.toNat (watchSize vs2.watch_vec lit.toNat) wstk_cp)
    (hws_len : wstk'.length = h0.wcap.toNat) (hwso_len : wsort'.length = 2 * h0.max_vars.toNat)
    (hws_lt : ∀ i < h2.wlen.toNat + watchSize vs2.watch_vec lit.toNat, wstk'[i]? = wstk_cp[i]?)
    (hat0 : wstk'[h2.wlen.toNat + watchSize vs2.watch_vec lit.toNat]? = some w0)
    (hat1 : cnt.toNat = 2 →
      wstk'[h2.wlen.toNat + watchSize vs2.watch_vec lit.toNat + 1]? = some w1)
    (wvec' : List (BitVec 32))
    (hwvec'_eq : wvec' = (vs2.watch_vec.set (2 * lit.toNat) (BitVec.ofNat 32 h2.wlen.toNat)).set
      (2 * lit.toNat + 1) (BitVec.ofNat 32 (watchSize vs2.watch_vec lit.toNat + cnt.toNat)))
    (hm' : (Eq ((pushWatchHdr h0 wlen' wu').At hp) ⋆
      ArrSet (pushWatchHdr h0 wlen' wu') watchPushArrs (wpSet vs0 wvec' wstk' wsort') ⋆ R) m') :
    Q (true, ()) m' := by
  have hcv2 := hst.2.1; have hlit2 : lit.toNat < 2 * h2.cur_vars.toNat := hcv2 ▸ hlit
  have hlay2 := hst.2.2.2.2.1; have hb2 := hst.2.2.1; have hl2 := hst.2.2.2.1
  obtain ⟨_, hoth_cp, hcp_cp, _, _⟩ := hinv
  have hwv_len2 := wt_arrLensOk_watch_vec hl2
  have hcv_le2 := hb2.cur_vars_le; have hwc_lt32 := wt_watchHdrBounds_wcap_lt32 hb2
  have hwc_eq := cfgEq_wcap hst.1; have hmv_eq := cfgEq_max_vars hst.1
  have hwlen_le2 : h2.wlen.toNat ≤ h0.wcap.toNat := by rw [← hwc_eq]; exact hb2.wlen_le
  have hwlen2_32 : h2.wlen.toNat < 2 ^ 32 := by have := hb2.wlen_le; omega
  have hb_lit := hlay2.bounds lit.toNat hlit2
  have hcnt_le2 : cnt.toNat ≤ 2 := by rcases hc12 with h | h <;> omega
  have hwv1 : 2 * lit.toNat < vs2.watch_vec.length := by omega
  have hwv2 : 2 * lit.toNat + 1 < vs2.watch_vec.length := by omega
  have hsz32 : watchSize vs2.watch_vec lit.toNat + cnt.toNat < 2 ^ 32 := by
    have hwc0 : h0.wcap.toNat < 2 ^ 32 := hwc_eq ▸ hwc_lt32; omega
  obtain ⟨hwv'_len, hoth_w, hoff_w, hsz_w⟩ :=
    wpush_wvec_set_off_sz (BitVec.ofNat 32 h2.wlen.toNat)
      (BitVec.ofNat 32 (watchSize vs2.watch_vec lit.toNat + cnt.toNat)) hwv1 hwv2
  subst hwvec'_eq
  refine wpush_ok_post hQ hst hlit hc12 hw0 hw1
    ⟨by rw [hwlen'_eq]; omega, by rw [hwlen'_eq]; exact hfit⟩
    hst.2.2.2.2.2.2 (by rw [hwlen'_eq]; omega)
    (by rw [hwv'_len, hwv_len2, hmv_eq])
    hws_len hwso_len (fun j _ hne => hoth_w j hne)
    (by rw [hoff_w, wt_bv32_ofNat hwlen2_32])
    (by rw [hsz_w, wt_bv32_ofNat hsz32])
    (fun j hj _ _ => Or.inl (hlay2.bounds j (hcv2 ▸ hj)))
    (fun j hj hne k hk =>
      (hws_lt _ (by have := hlay2.bounds j (hcv2 ▸ hj); omega)).trans
        (hoth_cp j (hcv2 ▸ hj) hne k hk))
    (fun k hk => (hws_lt _ (Nat.add_lt_add_left hk _)).trans (hcp_cp k hk)) hat0 hat1 hm'

end LeanQbe.T.Examples.Kissat.Proofs.Watch
