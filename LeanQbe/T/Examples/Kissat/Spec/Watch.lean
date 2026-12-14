/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Watch.Base
public import LeanQbe.T.Logic.CanonicalEnv

/-!
# Canonical Upward-Only Specification Module for `Watch` (`Spec.Watch`)

Coalesced specification module defining `Watch` contracts and `specs` matching `Src.Watch.fns`
1-to-1 (`0` `Src.*` imports, `0` `Proof.*` imports).
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Spec.Watch

open LeanQbe.T
open LeanQbe.T.Examples.Kissat.Spec.Dense
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Ref

/-- Small-footprint (`3`-array) specification of `kissat_push_watch(h, lit, w0, w1, cnt)`. -/
@[expose] def pushWatchSpec : Spec [i64, i32, i32, i32, i32] [.bool] :=
  fun (hp, lit, w0, w1, cnt, ()) m Q _ => PushWatchBody hp lit w0 w1 cnt m Q

/-- Small-footprint (`2`-array, read-only) specification of `kissat_has_binary(h, a, b)`:
scans the shorter watch slice of `a` / `b` under `ModeWatchesInv`, returning `true` only when
`a, b < 2 * cur_vars`, `a ≠ b`, `a ≠ b ^^^ 1`, and `F_cur ⊨ [a, b]`. -/
@[expose] def hasBinarySpec : Spec [i64, i32, i32] [.bool] :=
  fun (hp, a, b, ()) m Q _ =>
    ∃ (h : FullHdr) (F_cur : List (List Nat)) (alen : Nat) (ar : List (BitVec 32))
      (vs : ArrVals) (R : Mem 64 → Prop),
      WatchHdrBounds h ∧
      ArrLensOk h watchBaseArrs vs ∧
      ModeWatchesInv F_cur h.cur_vars.toNat alen h.wlen.toNat h.dense_mode ar
        vs.watch_vec vs.watch_stk ∧
      (Eq (h.At hp) ⋆ ArrSet h watchBaseArrs vs ⋆ R) m ∧
      ∀ ok : Bool,
        (ok = true →
          a.toNat < 2 * h.cur_vars.toNat ∧
          b.toNat < 2 * h.cur_vars.toNat ∧
          a ≠ b ∧
          a ≠ b ^^^ 1#32 ∧
          (cnfOfClauses F_cur).EntailsClause (cnfClause [a.toNat, b.toNat])) →
        Q (ok, ()) m

/-- Small-footprint (`4`-array, read-only) specification of `kissat_has_ternary(h, a, b, c)`:
scans the shortest watch list among `a, b, c` at level 0 and returns `true` only when a live
non-satisfied clause witnesses `F_cur ⊨ [a, b, c]` for distinct `a, b, c`. -/
@[expose] def hasTernarySpec : Spec [i64, i32, i32, i32] [.bool] :=
  fun (hp, a, b, cl, ()) m Q _ =>
    ∃ (h : FullHdr) (F_cur : List (List Nat)) (vs : ArrVals) (R : Mem 64 → Prop),
      WatchArenaBounds h ∧
      ArrLensOk h hasTernaryArrs vs ∧
      ArenaClausesInv F_cur h.cur_vars.toNat h.arena_len.toNat vs.arena ∧
      ArenaVarsNodup h.arena_len.toNat vs.arena ∧
      ModeWatchesInv F_cur h.cur_vars.toNat h.arena_len.toNat h.wlen.toNat h.dense_mode
        vs.arena vs.watch_vec vs.watch_stk ∧
      WatchLevel0ValsSound F_cur h.cur_vars.toNat vs.values ∧
      a.toNat < 2 * h.cur_vars.toNat ∧
      (Eq (h.At hp) ⋆ ArrSet h hasTernaryArrs vs ⋆ R) m ∧
      ∀ ok : Bool,
        (ok = true →
          a ≠ b → a ≠ cl → b ≠ cl →
          (cnfOfClauses F_cur).EntailsClause (cnfClause [a.toNat, b.toNat, cl.toNat])) →
        Q (ok, ()) m

/-- Small-footprint (`3`-array) universal specification of `kissat_factor_flush_large(h)`:
strips all non-binary words (`(w0 &&& 0x80000000#32) = 0#32`) from every literal's watch slice,
defragmenting if needed, preserving `WatchStackLayout` and guaranteeing that every surviving
watch word in `l`'s slice is a non-sentinel binary watch present in `l`'s input slice. -/
@[expose] def factorFlushLargeSpec : Spec [i64] [] :=
  fun (hp, ()) m Q _ =>
    ∃ (h : FullHdr) (vs : ArrVals) (R : Mem 64 → Prop),
      WatchHdrBounds h ∧
      ArrLensOk h watchPushArrs vs ∧
      WatchStackLayout h.cur_vars.toNat h.wlen.toNat vs.watch_vec vs.watch_stk ∧
      (Eq (h.At hp) ⋆ ArrSet h watchPushArrs vs ⋆ R) m ∧
      ∀ (wvec' wstk' wsort' : List (BitVec 32)) (wlen' wu' : BitVec 64) (m' : Mem 64),
        let h' := factorFlushHdr h wlen' wu'
        let vs' := ((vs.set .watch_vec wvec').set .watch_stk wstk').set .wsort wsort'
        WatchHdrBounds h' →
        ArrLensOk h' watchPushArrs vs' →
        WatchStackLayout h'.cur_vars.toNat h'.wlen.toNat wvec' wstk' →
        (∀ l < 2 * h'.cur_vars.toNat, ∀ k < watchSize wvec' l,
          ∃ w0, wstk'[watchOff wvec' l + k]? = some w0 ∧
            (w0 &&& 0x80000000#32) ≠ 0#32 ∧ w0 ≠ 0xFFFFFFFF#32 ∧
            ∃ k0 < watchSize vs.watch_vec l,
              vs.watch_stk[watchOff vs.watch_vec l + k0]? = some w0) →
        (Eq (h'.At hp) ⋆ ArrSet h' watchPushArrs vs' ⋆ R) m' →
        Q () m'

/-- Specification of `kissat_vector_sift(wvec, ws, start, n)`: restores `WsortMaxHeap` on
`ws[start ..< n)` keyed by `watchOff wvec`, preserving `ws.Perm` outside `[start, n)`. -/
@[expose] def vectorSiftSpec : Spec [i64, i64, i64, i64] [] :=
  fun (wvec_ptr, ws_ptr, start, n, ()) m Q _ =>
    ∃ (nlits : Nat) (wvec ws : List (BitVec 32)) (R : Mem 64 → Prop),
      2 * nlits ≤ wvec.length ∧
      start.toNat < n.toNat ∧
      n.toNat < 2 ^ 62 ∧
      n.toNat ≤ ws.length ∧
      (∀ i < n.toNat, (ws[i]?.getD 0#32).toNat < nlits) ∧
      WsortMaxHeap wvec ws (start.toNat + 1) n.toNat ∧
      (array (t := i32) wvec_ptr wvec ⋆ array (t := i32) ws_ptr ws ⋆ R) m ∧
      ∀ (ws' : List (BitVec 32)) (m' : Mem 64),
        ws'.length = ws.length →
        ws'.Perm ws →
        (∀ i, i < start.toNat ∨ n.toNat ≤ i → ws'[i]? = ws[i]?) →
        WsortMaxHeap wvec ws' start.toNat n.toNat →
        (array (t := i32) wvec_ptr wvec ⋆ array (t := i32) ws_ptr ws' ⋆ R) m' →
        Q () m'

/-- Specification of `kissat_vector_radix_sort(wvec, ws, tmp, cnt, n, max_off)`: sorts
`ws[0 ..< n)` in non-decreasing order of `watchOff wvec (wsVal ws j)` using auxiliary
`tmp` and `cnt` (`256` entries) buffers, preserving `ws[n ..)`. -/
@[expose] def vectorRadixSortSpec : Spec [i64, i64, i64, i64, i64, i64] [] :=
  fun (wvec_ptr, ws_ptr, tmp_ptr, cnt_ptr, n, max_off, ()) m Q _ =>
    ∃ (wvec ws tmp cnt : List (BitVec 32)) (R : Mem 64 → Prop),
      n.toNat ≤ ws.length ∧
      n.toNat ≤ tmp.length ∧
      256 ≤ cnt.length ∧
      n.toNat < 2 ^ 31 ∧
      max_off.toNat < 2 ^ 32 ∧
      (∀ j < n.toNat, 2 * wsVal ws j + 1 < wvec.length ∧
        watchOff wvec (wsVal ws j) ≤ max_off.toNat) ∧
      (array (t := i32) wvec_ptr wvec ⋆ array (t := i32) ws_ptr ws ⋆
        array (t := i32) tmp_ptr tmp ⋆ array (t := i32) cnt_ptr cnt ⋆ R) m ∧
      ∀ (ws' tmp' cnt' : List (BitVec 32)) (m' : Mem 64),
        ws'.length = ws.length →
        tmp'.length = tmp.length →
        cnt'.length = cnt.length →
        (ws'.take n.toNat).Perm (ws.take n.toNat) →
        SortedRange (watchOff wvec) ws' 0 n.toNat →
        (∀ i, n.toNat ≤ i → ws'[i]? = ws[i]?) →
        (array (t := i32) wvec_ptr wvec ⋆ array (t := i32) ws_ptr ws' ⋆
          array (t := i32) tmp_ptr tmp' ⋆ array (t := i32) cnt_ptr cnt' ⋆ R) m' →
        Q () m'

/-- Small-footprint (`3`-array) specification of `kissat_defrag_vectors_impl(h)`: compacts
live watch slices into `watch_stk[1 .. wlen')`, zeroes `wusable`, preserves `WatchStackLayout`
and all slice contents, and frames all arrays outside `watchPushArrs`. -/
@[expose] def defragVectorsImplSpec : Spec [i64] [] :=
  fun (hp, ()) m Q _ =>
    ∃ (h : FullHdr) (vs : ArrVals) (R : Mem 64 → Prop),
      WatchHdrBounds h ∧
      ArrLensOk h watchPushArrs vs ∧
      WatchStackLayout h.cur_vars.toNat h.wlen.toNat vs.watch_vec vs.watch_stk ∧
      (Eq (h.At hp) ⋆ ArrSet h watchPushArrs vs ⋆ R) m ∧
      ∀ (wvec' wstk' wsort' : List (BitVec 32)) (wlen' : BitVec 64) (m' : Mem 64),
        let h' := defragHdr h wlen'
        let vs' := ((vs.set .watch_vec wvec').set .watch_stk wstk').set .wsort wsort'
        WatchHdrBounds h' →
        ArrLensOk h' watchPushArrs vs' →
        WatchStackLayout h'.cur_vars.toNat h'.wlen.toNat wvec' wstk' →
        (1 ≤ h.wlen.toNat → 1 ≤ wlen'.toNat) →
        (∀ l < 2 * h.cur_vars.toNat,
          watchSize wvec' l = watchSize vs.watch_vec l ∧
          ∀ k < watchSize vs.watch_vec l,
            wstk'[watchOff wvec' l + k]? = vs.watch_stk[watchOff vs.watch_vec l + k]?) →
        (Eq (h'.At hp) ⋆ ArrSet h' watchPushArrs vs' ⋆ R) m' →
        Q () m'

/-- Small-footprint (`3`-array) specification of `kissat_push_watch_slow(h, lit, w0, w1, cnt)`. -/
@[expose] def pushWatchSlowSpec : Spec [i64, i32, i32, i32, i32] [.bool] :=
  fun (hp, lit, w0, w1, cnt, ()) m Q _ =>
    ∃ (h : FullHdr) (vs : ArrVals) (R : Mem 64 → Prop),
      WatchHdrBounds h ∧
      ArrLensOk h watchPushArrs vs ∧
      WatchStackLayout h.cur_vars.toNat h.wlen.toNat vs.watch_vec vs.watch_stk ∧
      (cnt.toNat = 1 → w0 ≠ 0xFFFFFFFF#32) ∧
      (cnt.toNat = 2 → w0 ≠ 0xFFFFFFFF#32 ∧ w1 ≠ 0xFFFFFFFF#32) ∧
      (Eq (h.At hp) ⋆ ArrSet h watchPushArrs vs ⋆ R) m ∧
      ∀ (ok : Bool) (wvec' wstk' wsort' : List (BitVec 32)) (wlen' wu' : BitVec 64)
        (m' : Mem 64),
        let h' := pushWatchHdr h wlen' wu'
        let vs' := ((vs.set .watch_vec wvec').set .watch_stk wstk').set .wsort wsort'
        WatchHdrBounds h' →
        ArrLensOk h' watchPushArrs vs' →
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
            wstk'[watchOff wvec' lit.toNat + watchSize vs.watch_vec lit.toNat + 1]? =
              some w1)) →
        (ok = false →
          (lit.toNat < 2 * h.cur_vars.toNat →
            watchSize wvec' lit.toNat = watchSize vs.watch_vec lit.toNat ∧
            ∀ k < watchSize vs.watch_vec lit.toNat,
              wstk'[watchOff wvec' lit.toNat + k]? =
                vs.watch_stk[watchOff vs.watch_vec lit.toNat + k]?) ∧
          (2 * h.cur_vars.toNat ≤ lit.toNat ∨ (cnt.toNat ≠ 1 ∧ cnt.toNat ≠ 2) ∨
            (wvec' = vs.watch_vec ∧ wstk' = vs.watch_stk ∧ wlen' = h.wlen ∧
              wu' = h.wusable ∧ wsort' = vs.wsort) ∨ wu' = 0#64)) →
        (Eq (h'.At hp) ⋆ ArrSet h' watchPushArrs vs' ⋆ R) m' →
        Q (ok, ()) m'

/-- Small-footprint (`3`-array) specification of `kissat_push_watch_impl(h, lit, w0, w1, cnt)`. -/
@[expose] def pushWatchImplSpec : Spec [i64, i32, i32, i32, i32] [.bool] :=
  fun (hp, lit, w0, w1, cnt, ()) m Q _ =>
    ∃ (h : FullHdr) (vs : ArrVals) (R : Mem 64 → Prop),
      WatchHdrBounds h ∧
      ArrLensOk h watchPushArrs vs ∧
      WatchStackLayout h.cur_vars.toNat h.wlen.toNat vs.watch_vec vs.watch_stk ∧
      (cnt.toNat = 1 → w0 ≠ 0xFFFFFFFF#32) ∧
      (cnt.toNat = 2 → w0 ≠ 0xFFFFFFFF#32 ∧ w1 ≠ 0xFFFFFFFF#32) ∧
      (Eq (h.At hp) ⋆ ArrSet h watchPushArrs vs ⋆ R) m ∧
      ∀ (ok : Bool) (wvec' wstk' wsort' : List (BitVec 32)) (wlen' wu' : BitVec 64)
        (m' : Mem 64),
        let h' := pushWatchHdr h wlen' wu'
        let vs' := ((vs.set .watch_vec wvec').set .watch_stk wstk').set .wsort wsort'
        WatchHdrBounds h' →
        ArrLensOk h' watchPushArrs vs' →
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
            wstk'[watchOff wvec' lit.toNat + watchSize vs.watch_vec lit.toNat + 1]? =
              some w1)) →
        (ok = false →
          (lit.toNat < 2 * h.cur_vars.toNat →
            watchSize wvec' lit.toNat = watchSize vs.watch_vec lit.toNat ∧
            ∀ k < watchSize vs.watch_vec lit.toNat,
              wstk'[watchOff wvec' lit.toNat + k]? =
                vs.watch_stk[watchOff vs.watch_vec lit.toNat + k]?) ∧
          (2 * h.cur_vars.toNat ≤ lit.toNat ∨ (cnt.toNat ≠ 1 ∧ cnt.toNat ≠ 2) ∨
            (wvec' = vs.watch_vec ∧ wstk' = vs.watch_stk ∧ wlen' = h.wlen ∧
              wu' = h.wusable ∧ wsort' = vs.wsort) ∨ wu' = 0#64)) →
        (Eq (h'.At hp) ⋆ ArrSet h' watchPushArrs vs' ⋆ R) m' →
        Q (ok, ()) m'

/-- Small-footprint (`3`-array) specification of `kissat_defrag_vectors(h)`: compacts
live watch slices into `watch_stk[1 .. wlen')`, zeroes `wusable`, preserves `WatchStackLayout`
and all slice contents, and frames all arrays outside `watchPushArrs`. -/
@[expose] def defragVectorsSpec : Spec [i64] [] :=
  fun (hp, ()) m Q _ =>
    ∃ (h : FullHdr) (vs : ArrVals) (R : Mem 64 → Prop),
      WatchHdrBounds h ∧
      ArrLensOk h watchPushArrs vs ∧
      WatchStackLayout h.cur_vars.toNat h.wlen.toNat vs.watch_vec vs.watch_stk ∧
      (Eq (h.At hp) ⋆ ArrSet h watchPushArrs vs ⋆ R) m ∧
      ∀ (wvec' wstk' wsort' : List (BitVec 32)) (wlen' : BitVec 64) (m' : Mem 64),
        let h' := defragHdr h wlen'
        let vs' := ((vs.set .watch_vec wvec').set .watch_stk wstk').set .wsort wsort'
        WatchHdrBounds h' →
        ArrLensOk h' watchPushArrs vs' →
        WatchStackLayout h'.cur_vars.toNat h'.wlen.toNat wvec' wstk' →
        (1 ≤ h.wlen.toNat → 1 ≤ wlen'.toNat) →
        (∀ l < 2 * h.cur_vars.toNat,
          watchSize wvec' l = watchSize vs.watch_vec l ∧
          ∀ k < watchSize vs.watch_vec l,
            wstk'[watchOff wvec' l + k]? = vs.watch_stk[watchOff vs.watch_vec l + k]?) →
        (Eq (h'.At hp) ⋆ ArrSet h' watchPushArrs vs' ⋆ R) m' →
        Q () m'

/-- Small-footprint (`2`-array) specification of `kissat_pop_watch(h, lit, cnt)`: shrinks
`lit`'s watch slice by `cnt` words, sets popped stack words to sentinel if not at top, updates
`wusable`, and preserves `WatchStackLayout` and all other watch slices. -/
@[expose] def popWatchSpec : Spec [i64, i32, i32] [] :=
  fun (hp, lit, cnt, ()) m Q _ =>
    ∃ (h : FullHdr) (vs : ArrVals) (R : Mem 64 → Prop),
      WatchHdrBounds h ∧
      ArrLensOk h watchBaseArrs vs ∧
      WatchStackLayout h.cur_vars.toNat h.wlen.toNat vs.watch_vec vs.watch_stk ∧
      lit.toNat < 2 * h.cur_vars.toNat ∧
      0 < cnt.toNat ∧
      cnt.toNat ≤ watchSize vs.watch_vec lit.toNat ∧
      (Eq (h.At hp) ⋆ ArrSet h watchBaseArrs vs ⋆ R) m ∧
      ∀ (wvec' wstk' : List (BitVec 32)) (wu' : BitVec 64) (m' : Mem 64),
        let h' := h.set_wusable wu'
        let vs' := (vs.set .watch_vec wvec').set .watch_stk wstk'
        ArrLensOk h' watchBaseArrs vs' →
        WatchStackLayout h'.cur_vars.toNat h'.wlen.toNat wvec' wstk' →
        (∀ l < 2 * h.cur_vars.toNat, l ≠ lit.toNat →
          watchOff wvec' l = watchOff vs.watch_vec l ∧
          watchSize wvec' l = watchSize vs.watch_vec l ∧
          ∀ k < watchSize vs.watch_vec l,
            wstk'[watchOff wvec' l + k]? = vs.watch_stk[watchOff vs.watch_vec l + k]?) →
        watchOff wvec' lit.toNat = watchOff vs.watch_vec lit.toNat →
        watchSize wvec' lit.toNat = watchSize vs.watch_vec lit.toNat - cnt.toNat →
        (∀ k < watchSize vs.watch_vec lit.toNat - cnt.toNat,
          wstk'[watchOff wvec' lit.toNat + k]? =
            vs.watch_stk[watchOff vs.watch_vec lit.toNat + k]?) →
        (Eq (h'.At hp) ⋆ ArrSet h' watchBaseArrs vs' ⋆ R) m' →
        Q () m'

/-- Small-footprint (`2`-array) specification of `kissat_unwatch_large(h, lit, cref)`: removes a
2-word large watch matching `cref` from `lit`'s watch slice via packed `u64` copy or tombstone
shift, preserving `WatchStackLayout` and `ModeWatchesInv` for any `F_cur`, `alen`, `ar`. -/
@[expose] def unwatchLargeSpec : Spec [i64, i32, i32] [] :=
  fun (hp, _lit, _cref, ()) m Q _ =>
    ∃ (h : FullHdr) (vs : ArrVals) (R : Mem 64 → Prop),
      WatchHdrBounds h ∧
      ArrLensOk h watchBaseArrs vs ∧
      WatchStackLayout h.cur_vars.toNat h.wlen.toNat vs.watch_vec vs.watch_stk ∧
      (Eq (h.At hp) ⋆ ArrSet h watchBaseArrs vs ⋆ R) m ∧
      ∀ (wvec' wstk' : List (BitVec 32)) (wu' : BitVec 64) (m' : Mem 64),
        let h' := h.set_wusable wu'
        let vs' := (vs.set .watch_vec wvec').set .watch_stk wstk'
        ArrLensOk h' watchBaseArrs vs' →
        WatchStackLayout h'.cur_vars.toNat h'.wlen.toNat wvec' wstk' →
        (∀ (F_cur : List (List Nat)) (alen : Nat) (ar : List (BitVec 32)),
          ModeWatchesInv F_cur h.cur_vars.toNat alen h.wlen.toNat h.dense_mode ar
            vs.watch_vec vs.watch_stk →
          ModeWatchesInv F_cur h'.cur_vars.toNat alen h'.wlen.toNat h'.dense_mode ar
            wvec' wstk') →
        (h.dense_mode = 0#64 →
          ∀ (F_cur : List (List Nat)) (alen : Nat) (ar : List (BitVec 32)),
            alen < 2 ^ 30 →
            WatchesInv F_cur h.cur_vars.toNat alen h.wlen.toNat ar vs.watch_vec vs.watch_stk →
            ∀ l < 2 * h.cur_vars.toNat,
              (Spec.Arena.arenaWatchLargePairs wstk' (watchOff wvec' l)
                (watchSize wvec' l)).Sublist
                (Spec.Arena.arenaWatchLargePairs vs.watch_stk (watchOff vs.watch_vec l)
                  (watchSize vs.watch_vec l))) →
        (_lit.toNat < 2 * h.cur_vars.toNat → (_cref &&& 0xC0000000#32) = 0#32 →
          h.dense_mode = 0#64 →
          ∀ (F_cur : List (List Nat)) (alen : Nat) (ar : List (BitVec 32)),
            alen < 2 ^ 30 →
            WatchesInv F_cur h.cur_vars.toNat alen h.wlen.toNat ar vs.watch_vec vs.watch_stk →
            ((Spec.Arena.arenaWatchLargePairs vs.watch_stk (watchOff vs.watch_vec _lit.toNat)
              (watchSize vs.watch_vec _lit.toNat)).map (·.2.toNat)).Nodup →
            ∀ pr ∈ Spec.Arena.arenaWatchLargePairs wstk' (watchOff wvec' _lit.toNat)
              (watchSize wvec' _lit.toNat), pr.2 ≠ _cref) →
        (Eq (h'.At hp) ⋆ ArrSet h' watchBaseArrs vs' ⋆ R) m' →
        Q () m'

/-- Small-footprint (`2`-array) specification of `kissat_remove_binary_watch(h, lit, other)`:
removes a single matching binary watch from `lit`'s watch slice while preserving all other slices,
outside `watch_stk` entries, `WatchSliceOk`, `DenseWatchSliceOk`, `WatchStackLayout`, and
`ModeWatchesInv`. -/
@[expose] def removeBinaryWatchSpec : Spec [i64, i32, i32] [] :=
  fun (hp, lit, _other, ()) m Q _ =>
    ∃ (h : FullHdr) (vs : ArrVals) (R : Mem 64 → Prop),
      WatchHdrBounds h ∧
      ArrLensOk h watchBaseArrs vs ∧
      (lit.toNat < 2 * h.cur_vars.toNat →
        watchOff vs.watch_vec lit.toNat + watchSize vs.watch_vec lit.toNat ≤ h.wlen.toNat) ∧
      (Eq (h.At hp) ⋆ ArrSet h watchBaseArrs vs ⋆ R) m ∧
      ∀ (wvec' wstk' : List (BitVec 32)) (wu' : BitVec 64) (m' : Mem 64),
        let h' := h.set_wusable wu'
        let vs' := (vs.set .watch_vec wvec').set .watch_stk wstk'
        ArrLensOk h' watchBaseArrs vs' →
        (lit.toNat < 2 * h.cur_vars.toNat →
          watchOff wvec' lit.toNat = watchOff vs.watch_vec lit.toNat ∧
          watchSize wvec' lit.toNat ≤ watchSize vs.watch_vec lit.toNat) →
        (∀ l < 2 * h.cur_vars.toNat, l ≠ lit.toNat →
          watchOff wvec' l = watchOff vs.watch_vec l ∧
          watchSize wvec' l = watchSize vs.watch_vec l) →
        (∀ idx < h.wcap.toNat,
          (lit.toNat < 2 * h.cur_vars.toNat →
            idx < watchOff vs.watch_vec lit.toNat ∨
            watchOff vs.watch_vec lit.toNat + watchSize vs.watch_vec lit.toNat ≤ idx) →
          wstk'[idx]? = vs.watch_stk[idx]?) →
        (∀ (F_cur : List (List Nat)) (alen : Nat) (ar : List (BitVec 32)),
          WatchSliceOk F_cur h.cur_vars.toNat alen ar vs.watch_stk lit.toNat
            (watchOff vs.watch_vec lit.toNat) (watchSize vs.watch_vec lit.toNat) →
          WatchSliceOk F_cur h'.cur_vars.toNat alen ar wstk' lit.toNat
            (watchOff wvec' lit.toNat) (watchSize wvec' lit.toNat)) →
        (∀ (F_cur : List (List Nat)) (alen : Nat) (ar : List (BitVec 32)),
          DenseWatchSliceOk F_cur h.cur_vars.toNat alen ar vs.watch_stk lit.toNat
            (watchOff vs.watch_vec lit.toNat) (watchSize vs.watch_vec lit.toNat) →
          DenseWatchSliceOk F_cur h'.cur_vars.toNat alen ar wstk' lit.toNat
            (watchOff wvec' lit.toNat) (watchSize wvec' lit.toNat)) →
        (WatchStackLayout h.cur_vars.toNat h.wlen.toNat vs.watch_vec vs.watch_stk →
          WatchStackLayout h'.cur_vars.toNat h'.wlen.toNat wvec' wstk') →
        (∀ (F_cur : List (List Nat)) (alen : Nat) (ar : List (BitVec 32)),
          ModeWatchesInv F_cur h.cur_vars.toNat alen h.wlen.toNat h.dense_mode ar
            vs.watch_vec vs.watch_stk →
          ModeWatchesInv F_cur h'.cur_vars.toNat alen h'.wlen.toNat h'.dense_mode ar
            wvec' wstk') →
        (∀ (F_cur : List (List Nat)) (alen : Nat) (ar : List (BitVec 32)),
          WatchSliceOk F_cur h.cur_vars.toNat alen ar vs.watch_stk lit.toNat
            (watchOff vs.watch_vec lit.toNat) (watchSize vs.watch_vec lit.toNat) →
          (Spec.Arena.arenaWatchLargePairs wstk' (watchOff wvec' lit.toNat)
            (watchSize wvec' lit.toNat)).Sublist
            (Spec.Arena.arenaWatchLargePairs vs.watch_stk (watchOff vs.watch_vec lit.toNat)
              (watchSize vs.watch_vec lit.toNat))) →
        (Eq (h'.At hp) ⋆ ArrSet h' watchBaseArrs vs' ⋆ R) m' →
        Q () m'

/-- Small-footprint (`3`-array) specification of `kissat_delete_binary(h, a, b)`: removes
`(a, b)` and `(b, a)` binary watches, updates `flags` / `num_binary` / `wusable`, and
preserves `WatchStackLayout` and `ModeWatchesInv`. -/
@[expose] def deleteBinarySpec : Spec [i64, i32, i32] [] :=
  fun (hp, a, b, ()) m Q _ =>
    ∃ (h : FullHdr) (vs : ArrVals) (R : Mem 64 → Prop),
      WatchHdrBounds h ∧
      ArrLensOk h deleteBinaryArrs vs ∧
      WatchStackLayout h.cur_vars.toNat h.wlen.toNat vs.watch_vec vs.watch_stk ∧
      a.toNat < 2 * h.max_vars.toNat ∧
      b.toNat < 2 * h.max_vars.toNat ∧
      (Eq (h.At hp) ⋆ ArrSet h deleteBinaryArrs vs ⋆ R) m ∧
      ∀ (flags' wvec' wstk' : List (BitVec 32)) (wu' nb' : BitVec 64) (m' : Mem 64),
        let h' := deleteBinaryHdr h wu' nb'
        let vs' := ((vs.set .flags flags').set .watch_vec wvec').set .watch_stk wstk'
        ArrLensOk h' deleteBinaryArrs vs' →
        WatchStackLayout h'.cur_vars.toNat h'.wlen.toNat wvec' wstk' →
        (∀ (F_cur : List (List Nat)) (alen : Nat) (ar : List (BitVec 32)),
          ModeWatchesInv F_cur h.cur_vars.toNat alen h.wlen.toNat h.dense_mode ar
            vs.watch_vec vs.watch_stk →
          ModeWatchesInv F_cur h'.cur_vars.toNat alen h'.wlen.toNat h'.dense_mode ar
            wvec' wstk') →
        (Eq (h'.At hp) ⋆ ArrSet h' deleteBinaryArrs vs' ⋆ R) m' →
        Q () m'

/-- Small-footprint (`3`-array) specification of `kissat_prioritize_binaries(h)`: partitions each
literal's sparse watch slice so binary watches precede large watches using `scratch_buf`,
preserving `WatchesInv` and leaving `FullHdr` unchanged. -/
@[expose] def prioritizeBinariesSpec : Spec [i64] [.bool] :=
  fun (hp, ()) m Q _ =>
    ∃ (h : FullHdr) (F_cur : List (List Nat)) (alen : Nat) (ar : List (BitVec 32))
      (vs : ArrVals) (R : Mem 64 → Prop),
      WatchPrioBounds h ∧
      ArrLensOk h prioBinArrs vs ∧
      h.dense_mode = 0#64 ∧
      WatchesInv F_cur h.cur_vars.toNat alen h.wlen.toNat ar vs.watch_vec vs.watch_stk ∧
      (Eq (h.At hp) ⋆ ArrSet h prioBinArrs vs ⋆ R) m ∧
      ∀ (ok : Bool) (wstk' scr' : List (BitVec 32)) (m' : Mem 64),
        let vs' := (vs.set .watch_stk wstk').set .scratch_buf scr'
        ArrLensOk h prioBinArrs vs' →
        WatchesInv F_cur h.cur_vars.toNat alen h.wlen.toNat ar vs.watch_vec wstk' →
        (∀ l < 2 * h.cur_vars.toNat,
          Spec.Arena.arenaWatchLargePairs wstk'
            (watchOff vs.watch_vec l) (watchSize vs.watch_vec l) =
          Spec.Arena.arenaWatchLargePairs vs.watch_stk (watchOff vs.watch_vec l)
            (watchSize vs.watch_vec l)) →
        (Eq (h.At hp) ⋆ ArrSet h prioBinArrs vs' ⋆ R) m' →
        Q (ok, ()) m'

/-- Small-footprint (`2`-array) specification of `kissat_sort_binary_watches(h)`:
heapsorts each literal's leading binary-watch prefix (`(w &&& 0x80000000) ≠ 0`) in-place in
`watch_stk` while preserving `WatchStackLayout` and all non-binary tail entries. -/
@[expose] def sortBinaryWatchesSpec : Spec [i64] [] :=
  fun (hp, ()) m Q _ =>
    ∃ (h : FullHdr) (vs : ArrVals) (R : Mem 64 → Prop),
      WatchHdrBounds h ∧
      ArrLensOk h watchBaseArrs vs ∧
      WatchStackLayout h.cur_vars.toNat h.wlen.toNat vs.watch_vec vs.watch_stk ∧
      (Eq (h.At hp) ⋆ ArrSet h watchBaseArrs vs ⋆ R) m ∧
      ∀ (wstk' : List (BitVec 32)) (m' : Mem 64),
        let vs' := vs.set .watch_stk wstk'
        wstk'.length = h.wcap.toNat →
        WatchStackLayout h.cur_vars.toNat h.wlen.toNat vs.watch_vec wstk' →
        (∀ l < 2 * h.cur_vars.toNat,
          let off := watchOff vs.watch_vec l
          let sz := watchSize vs.watch_vec l
          ∃ bn ≤ sz,
            (∀ j < bn,
              (vs.watch_stk[off + j]?.getD 0#32 &&& 0x80000000#32) ≠ 0#32 ∧
              ∃ k < bn, wstk'[off + j]? = vs.watch_stk[off + k]?) ∧
            (∀ j, bn ≤ j → j < sz → wstk'[off + j]? = vs.watch_stk[off + j]?)) →
        (Eq (h.At hp) ⋆ ArrSet h watchBaseArrs vs' ⋆ R) m' →
        Q () m'

/-- Small-footprint (`2`-array) specification of `kissat_factor_unwatch_large(h, lit, cref)`:
removes a 1-word occurrence matching `cref` from `lit`'s watch slice while preserving all
other slices, `WatchStackLayout`, and `FactorWatchesInv` (`OPT-B9a`). -/
@[expose] def factorUnwatchLargeSpec : Spec [i64, i32, i32] [] :=
  fun (hp, lit, _cref, ()) m Q _ =>
    ∃ (h : FullHdr) (vs : ArrVals) (R : Mem 64 → Prop),
      WatchHdrBounds h ∧
      ArrLensOk h watchBaseArrs vs ∧
      WatchStackLayout h.cur_vars.toNat h.wlen.toNat vs.watch_vec vs.watch_stk ∧
      (Eq (h.At hp) ⋆ ArrSet h watchBaseArrs vs ⋆ R) m ∧
      ∀ (wvec' wstk' : List (BitVec 32)) (wu' : BitVec 64) (m' : Mem 64),
        let h' := h.set_wusable wu'
        let vs' := (vs.set .watch_vec wvec').set .watch_stk wstk'
        ArrLensOk h' watchBaseArrs vs' →
        WatchStackLayout h'.cur_vars.toNat h'.wlen.toNat wvec' wstk' →
        (∀ l < 2 * h.cur_vars.toNat, l ≠ lit.toNat →
          watchOff wvec' l = watchOff vs.watch_vec l ∧
          watchSize wvec' l = watchSize vs.watch_vec l ∧
          ∀ k < watchSize vs.watch_vec l,
            wstk'[watchOff wvec' l + k]? = vs.watch_stk[watchOff vs.watch_vec l + k]?) →
        (lit.toNat < 2 * h.cur_vars.toNat →
          watchOff wvec' lit.toNat = watchOff vs.watch_vec lit.toNat ∧
          watchSize wvec' lit.toNat ≤ watchSize vs.watch_vec lit.toNat ∧
          ∀ k < watchSize wvec' lit.toNat,
            ∃ j < watchSize vs.watch_vec lit.toNat,
              wstk'[watchOff wvec' lit.toNat + k]? =
                vs.watch_stk[watchOff vs.watch_vec lit.toNat + j]?) →
        (∀ (F_cur : List (List Nat)) (alen : Nat) (ar : List (BitVec 32)),
          FactorWatchesInv F_cur h.cur_vars.toNat alen h.wlen.toNat ar
            vs.watch_vec vs.watch_stk →
          FactorWatchesInv F_cur h'.cur_vars.toNat alen h'.wlen.toNat ar wvec' wstk') →
        (Eq (h'.At hp) ⋆ ArrSet h' watchBaseArrs vs' ⋆ R) m' →
        Q () m'

/-- Canonical `17`-function specification table for `Src.Watch.fns`. -/
@[expose] def specs : List SpecEntry :=
  [ ⟨"kissat_vector_sift", [i64, i64, i64, i64], [], vectorSiftSpec, true⟩
  , ⟨"kissat_vector_radix_sort", [i64, i64, i64, i64, i64, i64], [], vectorRadixSortSpec, true⟩
  , ⟨"kissat_defrag_vectors_impl", [i64], [], defragVectorsImplSpec, true⟩
  , ⟨"kissat_push_watch_slow", [i64, i32, i32, i32, i32], [.bool], pushWatchSlowSpec, true⟩
  , ⟨"kissat_push_watch_impl", [i64, i32, i32, i32, i32], [.bool], pushWatchImplSpec, true⟩
  , ⟨"kissat_defrag_vectors", [i64], [], defragVectorsSpec, true⟩
  , ⟨"kissat_push_watch", [i64, i32, i32, i32, i32], [.bool], pushWatchSpec, true⟩
  , ⟨"kissat_pop_watch", [i64, i32, i32], [], popWatchSpec, true⟩
  , ⟨"kissat_unwatch_large", [i64, i32, i32], [], unwatchLargeSpec, true⟩
  , ⟨"kissat_has_binary", [i64, i32, i32], [.bool], hasBinarySpec, true⟩
  , ⟨"kissat_remove_binary_watch", [i64, i32, i32], [], removeBinaryWatchSpec, true⟩
  , ⟨"kissat_delete_binary", [i64, i32, i32], [], deleteBinarySpec, true⟩
  , ⟨"kissat_prioritize_binaries", [i64], [.bool], prioritizeBinariesSpec, true⟩
  , ⟨"kissat_sort_binary_watches", [i64], [], sortBinaryWatchesSpec, true⟩
  , ⟨"kissat_has_ternary", [i64, i32, i32, i32], [.bool], hasTernarySpec, true⟩
  , ⟨"kissat_factor_unwatch_large", [i64, i32, i32], [], factorUnwatchLargeSpec, true⟩
  , ⟨"kissat_factor_flush_large", [i64], [], factorFlushLargeSpec, true⟩ ]

end LeanQbe.T.Examples.Kissat.Spec.Watch
