/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Watch.Base

/-!
# Specification of `kissat_remove_binary_watch` (`Spec.Watch.kissat_remove_binary_watch`)
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Spec.Watch

open LeanQbe.T
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Dense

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

end LeanQbe.T.Examples.Kissat.Spec.Watch
