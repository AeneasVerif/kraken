/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Watch.Base

/-!
# Specification of `kissat_unwatch_large` (`Spec.Watch.kissat_unwatch_large`)
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Spec.Watch

open LeanQbe.T
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Dense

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

end LeanQbe.T.Examples.Kissat.Spec.Watch
