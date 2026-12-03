/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Watch.Base

/-!
# Specification of `kissat_pop_watch` (`Spec.Watch.kissat_pop_watch`)
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Spec.Watch

open LeanQbe.T
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Dense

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

end LeanQbe.T.Examples.Kissat.Spec.Watch
