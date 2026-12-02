/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Watch.Base

/-!
# Specification of `kissat_factor_unwatch_large` (`Spec.Watch.kissat_factor_unwatch_large`)
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Spec.Watch

open LeanQbe.T
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Dense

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

end LeanQbe.T.Examples.Kissat.Spec.Watch
