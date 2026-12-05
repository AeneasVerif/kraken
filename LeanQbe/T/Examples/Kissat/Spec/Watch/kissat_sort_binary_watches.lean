/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Watch.Base

/-!
# Specification of `kissat_sort_binary_watches` (`Spec.Watch.kissat_sort_binary_watches`)
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Spec.Watch

open LeanQbe.T
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Dense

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

end LeanQbe.T.Examples.Kissat.Spec.Watch
