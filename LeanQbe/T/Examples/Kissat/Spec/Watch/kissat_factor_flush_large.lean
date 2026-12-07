/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Watch.Base

/-!
# Specification of `kissat_factor_flush_large` (`Spec.Watch.kissat_factor_flush_large`)
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Spec.Watch

open LeanQbe.T
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Dense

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

end LeanQbe.T.Examples.Kissat.Spec.Watch
