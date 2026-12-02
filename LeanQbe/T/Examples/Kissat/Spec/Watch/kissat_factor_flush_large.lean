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

/-- Small-footprint (`3`-array) specification of `kissat_factor_flush_large(h)`: strips all
non-binary 1-word entries from every literal's watch slice, defragmenting if needed, and
produces both `DenseWatchesInv` and `FactorWatchesInv` (`OPT-B9a`). -/
@[expose] def factorFlushLargeSpec : Spec [i64] [] :=
  fun (hp, ()) m Q _ =>
    ∃ (h : FullHdr) (F_cur : List (List Nat)) (vs : ArrVals) (R : Mem 64 → Prop),
      WatchHdrBounds h ∧
      ArrLensOk h watchPushArrs vs ∧
      BinFlushWatchesInv F_cur h.cur_vars.toNat h.wlen.toNat vs.watch_vec vs.watch_stk ∧
      (Eq (h.At hp) ⋆ ArrSet h watchPushArrs vs ⋆ R) m ∧
      ∀ (wvec' wstk' wsort' : List (BitVec 32)) (wlen' wu' : BitVec 64) (m' : Mem 64),
        let h' := factorFlushHdr h wlen' wu'
        let vs' := ((vs.set .watch_vec wvec').set .watch_stk wstk').set .wsort wsort'
        WatchHdrBounds h' →
        ArrLensOk h' watchPushArrs vs' →
        (∀ (alen : Nat) (ar : List (BitVec 32)),
          DenseWatchesInv F_cur h'.cur_vars.toNat alen h'.wlen.toNat ar wvec' wstk' ∧
          FactorWatchesInv F_cur h'.cur_vars.toNat alen h'.wlen.toNat ar wvec' wstk') →
        (Eq (h'.At hp) ⋆ ArrSet h' watchPushArrs vs' ⋆ R) m' →
        Q () m'

end LeanQbe.T.Examples.Kissat.Spec.Watch
