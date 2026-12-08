/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Collect.Base

/-!
# Specification of `kissat_flush_binary_watches_impl`
(`Spec.Collect.kissat_flush_binary_watches_impl`)
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Spec.Collect

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Dense
open LeanQbe.T.Examples.Kissat.Spec.Watch

/-- Small-footprint `6`-array contract for `kissat_flush_binary_watches_impl(h)`:
flushes all large watches and deduplicates binary watches, yielding `BinOnlyWatchesInv`. -/
@[expose] def flushBinaryWatchesImplSpec : Spec [i64] [] :=
  fun (hp, ()) m Q _ =>
    ∃ (h : FullHdr) (F_cur : List (List Nat)) (alen : Nat) (ar : List (BitVec 32))
      (vs : ArrVals) (R : Mem 64 → Prop),
      WatchHdrBounds h ∧
      ArrLensOk h collectFlushArrs vs ∧
      ModeWatchesInv F_cur h.cur_vars.toNat alen h.wlen.toNat h.dense_mode ar
        vs.watch_vec vs.watch_stk ∧
      (Eq (h.At hp) ⋆ ArrSet h collectFlushArrs vs ⋆ R) m ∧
      ∀ (fl' wvec' wstk' wsort' : List (BitVec 32)) (wlen' wu' nb' : BitVec 64) (m' : Mem 64),
        let h' := collectFlushHdr h wlen' wu' nb'
        let vs' :=
          (((vs.set .flags fl').set .watch_vec wvec').set .watch_stk wstk').set .wsort wsort'
        WatchHdrBounds h' →
        ArrLensOk h' collectFlushArrs vs' →
        BinOnlyWatchesInv F_cur h'.cur_vars.toNat h'.wlen.toNat wvec' wstk' →
        (Eq (h'.At hp) ⋆ ArrSet h' collectFlushArrs vs' ⋆ R) m' →
        Q () m'

end LeanQbe.T.Examples.Kissat.Spec.Collect
