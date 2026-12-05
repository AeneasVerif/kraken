/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Collect.Base

/-!
# Specification of `kissat_flush_large_watches_dedup`
(`Spec.Collect.kissat_flush_large_watches_dedup`)
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Spec.Collect

open LeanQbe.T
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Dense
open LeanQbe.T.Examples.Kissat.Spec.Watch

/-- Small-footprint `5`-array (`collectFlushLargeDedupArrs`) specification of
`kissat_flush_large_watches_dedup(h)`: strips large watches and deduplicates binary watches using
`lit_mark` (zeroed on exit), sets `FL_ELIM_C` on affected endpoints without altering
`FL_ACTIVE | FL_ELIM | FL_SUBST`, and updates `h.wlen`, `h.wusable`, and `h.num_binary`. -/
@[expose] def flushLargeWatchesDedupSpec : Spec [i64] [] :=
  fun (hp, ()) m Q _ =>
    ∃ (h : FullHdr) (F_cur : List (List Nat)) (alen : Nat) (ar : List (BitVec 32))
      (vs : ArrVals) (R : Mem 64 → Prop),
      WatchHdrBounds h ∧
      ArrLensOk h collectFlushLargeDedupArrs vs ∧
      ModeWatchesInv F_cur h.cur_vars.toNat alen h.wlen.toNat h.dense_mode ar
        vs.watch_vec vs.watch_stk ∧
      (Eq (h.At hp) ⋆ ArrSet h collectFlushLargeDedupArrs vs ⋆ R) m ∧
      ∀ (fl' : List (BitVec 32)) (lm' : List (BitVec 8)) (wvec' wstk' wsort' : List (BitVec 32))
        (wlen' wu' nb' : BitVec 64) (m' : Mem 64),
        let h' := collectFlushHdr h wlen' wu' nb'
        let vs' := ((((vs.set .flags fl').set .lit_mark lm').set .watch_vec wvec').set .watch_stk
          wstk').set .wsort wsort'
        WatchHdrBounds h' →
        ArrLensOk h' collectFlushLargeDedupArrs vs' →
        BinOnlyWatchesInv F_cur h'.cur_vars.toNat h'.wlen.toNat wvec' wstk' →
        (∀ v < h.max_vars.toNat,
          (fl'[v]?.getD 0#32 &&& ~~~flElimCBit) = (vs.flags[v]?.getD 0#32 &&& ~~~flElimCBit)) →
        (∀ l < 2 * h.cur_vars.toNat, lm'[l]?.getD 0#8 = 0#8) →
        (∀ l, 2 * h.cur_vars.toNat ≤ l → lm'[l]? = vs.lit_mark[l]?) →
        (Eq (h'.At hp) ⋆ ArrSet h' collectFlushLargeDedupArrs vs' ⋆ R) m' →
        Q () m'

theorem flushLargeWatchesDedupSpec_xfree : Spec.XFree flushLargeWatchesDedupSpec := by xfree

end LeanQbe.T.Examples.Kissat.Spec.Collect
