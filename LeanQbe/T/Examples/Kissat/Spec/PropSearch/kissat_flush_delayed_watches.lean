/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.PropSearch.Base

/-!
# Specification of `kissat_flush_delayed_watches` (`Spec.PropSearch.kissat_flush_delayed_watches`)

(`0` `Src.*` imports, `0` `Proof.*` imports, `0` `public section`, `1` `: Spec` decl.)
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Kissat.Spec.PropSearch

open LeanQbe.T
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Dense

/-- Small-footprint (`4`-array `delayedFlushArrs`) specification of
`kissat_flush_delayed_watches(h, di)`. -/
@[expose] public def flushDelayedWatchesSpec : Spec [i64, i64] [.bool] :=
  fun (hp, di, ()) m Q _ =>
    ∃ (F_cur : List (List Nat)) (h : FullHdr) (vs : ArrVals)
      (dlen skip_lit : Nat) (R : Mem 64 → Prop),
      PropSearchHdrBounds h ∧
      ArrLensOk h delayedFlushArrs vs ∧
      WatchStackLayout h.cur_vars.toNat h.wlen.toNat vs.watch_vec vs.watch_stk ∧
      di.toNat = 3 * dlen ∧
      dlen ≤ h.delayed_cap.toNat ∧
      DelayedWatchesOk h.cur_vars.toNat h.arena_len.toNat vs.arena vs.delayed dlen skip_lit ∧
      (DelayedFlushMem hp h vs ⋆ R) m ∧
      ∀ (ok : Bool) (wlen' wu' : BitVec 64)
        (wvec' wstk' wsort' : List (BitVec 32)) (m' : Mem 64),
        let h' := (h.set_wlen wlen').set_wusable wu'
        let vs' := ((vs.set .watch_vec wvec').set .watch_stk wstk').set .wsort wsort'
        FlushWatchesPost F_cur h h' vs vs' 0 dlen skip_lit →
        (DelayedFlushMem hp h' vs' ⋆ R) m' →
        Q (ok, ()) m'

public theorem flushDelayedWatchesSpec_xfree : Spec.XFree flushDelayedWatchesSpec := by xfree

end LeanQbe.T.Examples.Kissat.Spec.PropSearch
