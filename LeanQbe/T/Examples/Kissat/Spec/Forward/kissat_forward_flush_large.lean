/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Forward.Base

/-!
# Specification of `kissat_forward_flush_large` (`Spec.Forward.kissat_forward_flush_large`)
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Spec.Forward

open LeanQbe.T
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Dense

/-- Small-footprint `3`-array specification of `kissat_forward_flush_large(h)`: flushes all
large-clause watch entries in both sparse and dense modes while keeping binary watches intact,
modifying only `wlen`, `wusable`, and `(watch_vec, watch_stk, wsort)`. -/
@[expose] def forwardFlushLargeSpec : Spec [i64] [] :=
  fun (hp, ()) m Q _ =>
    ∃ (h : FullHdr) (wvec wstk wsort : List (BitVec 32)) (R : Mem 64 → Prop),
      FlushLargeOk h wvec wstk wsort ∧
      WatchStackLayout h.cur_vars.toNat h.wlen.toNat wvec wstk ∧
      (Eq (h.At hp) ⋆ array (t := i32) h.watch_vec wvec ⋆
        array (t := i32) h.watch_stk wstk ⋆ array (t := i32) h.wsort wsort ⋆ R) m ∧
      ∀ (wlen' wusable' : BitVec 64) (wvec' wstk' wsort' : List (BitVec 32)) (m' : Mem 64),
        let h' := (h.set_wlen wlen').set_wusable wusable'
        FlushLargeOk h' wvec' wstk' wsort' →
        WatchStackLayout h.cur_vars.toNat wlen'.toNat wvec' wstk' →
        (∀ l < 2 * h.cur_vars.toNat,
          Spec.Arena.arenaWatchLargePairs wstk' (watchOff wvec' l) (watchSize wvec' l) = []) →
        (∀ (F_cur : List (List Nat)) (alen : Nat) (ar : List (BitVec 32)),
          ModeWatchesInv F_cur h.cur_vars.toNat alen h.wlen.toNat h.dense_mode ar wvec wstk →
          ModeWatchesInv F_cur h.cur_vars.toNat alen wlen'.toNat h.dense_mode ar wvec' wstk') →
        (Eq (h'.At hp) ⋆ array (t := i32) h.watch_vec wvec' ⋆
          array (t := i32) h.watch_stk wstk' ⋆ array (t := i32) h.wsort wsort' ⋆ R) m' →
        Q () m'

theorem forwardFlushLargeSpec_xfree : Spec.XFree forwardFlushLargeSpec := by xfree

end LeanQbe.T.Examples.Kissat.Spec.Forward
