/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Forward.Base

/-!
# Specification of `kissat_forward_connect_subsumer`
(`Spec.Forward.kissat_forward_connect_subsumer`)
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Spec.Forward

open LeanQbe.T
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Dense

/-- Small-footprint `6`-array specification of `kissat_forward_connect_subsumer(h, cref)`:
connects surviving candidate clause `cref` on its least-occurring active subsumption literal in
dense watches using `O(1)` `work_stk2` occurrence counts, modifying only `oom`, `wlen`, `wusable`,
and `(watch_vec, watch_stk, wsort, work_stk2)` (`flags` and `arena` read-only). -/
@[expose] def forwardConnectSubsumerSpec : Spec [i64, i32] [] :=
  fun (hp, cref, ()) m Q _ =>
    ∃ (h : FullHdr) (F_cur : List (List Nat)) (fl ar wvec wstk wsort occ : List (BitVec 32))
      (R : Mem 64 → Prop),
      ConnectSubsumerOk h fl ar wvec wstk wsort occ ∧
      ArenaClausesInv F_cur h.cur_vars.toNat h.arena_len.toNat ar ∧
      DenseWatchesInv F_cur h.cur_vars.toNat h.arena_len.toNat h.wlen.toNat ar wvec wstk ∧
      cref.toNat ∈ arenaClauseRefs ar h.arena_len.toNat ∧
      (Eq (h.At hp) ⋆ array (t := i32) h.flags fl ⋆ array (t := i32) h.arena ar ⋆
        array (t := i32) h.watch_vec wvec ⋆ array (t := i32) h.watch_stk wstk ⋆
        array (t := i32) h.wsort wsort ⋆ array (t := i32) h.work_stk2 occ ⋆ R) m ∧
      ∀ (oom' wlen' wusable' : BitVec 64) (wvec' wstk' wsort' occ' : List (BitVec 32))
        (m' : Mem 64),
        let h' := ((h.set_oom oom').set_wlen wlen').set_wusable wusable'
        ConnectSubsumerOk h' fl ar wvec' wstk' wsort' occ' →
        DenseWatchesInv F_cur h.cur_vars.toNat h.arena_len.toNat wlen'.toNat ar wvec' wstk' →
        (Eq (h'.At hp) ⋆ array (t := i32) h.flags fl ⋆ array (t := i32) h.arena ar ⋆
          array (t := i32) h.watch_vec wvec' ⋆ array (t := i32) h.watch_stk wstk' ⋆
          array (t := i32) h.wsort wsort' ⋆ array (t := i32) h.work_stk2 occ' ⋆ R) m' →
        Q () m'

theorem forwardConnectSubsumerSpec_xfree : Spec.XFree forwardConnectSubsumerSpec := by xfree

end LeanQbe.T.Examples.Kissat.Spec.Forward
