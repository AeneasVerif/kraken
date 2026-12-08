/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Forward.Base

/-!
# Specification of `kissat_forward_reconnect_irredundant`
(`Spec.Forward.kissat_forward_reconnect_irredundant`)
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Spec.Forward

open LeanQbe.T
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Dense

/-- Small-footprint `5`-array specification of `kissat_forward_reconnect_irredundant(h)`: flushes
large occurrences, marks satisfied irredundant large clauses `PH_GARB`, and reconnects surviving
irredundant large clauses into dense watch lists, modifying only `oom`, `wlen`, `wusable`,
`arena_garbage`, and `(arena, watch_vec, watch_stk, wsort)` (`values` read-only). -/
@[expose] def forwardReconnectIrredundantSpec : Spec [i64] [] :=
  fun (hp, ()) m Q _ =>
    ∃ (h : FullHdr) (F_cur : List (List Nat)) (vals : List (BitVec 8))
      (fl ar wvec wstk wsort : List (BitVec 32)) (R : Mem 64 → Prop),
      ReconnectIrredOk h vals fl ar wvec wstk wsort ∧
      ArenaClausesInv F_cur h.cur_vars.toNat h.arena_len.toNat ar ∧
      DenseWatchesInv F_cur h.cur_vars.toNat h.arena_len.toNat h.wlen.toNat ar wvec wstk ∧
      ArenaVarsNodup h.arena_len.toNat ar ∧
      Spec.Arena.arenaLargeSrchOk (arenaClauseRefs ar h.arena_len.toNat) ar ∧
      (Eq (h.At hp) ⋆ array (t := i8) h.values vals ⋆ array (t := i32) h.flags fl ⋆
        array (t := i32) h.arena ar ⋆ array (t := i32) h.watch_vec wvec ⋆
        array (t := i32) h.watch_stk wstk ⋆ array (t := i32) h.wsort wsort ⋆ R) m ∧
      ∀ (oom' wlen' wusable' ag' ni' nr' : BitVec 64)
        (fl' ar' wvec' wstk' wsort' : List (BitVec 32)) (m' : Mem 64),
        let h' := (((((h.set_oom oom').set_wlen wlen').set_wusable wusable').set_arena_garbage
          ag').set_num_irred ni').set_num_redundant nr'
        ReconnectIrredOk h' vals fl' ar' wvec' wstk' wsort' →
        ArenaClausesInv F_cur h.cur_vars.toNat h.arena_len.toNat ar' →
        DenseWatchesInv F_cur h.cur_vars.toNat h.arena_len.toNat wlen'.toNat ar' wvec' wstk' →
        ArenaVarsNodup h.arena_len.toNat ar' →
        arenaClauseRefs ar' h.arena_len.toNat = arenaClauseRefs ar h.arena_len.toNat →
        Spec.Arena.arenaLargeSrchOk (arenaClauseRefs ar' h.arena_len.toNat) ar' →
        (Eq (h'.At hp) ⋆ array (t := i8) h.values vals ⋆ array (t := i32) h.flags fl' ⋆
          array (t := i32) h.arena ar' ⋆ array (t := i32) h.watch_vec wvec' ⋆
          array (t := i32) h.watch_stk wstk' ⋆ array (t := i32) h.wsort wsort' ⋆ R) m' →
        Q () m'

theorem forwardReconnectIrredundantSpec_xfree :
    Spec.XFree forwardReconnectIrredundantSpec := by xfree

end LeanQbe.T.Examples.Kissat.Spec.Forward
