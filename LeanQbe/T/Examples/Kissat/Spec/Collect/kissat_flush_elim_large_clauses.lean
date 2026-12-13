/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Collect.Base

/-!
# Specification of `kissat_flush_elim_large_clauses`
(`Spec.Collect.kissat_flush_elim_large_clauses`)
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Spec.Collect

open Std.Internal.Sat
open LeanQbe.T
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Arena
open LeanQbe.T.Examples.Kissat.Spec.Dense

/-- Small-footprint `3`-array (`collectFlushElimArrs`) specification of
`kissat_flush_elim_large_clauses(h)`: sets `PH_GARB` on live large arena clauses containing a
positive-value (`vals > 0`) or eliminated (`FL_ELIM`) literal, updating `arena_garbage`,
`num_redundant`, and `num_irred` while preserving `ArenaClausesInv` and `ArenaVarsNodup`. -/
@[expose] def flushElimLargeClausesSpec : Spec [i64] [] :=
  fun (hp, ()) m Q _ =>
    ∃ (h : FullHdr) (F_cur : List (List Nat)) (vs : ArrVals) (R : Mem 64 → Prop),
      h.max_vars.toNat < 2 * dimacsBound ∧
      h.arena_cap.toNat < 2 * dimacsBound ∧
      h.cur_vars.toNat ≤ h.max_vars.toNat ∧
      h.arena_len.toNat ≤ h.arena_cap.toNat ∧
      ArrLensOk h collectFlushElimArrs vs ∧
      ArenaClausesInv F_cur h.cur_vars.toNat h.arena_len.toNat vs.arena ∧
      ArenaVarsNodup h.arena_len.toNat vs.arena ∧
      arenaLargeSrchOk (arenaClauseRefs vs.arena h.arena_len.toNat) vs.arena ∧
      (Eq (h.At hp) ⋆ ArrSet h collectFlushElimArrs vs ⋆ R) m ∧
      ∀ (ag' nr' ni' : BitVec 64) (ar' : List (BitVec 32)) (m' : Mem 64),
        let h' := ((h.set_arena_garbage ag').set_num_redundant nr').set_num_irred ni'
        let vs' := vs.set .arena ar'
        ArrLensOk h' collectFlushElimArrs vs' →
        ArenaClausesInv F_cur h.cur_vars.toNat h.arena_len.toNat ar' →
        ArenaVarsNodup h.arena_len.toNat ar' →
        arenaClauseRefs ar' h.arena_len.toNat = arenaClauseRefs vs.arena h.arena_len.toNat →
        arenaLargeSrchOk (arenaClauseRefs ar' h.arena_len.toNat) ar' →
        (∀ r ∈ arenaClauseRefs vs.arena h.arena_len.toNat,
          arenaClauseSize ar' r = arenaClauseSize vs.arena r ∧
          (arenaClauseGarb ar' r = false → arenaClauseGarb vs.arena r = false) ∧
          (arenaClauseGarb ar' r = false →
            arenaClauseLits ar' r = arenaClauseLits vs.arena r)) →
        (Eq (h'.At hp) ⋆ ArrSet h' collectFlushElimArrs vs' ⋆ R) m' →
        Q () m'

theorem flushElimLargeClausesSpec_xfree : Spec.XFree flushElimLargeClausesSpec := by xfree

end LeanQbe.T.Examples.Kissat.Spec.Collect
