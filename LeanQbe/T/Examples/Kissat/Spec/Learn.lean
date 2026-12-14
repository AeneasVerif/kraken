/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Learn.Base
public import LeanQbe.T.Logic.CanonicalEnv

/-!
# Canonical Upward-Only Specification Module for `Learn` (`Spec.Learn`)

Coalesced specification module defining `Learn` contracts and `specs` matching
`Src.Learn.fns` 1-to-1 (`0` `Src.*` imports, `0` `Proof.*` imports, `0` theorems).
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Spec.Learn

open LeanQbe.T
open LeanQbe.T.Examples.Kissat.Spec
open Std.Internal.Sat
open LeanQbe.T.Examples.Kissat.Spec.Reduce

/-- Small-footprint read-only specification of `kissat_determine_new_level(h, jump)`:
header-only (`0` arrays), returning `detNewLevel h.cur_level h.chrono_levels jump`. -/
@[expose] def detNewLevelSpec : Spec [i64, i64] [i64] :=
  fun (hp, jump, ()) m Q _ =>
    ∃ (h : FullHdr) (R : Mem 64 → Prop),
      (Eq (h.At hp) ⋆ R) m ∧
      Q (detNewLevel h.cur_level h.chrono_levels jump, ()) m

/-- Small-footprint (`ArrSet`-framed, `18` arrays) specification of
`kissat_one_literal_on_conflict_level(h)`: chronological-backtracking fast path for conflicts
with at most one literal on `cur_level`. -/
@[expose] def oneLitConflSpec : Spec [i64] [i64] :=
  fun (hp, ()) m Q _ =>
    ∃ (F0 : CNF Nat) (F_cur : List (List Nat)) (cut : Nat) (h : FullHdr) (vs : ArrVals)
      (R : Mem 64 → Prop),
      OneLitLengthsOk h vs ∧
      LearnCutCoreInvW F0 F_cur cut h vs ∧
      Spec.Reduce.SparseWatchLargePairs0 h vs ∧
      LearnConflictOkCut F_cur cut h vs ∧
      (OneLitMem hp h vs ⋆ R) m ∧
      ∀ r h' vs' m',
        OneLitConflPost F0 F_cur h h' vs vs' r →
        (OneLitMem hp h' vs' ⋆ R) m' →
        Q (r, ()) m'

/-- Small-footprint (`7`-array explicit-atom) specification of
`kissat_eagerly_subsume_last_learned(h, new_ref)`: marks recently learned non-reason clauses
subsumed by `tmp_lits[0 ..< tmp_len)` as garbage, restores `lit_mark`, updates `last_learned`,
and mutates only `arena_garbage`, `num_redundant`, and `eager_sub_cnt` in `FullHdr`. -/
@[expose] def eagerSubsumeSpec : Spec [i64, i64] [] :=
  fun (hp, new_ref, ()) m Q _ =>
    ∃ (h : FullHdr) (lm vals : List (BitVec 8)) (tmp ar ll lvl rsns : List (BitVec 32))
      (R : Mem 64 → Prop),
      EagerSubsumePre h new_ref lm vals tmp ar ll lvl rsns ∧
      (EagerSubsumeMem hp h lm vals tmp ar ll lvl rsns ⋆ R) m ∧
      ∀ ag' nr' es' ar' ll' m',
        let h' := eagerSubsumeHdr h ag' nr' es'
        EagerSubsumeArenaRel h vals lvl rsns ar ar' →
        ll'.length = 16 →
        LastLearnedWf h' ar' ll' →
        (EagerSubsumeMem hp h' lm vals tmp ar' ll' lvl rsns ⋆ R) m' →
        Q () m'

/-- Small-footprint (`ArrSet`-framed, `31` arrays + `M6HdrExt`) specification of
`kissat_learn_clause(h, glue)`: backtracks, installs the learned unit/binary/large clause
(invoking forced reduction / purge on arena pressure), assigns the 1UIP literal, and runs
eager subsumption on `last_learned`. -/
@[expose] def learnClauseSpec : Spec [i64, i64] [i64] :=
  fun (hp, _glue, ()) m Q _ =>
    ∃ (F0 : CNF Nat) (F_cur : List (List Nat)) (h : FullHdr) (ext : List (BitVec 64))
      (vs : ArrVals) (R : Mem 64 → Prop),
      LearnClausePre F0 F_cur hp h ext vs ∧
      (LearnClauseMem hp h ext vs ⋆ R) m ∧
      ∀ r h' ext' vs' m',
        LearnClausePost F0 F_cur hp h h' ext' vs vs' r →
        (LearnClauseMem hp h' ext' vs' ⋆ R) m' →
        Q (r, ()) m'

/-- Canonical `4`-row `SpecEntry` table matching `Src.Learn.fns` 1-to-1. -/
@[expose] def specs : List SpecEntry :=
  [ ⟨"kissat_determine_new_level", [i64, i64], [i64], detNewLevelSpec, true⟩
  , ⟨"kissat_one_literal_on_conflict_level", [i64], [i64], oneLitConflSpec, true⟩
  , ⟨"kissat_eagerly_subsume_last_learned", [i64, i64], [], eagerSubsumeSpec, true⟩
  , ⟨"kissat_learn_clause", [i64, i64], [i64], learnClauseSpec, true⟩ ]

end LeanQbe.T.Examples.Kissat.Spec.Learn
