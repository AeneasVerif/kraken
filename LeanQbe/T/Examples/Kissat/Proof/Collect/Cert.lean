/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Proof.Collect.Spec
public import LeanQbe.T.Examples.Kissat.Src.Collect
public import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Examples.Kissat.Proof.Arena.Spec
import LeanQbe.T.Examples.Kissat.Proof.Backtrack.Spec
import LeanQbe.T.Examples.Kissat.Proof.Watch.Spec
import LeanQbe.T.Examples.Kissat.Proof.Collect.WpMarkRank
import LeanQbe.T.Examples.Kissat.Proof.Collect.WpSweepBins
import LeanQbe.T.Examples.Kissat.Proof.Collect.WpRewatch
import LeanQbe.T.Examples.Kissat.Proof.Collect.WpSweepCopy
import LeanQbe.T.Examples.Kissat.Proof.Collect.WpMoveRed0
import LeanQbe.T.Examples.Kissat.Proof.Collect.WpMoveRed1
import LeanQbe.T.Examples.Kissat.Proof.Collect.WpMoveRed2
import LeanQbe.T.Examples.Kissat.Proof.Collect.WpSweep

/-!
# Canonical Segment Certificate for `Kissat.Src.Collect` (`Proof.Collect.Cert`)

Assembles `Proof.Collect.cert : SegCert Spec.deps Src.Collect.fns Spec.specs` from the 15 canonical
WP proofs across `WpMarkRank`, `WpSweepBins`, `WpRewatch`, `WpSweepCopy`, `WpMoveRed0..2`, and
`WpSweep`, together with upstream `Arena`/`Backtrack`/`Watch` capability tables (`0` legacy
imports, `public section` only).
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Proof.Collect

open LeanQbe.T
open LeanQbe.T.Examples.Kissat
open LeanQbe.T.Examples.Kissat.Proof

private theorem has_kissat_sparse_collect_impl_step13 {Γ : Env} (h : Γ.Sat Spec.specs) :
    Γ.Has "kissat_sparse_collect_impl" Spec.step13ArenaSweepSpec :=
  Env.Sat.has h
    (List.getElem_mem (l := Spec.specs) (n := 11) (by decide))
    (Spec.specs_xfree _ (List.getElem_mem (l := Spec.specs) (n := 11) (by decide)))

/-- Canonical segment certificate for `LeanQbe.T.Examples.Kissat.Src.Collect.fns`. -/
theorem cert : SegCert Spec.deps Src.Collect.fns Spec.specs := by
  intro Γ hdeps hrows
  have hArenaNext := Arena.Spec.has_kissat_arena_next hdeps.left.left
  have hAssignLvl := Backtrack.Spec.has_kissat_assign_at_level hdeps.left.right
  have hDefragM6 := Watch.Spec.has_kissat_defrag_vectors_impl hdeps.right
  have hDefrag := Watch.Spec.has_kissat_defrag_vectors hdeps.right
  have hPushM6 := Watch.Spec.has_kissat_push_watch_impl hdeps.right
  have hPush := Watch.Spec.has_kissat_push_watch hdeps.right
  have hPop := Watch.Spec.has_kissat_pop_watch hdeps.right
  have hLitRank := Spec.has_kissat_collect_lit_rank hrows
  have hSweepBinsRange := Spec.has_kissat_flush_binary_watches_range hrows
  have hRewatchRange := Spec.has_kissat_rewatch_clauses_range hrows
  have hRewatchArenaM6 := Spec.has_kissat_rewatch_arena_impl hrows
  have hSweepBinsM6cf := Spec.has_kissat_flush_binary_watches_impl hrows
  have hSweepCopy := Spec.has_kissat_sparse_sweep_clause hrows
  have hMovePass2 := Spec.has_kissat_move_redundant_pass2 hrows
  have hMoveEndBuf := Spec.has_kissat_move_redundant_buffered hrows
  have hMoveRedEnd := Spec.has_kissat_move_redundant_clauses_to_end hrows
  have hArenaSweepM6 := has_kissat_sparse_collect_impl_step13 hrows
  have hMarkReasonsM6 := Spec.has_kissat_mark_reason_clauses_impl hrows
  unfold Src.Collect.fns Spec.specs
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, trivial⟩
  · exact SpecEntry.Impl.of (kissat_collect_lit_rank_wp Γ)
  · exact SpecEntry.Impl.of (kissat_flush_binary_watches_range_wp Γ hDefragM6)
  · exact SpecEntry.Impl.of (kissat_rewatch_clauses_range_wp Γ hLitRank hPushM6)
  · exact SpecEntry.Impl.of (kissat_rewatch_arena_impl_wp Γ hRewatchRange)
  · exact SpecEntry.Impl.of (kissat_flush_binary_watches_impl_wp Γ hDefrag)
  · exact SpecEntry.Impl.of (kissat_flush_binary_watches_wp Γ hSweepBinsM6cf)
  · exact SpecEntry.Impl.of (kissat_sparse_sweep_clause_wp Γ hAssignLvl hPush hPop)
  · exact SpecEntry.Impl.of (kissat_rewatch_arena_wp Γ hRewatchArenaM6)
  · exact SpecEntry.Impl.of (kissat_move_redundant_pass2_wp Γ)
  · exact SpecEntry.Impl.of (kissat_move_redundant_buffered_wp Γ hMovePass2)
  · exact SpecEntry.Impl.of (kissat_move_redundant_clauses_to_end_wp Γ hMoveEndBuf)
  · exact SpecEntry.Impl.of
      (kissat_sparse_collect_impl_wp Γ hSweepBinsRange hArenaNext hSweepCopy hMoveRedEnd
        hRewatchRange)
  · exact SpecEntry.Impl.of (kissat_mark_reason_clauses_impl_wp Γ)
  · exact SpecEntry.Impl.of (kissat_sparse_collect_wp Γ hArenaSweepM6)
  · exact SpecEntry.Impl.of (kissat_mark_reason_clauses_wp Γ hMarkReasonsM6)

end LeanQbe.T.Examples.Kissat.Proof.Collect
