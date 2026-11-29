/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Proof.Arena.Spec
public import LeanQbe.T.Examples.Kissat.Proof.Backtrack.Spec
public import LeanQbe.T.Examples.Kissat.Proof.Clause.Spec
public import LeanQbe.T.Examples.Kissat.Proof.Collect.Spec
public import LeanQbe.T.Examples.Kissat.Proof.Dense.Spec
public import LeanQbe.T.Examples.Kissat.Proof.PropSearch.Spec
public import LeanQbe.T.Examples.Kissat.Proof.Watch.Spec
public import LeanQbe.T.Examples.Kissat.Src.Dense
public import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Examples.Kissat.Proof.Dense.WpOccEnter
import LeanQbe.T.Examples.Kissat.Proof.Dense.WpRebuild
import LeanQbe.T.Examples.Kissat.Proof.Dense.WpDenseProp
import LeanQbe.T.Examples.Kissat.Proof.Dense.WpFlushUnits
import LeanQbe.T.Examples.Kissat.Proof.Dense.WpWatchLarge

/-!
# Segment Certificate for `Kissat.Src.Dense` (`Proof.Dense.Cert`)

Establishes `cert : SegCert Spec.deps Src.Dense.fns Spec.specs` on `CanonicalEnv`
covering all `10` functions in `Src.Dense.fns` (`0` legacy imports, `0` `@[expose]` on
theorems, lemmas, or sections).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Kissat.Proof.Dense

open LeanQbe.T
open LeanQbe.T.Examples.Kissat.Src.Dense

public section

/-- Canonical segment certificate for `Kissat.Src.Dense` (`10` functions). -/
theorem cert : SegCert Spec.deps Src.Dense.fns Spec.specs := by
  intro Γ hDeps hSat
  simp only [Spec.deps, Env.Sat.append_iff] at hDeps
  rcases hDeps with ⟨⟨⟨⟨⟨hAr, hBk⟩, hCl⟩, hCol⟩, hPs⟩, hWa⟩
  have hArenaNext := Arena.Spec.has_kissat_arena_next hAr
  have hAssign := Backtrack.Spec.has_kissat_assign_at_level hBk
  have hBacktrack := Backtrack.Spec.has_kissat_backtrack hBk
  have hAddUnit := Clause.Spec.has_kissat_assign_unit hCl
  have hLitRank := Collect.Spec.has_kissat_collect_lit_rank hCol
  have hSweepBins := Collect.Spec.has_kissat_flush_binary_watches hCol
  have hSweep := Collect.Spec.has_kissat_sparse_collect hCol
  have hProp := PropSearch.Spec.has_kissat_search_propagate hPs
  have hFlush := PropSearch.Spec.has_kissat_flush_trail hPs
  have hWatchPush := Watch.Spec.has_kissat_push_watch_impl hWa
  have hWatchPushFull := Watch.Spec.has_kissat_push_watch hWa
  have hSort := Watch.Spec.has_kissat_sort_binary_watches hWa
  have hEx := Spec.has_kissat_enter_dense_mode_extended hSat
  have hNosort := Spec.has_kissat_resume_sparse_nosort hSat
  have hPropLit := Spec.has_kissat_dense_propagate_literal hSat
  have hPropUnit := Spec.has_kissat_dense_propagate_unit hSat
  exact
    ⟨ SpecEntry.Impl.of (kissat_count_occurrences_wp Γ)
    , SpecEntry.Impl.of
        (kissat_enter_dense_mode_extended_wp Γ hBacktrack hFlush hSweep hProp hSweepBins
          hWatchPushFull
          hArenaNext)
    , SpecEntry.Impl.of (kissat_enter_dense_mode_wp Γ hEx)
    , SpecEntry.Impl.of (kissat_resume_sparse_nosort_wp Γ hSweep hProp)
    , SpecEntry.Impl.of (kissat_resume_sparse_mode_wp Γ hNosort hSort)
    , SpecEntry.Impl.of (kissat_dense_propagate_literal_wp Γ hAssign)
    , SpecEntry.Impl.of (kissat_dense_propagate_wp Γ hPropLit)
    , SpecEntry.Impl.of (kissat_dense_propagate_unit_wp Γ hAddUnit)
    , SpecEntry.Impl.of (kissat_dense_flush_units_wp Γ hPropUnit)
    , SpecEntry.Impl.of (kissat_watch_large_clauses_wp Γ hArenaNext hLitRank hWatchPush)
    , trivial
    ⟩

end

end LeanQbe.T.Examples.Kissat.Proof.Dense
