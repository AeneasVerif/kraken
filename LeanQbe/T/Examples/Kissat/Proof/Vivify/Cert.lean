/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Proof.Arena.Spec
public import LeanQbe.T.Examples.Kissat.Proof.Backtrack.Spec
public import LeanQbe.T.Examples.Kissat.Proof.Clause.Spec
public import LeanQbe.T.Examples.Kissat.Proof.PropSearch.Spec
public import LeanQbe.T.Examples.Kissat.Proof.Tiers.Spec
public import LeanQbe.T.Examples.Kissat.Proof.Watch.Spec
public import LeanQbe.T.Examples.Kissat.Proof.Vivify.Spec
public import LeanQbe.T.Examples.Kissat.Src.Vivify
public import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Examples.Kissat.Proof.Vivify.WpCore
import LeanQbe.T.Examples.Kissat.Proof.Vivify.WpSimplify
import LeanQbe.T.Examples.Kissat.Proof.Vivify.WpCommit
import LeanQbe.T.Examples.Kissat.Proof.Vivify.WpDeduce
import LeanQbe.T.Examples.Kissat.Proof.Vivify.WpCounts
import LeanQbe.T.Examples.Kissat.Proof.Vivify.WpInst
import LeanQbe.T.Examples.Kissat.Proof.Vivify.WpFinish
import LeanQbe.T.Examples.Kissat.Proof.Vivify.WpClause
import LeanQbe.T.Examples.Kissat.Proof.Vivify.WpCollect
import LeanQbe.T.Examples.Kissat.Proof.Vivify.WpSortFid
import LeanQbe.T.Examples.Kissat.Proof.Vivify.WpTop

/-!
# Canonical Segment Certificate for `Kissat.Src.Vivify` (`Kissat.Proof.Vivify.Cert`)

Proves `cert : SegCert Spec.deps Src.Vivify.fns Spec.specs` across all `28` functions of
`Kissat.Src.Vivify` via `Env.Sat.{left,right}`, upstream `*.Spec.has_*`, `Spec.has_*`, and
`SpecEntry.Impl.of`.
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Proof.Vivify

open LeanQbe.T
open LeanQbe.T.Examples.Kissat.Proof.Vivify.Spec

theorem cert : SegCert Spec.deps Src.Vivify.fns Spec.specs := by
  intro Γ hdeps hrows
  have hWatchDep := hdeps.right
  have hTiersDep := hdeps.left.right
  have hPropDep := hdeps.left.left.right
  have hClauseDep := hdeps.left.left.left.right
  have hBtDep := hdeps.left.left.left.left.right
  have hArenaNext := Arena.Spec.has_kissat_arena_next hdeps.left.left.left.left.left
  have hAssign := Backtrack.Spec.has_kissat_assign hBtDep
  have hBacktrack := Backtrack.Spec.has_kissat_backtrack hBtDep
  have hAddBin := Clause.Spec.has_kissat_new_binary_clause_impl hClauseDep
  have hAddUnit := Clause.Spec.has_kissat_assign_unit hClauseDep
  have hPropIgn := PropSearch.Spec.has_kissat_propagate_ignore hPropDep
  have hProp := PropSearch.Spec.has_kissat_search_propagate hPropDep
  have hSync := Tiers.Spec.has_kissat_sync_tier_limits hTiersDep
  have hGetTier1 := Tiers.Spec.has_kissat_get_tier1_limit hTiersDep
  have hGetTier2 := Tiers.Spec.has_kissat_get_tier2_limit hTiersDep
  have hDelaying := Tiers.Spec.has_kissat_delaying hTiersDep
  have hBump := Tiers.Spec.has_kissat_bump_delay hTiersDep
  have hReduce := Tiers.Spec.has_kissat_reduce_delay hTiersDep
  have hGetWm := Tiers.Spec.has_kissat_get_watermark_ro hTiersDep
  have hWatchPush := Watch.Spec.has_kissat_push_watch hWatchDep
  have hUnwatch := Watch.Spec.has_kissat_unwatch_large hWatchDep
  have hUnreason := has_kissat_vivify_unreason hrows
  have hWatchRank := has_kissat_vivify_watch_rank hrows
  have hBestWatch := has_kissat_vivify_best_watch hrows
  have hSimplify := has_kissat_vivify_simplify hrows
  have hCommit := has_kissat_vivify_commit hrows
  have hMarkGarb := has_kissat_vivify_mark_garbage hrows
  have hSubBin := has_kissat_vivify_subsumes_binary hrows
  have hSubCl := has_kissat_vivify_subsumes_clause hrows
  have hPromote := has_kissat_recompute_and_promote hrows
  have hDeduce := has_kissat_vivify_deduce hrows
  have hBestImpl := has_kissat_vivify_best_implied hrows
  have hReest := has_kissat_vivify_reestablish hrows
  have hInstChk := has_kissat_vivify_instantiate_check hrows
  have hInst := has_kissat_vivify_instantiate hrows
  have hFinish := has_kissat_vivify_finish hrows
  have hSift := has_kissat_vivify_sift_counts hrows
  have hSortCounts := has_kissat_vivify_sort_by_counts hrows
  have hHasL0 := has_kissat_vivify_has_root_lit hrows
  have hL0Simp := has_kissat_vivify_root_simplify hrows
  have hReuse := has_kissat_vivify_reuse_prefix hrows
  have hClause := has_kissat_vivify_clause hrows
  have hTierMatch := has_kissat_vivify_tier_match hrows
  have hClearTier := has_kissat_vivify_clear_tier hrows
  have hCollect := has_kissat_vivify_collect hrows
  have hSort2 := has_kissat_vivify_sort_sift hrows
  have hSortFid := has_kissat_vivify_sort_schedule hrows
  have hVivTier := has_kissat_vivify_tier hrows
  exact
    ⟨ SpecEntry.Impl.of (kissat_vivify_unreason_wp Γ hBacktrack)
    , SpecEntry.Impl.of (kissat_vivify_watch_rank_wp Γ)
    , SpecEntry.Impl.of (kissat_vivify_best_watch_wp Γ hWatchRank)
    , SpecEntry.Impl.of (kissat_vivify_simplify_wp Γ hUnwatch hAddUnit hAddBin hWatchPush)
    , SpecEntry.Impl.of
        (kissat_vivify_commit_wp Γ hBacktrack hUnwatch hAddUnit hAddBin hWatchPush hUnreason
          hBestWatch)
    , SpecEntry.Impl.of (kissat_vivify_mark_garbage_wp Γ hUnreason hUnwatch)
    , SpecEntry.Impl.of (kissat_vivify_subsumes_binary_wp Γ)
    , SpecEntry.Impl.of (kissat_vivify_subsumes_clause_wp Γ)
    , SpecEntry.Impl.of (kissat_recompute_and_promote_wp Γ)
    , SpecEntry.Impl.of (kissat_vivify_deduce_wp Γ hPromote hSubBin hSubCl)
    , SpecEntry.Impl.of (kissat_vivify_best_implied_wp Γ)
    , SpecEntry.Impl.of (kissat_vivify_reestablish_wp Γ hBacktrack)
    , SpecEntry.Impl.of (kissat_vivify_instantiate_check_wp Γ)
    , SpecEntry.Impl.of
        (kissat_vivify_instantiate_wp Γ hBacktrack hAssign hPropIgn hDeduce hInstChk hCommit)
    , SpecEntry.Impl.of
        (kissat_vivify_finish_wp Γ hDeduce hMarkGarb hBacktrack hCommit hReest hInst)
    , SpecEntry.Impl.of (kissat_vivify_sift_counts_wp Γ)
    , SpecEntry.Impl.of (kissat_vivify_sort_by_counts_wp Γ hSift)
    , SpecEntry.Impl.of (kissat_vivify_has_root_lit_wp Γ)
    , SpecEntry.Impl.of (kissat_vivify_root_simplify_wp Γ hHasL0 hBacktrack hSimplify)
    , SpecEntry.Impl.of (kissat_vivify_reuse_prefix_wp Γ hBacktrack)
    , SpecEntry.Impl.of
        (kissat_vivify_clause_wp Γ hL0Simp hSortCounts hReuse hBestImpl hAssign hPropIgn
          hBacktrack hFinish)
    , SpecEntry.Impl.of (kissat_vivify_tier_match_wp Γ)
    , SpecEntry.Impl.of (kissat_vivify_clear_tier_wp Γ hTierMatch hArenaNext)
    , SpecEntry.Impl.of (kissat_vivify_collect_wp Γ hTierMatch hArenaNext)
    , SpecEntry.Impl.of (kissat_vivify_sort_sift_wp Γ hSortCounts hWatchRank hUnwatch hWatchPush)
    , SpecEntry.Impl.of (kissat_vivify_sort_schedule_wp Γ hSort2)
    , SpecEntry.Impl.of
        (kissat_vivify_tier_wp Γ hCollect hSort2 hSortFid hClearTier hClause hBacktrack hProp
          hGetWm hArenaNext)
    , SpecEntry.Impl.of
        (kissat_vivify_wp Γ hVivTier hGetTier1 hGetTier2 hGetWm hSync hBump hReduce
          hDelaying hBacktrack)
    , trivial
    ⟩

end LeanQbe.T.Examples.Kissat.Proof.Vivify
