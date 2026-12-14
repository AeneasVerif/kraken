/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Arena
public import LeanQbe.T.Examples.Kissat.Spec.Backtrack
public import LeanQbe.T.Examples.Kissat.Spec.Clause
public import LeanQbe.T.Examples.Kissat.Spec.Limits
public import LeanQbe.T.Examples.Kissat.Spec.Tiers
public import LeanQbe.T.Examples.Kissat.Spec.Vivify
public import LeanQbe.T.Examples.Kissat.Src.Vivify
public import LeanQbe.T.Examples.Kissat.Proofs.Dense.Deps
public import LeanQbe.T.Examples.Kissat.Proofs.Vivify.Deps
public import LeanQbe.T.Examples.Kissat.Proofs.Vivify.DepsV2
public import LeanQbe.T.Logic.CanonicalEnv
public import LeanQbe.T.Examples.Kissat.Proofs.Lib.SubsystemCert
import LeanQbe.T.Examples.Kissat.Proofs.Lib.CertTactics
import LeanQbe.T.Examples.Kissat.Proofs.Vivify.kissat_vivify_unreason
import LeanQbe.T.Examples.Kissat.Proofs.Vivify.kissat_vivify_best_watch_slice
import LeanQbe.T.Examples.Kissat.Proofs.Vivify.kissat_vivify_simplify
import LeanQbe.T.Examples.Kissat.Proofs.Vivify.kissat_vivify_commit
import LeanQbe.T.Examples.Kissat.Proofs.Vivify.kissat_vivify_mark_garbage
import LeanQbe.T.Examples.Kissat.Proofs.Vivify.kissat_vivify_subsumes_binary
import LeanQbe.T.Examples.Kissat.Proofs.Vivify.kissat_vivify_subsumes_clause
import LeanQbe.T.Examples.Kissat.Proofs.Vivify.kissat_recompute_and_promote
import LeanQbe.T.Examples.Kissat.Proofs.Vivify.kissat_vivify_deduce
import LeanQbe.T.Examples.Kissat.Proofs.Vivify.kissat_vivify_best_implied
import LeanQbe.T.Examples.Kissat.Proofs.Vivify.kissat_vivify_reestablish
import LeanQbe.T.Examples.Kissat.Proofs.Vivify.kissat_vivify_instantiate
import LeanQbe.T.Examples.Kissat.Proofs.Vivify.kissat_vivify_finish
import LeanQbe.T.Examples.Kissat.Proofs.Vivify.kissat_vivify_sift_counts
import LeanQbe.T.Examples.Kissat.Proofs.Vivify.kissat_vivify_sort_by_counts
import LeanQbe.T.Examples.Kissat.Proofs.Vivify.kissat_vivify_clause
import LeanQbe.T.Examples.Kissat.Proofs.Vivify.kissat_vivify_tier_match
import LeanQbe.T.Examples.Kissat.Proofs.Vivify.kissat_vivify_collect
import LeanQbe.T.Examples.Kissat.Proofs.Vivify.kissat_vivify_sort_sift
import LeanQbe.T.Examples.Kissat.Proofs.Vivify.kissat_vivify_sort_schedule
import LeanQbe.T.Examples.Kissat.Proofs.Vivify.kissat_vivify_tier
import LeanQbe.T.Examples.Kissat.Proofs.Vivify.kissat_vivify

/-!
# Canonical Upward-Only Certificate Hub for `Vivify` (`Proofs.Vivify`)

Assembles `SegCert deps Src.Vivify.fns Spec.Vivify.specs` from all `28` per-function FrameCalc
WP proofs under `LeanQbe.T.Examples.Kissat.Proofs.Vivify.*` (`17` V1 leaves + `11` V2 leaves,
`0` `Proof.*` imports, `0` `FullMem`, `0` `public section`, `set_option framecalc.check true`).
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.Kissat.Proofs.Vivify

open LeanQbe.T
open LeanQbe.T.Examples.Kissat
open LeanQbe.T.Examples.Kissat.Proofs.Lib
open LeanQbe.T.Examples.Kissat.Proofs.Dense

/-- Small-footprint upstream specification table covering all external callees of `Src.Vivify`. -/
@[expose] public def deps : List SpecEntry :=
  Spec.Arena.specs ++ Spec.Backtrack.specs ++ Spec.Clause.specs ++ Spec.Limits.specs ++
    Spec.Tiers.specs ++
    [ ⟨"kissat_push_watch", [i64, i32, i32, i32, i32], [.bool], pushWatchSpec, true⟩
    , ⟨"kissat_unwatch_large", [i64, i32, i32], [], unwatchLargeSpec, true⟩
    , ⟨"kissat_propagate_ignore", [i64, i64], [i64], vivPropIgnoreSpec, true⟩
    , ⟨"kissat_flush_trail", [i64], [i64], Spec.PropSearch.flushTrailSpec, true⟩
    , ⟨"kissat_watch_large_clauses", [i64], [], Spec.Collect.watchLargeClausesSpec, true⟩
    , ⟨"kissat_flush_large_watches_dedup", [i64], [],
        Spec.Collect.flushLargeWatchesDedupSpec, true⟩ ]

/-- All `28` Kissat vivify C0 functions (`Src.Vivify.fns`). -/
public abbrev fns : List Fn := Src.Vivify.fns

/-- Canonical `28`-row specification table (`Spec.Vivify.specs`). -/
public abbrev specs : List SpecEntry := Spec.Vivify.specs

public theorem specs_sigs : specs.map SpecEntry.sig = fns.map Fn.sig := rfl

public theorem specs_nodup : (specs.map SpecEntry.name).Nodup := by decide

public theorem specs_noExit : specs.all SpecEntry.noExit = true := rfl

/-- Full `28`-function FrameCalc segment certificate for `Src.Vivify.fns`. -/
public theorem cert : SegCert deps fns specs := by
  intro Γ hDeps hOwn
  have hAr : Γ.Sat Spec.Arena.specs := by sat_proj hDeps
  have hBtSpec : Γ.Sat Spec.Backtrack.specs := by sat_proj hDeps
  have hCl : Γ.Sat Spec.Clause.specs := by sat_proj hDeps
  have hLim : Γ.Sat Spec.Limits.specs := by sat_proj hDeps
  have hTr : Γ.Sat Spec.Tiers.specs := by sat_proj hDeps
  have hExt := hDeps.right
  have hMarkAdded : Γ.Has "kissat_mark_added_literal" Spec.Limits.markAddedLiteralSpec :=
    SpecTable.has_at hLim 14 rfl (by xfree)
  have hNext := Spec.Arena.has_kissat_arena_next hAr
  have hBt : Γ.Has "kissat_backtrack" Spec.Backtrack.backtrackSpec :=
    SpecTable.has_at hBtSpec 5 rfl (by xfree)
  have hAssign : Γ.Has "kissat_assign" Spec.Backtrack.assignSpec :=
    SpecTable.has_at hBtSpec 2 rfl (by xfree)
  have hUnit : Γ.Has "kissat_assign_unit" Spec.Clause.assignUnitSpec :=
    SpecTable.has_at hCl 4 rfl (by xfree)
  have hBin : Γ.Has "kissat_new_binary_clause_impl" Spec.Clause.addBinSpec :=
    SpecTable.has_at hCl 1 rfl (by xfree)
  have hGetWm : Γ.Has "kissat_get_watermark" Spec.Tiers.getWatermarkSpec :=
    SpecTable.has_at hTr 13 rfl (by
      rintro ⟨_, k, ⟨⟩⟩ _ _ _ _ hwm
      by_cases hk : k.toNat < 8 <;>
        simpa [Spec.Tiers.getWatermarkSpec, Spec.Tiers.wmGetSpec, hk] using hwm)
  have hT1 : Γ.Has "kissat_get_tier1_limit" Spec.Tiers.getTier1LimitSpec :=
    SpecTable.has_at hTr 8 rfl (by xfree)
  have hT2 : Γ.Has "kissat_get_tier2_limit" Spec.Tiers.getTier2LimitSpec :=
    SpecTable.has_at hTr 9 rfl (by xfree)
  have hDelay : Γ.Has "kissat_delaying" Spec.Tiers.delayingSpec :=
    SpecTable.has_at hTr 10 rfl (by xfree)
  have hBump : Γ.Has "kissat_bump_delay" Spec.Tiers.bumpDelaySpec :=
    SpecTable.has_at hTr 11 rfl (by xfree)
  have hReduce : Γ.Has "kissat_reduce_delay" Spec.Tiers.reduceDelaySpec :=
    SpecTable.has_at hTr 12 rfl (by xfree)
  have hSync : Γ.Has "kissat_sync_tier_limits" Spec.Tiers.syncTierLimitsSpec :=
    SpecTable.has_at hTr 3 rfl (by xfree)
  have hPush : Γ.Has "kissat_push_watch" pushWatchSpec :=
    SpecTable.has_at hExt 0 rfl pushWatchSpec_xfree
  have hUnw : Γ.Has "kissat_unwatch_large" unwatchLargeSpec :=
    SpecTable.has_at hExt 1 rfl unwatchLargeSpec_xfree
  have hPropIgn : Γ.Has "kissat_propagate_ignore" vivPropIgnoreSpec :=
    SpecTable.has_at hExt 2 rfl vivPropIgnoreSpec_xfree
  have hFlushTrail : Γ.Has "kissat_flush_trail" Spec.PropSearch.flushTrailSpec :=
    SpecTable.has_at hExt 3 rfl Spec.PropSearch.flushTrailSpec_xfree
  have hWatchLarge : Γ.Has "kissat_watch_large_clauses" Spec.Collect.watchLargeClausesSpec :=
    SpecTable.has_at hExt 4 rfl (by xfree)
  have hFlushDedup :
      Γ.Has "kissat_flush_large_watches_dedup" Spec.Collect.flushLargeWatchesDedupSpec :=
    SpecTable.has_at hExt 5 rfl (by xfree)
  have hUnreason : Γ.Has "kissat_vivify_unreason" Spec.Vivify.vivUnreasonSpec :=
    SpecTable.has_at hOwn 0 rfl (by xfree)
  have hBestWatchSlice :
      Γ.Has "kissat_vivify_best_watch_slice" Spec.Vivify.vivBestWatchSliceSpec :=
    SpecTable.has_at hOwn 1 rfl (by xfree)
  have hSimp : Γ.Has "kissat_vivify_simplify" Spec.Vivify.vivSimplifySpec :=
    SpecTable.has_at hOwn 2 rfl (by xfree)
  have hCommit : Γ.Has "kissat_vivify_commit" Spec.Vivify.vivCommitSpec :=
    SpecTable.has_at hOwn 3 rfl (by xfree)
  have hMark : Γ.Has "kissat_vivify_mark_garbage" Spec.Vivify.vivMarkGarbSpec :=
    SpecTable.has_at hOwn 4 rfl (by xfree)
  have hSubBin : Γ.Has "kissat_vivify_subsumes_binary" Spec.Vivify.vivSubsumesBinSpec :=
    SpecTable.has_at hOwn 5 rfl (by xfree)
  have hSubCl : Γ.Has "kissat_vivify_subsumes_clause" Spec.Vivify.vivSubsumesClSpec :=
    SpecTable.has_at hOwn 6 rfl (by xfree)
  have hPromote : Γ.Has "kissat_recompute_and_promote" Spec.Vivify.vivRecomputePromoteSpec :=
    SpecTable.has_at hOwn 7 rfl (by xfree)
  have hDed : Γ.Has "kissat_vivify_deduce" Spec.Vivify.vivDeduceSpec :=
    SpecTable.has_at hOwn 8 rfl (by xfree)
  have hBestImpl : Γ.Has "kissat_vivify_best_implied" Spec.Vivify.vivBestImpliedSpec :=
    SpecTable.has_at hOwn 9 rfl (by xfree)
  have hReest : Γ.Has "kissat_vivify_reestablish" Spec.Vivify.vivReestablishSpec :=
    SpecTable.has_at hOwn 10 rfl (by xfree)
  have hInst : Γ.Has "kissat_vivify_instantiate" Spec.Vivify.vivInstSpec :=
    SpecTable.has_at hOwn 11 rfl (by xfree)
  have hFinish : Γ.Has "kissat_vivify_finish" Spec.Vivify.vivFinishSpec :=
    SpecTable.has_at hOwn 12 rfl (by xfree)
  have hSift : Γ.Has "kissat_vivify_sift_counts" Spec.Vivify.vivSiftCountsSpec :=
    SpecTable.has_at hOwn 13 rfl (by xfree)
  have hSortCounts : Γ.Has "kissat_vivify_sort_by_counts" Spec.Vivify.vivSortCountsSpec :=
    SpecTable.has_at hOwn 14 rfl (by xfree)
  have hClause : Γ.Has "kissat_vivify_clause" Spec.Vivify.vivClauseSpec :=
    SpecTable.has_at hOwn 15 rfl (by xfree)
  have hMatch : Γ.Has "kissat_vivify_tier_match" Spec.Vivify.vivTierMatchSpec :=
    SpecTable.has_at hOwn 16 rfl (by xfree)
  have hCollect : Γ.Has "kissat_vivify_collect" Spec.Vivify.vivCollectSpec :=
    SpecTable.has_at hOwn 17 rfl (by xfree)
  have hSortSift : Γ.Has "kissat_vivify_sort_sift" Spec.Vivify.vivSortSiftSpec :=
    SpecTable.has_at hOwn 18 rfl (by xfree)
  have hSortSched : Γ.Has "kissat_vivify_sort_schedule" Spec.Vivify.vivSortScheduleSpec :=
    SpecTable.has_at hOwn 19 rfl (by xfree)
  have hTier : Γ.Has "kissat_vivify_tier" Spec.Vivify.vivifyTierSpec :=
    SpecTable.has_at hOwn 20 rfl (by xfree)
  simp only [fns, specs, Src.Vivify.fns, Spec.Vivify.specs]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, trivial⟩
  · exact ⟨⟨rfl, rfl, rfl⟩, kissat_vivify_unreason_wp Γ hBt⟩
  · exact ⟨⟨rfl, rfl, rfl⟩, kissat_vivify_best_watch_slice_wp Γ⟩
  · exact ⟨⟨rfl, rfl, rfl⟩, kissat_vivify_simplify_wp Γ hUnit hBin⟩
  · exact ⟨⟨rfl, rfl, rfl⟩,
      kissat_vivify_commit_wp Γ hBt hUnreason hBestWatchSlice hUnw hUnit hBin hPush hMarkAdded
        hPropIgn⟩
  · exact ⟨⟨rfl, rfl, rfl⟩, kissat_vivify_mark_garbage_wp Γ hUnreason⟩
  · exact ⟨⟨rfl, rfl, rfl⟩, kissat_vivify_subsumes_binary_wp Γ⟩
  · exact ⟨⟨rfl, rfl, rfl⟩, kissat_vivify_subsumes_clause_wp Γ⟩
  · exact ⟨⟨rfl, rfl, rfl⟩, kissat_recompute_and_promote_wp Γ⟩
  · exact ⟨⟨rfl, rfl, rfl⟩, kissat_vivify_deduce_wp Γ hPromote hSubBin hSubCl⟩
  · exact ⟨⟨rfl, rfl, rfl⟩, kissat_vivify_best_implied_wp Γ⟩
  · exact ⟨⟨rfl, rfl, rfl⟩, kissat_vivify_reestablish_wp Γ hBt⟩
  · exact ⟨⟨rfl, rfl, rfl⟩,
      kissat_vivify_instantiate_wp Γ hBt hAssign hPropIgn hUnw hBin hMarkAdded hUnreason
        hBestWatchSlice hPush⟩
  · exact ⟨⟨rfl, rfl, rfl⟩,
      kissat_vivify_finish_wp Γ hDed hMark hBt hCommit hReest hInst hMarkAdded⟩
  · exact ⟨⟨rfl, rfl, rfl⟩, kissat_vivify_sift_counts_wp Γ⟩
  · exact ⟨⟨rfl, rfl, rfl⟩, kissat_vivify_sort_by_counts_wp Γ hSift⟩
  · exact ⟨⟨rfl, rfl, rfl⟩,
      kissat_vivify_clause_wp Γ hSortCounts hAssign hPropIgn hBestImpl hFinish hBt hMark hUnit⟩
  · exact ⟨⟨rfl, rfl, rfl⟩, kissat_vivify_tier_match_wp Γ⟩
  · exact ⟨⟨rfl, rfl, rfl⟩, kissat_vivify_collect_wp Γ hMatch hNext hSimp⟩
  · exact ⟨⟨rfl, rfl, rfl⟩, kissat_vivify_sort_sift_wp Γ hSortCounts⟩
  · exact ⟨⟨rfl, rfl, rfl⟩, kissat_vivify_sort_schedule_wp Γ⟩
  · exact ⟨⟨rfl, rfl, rfl⟩,
      kissat_vivify_tier_wp Γ hBt hFlushDedup hCollect hWatchLarge hSortSift hSortSched hGetWm
        hClause hPropIgn⟩
  · exact ⟨⟨rfl, rfl, rfl⟩,
      kissat_vivify_wp Γ hBt hT1 hT2 hDelay hGetWm hTier hBump hReduce hSync hFlushTrail⟩

@[expose] public def subsysCert : SubsystemCert :=
  ⟨fns, specs, deps, specs_sigs, specs_noExit, cert⟩

end LeanQbe.T.Examples.Kissat.Proofs.Vivify
