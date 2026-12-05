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
import LeanQbe.T.Examples.Kissat.Proofs.Vivify.kissat_vivify_instantiate_check
import LeanQbe.T.Examples.Kissat.Proofs.Vivify.kissat_vivify_instantiate
import LeanQbe.T.Examples.Kissat.Proofs.Vivify.kissat_vivify_finish
import LeanQbe.T.Examples.Kissat.Proofs.Vivify.kissat_vivify_sift_counts
import LeanQbe.T.Examples.Kissat.Proofs.Vivify.kissat_vivify_sort_by_counts
import LeanQbe.T.Examples.Kissat.Proofs.Vivify.kissat_vivify_has_root_lit
import LeanQbe.T.Examples.Kissat.Proofs.Vivify.kissat_vivify_root_simplify
import LeanQbe.T.Examples.Kissat.Proofs.Vivify.kissat_vivify_reuse_prefix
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

public theorem specs_nodup : (specs.map SpecEntry.name).Nodup := Spec.Vivify.specs_nodup

public theorem specs_noExit : specs.all SpecEntry.noExit = true := Spec.Vivify.specs_noExit

/-- Full `28`-function FrameCalc segment certificate for `Src.Vivify.fns`. -/
public theorem cert : SegCert deps fns specs := by
  intro Γ hDeps hOwn
  have hAr : Γ.Sat Spec.Arena.specs := fun e he => hDeps e (by
    simp only [deps, List.mem_append]; exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl he)))))
  have hBtSpec : Γ.Sat Spec.Backtrack.specs := fun e he => hDeps e (by
    simp only [deps, List.mem_append]; exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr he)))))
  have hCl : Γ.Sat Spec.Clause.specs := fun e he => hDeps e (by
    simp only [deps, List.mem_append]; exact Or.inl (Or.inl (Or.inl (Or.inr he))))
  have hLim : Γ.Sat Spec.Limits.specs := fun e he => hDeps e (by
    simp only [deps, List.mem_append]; exact Or.inl (Or.inl (Or.inr he)))
  have hMarkAdded : Γ.Has "kissat_mark_added_literal" Spec.Limits.markAddedLiteralSpec :=
    Env.Sat.has hLim
      (e := ⟨"kissat_mark_added_literal", [i64, i32], [], Spec.Limits.markAddedLiteralSpec, true⟩)
      (by simp [Spec.Limits.specs]) (by xfree)
  have hTr : Γ.Sat Spec.Tiers.specs := fun e he => hDeps e (by
    simp only [deps, List.mem_append]; exact Or.inl (Or.inr he))
  have hNext := Spec.Arena.has_kissat_arena_next hAr
  have hBt : Γ.Has "kissat_backtrack" Spec.Backtrack.backtrackSpec :=
    Env.Sat.has hBtSpec
      (e := ⟨"kissat_backtrack", [i64, i64], [], Spec.Backtrack.backtrackSpec, true⟩)
      (by simp [Spec.Backtrack.specs]) (by xfree)
  have hAssign : Γ.Has "kissat_assign" Spec.Backtrack.assignSpec :=
    Env.Sat.has hBtSpec
      (e := ⟨"kissat_assign", [i64, i32, i32], [], Spec.Backtrack.assignSpec, true⟩)
      (by simp [Spec.Backtrack.specs]) (by xfree)
  have hUnit : Γ.Has "kissat_assign_unit" Spec.Clause.assignUnitSpec :=
    Env.Sat.has hCl
      (e := ⟨"kissat_assign_unit", [i64, i32], [.bool], Spec.Clause.assignUnitSpec, true⟩)
      (by simp [Spec.Clause.specs]) (by xfree)
  have hBin : Γ.Has "kissat_new_binary_clause_impl" Spec.Clause.addBinSpec :=
    Env.Sat.has hCl
      (e := ⟨"kissat_new_binary_clause_impl", [i64, i32, i32], [i64],
        Spec.Clause.addBinSpec, true⟩)
      (by simp [Spec.Clause.specs]) (by xfree)
  have hGetWm := Spec.Tiers.has_kissat_get_watermark hTr
  have hT1 := Spec.Tiers.has_kissat_get_tier1_limit hTr
  have hT2 := Spec.Tiers.has_kissat_get_tier2_limit hTr
  have hDelay := Spec.Tiers.has_kissat_delaying hTr
  have hBump := Spec.Tiers.has_kissat_bump_delay hTr
  have hReduce := Spec.Tiers.has_kissat_reduce_delay hTr
  have hSync := Spec.Tiers.has_kissat_sync_tier_limits hTr
  have hPush : Γ.Has "kissat_push_watch" pushWatchSpec :=
    Env.Sat.has hDeps
      (e := ⟨"kissat_push_watch", [i64, i32, i32, i32, i32], [.bool], pushWatchSpec, true⟩)
      (by simp [deps]) pushWatchSpec_xfree
  have hUnw : Γ.Has "kissat_unwatch_large" unwatchLargeSpec :=
    Env.Sat.has hDeps
      (e := ⟨"kissat_unwatch_large", [i64, i32, i32], [], unwatchLargeSpec, true⟩)
      (by simp [deps]) unwatchLargeSpec_xfree
  have hPropIgn : Γ.Has "kissat_propagate_ignore" vivPropIgnoreSpec :=
    Env.Sat.has hDeps
      (e := ⟨"kissat_propagate_ignore", [i64, i64], [i64], vivPropIgnoreSpec, true⟩)
      (by simp [deps]) vivPropIgnoreSpec_xfree
  have hFlushTrail : Γ.Has "kissat_flush_trail" Spec.PropSearch.flushTrailSpec :=
    Env.Sat.has hDeps
      (e := ⟨"kissat_flush_trail", [i64], [i64], Spec.PropSearch.flushTrailSpec, true⟩)
      (by simp [deps]) Spec.PropSearch.flushTrailSpec_xfree
  have hWatchLarge : Γ.Has "kissat_watch_large_clauses" Spec.Collect.watchLargeClausesSpec :=
    Env.Sat.has hDeps
      (e := ⟨"kissat_watch_large_clauses", [i64], [], Spec.Collect.watchLargeClausesSpec, true⟩)
      (by simp [deps]) Spec.Collect.watchLargeClausesSpec_xfree
  have hFlushDedup :
      Γ.Has "kissat_flush_large_watches_dedup" Spec.Collect.flushLargeWatchesDedupSpec :=
    Env.Sat.has hDeps
      (e := ⟨"kissat_flush_large_watches_dedup", [i64], [],
        Spec.Collect.flushLargeWatchesDedupSpec, true⟩)
      (by simp [deps]) Spec.Collect.flushLargeWatchesDedupSpec_xfree
  have hUnreason := Spec.Vivify.has_kissat_vivify_unreason hOwn
  have hBestWatchSlice := Spec.Vivify.has_kissat_vivify_best_watch_slice hOwn
  have hSimp := Spec.Vivify.has_kissat_vivify_simplify hOwn
  have hCommit := Spec.Vivify.has_kissat_vivify_commit hOwn
  have hMark := Spec.Vivify.has_kissat_vivify_mark_garbage hOwn
  have hSubBin := Spec.Vivify.has_kissat_vivify_subsumes_binary hOwn
  have hSubCl := Spec.Vivify.has_kissat_vivify_subsumes_clause hOwn
  have hPromote := Spec.Vivify.has_kissat_recompute_and_promote hOwn
  have hDed := Spec.Vivify.has_kissat_vivify_deduce hOwn
  have hBestImpl := Spec.Vivify.has_kissat_vivify_best_implied hOwn
  have hReest := Spec.Vivify.has_kissat_vivify_reestablish hOwn
  have hInst := Spec.Vivify.has_kissat_vivify_instantiate hOwn
  have hFinish := Spec.Vivify.has_kissat_vivify_finish hOwn
  have hSift := Spec.Vivify.has_kissat_vivify_sift_counts hOwn
  have hSortCounts := Spec.Vivify.has_kissat_vivify_sort_by_counts hOwn
  have hHasL0 := Spec.Vivify.has_kissat_vivify_has_root_lit hOwn
  have hClause := Spec.Vivify.has_kissat_vivify_clause hOwn
  have hMatch := Spec.Vivify.has_kissat_vivify_tier_match hOwn
  have hCollect := Spec.Vivify.has_kissat_vivify_collect hOwn
  have hSortSift := Spec.Vivify.has_kissat_vivify_sort_sift hOwn
  have hSortSched := Spec.Vivify.has_kissat_vivify_sort_schedule hOwn
  have hTier := Spec.Vivify.has_kissat_vivify_tier hOwn
  simp only [fns, specs, Src.Vivify.fns, Spec.Vivify.specs]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, trivial⟩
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
  · exact ⟨⟨rfl, rfl, rfl⟩, kissat_vivify_instantiate_check_wp Γ⟩
  · exact ⟨⟨rfl, rfl, rfl⟩,
      kissat_vivify_instantiate_wp Γ hBt hAssign hPropIgn hUnw hBin hMarkAdded hUnreason
        hBestWatchSlice hPush⟩
  · exact ⟨⟨rfl, rfl, rfl⟩,
      kissat_vivify_finish_wp Γ hDed hMark hBt hCommit hReest hInst hMarkAdded⟩
  · exact ⟨⟨rfl, rfl, rfl⟩, kissat_vivify_sift_counts_wp Γ⟩
  · exact ⟨⟨rfl, rfl, rfl⟩, kissat_vivify_sort_by_counts_wp Γ hSift⟩
  · exact ⟨⟨rfl, rfl, rfl⟩, kissat_vivify_has_root_lit_wp Γ⟩
  · exact ⟨⟨rfl, rfl, rfl⟩, kissat_vivify_root_simplify_wp Γ hHasL0 hBt hSimp⟩
  · exact ⟨⟨rfl, rfl, rfl⟩, kissat_vivify_reuse_prefix_wp Γ hBt⟩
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

end LeanQbe.T.Examples.Kissat.Proofs.Vivify
