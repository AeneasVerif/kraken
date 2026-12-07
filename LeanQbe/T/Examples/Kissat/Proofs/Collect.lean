/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Arena
public import LeanQbe.T.Examples.Kissat.Spec.Backtrack
public import LeanQbe.T.Examples.Kissat.Spec.Watch
public import LeanQbe.T.Examples.Kissat.Spec.Collect
public import LeanQbe.T.Examples.Kissat.Src.Collect
public import LeanQbe.T.Examples.Kissat.Proofs.Collect.Deps
public import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Examples.Kissat.Proofs.Collect.kissat_collect_lit_rank
import LeanQbe.T.Examples.Kissat.Proofs.Collect.kissat_flush_binary_watches_range
import LeanQbe.T.Examples.Kissat.Proofs.Collect.kissat_rewatch_clauses_range
import LeanQbe.T.Examples.Kissat.Proofs.Collect.kissat_rewatch_arena_impl
import LeanQbe.T.Examples.Kissat.Proofs.Collect.kissat_watch_large_clauses
import LeanQbe.T.Examples.Kissat.Proofs.Collect.kissat_flush_large_connected
import LeanQbe.T.Examples.Kissat.Proofs.Collect.kissat_flush_large_watches_dedup
import LeanQbe.T.Examples.Kissat.Proofs.Collect.kissat_flush_elim_large_clauses
import LeanQbe.T.Examples.Kissat.Proofs.Collect.kissat_flush_binary_watches_impl
import LeanQbe.T.Examples.Kissat.Proofs.Collect.kissat_flush_binary_watches
import LeanQbe.T.Examples.Kissat.Proofs.Collect.kissat_sparse_sweep_clause
import LeanQbe.T.Examples.Kissat.Proofs.Collect.kissat_rewatch_arena
import LeanQbe.T.Examples.Kissat.Proofs.Collect.kissat_move_redundant_pass2
import LeanQbe.T.Examples.Kissat.Proofs.Collect.kissat_move_redundant_buffered
import LeanQbe.T.Examples.Kissat.Proofs.Collect.kissat_move_redundant_clauses_to_end
import LeanQbe.T.Examples.Kissat.Proofs.Collect.kissat_sparse_collect_impl
import LeanQbe.T.Examples.Kissat.Proofs.Collect.kissat_mark_reason_clauses_impl
import LeanQbe.T.Examples.Kissat.Proofs.Collect.kissat_sparse_collect_reduce
import LeanQbe.T.Examples.Kissat.Proofs.Collect.kissat_sparse_collect
import LeanQbe.T.Examples.Kissat.Proofs.Collect.kissat_dense_collect
import LeanQbe.T.Examples.Kissat.Proofs.Collect.kissat_mark_reason_clauses

/-!
# Canonical Upward-Only Certificate Hub for `Collect` (`Proofs.Collect`)

Assembles `SegCert deps Src.Collect.fns Spec.Collect.specs` from the `21` per-function FrameCalc
WP proofs under `LeanQbe.T.Examples.Kissat.Proofs.Collect.*` (`0` `Proof.*` imports, `0` `FullMem`,
`0` `public section`).
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.Kissat.Proofs.Collect

open LeanQbe.T
open LeanQbe.T.Examples.Kissat.Spec.Arena
open LeanQbe.T.Examples.Kissat.Spec.Backtrack
open LeanQbe.T.Examples.Kissat.Spec.Watch
open LeanQbe.T.Examples.Kissat.Spec.Collect
open LeanQbe.T.Examples.Kissat.Src.Collect

/-! ## 1. External Dependencies, Table Metadata & `Spec.XFree` Coverage -/

/-- Canonical upstream specification table covering all external callees of `Src.Collect.fns`. -/
@[expose] public def deps : List SpecEntry :=
  Spec.Arena.specs ++ Spec.Backtrack.specs ++ Spec.Watch.specs

public theorem specs_length : Spec.Collect.specs.length = 21 := rfl

public theorem specs_sigs :
    Spec.Collect.specs.map SpecEntry.sig = Src.Collect.fns.map Fn.sig := rfl

public theorem specs_nodup : (Spec.Collect.specs.map SpecEntry.name).Nodup := by decide

public theorem specs_noExit : Spec.Collect.specs.all SpecEntry.noExit = true := rfl

public theorem specs_xfree : ∀ e ∈ Spec.Collect.specs, Spec.XFree e.spec := by
  intro e he
  simp only [Spec.Collect.specs, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact collectLitRankSpec_xfree
  · exact flushBinaryWatchesRangeSpec_xfree
  · exact rewatchClausesRangeSpec_xfree
  · exact rewatchArenaImplSpec_xfree
  · exact watchLargeClausesSpec_xfree
  · exact flushLargeConnectedSpec_xfree
  · exact flushLargeWatchesDedupSpec_xfree
  · exact flushElimLargeClausesSpec_xfree
  · exact flushBinaryWatchesImplSpec_xfree
  · exact flushBinaryWatchesSpec_xfree
  · exact sparseSweepClauseSpec_xfree
  · exact rewatchArenaSpec_xfree
  · exact movePass2Spec_xfree
  · exact moveBufSpec_xfree
  · exact moveEndSpec_xfree
  · exact sparseCollectImplSpec_xfree
  · exact markReasonsSpec_xfree
  · exact sparseCollectReduceSpec_xfree
  · exact sparseCollectSpec_xfree
  · exact denseCollectSpec_xfree
  · exact markReasonsSpec_xfree

/-! ## 2. Canonical Table `Γ.Has` Projections -/

public theorem has_collect_lit_rank {Γ : Env} (h : Γ.Sat Spec.Collect.specs) :
    Γ.Has "kissat_collect_lit_rank" collectLitRankSpec :=
  Env.Sat.has h
    (e := ⟨"kissat_collect_lit_rank", [i64, i64, i32], [i64], collectLitRankSpec, true⟩)
    (by simp [Spec.Collect.specs]) collectLitRankSpec_xfree

public theorem has_flush_binary_watches_range {Γ : Env} (h : Γ.Sat Spec.Collect.specs) :
    Γ.Has "kissat_flush_binary_watches_range" flushBinaryWatchesRangeSpec :=
  Env.Sat.has h
    (e := ⟨"kissat_flush_binary_watches_range", [i64, i64], [],
      flushBinaryWatchesRangeSpec, true⟩)
    (by simp [Spec.Collect.specs]) flushBinaryWatchesRangeSpec_xfree

public theorem has_rewatch_clauses_range {Γ : Env} (h : Γ.Sat Spec.Collect.specs) :
    Γ.Has "kissat_rewatch_clauses_range" rewatchClausesRangeSpec :=
  Env.Sat.has h
    (e := ⟨"kissat_rewatch_clauses_range", [i64, i64, i64], [.bool],
      rewatchClausesRangeSpec, true⟩)
    (by simp [Spec.Collect.specs]) rewatchClausesRangeSpec_xfree

public theorem has_rewatch_arena_impl {Γ : Env} (h : Γ.Sat Spec.Collect.specs) :
    Γ.Has "kissat_rewatch_arena_impl" rewatchArenaImplSpec :=
  Env.Sat.has h
    (e := ⟨"kissat_rewatch_arena_impl", [i64, i64], [.bool], rewatchArenaImplSpec, true⟩)
    (by simp [Spec.Collect.specs]) rewatchArenaImplSpec_xfree

public theorem has_flush_binary_watches_impl {Γ : Env} (h : Γ.Sat Spec.Collect.specs) :
    Γ.Has "kissat_flush_binary_watches_impl" flushBinaryWatchesImplSpec :=
  Env.Sat.has h
    (e := ⟨"kissat_flush_binary_watches_impl", [i64], [], flushBinaryWatchesImplSpec, true⟩)
    (by simp [Spec.Collect.specs]) flushBinaryWatchesImplSpec_xfree

public theorem has_sparse_sweep_clause {Γ : Env} (h : Γ.Sat Spec.Collect.specs) :
    Γ.Has "kissat_sparse_sweep_clause" sparseSweepClauseSpec :=
  Env.Sat.has h
    (e := ⟨"kissat_sparse_sweep_clause", [i64, i64, i64, i32, .bool], [i64],
      sparseSweepClauseSpec, true⟩)
    (by simp [Spec.Collect.specs]) sparseSweepClauseSpec_xfree

public theorem has_move_redundant_pass2 {Γ : Env} (h : Γ.Sat Spec.Collect.specs) :
    Γ.Has "kissat_move_redundant_pass2" movePass2Spec :=
  Env.Sat.has h
    (e := ⟨"kissat_move_redundant_pass2", [i64, i64, i64, i64, i64], [], movePass2Spec, true⟩)
    (by simp [Spec.Collect.specs]) movePass2Spec_xfree

public theorem has_move_redundant_buffered {Γ : Env} (h : Γ.Sat Spec.Collect.specs) :
    Γ.Has "kissat_move_redundant_buffered" moveBufSpec :=
  Env.Sat.has h
    (e := ⟨"kissat_move_redundant_buffered", [i64, i64, i64, i64], [], moveBufSpec, true⟩)
    (by simp [Spec.Collect.specs]) moveBufSpec_xfree

public theorem has_move_redundant_clauses_to_end {Γ : Env} (h : Γ.Sat Spec.Collect.specs) :
    Γ.Has "kissat_move_redundant_clauses_to_end" moveEndSpec :=
  Env.Sat.has h
    (e := ⟨"kissat_move_redundant_clauses_to_end", [i64, i64, i64], [], moveEndSpec, true⟩)
    (by simp [Spec.Collect.specs]) moveEndSpec_xfree

public theorem has_sparse_collect_impl {Γ : Env} (h : Γ.Sat Spec.Collect.specs) :
    Γ.Has "kissat_sparse_collect_impl" sparseCollectImplSpec :=
  Env.Sat.has h
    (e := ⟨"kissat_sparse_collect_impl", [i64, .bool], [i64], sparseCollectImplSpec, true⟩)
    (by simp [Spec.Collect.specs]) sparseCollectImplSpec_xfree

public theorem has_mark_reason_clauses_impl {Γ : Env} (h : Γ.Sat Spec.Collect.specs) :
    Γ.Has "kissat_mark_reason_clauses_impl" markReasonsSpec :=
  Env.Sat.has h
    (e := ⟨"kissat_mark_reason_clauses_impl", [i64, .bool], [], markReasonsSpec, true⟩)
    (by simp [Spec.Collect.specs]) markReasonsSpec_xfree

/-! ## 3. Canonical `21`-Function `SegCert` Assembly -/

/-- Upward-only `SegCert` covering all `21` functions in `Src.Collect.fns`. -/
public theorem cert : SegCert deps Src.Collect.fns Spec.Collect.specs := by
  intro Γ hDeps hOwn
  have hAr : Γ.Sat Spec.Arena.specs := fun e he => hDeps e (by
    simp only [deps, List.mem_append]; exact Or.inl (Or.inl he))
  have hBk : Γ.Sat Spec.Backtrack.specs := fun e he => hDeps e (by
    simp only [deps, List.mem_append]; exact Or.inl (Or.inr he))
  have hWt : Γ.Sat Spec.Watch.specs := fun e he => hDeps e (by
    simp only [deps, List.mem_append]; exact Or.inr he)
  have hNext := Spec.Arena.has_kissat_arena_next hAr
  have hAssign : Γ.Has "kissat_assign_at_level" assignAtLevelSpec :=
    Env.Sat.has hBk
      (e := ⟨"kissat_assign_at_level", [i64, i32, i32, i32], [], assignAtLevelSpec, true⟩)
      (by simp [Spec.Backtrack.specs]) assignAtLevelSpec_xfree
  have hBt : Γ.Has "kissat_backtrack" backtrackSpec :=
    Env.Sat.has hBk (e := ⟨"kissat_backtrack", [i64, i64], [], backtrackSpec, true⟩)
      (by simp [Spec.Backtrack.specs]) backtrackSpec_xfree
  have hDefragImpl : Γ.Has "kissat_defrag_vectors_impl" defragVectorsImplSpec :=
    Env.Sat.has hWt
      (e := ⟨"kissat_defrag_vectors_impl", [i64], [], defragVectorsImplSpec, true⟩)
      (by simp [Spec.Watch.specs]) defragVectorsImplSpec_xfree
  have hPushImpl : Γ.Has "kissat_push_watch_impl" pushWatchImplSpec :=
    Env.Sat.has hWt
      (e := ⟨"kissat_push_watch_impl", [i64, i32, i32, i32, i32], [.bool],
        pushWatchImplSpec, true⟩)
      (by simp [Spec.Watch.specs]) pushWatchImplSpec_xfree
  have hDefrag : Γ.Has "kissat_defrag_vectors" defragVectorsSpec :=
    Env.Sat.has hWt
      (e := ⟨"kissat_defrag_vectors", [i64], [], defragVectorsSpec, true⟩)
      (by simp [Spec.Watch.specs]) defragVectorsSpec_xfree
  have hPush : Γ.Has "kissat_push_watch" pushWatchSpec :=
    Env.Sat.has hWt
      (e := ⟨"kissat_push_watch", [i64, i32, i32, i32, i32], [.bool], pushWatchSpec, true⟩)
      (by simp [Spec.Watch.specs]) pushWatchSpec_xfree
  have hPop : Γ.Has "kissat_pop_watch" popWatchSpec :=
    Env.Sat.has hWt
      (e := ⟨"kissat_pop_watch", [i64, i32, i32], [], popWatchSpec, true⟩)
      (by simp [Spec.Watch.specs]) popWatchSpec_xfree
  have hFactorFlush : Γ.Has "kissat_factor_flush_large" factorFlushLargeSpec :=
    Env.Sat.has hWt
      (e := ⟨"kissat_factor_flush_large", [i64], [], factorFlushLargeSpec, true⟩)
      (by simp [Spec.Watch.specs]) (by unfold factorFlushLargeSpec; xfree)
  have hRank := has_collect_lit_rank hOwn
  have hFlushRange := has_flush_binary_watches_range hOwn
  have hRewRange := has_rewatch_clauses_range hOwn
  have hRewImpl := has_rewatch_arena_impl hOwn
  have hFlushImpl := has_flush_binary_watches_impl hOwn
  have hSweep := has_sparse_sweep_clause hOwn
  have hPass2 := has_move_redundant_pass2 hOwn
  have hBuf := has_move_redundant_buffered hOwn
  have hMoveEnd := has_move_redundant_clauses_to_end hOwn
  have hSparseImpl := has_sparse_collect_impl hOwn
  have hMarkImpl := has_mark_reason_clauses_impl hOwn
  simp only [Src.Collect.fns, Spec.Collect.specs]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    trivial⟩
  · exact ⟨⟨rfl, rfl, rfl⟩, kissat_collect_lit_rank_wp Γ⟩
  · exact ⟨⟨rfl, rfl, rfl⟩, kissat_flush_binary_watches_range_wp Γ hDefragImpl⟩
  · exact ⟨⟨rfl, rfl, rfl⟩, kissat_rewatch_clauses_range_wp Γ hRank hPushImpl⟩
  · exact ⟨⟨rfl, rfl, rfl⟩, kissat_rewatch_arena_impl_wp Γ hRewRange⟩
  · exact ⟨⟨rfl, rfl, rfl⟩, kissat_watch_large_clauses_wp Γ hNext hRank hPushImpl⟩
  · exact ⟨⟨rfl, rfl, rfl⟩, kissat_flush_large_connected_wp Γ hFactorFlush⟩
  · exact ⟨⟨rfl, rfl, rfl⟩, kissat_flush_large_watches_dedup_wp Γ hDefragImpl⟩
  · exact ⟨⟨rfl, rfl, rfl⟩, kissat_flush_elim_large_clauses_wp Γ hNext⟩
  · exact ⟨⟨rfl, rfl, rfl⟩, kissat_flush_binary_watches_impl_wp Γ hDefrag⟩
  · exact ⟨⟨rfl, rfl, rfl⟩, kissat_flush_binary_watches_wp Γ hFlushImpl⟩
  · exact ⟨⟨rfl, rfl, rfl⟩, kissat_sparse_sweep_clause_wp Γ hBt hAssign hPush hPop⟩
  · exact ⟨⟨rfl, rfl, rfl⟩, kissat_rewatch_arena_wp Γ hRewImpl⟩
  · exact ⟨⟨rfl, rfl, rfl⟩, kissat_move_redundant_pass2_wp Γ⟩
  · exact ⟨⟨rfl, rfl, rfl⟩, kissat_move_redundant_buffered_wp Γ hPass2⟩
  · exact ⟨⟨rfl, rfl, rfl⟩, kissat_move_redundant_clauses_to_end_wp Γ hBuf⟩
  · exact ⟨⟨rfl, rfl, rfl⟩,
      kissat_sparse_collect_impl_wp Γ hFlushRange hNext hSweep hMoveEnd hRewRange⟩
  · exact ⟨⟨rfl, rfl, rfl⟩, kissat_mark_reason_clauses_impl_wp Γ⟩
  · exact ⟨⟨rfl, rfl, rfl⟩, kissat_sparse_collect_reduce_wp Γ hSparseImpl⟩
  · exact ⟨⟨rfl, rfl, rfl⟩, kissat_sparse_collect_wp Γ hSparseImpl⟩
  · exact ⟨⟨rfl, rfl, rfl⟩, kissat_dense_collect_wp Γ hNext⟩
  · exact ⟨⟨rfl, rfl, rfl⟩, kissat_mark_reason_clauses_wp Γ hMarkImpl⟩

end LeanQbe.T.Examples.Kissat.Proofs.Collect
