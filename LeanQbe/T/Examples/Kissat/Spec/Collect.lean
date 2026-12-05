/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Collect.Base
public import LeanQbe.T.Examples.Kissat.Spec.Collect.kissat_collect_lit_rank
public import LeanQbe.T.Examples.Kissat.Spec.Collect.kissat_flush_binary_watches_range
public import LeanQbe.T.Examples.Kissat.Spec.Collect.kissat_rewatch_clauses_range
public import LeanQbe.T.Examples.Kissat.Spec.Collect.kissat_rewatch_arena_impl
public import LeanQbe.T.Examples.Kissat.Spec.Collect.kissat_watch_large_clauses
public import LeanQbe.T.Examples.Kissat.Spec.Collect.kissat_flush_large_connected
public import LeanQbe.T.Examples.Kissat.Spec.Collect.kissat_flush_large_watches_dedup
public import LeanQbe.T.Examples.Kissat.Spec.Collect.kissat_flush_elim_large_clauses
public import LeanQbe.T.Examples.Kissat.Spec.Collect.kissat_flush_binary_watches_impl
public import LeanQbe.T.Examples.Kissat.Spec.Collect.kissat_flush_binary_watches
public import LeanQbe.T.Examples.Kissat.Spec.Collect.kissat_sparse_sweep_clause
public import LeanQbe.T.Examples.Kissat.Spec.Collect.kissat_rewatch_arena
public import LeanQbe.T.Examples.Kissat.Spec.Collect.kissat_move_redundant_pass2
public import LeanQbe.T.Examples.Kissat.Spec.Collect.kissat_move_redundant_buffered
public import LeanQbe.T.Examples.Kissat.Spec.Collect.kissat_move_redundant_clauses_to_end
public import LeanQbe.T.Examples.Kissat.Spec.Collect.kissat_sparse_collect_impl
public import LeanQbe.T.Examples.Kissat.Spec.Collect.kissat_mark_reason_clauses_impl
public import LeanQbe.T.Examples.Kissat.Spec.Collect.kissat_sparse_collect_reduce
public import LeanQbe.T.Examples.Kissat.Spec.Collect.kissat_sparse_collect
public import LeanQbe.T.Examples.Kissat.Spec.Collect.kissat_dense_collect
public import LeanQbe.T.Examples.Kissat.Spec.Collect.kissat_mark_reason_clauses

/-!
# Sparse Garbage Collection, Rewatching & Reason Marking Specification Hub (`Spec.Collect`)

Canonical `21`-function specification table `Spec.Collect.specs` matching `Src.Collect.fns` 1:1.

Zero inline `: Spec` contracts, zero theorems, zero `Proof.*` imports, zero `Src.*` imports.
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Spec.Collect

open LeanQbe.T

/-- Canonical `21`-function specification table for `Src.Collect.fns`. -/
@[expose] def specs : List SpecEntry :=
  [ ⟨"kissat_collect_lit_rank", [i64, i64, i32], [i64], collectLitRankSpec, true⟩
  , ⟨"kissat_flush_binary_watches_range", [i64, i64], [], flushBinaryWatchesRangeSpec, true⟩
  , ⟨"kissat_rewatch_clauses_range", [i64, i64, i64], [.bool], rewatchClausesRangeSpec, true⟩
  , ⟨"kissat_rewatch_arena_impl", [i64, i64], [.bool], rewatchArenaImplSpec, true⟩
  , ⟨"kissat_watch_large_clauses", [i64], [], watchLargeClausesSpec, true⟩
  , ⟨"kissat_flush_large_connected", [i64], [], flushLargeConnectedSpec, true⟩
  , ⟨"kissat_flush_large_watches_dedup", [i64], [], flushLargeWatchesDedupSpec, true⟩
  , ⟨"kissat_flush_elim_large_clauses", [i64], [], flushElimLargeClausesSpec, true⟩
  , ⟨"kissat_flush_binary_watches_impl", [i64], [], flushBinaryWatchesImplSpec, true⟩
  , ⟨"kissat_flush_binary_watches", [i64], [], flushBinaryWatchesSpec, true⟩
  , ⟨"kissat_sparse_sweep_clause", [i64, i64, i64, i32, .bool], [i64],
      sparseSweepClauseSpec, true⟩
  , ⟨"kissat_rewatch_arena", [i64, i64], [.bool], rewatchArenaSpec, true⟩
  , ⟨"kissat_move_redundant_pass2", [i64, i64, i64, i64, i64], [], movePass2Spec, true⟩
  , ⟨"kissat_move_redundant_buffered", [i64, i64, i64, i64], [], moveBufSpec, true⟩
  , ⟨"kissat_move_redundant_clauses_to_end", [i64, i64, i64], [], moveEndSpec, true⟩
  , ⟨"kissat_sparse_collect_impl", [i64, .bool], [i64], sparseCollectImplSpec, true⟩
  , ⟨"kissat_mark_reason_clauses_impl", [i64, .bool], [], markReasonsSpec, true⟩
  , ⟨"kissat_sparse_collect_reduce", [i64, .bool], [i64], sparseCollectReduceSpec, true⟩
  , ⟨"kissat_sparse_collect", [i64], [i64], sparseCollectSpec, true⟩
  , ⟨"kissat_dense_collect", [i64], [], denseCollectSpec, true⟩
  , ⟨"kissat_mark_reason_clauses", [i64, .bool], [], markReasonsSpec, true⟩ ]

end LeanQbe.T.Examples.Kissat.Spec.Collect
