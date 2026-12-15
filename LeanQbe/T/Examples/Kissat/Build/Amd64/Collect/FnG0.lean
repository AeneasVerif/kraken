module

public import LeanQbe.T.MainCertSegApi
public import LeanQbe.T.Amd64.TargLemmas
public import LeanQbe.T.Examples.Kissat.Build.Inl.Collect
import LeanQbe.T.MainCertFlat
import LeanQbe.T.MainCertSegElab
meta import Lean
meta import LeanQbe.T.Amd64.Isa
meta import LeanQbe.T.Examples.Kissat.Build.Oracle.Amd64.Collect

/-!
# Coalesced Heavy Function Certs `Collect.FnG0` on SysV x64 (`9` Fns)

Zero `Spill`/`MainHints`/`Live` imports (`[H1]` clean); reads precomputed oracle hints.
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Build.Amd64.Collect

open LeanQbe.T LeanQbe.T.Amd64 LeanQbe.T.Examples.Kissat.Build
open scoped LeanQbe.T

namespace KissatFlushBinaryWatchesRange
fn_cert! cert x64Target x64Layout x64LegalTarget x64LabelClean Inl.Collect.inl.flat.f1
  (hints := Oracle.Amd64.Collect.hint_kissat_flush_binary_watches_range)
  (ext := Oracle.Amd64.Collect.ext_kissat_flush_binary_watches_range) (maxBound := 2048)
  (pruneExt := true)
end KissatFlushBinaryWatchesRange

namespace KissatRewatchClausesRange
fn_cert! cert x64Target x64Layout x64LegalTarget x64LabelClean Inl.Collect.inl.flat.f2
  (hints := Oracle.Amd64.Collect.hint_kissat_rewatch_clauses_range)
  (ext := Oracle.Amd64.Collect.ext_kissat_rewatch_clauses_range) (maxBound := 2048)
  (pruneExt := true)
end KissatRewatchClausesRange

namespace KissatWatchLargeClauses
fn_cert! cert x64Target x64Layout x64LegalTarget x64LabelClean Inl.Collect.inl.flat.f4
  (hints := Oracle.Amd64.Collect.hint_kissat_watch_large_clauses)
  (ext := Oracle.Amd64.Collect.ext_kissat_watch_large_clauses) (maxBound := 2048) (pruneExt := true)
end KissatWatchLargeClauses

namespace KissatFlushLargeWatchesDedup
fn_cert! cert x64Target x64Layout x64LegalTarget x64LabelClean Inl.Collect.inl.flat.f6
  (hints := Oracle.Amd64.Collect.hint_kissat_flush_large_watches_dedup)
  (ext := Oracle.Amd64.Collect.ext_kissat_flush_large_watches_dedup) (maxBound := 2048)
  (pruneExt := true)
end KissatFlushLargeWatchesDedup

namespace KissatFlushBinaryWatchesImpl
fn_cert! cert x64Target x64Layout x64LegalTarget x64LabelClean Inl.Collect.inl.flat.f8
  (hints := Oracle.Amd64.Collect.hint_kissat_flush_binary_watches_impl)
  (ext := Oracle.Amd64.Collect.ext_kissat_flush_binary_watches_impl) (maxBound := 2048)
  (pruneExt := true)
end KissatFlushBinaryWatchesImpl

namespace KissatSparseSweepClause
fn_cert! cert x64Target x64Layout x64LegalTarget x64LabelClean Inl.Collect.inl.flat.f10
  (hints := Oracle.Amd64.Collect.hint_kissat_sparse_sweep_clause)
  (ext := Oracle.Amd64.Collect.ext_kissat_sparse_sweep_clause) (maxBound := 2048) (pruneExt := true)
end KissatSparseSweepClause

namespace KissatMoveRedundantBuffered
fn_cert! cert x64Target x64Layout x64LegalTarget x64LabelClean Inl.Collect.inl.flat.f13
  (hints := Oracle.Amd64.Collect.hint_kissat_move_redundant_buffered)
  (ext := Oracle.Amd64.Collect.ext_kissat_move_redundant_buffered) (maxBound := 2048)
  (pruneExt := true)
end KissatMoveRedundantBuffered

namespace KissatSparseCollectImpl
fn_cert! cert x64Target x64Layout x64LegalTarget x64LabelClean Inl.Collect.inl.flat.f15
  (hints := Oracle.Amd64.Collect.hint_kissat_sparse_collect_impl)
  (ext := Oracle.Amd64.Collect.ext_kissat_sparse_collect_impl) (maxBound := 2048) (pruneExt := true)
end KissatSparseCollectImpl

namespace KissatDenseCollect
fn_cert! cert x64Target x64Layout x64LegalTarget x64LabelClean Inl.Collect.inl.flat.f19
  (hints := Oracle.Amd64.Collect.hint_kissat_dense_collect)
  (ext := Oracle.Amd64.Collect.ext_kissat_dense_collect) (maxBound := 2048) (pruneExt := true)
end KissatDenseCollect

end LeanQbe.T.Examples.Kissat.Build.Amd64.Collect
