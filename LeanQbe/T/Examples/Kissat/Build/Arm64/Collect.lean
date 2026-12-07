module

public import LeanQbe.T.MainCertSeg
public import LeanQbe.T.MainCertFlat
public import LeanQbe.T.Arm64.TargLemmas
public import LeanQbe.T.Examples.Kissat.Build.Inl.Collect
import LeanQbe.T.MainCertSegElab
meta import Lean
meta import LeanQbe.T.Arm64.Isa
meta import LeanQbe.T.Examples.Kissat.Build.Oracle.Arm64.Collect

/-!
# Declarative Subsystem Cert `Collect` on AAPCS64 Arm64

Zero `Spill` meta import; reads precomputed oracle `hints` and `ext`.
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Build.Arm64.Collect

open LeanQbe.T LeanQbe.T.Arm64
open scoped LeanQbe.T

seg_cert! cert armTarget armLayout armLegalTarget armLabelClean
  LeanQbe.T.Examples.Kissat.Build.Inl.Collect.inl.fns
  (hints := LeanQbe.T.Examples.Kissat.Build.Oracle.Arm64.Collect.hints)
  (ext := LeanQbe.T.Examples.Kissat.Build.Oracle.Arm64.Collect.ext) (chunkSize := 1)
  (maxDirs := 600) (maxBound := 2048) (pruneExt := true)
  (exclude := [
    "kissat_flush_binary_watches_range",
    "kissat_rewatch_clauses_range",
    "kissat_watch_large_clauses",
    "kissat_flush_large_watches_dedup",
    "kissat_flush_binary_watches_impl",
    "kissat_sparse_sweep_clause",
    "kissat_move_redundant_buffered",
    "kissat_sparse_collect_impl",
    "kissat_dense_collect"])

end LeanQbe.T.Examples.Kissat.Build.Arm64.Collect
