module

public import LeanQbe.T.MainCertSeg
public import LeanQbe.T.MainCertFlat
public import LeanQbe.T.Amd64.TargLemmas
public import LeanQbe.T.Examples.Kissat.Build.Inl.Watch
import LeanQbe.T.MainCertSegElab
meta import Lean
meta import LeanQbe.T.Amd64.Isa
meta import LeanQbe.T.Examples.Kissat.Build.Oracle.Amd64.Watch

/-!
# Declarative Subsystem Cert `Watch` on SysV x64

Zero `Spill` meta import; reads precomputed oracle `hints` and `ext`.
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Build.Amd64.Watch

open LeanQbe.T LeanQbe.T.Amd64
open scoped LeanQbe.T

seg_cert! cert x64Target x64Layout x64LegalTarget x64LabelClean
  LeanQbe.T.Examples.Kissat.Build.Inl.Watch.inl.fns
  (hints := LeanQbe.T.Examples.Kissat.Build.Oracle.Amd64.Watch.hints)
  (ext := LeanQbe.T.Examples.Kissat.Build.Oracle.Amd64.Watch.ext) (chunkSize := 1) (maxDirs := 600)
  (maxBound := 2048) (pruneExt := true)
  (exclude := [
    "kissat_vector_radix_sort",
    "kissat_defrag_vectors_impl",
    "kissat_push_watch_slow",
    "kissat_push_watch_impl",
    "kissat_push_watch",
    "kissat_unwatch_large",
    "kissat_delete_binary",
    "kissat_prioritize_binaries",
    "kissat_sort_binary_watches",
    "kissat_has_ternary"])

end LeanQbe.T.Examples.Kissat.Build.Amd64.Watch
