module

public import LeanQbe.T.MainCertSeg
public import LeanQbe.T.MainCertFlat
public import LeanQbe.T.Arm64.TargLemmas
public import LeanQbe.T.Examples.Kissat.Build.Inl.Watch
import LeanQbe.T.MainCertSegElab
meta import Lean
meta import LeanQbe.T.Arm64.Isa
meta import LeanQbe.T.Examples.Kissat.Build.Oracle.Arm64.Watch

/-!
# Declarative Subsystem Cert `Watch` on AAPCS64 Arm64

Zero `Spill` meta import; reads precomputed oracle `hints` and `ext`.
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Build.Arm64.Watch

open LeanQbe.T LeanQbe.T.Arm64
open scoped LeanQbe.T

seg_cert! cert armTarget armLayout armLegalTarget armLabelClean
  LeanQbe.T.Examples.Kissat.Build.Inl.Watch.inl.fns
  (hints := LeanQbe.T.Examples.Kissat.Build.Oracle.Arm64.Watch.hints)
  (ext := LeanQbe.T.Examples.Kissat.Build.Oracle.Arm64.Watch.ext) (chunkSize := 1) (maxDirs := 600)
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

end LeanQbe.T.Examples.Kissat.Build.Arm64.Watch
