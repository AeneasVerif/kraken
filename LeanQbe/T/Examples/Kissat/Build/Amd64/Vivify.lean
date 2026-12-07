module

public import LeanQbe.T.MainCertSeg
public import LeanQbe.T.MainCertFlat
public import LeanQbe.T.Amd64.TargLemmas
public import LeanQbe.T.Examples.Kissat.Build.Inl.Vivify
import LeanQbe.T.MainCertSegElab
meta import Lean
meta import LeanQbe.T.Amd64.Isa
meta import LeanQbe.T.Examples.Kissat.Build.Oracle.Amd64.Vivify

/-!
# Declarative Subsystem Cert `Vivify` on SysV x64

Zero `Spill` meta import; reads precomputed oracle `hints` and `ext`.
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Build.Amd64.Vivify

open LeanQbe.T LeanQbe.T.Amd64
open scoped LeanQbe.T

seg_cert! cert x64Target x64Layout x64LegalTarget x64LabelClean
  LeanQbe.T.Examples.Kissat.Build.Inl.Vivify.inl.fns
  (hints := LeanQbe.T.Examples.Kissat.Build.Oracle.Amd64.Vivify.hints)
  (ext := LeanQbe.T.Examples.Kissat.Build.Oracle.Amd64.Vivify.ext) (chunkSize := 1) (maxDirs := 600)
  (maxBound := 2048) (pruneExt := true)
  (exclude := [
    "kissat_vivify_simplify",
    "kissat_vivify_commit",
    "kissat_vivify_mark_garbage",
    "kissat_recompute_and_promote",
    "kissat_vivify_deduce",
    "kissat_vivify_instantiate",
    "kissat_vivify_finish",
    "kissat_vivify_sort_by_counts",
    "kissat_vivify_clause",
    "kissat_vivify_collect",
    "kissat_vivify_sort_sift",
    "kissat_vivify_sort_schedule",
    "kissat_vivify"])

end LeanQbe.T.Examples.Kissat.Build.Amd64.Vivify
