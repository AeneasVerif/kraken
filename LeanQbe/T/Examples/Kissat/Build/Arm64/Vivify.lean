module

public import LeanQbe.T.MainCertSeg
public import LeanQbe.T.MainCertFlat
public import LeanQbe.T.Arm64.TargLemmas
public import LeanQbe.T.Examples.Kissat.Build.Inl.Vivify
import LeanQbe.T.MainCertSegElab
meta import Lean
meta import LeanQbe.T.Arm64.Isa
meta import LeanQbe.T.Examples.Kissat.Build.Oracle.Arm64.Vivify

/-!
# Declarative Subsystem Cert `Vivify` on AAPCS64 Arm64

Zero `Spill` meta import; reads precomputed oracle `hints` and `ext`.
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Build.Arm64.Vivify

open LeanQbe.T LeanQbe.T.Arm64
open scoped LeanQbe.T

seg_cert! cert armTarget armLayout armLegalTarget armLabelClean
  LeanQbe.T.Examples.Kissat.Build.Inl.Vivify.inl.fns
  (hints := LeanQbe.T.Examples.Kissat.Build.Oracle.Arm64.Vivify.hints)
  (ext := LeanQbe.T.Examples.Kissat.Build.Oracle.Arm64.Vivify.ext) (chunkSize := 1) (maxDirs := 600)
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

end LeanQbe.T.Examples.Kissat.Build.Arm64.Vivify
