module

public import LeanQbe.T.MainCertSegApi
public import LeanQbe.T.Arm64.TargLemmas
public import LeanQbe.T.Examples.Kissat.Build.Inl.Eliminate
import LeanQbe.T.MainCertFlat
import LeanQbe.T.MainCertSegElab
meta import Lean
meta import LeanQbe.T.Arm64.Isa
meta import LeanQbe.T.Examples.Kissat.Build.Oracle.Arm64.Eliminate

/-!
# Declarative Subsystem Cert `Eliminate` on AAPCS64 Arm64

Zero `Spill` meta import; reads precomputed oracle `hints` and `ext`.
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Build.Arm64.Eliminate

open LeanQbe.T LeanQbe.T.Arm64
open scoped LeanQbe.T

seg_cert! cert armTarget armLayout armLegalTarget armLabelClean
  LeanQbe.T.Examples.Kissat.Build.Inl.Eliminate.inl.fns
  (hints := LeanQbe.T.Examples.Kissat.Build.Oracle.Arm64.Eliminate.hints)
  (ext := LeanQbe.T.Examples.Kissat.Build.Oracle.Arm64.Eliminate.ext) (chunkSize := 1)
  (maxDirs := 600) (maxBound := 2048) (pruneExt := true)
  (exclude := [
    "kissat_generate_resolvent_pair_lit",
    "kissat_bve_flush_units_while_connected",
    "kissat_bve_collect_occurrences",
    "kissat_bve_weaken_clauses",
    "kissat_bve_commit_resolvents",
    "kissat_bve_weaken_unit",
    "kissat_eliminate_variable",
    "kissat_eliminate_variables"])

end LeanQbe.T.Examples.Kissat.Build.Arm64.Eliminate
