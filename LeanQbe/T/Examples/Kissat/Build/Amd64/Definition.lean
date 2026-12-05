module

public import LeanQbe.T.MainCertSeg
public import LeanQbe.T.MainCertFlat
public import LeanQbe.T.Amd64.TargLemmas
public import LeanQbe.T.Examples.Kissat.Build.Inl.Definition
import LeanQbe.T.MainCertSegElab
meta import Lean
meta import LeanQbe.T.Amd64.Isa
meta import LeanQbe.T.Examples.Kissat.Build.Oracle.Amd64.Definition

/-!
# Declarative Subsystem Cert `Definition` on SysV x64

Zero `Spill` meta import; reads precomputed oracle `hints` and `ext`.
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Build.Amd64.Definition

open LeanQbe.T LeanQbe.T.Amd64
open scoped LeanQbe.T

seg_cert! cert x64Target x64Layout x64LegalTarget x64LabelClean
  LeanQbe.T.Examples.Kissat.Build.Inl.Definition.inl.fns
  (hints := LeanQbe.T.Examples.Kissat.Build.Oracle.Amd64.Definition.hints)
  (ext := LeanQbe.T.Examples.Kissat.Build.Oracle.Amd64.Definition.ext) (chunkSize := 1)
  (maxDirs := 600) (maxBound := 2048) (pruneExt := true)
  (exclude := [
    "kissat_def_kitten_analyze_fallback",
    "kissat_def_kitten_core_fallback",
    "kissat_def_certify_unit",
    "kissat_find_definition_fallback",
    "kissat_def_kitten_propagate",
    "kissat_def_kitten_analyze",
    "kissat_def_kitten_solve",
    "kissat_def_kitten_core",
    "kissat_def_kitten_shrink_and_shuffle",
    "kissat_def_kitten_extract_and_solve"])

end LeanQbe.T.Examples.Kissat.Build.Amd64.Definition
