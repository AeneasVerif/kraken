module

public import LeanQbe.T.MainCertSeg
public import LeanQbe.T.MainCertFlat
public import LeanQbe.T.Arm64.TargLemmas
public import LeanQbe.T.Examples.Kissat.Build.Inl.Definition
import LeanQbe.T.MainCertSegElab
meta import Lean
meta import LeanQbe.T.Arm64.Isa
meta import LeanQbe.T.Examples.Kissat.Build.Oracle.Arm64.Definition

/-!
# Declarative Subsystem Cert `Definition` on AAPCS64 Arm64

Zero `Spill` meta import; reads precomputed oracle `hints` and `ext`.
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Build.Arm64.Definition

open LeanQbe.T LeanQbe.T.Arm64
open scoped LeanQbe.T

seg_cert! cert armTarget armLayout armLegalTarget armLabelClean
  LeanQbe.T.Examples.Kissat.Build.Inl.Definition.inl.fns
  (hints := LeanQbe.T.Examples.Kissat.Build.Oracle.Arm64.Definition.hints)
  (ext := LeanQbe.T.Examples.Kissat.Build.Oracle.Arm64.Definition.ext) (chunkSize := 1)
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

end LeanQbe.T.Examples.Kissat.Build.Arm64.Definition
