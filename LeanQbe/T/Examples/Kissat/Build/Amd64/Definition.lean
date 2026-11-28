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
    "full_k6_analyze_m7",
    "full_k6_solve_m7",
    "full_k6_core_m7",
    "full_bve_certify_unit_fid",
    "full_bve_def_k6_m7",
    "full_k6_analyze_fid",
    "full_k6_solve_fid",
    "full_k6_core_fid",
    "full_k6_extract_and_solve_fid"])

end LeanQbe.T.Examples.Kissat.Build.Amd64.Definition
