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
    "full_k6_analyze_m7",
    "full_k6_solve_m7",
    "full_k6_core_m7",
    "full_bve_certify_unit_fid",
    "full_bve_def_k6_m7",
    "full_k6_analyze_fid",
    "full_k6_solve_fid",
    "full_k6_core_fid",
    "full_k6_extract_and_solve_fid"])

end LeanQbe.T.Examples.Kissat.Build.Arm64.Definition
