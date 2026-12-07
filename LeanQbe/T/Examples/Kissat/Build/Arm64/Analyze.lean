module

public import LeanQbe.T.MainCertSeg
public import LeanQbe.T.MainCertFlat
public import LeanQbe.T.Arm64.TargLemmas
public import LeanQbe.T.Examples.Kissat.Build.Inl.Analyze
import LeanQbe.T.MainCertSegElab
meta import Lean
meta import LeanQbe.T.Arm64.Isa
meta import LeanQbe.T.Examples.Kissat.Build.Oracle.Arm64.Analyze

/-!
# Declarative Subsystem Cert `Analyze` on AAPCS64 Arm64

Zero `Spill` meta import; reads precomputed oracle `hints` and `ext`.
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Build.Arm64.Analyze

open LeanQbe.T LeanQbe.T.Arm64
open scoped LeanQbe.T

seg_cert! cert armTarget armLayout armLegalTarget armLabelClean
  LeanQbe.T.Examples.Kissat.Build.Inl.Analyze.inl.fns
  (hints := LeanQbe.T.Examples.Kissat.Build.Oracle.Arm64.Analyze.hints)
  (ext := LeanQbe.T.Examples.Kissat.Build.Oracle.Arm64.Analyze.ext) (chunkSize := 1)
  (maxDirs := 600) (maxBound := 2048) (pruneExt := true)
  (exclude := ["kissat_analyze_failed_literal", "kissat_analyze_reason_side_literals"])

end LeanQbe.T.Examples.Kissat.Build.Arm64.Analyze
