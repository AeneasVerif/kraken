module

public import LeanQbe.T.MainCertSeg
public import LeanQbe.T.MainCertFlat
public import LeanQbe.T.Arm64.TargLemmas
public import LeanQbe.T.Examples.Kissat.Build.Inl.Forward
import LeanQbe.T.MainCertSegElab
meta import Lean
meta import LeanQbe.T.Arm64.Isa
meta import LeanQbe.T.Examples.Kissat.Build.Oracle.Arm64.Forward

/-!
# Declarative Subsystem Cert `Forward` on AAPCS64 Arm64

Zero `Spill` meta import; reads precomputed oracle `hints` and `ext`.
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Build.Arm64.Forward

open LeanQbe.T LeanQbe.T.Arm64
open scoped LeanQbe.T

seg_cert! cert armTarget armLayout armLegalTarget armLabelClean
  LeanQbe.T.Examples.Kissat.Build.Inl.Forward.inl.fns
  (hints := LeanQbe.T.Examples.Kissat.Build.Oracle.Arm64.Forward.hints)
  (ext := LeanQbe.T.Examples.Kissat.Build.Oracle.Arm64.Forward.ext) (chunkSize := 1)
  (maxDirs := 600) (maxBound := 2048) (pruneExt := true)
  (exclude := [
    "kissat_forward_scan_literal",
    "kissat_forward_check_clause",
    "kissat_forward_collect_and_sort",
    "kissat_forward_subsume_during_elimination"])

end LeanQbe.T.Examples.Kissat.Build.Arm64.Forward
