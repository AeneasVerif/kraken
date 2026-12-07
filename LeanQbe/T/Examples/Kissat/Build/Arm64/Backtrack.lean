module

public import LeanQbe.T.MainCertSeg
public import LeanQbe.T.MainCertFlat
public import LeanQbe.T.Arm64.TargLemmas
public import LeanQbe.T.Examples.Kissat.Build.Inl.Backtrack
import LeanQbe.T.MainCertSegElab
meta import Lean
meta import LeanQbe.T.Arm64.Isa
meta import LeanQbe.T.Examples.Kissat.Build.Oracle.Arm64.Backtrack

/-!
# Declarative Subsystem Cert `Backtrack` on AAPCS64 Arm64

Zero `Spill` meta import; reads precomputed oracle `hints` and `ext`.
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Build.Arm64.Backtrack

open LeanQbe.T LeanQbe.T.Arm64
open scoped LeanQbe.T

seg_cert! cert armTarget armLayout armLegalTarget armLabelClean
  LeanQbe.T.Examples.Kissat.Build.Inl.Backtrack.inl.fns
  (hints := LeanQbe.T.Examples.Kissat.Build.Oracle.Arm64.Backtrack.hints)
  (ext := LeanQbe.T.Examples.Kissat.Build.Oracle.Arm64.Backtrack.ext) (chunkSize := 1)
  (maxDirs := 600) (maxBound := 2048) (pruneExt := true)
  (exclude := ["kissat_deactivate_variable", "kissat_backtrack", "kissat_backtrack_after_conflict"])

end LeanQbe.T.Examples.Kissat.Build.Arm64.Backtrack
