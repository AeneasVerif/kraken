module

public import LeanQbe.T.MainCertSeg
public import LeanQbe.T.MainCertFlat
public import LeanQbe.T.Arm64.TargLemmas
public import LeanQbe.T.Examples.Kissat.Build.Inl.Compact
import LeanQbe.T.MainCertSegElab
meta import Lean
meta import LeanQbe.T.Arm64.Isa
meta import LeanQbe.T.Examples.Kissat.Build.Oracle.Arm64.Compact

/-!
# Declarative Subsystem Cert `Compact` on AAPCS64 Arm64

Zero `Spill` meta import; reads precomputed oracle `hints` and `ext`.
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Build.Arm64.Compact

open LeanQbe.T LeanQbe.T.Arm64
open scoped LeanQbe.T

seg_cert! cert armTarget armLayout armLegalTarget armLabelClean
  LeanQbe.T.Examples.Kissat.Build.Inl.Compact.inl.fns
  (hints := LeanQbe.T.Examples.Kissat.Build.Oracle.Arm64.Compact.hints)
  (ext := LeanQbe.T.Examples.Kissat.Build.Oracle.Arm64.Compact.ext) (chunkSize := 1)
  (maxDirs := 600) (maxBound := 2048) (pruneExt := true)
  (exclude := [
    "kissat_compact_binaries",
    "kissat_compact_arena",
    "kissat_compact_variables",
    "kissat_compact_queue",
    "kissat_compact"])

end LeanQbe.T.Examples.Kissat.Build.Arm64.Compact
