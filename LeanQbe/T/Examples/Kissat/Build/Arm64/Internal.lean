module

public import LeanQbe.T.MainCertSeg
public import LeanQbe.T.MainCertFlat
public import LeanQbe.T.Arm64.TargLemmas
public import LeanQbe.T.Examples.Kissat.Build.Inl.Internal
import LeanQbe.T.MainCertSegElab
meta import Lean
meta import LeanQbe.T.Arm64.Isa
meta import LeanQbe.T.Examples.Kissat.Build.Oracle.Arm64.Internal

/-!
# Declarative Subsystem Cert `Internal` on AAPCS64 Arm64

Zero `Spill` meta import; reads precomputed oracle `hints` and `ext`.
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Build.Arm64.Internal

open LeanQbe.T LeanQbe.T.Arm64
open scoped LeanQbe.T

seg_cert! cert armTarget armLayout armLegalTarget armLabelClean
  LeanQbe.T.Examples.Kissat.Build.Inl.Internal.inl.fns
  (hints := LeanQbe.T.Examples.Kissat.Build.Oracle.Arm64.Internal.hints)
  (ext := LeanQbe.T.Examples.Kissat.Build.Oracle.Arm64.Internal.ext) (chunkSize := 1)
  (maxDirs := 600) (maxBound := 2048) (pruneExt := true)
  (exclude := [
    "kissat_zero_tables_part1",
    "kissat_zero_tables_part2",
    "kissat_init_header",
    "kissat_init_state_impl"])

end LeanQbe.T.Examples.Kissat.Build.Arm64.Internal
