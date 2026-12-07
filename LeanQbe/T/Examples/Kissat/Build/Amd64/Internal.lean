module

public import LeanQbe.T.MainCertSeg
public import LeanQbe.T.MainCertFlat
public import LeanQbe.T.Amd64.TargLemmas
public import LeanQbe.T.Examples.Kissat.Build.Inl.Internal
import LeanQbe.T.MainCertSegElab
meta import Lean
meta import LeanQbe.T.Amd64.Isa
meta import LeanQbe.T.Examples.Kissat.Build.Oracle.Amd64.Internal

/-!
# Declarative Subsystem Cert `Internal` on SysV x64

Zero `Spill` meta import; reads precomputed oracle `hints` and `ext`.
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Build.Amd64.Internal

open LeanQbe.T LeanQbe.T.Amd64
open scoped LeanQbe.T

seg_cert! cert x64Target x64Layout x64LegalTarget x64LabelClean
  LeanQbe.T.Examples.Kissat.Build.Inl.Internal.inl.fns
  (hints := LeanQbe.T.Examples.Kissat.Build.Oracle.Amd64.Internal.hints)
  (ext := LeanQbe.T.Examples.Kissat.Build.Oracle.Amd64.Internal.ext) (chunkSize := 1)
  (maxDirs := 600) (maxBound := 2048) (pruneExt := true)
  (exclude := [
    "kissat_zero_tables_part1",
    "kissat_zero_tables_part2",
    "kissat_init_header",
    "kissat_init_state_impl"])

end LeanQbe.T.Examples.Kissat.Build.Amd64.Internal
