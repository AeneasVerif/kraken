module

public import LeanQbe.T.MainCertSeg
public import LeanQbe.T.MainCertFlat
public import LeanQbe.T.Amd64.TargLemmas
public import LeanQbe.T.Examples.Kissat.Build.Inl.Dense
import LeanQbe.T.MainCertSegElab
meta import Lean
meta import LeanQbe.T.Amd64.Isa
meta import LeanQbe.T.Examples.Kissat.Build.Oracle.Amd64.Dense

/-!
# Declarative Subsystem Cert `Dense` on SysV x64

Zero `Spill` meta import; reads precomputed oracle `hints` and `ext`.
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Build.Amd64.Dense

open LeanQbe.T LeanQbe.T.Amd64
open scoped LeanQbe.T

seg_cert! cert x64Target x64Layout x64LegalTarget x64LabelClean
  LeanQbe.T.Examples.Kissat.Build.Inl.Dense.inl.fns
  (hints := LeanQbe.T.Examples.Kissat.Build.Oracle.Amd64.Dense.hints)
  (ext := LeanQbe.T.Examples.Kissat.Build.Oracle.Amd64.Dense.ext) (chunkSize := 1) (maxDirs := 600)
  (maxBound := 2048) (pruneExt := true)
  (exclude := [
    "kissat_enter_dense_mode_opts",
    "kissat_dense_propagate_literal",
    "kissat_dense_flush_units"])

end LeanQbe.T.Examples.Kissat.Build.Amd64.Dense
