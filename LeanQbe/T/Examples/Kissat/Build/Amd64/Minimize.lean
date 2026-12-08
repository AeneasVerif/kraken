module

public import LeanQbe.T.MainCertSegApi
public import LeanQbe.T.Amd64.TargLemmas
public import LeanQbe.T.Examples.Kissat.Build.Inl.Minimize
import LeanQbe.T.MainCertFlat
import LeanQbe.T.MainCertSegElab
meta import Lean
meta import LeanQbe.T.Amd64.Isa
meta import LeanQbe.T.Examples.Kissat.Build.Oracle.Amd64.Minimize

/-!
# Declarative Subsystem Cert `Minimize` on SysV x64

Zero `Spill` meta import; reads precomputed oracle `hints` and `ext`.
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Build.Amd64.Minimize

open LeanQbe.T LeanQbe.T.Amd64
open scoped LeanQbe.T

seg_cert! cert x64Target x64Layout x64LegalTarget x64LabelClean
  LeanQbe.T.Examples.Kissat.Build.Inl.Minimize.inl.fns
  (hints := LeanQbe.T.Examples.Kissat.Build.Oracle.Amd64.Minimize.hints)
  (ext := LeanQbe.T.Examples.Kissat.Build.Oracle.Amd64.Minimize.ext) (chunkSize := 1)
  (maxDirs := 600) (maxBound := 2048) (pruneExt := true)
  (exclude := [
    "kissat_sort_deduced_clause",
    "kissat_minimize_literal",
    "kissat_shrink_and_minimize_impl"])

end LeanQbe.T.Examples.Kissat.Build.Amd64.Minimize
