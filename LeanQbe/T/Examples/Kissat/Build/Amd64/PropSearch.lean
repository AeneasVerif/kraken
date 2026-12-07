module

public import LeanQbe.T.MainCertSeg
public import LeanQbe.T.MainCertFlat
public import LeanQbe.T.Amd64.TargLemmas
public import LeanQbe.T.Examples.Kissat.Build.Inl.PropSearch
import LeanQbe.T.MainCertSegElab
meta import Lean
meta import LeanQbe.T.Amd64.Isa
meta import LeanQbe.T.Examples.Kissat.Build.Oracle.Amd64.PropSearch

/-!
# Declarative Subsystem Cert `PropSearch` on SysV x64

Zero `Spill` meta import; reads precomputed oracle `hints` and `ext`.
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Build.Amd64.PropSearch

open LeanQbe.T LeanQbe.T.Amd64
open scoped LeanQbe.T

seg_cert! cert x64Target x64Layout x64LegalTarget x64LabelClean
  LeanQbe.T.Examples.Kissat.Build.Inl.PropSearch.inl.fns
  (hints := LeanQbe.T.Examples.Kissat.Build.Oracle.Amd64.PropSearch.hints)
  (ext := LeanQbe.T.Examples.Kissat.Build.Oracle.Amd64.PropSearch.ext) (chunkSize := 1)
  (maxDirs := 600) (maxBound := 2048) (pruneExt := true)
  (exclude := [
    "kissat_propagate_ignore_hot",
    "kissat_search_propagate",
    "kissat_propagate_beyond_conflicts"])

end LeanQbe.T.Examples.Kissat.Build.Amd64.PropSearch
