module

public import LeanQbe.T.MainCertSeg
public import LeanQbe.T.MainCertFlat
public import LeanQbe.T.Amd64.TargLemmas
public import LeanQbe.T.Examples.Kissat.Build.Inl.Transitive
import LeanQbe.T.MainCertSegElab
meta import Lean
meta import LeanQbe.T.Amd64.Isa
meta import LeanQbe.T.Examples.Kissat.Build.Oracle.Amd64.Transitive

/-!
# Declarative Subsystem Cert `Transitive` on SysV x64

Zero `Spill` meta import; reads precomputed oracle `hints` and `ext`.
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Build.Amd64.Transitive

open LeanQbe.T LeanQbe.T.Amd64
open scoped LeanQbe.T

seg_cert! cert x64Target x64Layout x64LegalTarget x64LabelClean
  LeanQbe.T.Examples.Kissat.Build.Inl.Transitive.inl.fns
  (hints := LeanQbe.T.Examples.Kissat.Build.Oracle.Amd64.Transitive.hints)
  (ext := LeanQbe.T.Examples.Kissat.Build.Oracle.Amd64.Transitive.ext) (chunkSize := 1)
  (maxDirs := 600) (maxBound := 2048) (pruneExt := true)
  (exclude := ["kissat_transitive_reduce_literal", "kissat_transitive_sort_candidates"])

end LeanQbe.T.Examples.Kissat.Build.Amd64.Transitive
