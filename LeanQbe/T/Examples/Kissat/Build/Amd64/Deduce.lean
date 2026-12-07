module

public import LeanQbe.T.MainCertSeg
public import LeanQbe.T.MainCertFlat
public import LeanQbe.T.Amd64.TargLemmas
public import LeanQbe.T.Examples.Kissat.Build.Inl.Deduce
import LeanQbe.T.MainCertSegElab
meta import Lean
meta import LeanQbe.T.Amd64.Isa
meta import LeanQbe.T.Examples.Kissat.Build.Oracle.Amd64.Deduce

/-!
# Declarative Subsystem Cert `Deduce` on SysV x64

Zero `Spill` meta import; reads precomputed oracle `hints` and `ext`.
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Build.Amd64.Deduce

open LeanQbe.T LeanQbe.T.Amd64
open scoped LeanQbe.T

seg_cert! cert x64Target x64Layout x64LegalTarget x64LabelClean
  LeanQbe.T.Examples.Kissat.Build.Inl.Deduce.inl.fns
  (hints := LeanQbe.T.Examples.Kissat.Build.Oracle.Amd64.Deduce.hints)
  (ext := LeanQbe.T.Examples.Kissat.Build.Oracle.Amd64.Deduce.ext) (chunkSize := 1) (maxDirs := 600)
  (maxBound := 2048) (pruneExt := true)
  (exclude := [
    "kissat_analyze_reason",
    "kissat_large_on_the_fly_strengthen",
    "kissat_deduce_first_uip_clause"])

end LeanQbe.T.Examples.Kissat.Build.Amd64.Deduce
