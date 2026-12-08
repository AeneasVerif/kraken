module

public import LeanQbe.T.MainCertSegApi
public import LeanQbe.T.Arm64.TargLemmas
public import LeanQbe.T.Examples.Kissat.Build.Inl.Minimize
import LeanQbe.T.MainCertFlat
import LeanQbe.T.MainCertSegElab
meta import Lean
meta import LeanQbe.T.Arm64.Isa
meta import LeanQbe.T.Examples.Kissat.Build.Oracle.Arm64.Minimize

/-!
# Declarative Subsystem Cert `Minimize` on AAPCS64 Arm64

Zero `Spill` meta import; reads precomputed oracle `hints` and `ext`.
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Build.Arm64.Minimize

open LeanQbe.T LeanQbe.T.Arm64
open scoped LeanQbe.T

seg_cert! cert armTarget armLayout armLegalTarget armLabelClean
  LeanQbe.T.Examples.Kissat.Build.Inl.Minimize.inl.fns
  (hints := LeanQbe.T.Examples.Kissat.Build.Oracle.Arm64.Minimize.hints)
  (ext := LeanQbe.T.Examples.Kissat.Build.Oracle.Arm64.Minimize.ext) (chunkSize := 1)
  (maxDirs := 600) (maxBound := 2048) (pruneExt := true)
  (exclude := [
    "kissat_sort_deduced_clause",
    "kissat_minimize_literal",
    "kissat_shrink_and_minimize_impl"])

end LeanQbe.T.Examples.Kissat.Build.Arm64.Minimize
