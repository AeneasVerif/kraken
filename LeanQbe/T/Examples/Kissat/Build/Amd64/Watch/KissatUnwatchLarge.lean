module

public import LeanQbe.T.MainCertSeg
public import LeanQbe.T.MainCertFlat
public import LeanQbe.T.Amd64.TargLemmas
public import LeanQbe.T.Examples.Kissat.Build.Inl.Watch
import LeanQbe.T.MainCertSegElab
meta import Lean
meta import LeanQbe.T.Amd64.Isa
meta import LeanQbe.T.Examples.Kissat.Build.Oracle.Amd64.Watch

/-!
# Isolated Heavy Function Cert `Watch.kissat_unwatch_large` on SysV x64
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Build.Amd64.Watch.KissatUnwatchLarge

open LeanQbe.T LeanQbe.T.Amd64 LeanQbe.T.Examples.Kissat.Build
open scoped LeanQbe.T

fn_cert! cert x64Target x64Layout x64LegalTarget x64LabelClean Inl.Watch.inl.flat.f8
  (hints := Oracle.Amd64.Watch.hint_kissat_unwatch_large)
  (ext := Oracle.Amd64.Watch.ext_kissat_unwatch_large) (maxBound := 2048) (pruneExt := true)

end LeanQbe.T.Examples.Kissat.Build.Amd64.Watch.KissatUnwatchLarge
