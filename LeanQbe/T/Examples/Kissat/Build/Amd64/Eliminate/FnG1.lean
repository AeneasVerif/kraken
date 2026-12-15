module

public import LeanQbe.T.MainCertSegApi
public import LeanQbe.T.Amd64.TargLemmas
public import LeanQbe.T.Examples.Kissat.Build.Inl.Eliminate
import LeanQbe.T.MainCertFlat
import LeanQbe.T.MainCertSegElab
meta import Lean
meta import LeanQbe.T.Amd64.Isa
meta import LeanQbe.T.Examples.Kissat.Build.Oracle.Amd64.Eliminate

/-!
# Coalesced Heavy Function Certs `Eliminate.FnG1` on SysV x64 (`2` Fns)

Zero `Spill`/`MainHints`/`Live` imports (`[H1]` clean); reads precomputed oracle hints.
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Build.Amd64.Eliminate

open LeanQbe.T LeanQbe.T.Amd64 LeanQbe.T.Examples.Kissat.Build
open scoped LeanQbe.T

namespace KissatEliminateVariable
fn_cert! cert x64Target x64Layout x64LegalTarget x64LabelClean Inl.Eliminate.inl.flat.f8
  (hints := Oracle.Amd64.Eliminate.hint_kissat_eliminate_variable)
  (ext := Oracle.Amd64.Eliminate.ext_kissat_eliminate_variable) (maxBound := 2048)
  (pruneExt := true)
end KissatEliminateVariable

namespace KissatEliminateVariables
fn_cert! cert x64Target x64Layout x64LegalTarget x64LabelClean Inl.Eliminate.inl.flat.f10
  (hints := Oracle.Amd64.Eliminate.hint_kissat_eliminate_variables)
  (ext := Oracle.Amd64.Eliminate.ext_kissat_eliminate_variables) (maxBound := 2048)
  (pruneExt := true)
end KissatEliminateVariables

end LeanQbe.T.Examples.Kissat.Build.Amd64.Eliminate
