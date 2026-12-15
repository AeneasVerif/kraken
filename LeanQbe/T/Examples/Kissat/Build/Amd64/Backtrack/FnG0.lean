module

public import LeanQbe.T.MainCertSegApi
public import LeanQbe.T.Amd64.TargLemmas
public import LeanQbe.T.Examples.Kissat.Build.Inl.Backtrack
import LeanQbe.T.MainCertFlat
import LeanQbe.T.MainCertSegElab
meta import Lean
meta import LeanQbe.T.Amd64.Isa
meta import LeanQbe.T.Examples.Kissat.Build.Oracle.Amd64.Backtrack

/-!
# Coalesced Heavy Function Certs `Backtrack.FnG0` on SysV x64 (`2` Fns)

Zero `Spill`/`MainHints`/`Live` imports (`[H1]` clean); reads precomputed oracle hints.
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Build.Amd64.Backtrack

open LeanQbe.T LeanQbe.T.Amd64 LeanQbe.T.Examples.Kissat.Build
open scoped LeanQbe.T

namespace KissatDeactivateVariable
fn_cert! cert x64Target x64Layout x64LegalTarget x64LabelClean Inl.Backtrack.inl.flat.f0
  (hints := Oracle.Amd64.Backtrack.hint_kissat_deactivate_variable)
  (ext := Oracle.Amd64.Backtrack.ext_kissat_deactivate_variable) (maxBound := 2048)
  (pruneExt := true)
end KissatDeactivateVariable

namespace KissatBacktrackAfterConflict
fn_cert! cert x64Target x64Layout x64LegalTarget x64LabelClean Inl.Backtrack.inl.flat.f6
  (hints := Oracle.Amd64.Backtrack.hint_kissat_backtrack_after_conflict)
  (ext := Oracle.Amd64.Backtrack.ext_kissat_backtrack_after_conflict) (maxBound := 2048)
  (pruneExt := true)
end KissatBacktrackAfterConflict

end LeanQbe.T.Examples.Kissat.Build.Amd64.Backtrack
