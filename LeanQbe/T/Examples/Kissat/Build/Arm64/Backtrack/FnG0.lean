module

public import LeanQbe.T.MainCertSegApi
public import LeanQbe.T.Arm64.TargLemmas
public import LeanQbe.T.Examples.Kissat.Build.Inl.Backtrack
import LeanQbe.T.MainCertFlat
import LeanQbe.T.MainCertSegElab
meta import Lean
meta import LeanQbe.T.Arm64.Isa
meta import LeanQbe.T.Examples.Kissat.Build.Oracle.Arm64.Backtrack

/-!
# Coalesced Heavy Function Certs `Backtrack.FnG0` on AAPCS64 Arm64 (`2` Fns)

Zero `Spill`/`MainHints`/`Live` imports (`[H1]` clean); reads precomputed oracle hints.
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Build.Arm64.Backtrack

open LeanQbe.T LeanQbe.T.Arm64 LeanQbe.T.Examples.Kissat.Build
open scoped LeanQbe.T

namespace KissatDeactivateVariable
fn_cert! cert armTarget armLayout armLegalTarget armLabelClean Inl.Backtrack.inl.flat.f0
  (hints := Oracle.Arm64.Backtrack.hint_kissat_deactivate_variable)
  (ext := Oracle.Arm64.Backtrack.ext_kissat_deactivate_variable) (maxBound := 2048)
  (pruneExt := true)
end KissatDeactivateVariable

namespace KissatBacktrackAfterConflict
fn_cert! cert armTarget armLayout armLegalTarget armLabelClean Inl.Backtrack.inl.flat.f6
  (hints := Oracle.Arm64.Backtrack.hint_kissat_backtrack_after_conflict)
  (ext := Oracle.Arm64.Backtrack.ext_kissat_backtrack_after_conflict) (maxBound := 2048)
  (pruneExt := true)
end KissatBacktrackAfterConflict

end LeanQbe.T.Examples.Kissat.Build.Arm64.Backtrack
