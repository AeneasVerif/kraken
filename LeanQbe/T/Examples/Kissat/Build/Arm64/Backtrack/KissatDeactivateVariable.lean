module

public import LeanQbe.T.MainCertSeg
public import LeanQbe.T.MainCertFlat
public import LeanQbe.T.Arm64.TargLemmas
public import LeanQbe.T.Examples.Kissat.Build.Inl.Backtrack
import LeanQbe.T.MainCertSegElab
meta import Lean
meta import LeanQbe.T.Arm64.Isa
meta import LeanQbe.T.Examples.Kissat.Build.Oracle.Arm64.Backtrack

/-!
# Isolated Heavy Function Cert `Backtrack.kissat_deactivate_variable` on AAPCS64 Arm64
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Build.Arm64.Backtrack.KissatDeactivateVariable

open LeanQbe.T LeanQbe.T.Arm64 LeanQbe.T.Examples.Kissat.Build
open scoped LeanQbe.T

fn_cert! cert armTarget armLayout armLegalTarget armLabelClean Inl.Backtrack.inl.flat.f0
  (hints := Oracle.Arm64.Backtrack.hint_kissat_deactivate_variable)
  (ext := Oracle.Arm64.Backtrack.ext_kissat_deactivate_variable) (maxBound := 2048)
  (pruneExt := true)

end LeanQbe.T.Examples.Kissat.Build.Arm64.Backtrack.KissatDeactivateVariable
