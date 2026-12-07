module

public import LeanQbe.T.MainCertSeg
public import LeanQbe.T.MainCertFlat
public import LeanQbe.T.Arm64.TargLemmas
public import LeanQbe.T.Examples.Kissat.Build.Inl.PropSearch
import LeanQbe.T.MainCertSegElab
meta import Lean
meta import LeanQbe.T.Arm64.Isa
meta import LeanQbe.T.Examples.Kissat.Build.Oracle.Arm64.PropSearch

/-!
# Isolated Heavy Function Cert `PropSearch.kissat_propagate_beyond_conflicts` on AAPCS64 Arm64
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Build.Arm64.PropSearch.KissatPropagateBeyondConflicts

open LeanQbe.T LeanQbe.T.Arm64 LeanQbe.T.Examples.Kissat.Build
open scoped LeanQbe.T

fn_cert! cert armTarget armLayout armLegalTarget armLabelClean Inl.PropSearch.inl.flat.f7
  (hints := Oracle.Arm64.PropSearch.hint_kissat_propagate_beyond_conflicts)
  (ext := Oracle.Arm64.PropSearch.ext_kissat_propagate_beyond_conflicts) (maxBound := 2048)
  (pruneExt := true)

end LeanQbe.T.Examples.Kissat.Build.Arm64.PropSearch.KissatPropagateBeyondConflicts
