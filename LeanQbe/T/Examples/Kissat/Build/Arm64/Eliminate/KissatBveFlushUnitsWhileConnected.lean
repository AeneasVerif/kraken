module

public import LeanQbe.T.MainCertSeg
public import LeanQbe.T.MainCertFlat
public import LeanQbe.T.Arm64.TargLemmas
public import LeanQbe.T.Examples.Kissat.Build.Inl.Eliminate
import LeanQbe.T.MainCertSegElab
meta import Lean
meta import LeanQbe.T.Arm64.Isa
meta import LeanQbe.T.Examples.Kissat.Build.Oracle.Arm64.Eliminate

/-!
# Isolated Heavy Function Cert `Eliminate.kissat_bve_flush_units_while_connected` on AAPCS64 Arm64
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Build.Arm64.Eliminate.KissatBveFlushUnitsWhileConnected

open LeanQbe.T LeanQbe.T.Arm64 LeanQbe.T.Examples.Kissat.Build
open scoped LeanQbe.T

fn_cert! cert armTarget armLayout armLegalTarget armLabelClean Inl.Eliminate.inl.flat.f2
  (hints := Oracle.Arm64.Eliminate.hint_kissat_bve_flush_units_while_connected)
  (ext := Oracle.Arm64.Eliminate.ext_kissat_bve_flush_units_while_connected) (maxBound := 2048)
  (pruneExt := true)

end LeanQbe.T.Examples.Kissat.Build.Arm64.Eliminate.KissatBveFlushUnitsWhileConnected
