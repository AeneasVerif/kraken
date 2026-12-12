module

public import LeanQbe.T.MainCertSegApi
public import LeanQbe.T.Arm64.TargLemmas
public import LeanQbe.T.Examples.Kissat.Build.Inl.Factor
import LeanQbe.T.MainCertFlat
import LeanQbe.T.MainCertSegElab
import LeanQbe.T.Examples.Kissat.Build.Arm64.BrCondToExprElab
meta import Lean
meta import LeanQbe.T.Arm64.Isa
meta import LeanQbe.T.Examples.Kissat.Build.Oracle.Arm64.Factor

/-!
# Isolated Heavy Function Cert `Factor.kissat_factor_scan_candidates` on AAPCS64 Arm64
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Build.Arm64.Factor.KissatFactorScanCandidates

open LeanQbe.T LeanQbe.T.Arm64 LeanQbe.T.Examples.Kissat.Build
open scoped LeanQbe.T

fn_cert! cert armTarget armLayout armLegalTarget armLabelClean Inl.Factor.inl.flat.f7
  (hints := Oracle.Arm64.Factor.hint_kissat_factor_scan_candidates)
  (ext := Oracle.Arm64.Factor.ext_kissat_factor_scan_candidates) (maxBound := 2048)
  (pruneExt := true)

end LeanQbe.T.Examples.Kissat.Build.Arm64.Factor.KissatFactorScanCandidates
