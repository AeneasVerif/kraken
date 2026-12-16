module

public import LeanQbe.T.MainCertSegApi
public import LeanQbe.T.Arm64.TargLemmas
public import LeanQbe.T.Examples.Kissat.Build.Inl.Factor
import LeanQbe.T.MainCertFlat
import LeanQbe.T.MainCertSegElab
meta import Lean
meta import LeanQbe.T.Arm64.Isa
meta import LeanQbe.T.Examples.Kissat.Build.Oracle.Arm64.Factor

/-!
# Coalesced Heavy Function Certs `Factor.FnG0` on AAPCS64 Arm64 (`3` Fns)

Zero `Spill`/`MainHints`/`Live` imports (`[H1]` clean); reads precomputed oracle hints.
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Build.Arm64.Factor

open LeanQbe.T LeanQbe.T.Arm64 LeanQbe.T.Examples.Kissat.Build
open scoped LeanQbe.T

namespace KissatFactorConnectClauses
fn_cert! cert armTarget armLayout armLegalTarget armLabelClean Inl.Factor.inl.flat.f5
  (hints := Oracle.Arm64.Factor.hint_kissat_factor_connect_clauses)
  (ext := Oracle.Arm64.Factor.ext_kissat_factor_connect_clauses) (maxBound := 2048)
  (pruneExt := true)
end KissatFactorConnectClauses

namespace KissatFactorScanCandidates
fn_cert! cert armTarget armLayout armLegalTarget armLabelClean Inl.Factor.inl.flat.f7
  (hints := Oracle.Arm64.Factor.hint_kissat_factor_scan_candidates)
  (ext := Oracle.Arm64.Factor.ext_kissat_factor_scan_candidates) (maxBound := 2048)
  (pruneExt := true)
end KissatFactorScanCandidates

namespace KissatFactorFilterRow
fn_cert! cert armTarget armLayout armLegalTarget armLabelClean Inl.Factor.inl.flat.f9
  (hints := Oracle.Arm64.Factor.hint_kissat_factor_filter_row)
  (ext := Oracle.Arm64.Factor.ext_kissat_factor_filter_row) (maxBound := 2048) (pruneExt := true)
end KissatFactorFilterRow

end LeanQbe.T.Examples.Kissat.Build.Arm64.Factor
