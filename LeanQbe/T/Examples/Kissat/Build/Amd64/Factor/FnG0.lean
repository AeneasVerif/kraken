module

public import LeanQbe.T.MainCertSegApi
public import LeanQbe.T.Amd64.TargLemmas
public import LeanQbe.T.Examples.Kissat.Build.Inl.Factor
import LeanQbe.T.MainCertFlat
import LeanQbe.T.MainCertSegElab
meta import Lean
meta import LeanQbe.T.Amd64.Isa
meta import LeanQbe.T.Examples.Kissat.Build.Oracle.Amd64.Factor

/-!
# Coalesced Heavy Function Certs `Factor.FnG0` on SysV x64 (`3` Fns)

Zero `Spill`/`MainHints`/`Live` imports (`[H1]` clean); reads precomputed oracle hints.
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Build.Amd64.Factor

open LeanQbe.T LeanQbe.T.Amd64 LeanQbe.T.Examples.Kissat.Build
open scoped LeanQbe.T

namespace KissatFactorConnectClauses
fn_cert! cert x64Target x64Layout x64LegalTarget x64LabelClean Inl.Factor.inl.flat.f5
  (hints := Oracle.Amd64.Factor.hint_kissat_factor_connect_clauses)
  (ext := Oracle.Amd64.Factor.ext_kissat_factor_connect_clauses) (maxBound := 2048)
  (pruneExt := true)
end KissatFactorConnectClauses

namespace KissatFactorScanCandidates
fn_cert! cert x64Target x64Layout x64LegalTarget x64LabelClean Inl.Factor.inl.flat.f7
  (hints := Oracle.Amd64.Factor.hint_kissat_factor_scan_candidates)
  (ext := Oracle.Amd64.Factor.ext_kissat_factor_scan_candidates) (maxBound := 2048)
  (pruneExt := true)
end KissatFactorScanCandidates

namespace KissatFactorFilterRow
fn_cert! cert x64Target x64Layout x64LegalTarget x64LabelClean Inl.Factor.inl.flat.f9
  (hints := Oracle.Amd64.Factor.hint_kissat_factor_filter_row)
  (ext := Oracle.Amd64.Factor.ext_kissat_factor_filter_row) (maxBound := 2048) (pruneExt := true)
end KissatFactorFilterRow

end LeanQbe.T.Examples.Kissat.Build.Amd64.Factor
