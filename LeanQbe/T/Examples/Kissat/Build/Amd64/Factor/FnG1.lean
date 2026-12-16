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
# Coalesced Heavy Function Certs `Factor.FnG1` on SysV x64 (`3` Fns)

Zero `Spill`/`MainHints`/`Live` imports (`[H1]` clean); reads precomputed oracle hints.
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Build.Amd64.Factor

open LeanQbe.T LeanQbe.T.Amd64 LeanQbe.T.Examples.Kissat.Build
open scoped LeanQbe.T

namespace KissatFactorCommit
fn_cert! cert x64Target x64Layout x64LegalTarget x64LabelClean Inl.Factor.inl.flat.f10
  (hints := Oracle.Amd64.Factor.hint_kissat_factor_commit)
  (ext := Oracle.Amd64.Factor.ext_kissat_factor_commit) (maxBound := 2048) (pruneExt := true)
end KissatFactorCommit

namespace KissatFactorTryLiteral
fn_cert! cert x64Target x64Layout x64LegalTarget x64LabelClean Inl.Factor.inl.flat.f11
  (hints := Oracle.Amd64.Factor.hint_kissat_factor_try_literal)
  (ext := Oracle.Amd64.Factor.ext_kissat_factor_try_literal) (maxBound := 2048) (pruneExt := true)
end KissatFactorTryLiteral

namespace KissatFactor
fn_cert! cert x64Target x64Layout x64LegalTarget x64LabelClean Inl.Factor.inl.flat.f13
  (hints := Oracle.Amd64.Factor.hint_kissat_factor) (ext := Oracle.Amd64.Factor.ext_kissat_factor)
  (maxBound := 2048) (pruneExt := true)
end KissatFactor

end LeanQbe.T.Examples.Kissat.Build.Amd64.Factor
