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
# Coalesced Heavy Function Certs `Factor.FnG1` on AAPCS64 Arm64 (`3` Fns)

Zero `Spill`/`MainHints`/`Live` imports (`[H1]` clean); reads precomputed oracle hints.
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Build.Arm64.Factor

open LeanQbe.T LeanQbe.T.Arm64 LeanQbe.T.Examples.Kissat.Build
open scoped LeanQbe.T

namespace KissatFactorCommit
fn_cert! cert armTarget armLayout armLegalTarget armLabelClean Inl.Factor.inl.flat.f10
  (hints := Oracle.Arm64.Factor.hint_kissat_factor_commit)
  (ext := Oracle.Arm64.Factor.ext_kissat_factor_commit) (maxBound := 2048) (pruneExt := true)
end KissatFactorCommit

namespace KissatFactorTryLiteral
fn_cert! cert armTarget armLayout armLegalTarget armLabelClean Inl.Factor.inl.flat.f11
  (hints := Oracle.Arm64.Factor.hint_kissat_factor_try_literal)
  (ext := Oracle.Arm64.Factor.ext_kissat_factor_try_literal) (maxBound := 2048) (pruneExt := true)
end KissatFactorTryLiteral

namespace KissatFactor
fn_cert! cert armTarget armLayout armLegalTarget armLabelClean Inl.Factor.inl.flat.f13
  (hints := Oracle.Arm64.Factor.hint_kissat_factor) (ext := Oracle.Arm64.Factor.ext_kissat_factor)
  (maxBound := 2048) (pruneExt := true)
end KissatFactor

end LeanQbe.T.Examples.Kissat.Build.Arm64.Factor
