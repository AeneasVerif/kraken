module

public import LeanQbe.T.MainCertSegApi
public import LeanQbe.T.Arm64.TargLemmas
public import LeanQbe.T.Examples.Kissat.Build.Inl.Analyze
import LeanQbe.T.MainCertFlat
import LeanQbe.T.MainCertSegElab
meta import Lean
meta import LeanQbe.T.Arm64.Isa
meta import LeanQbe.T.Examples.Kissat.Build.Oracle.Arm64.Analyze

/-!
# Coalesced Heavy Function Certs `Analyze.FnG0` on AAPCS64 Arm64 (`2` Fns)

Zero `Spill`/`MainHints`/`Live` imports (`[H1]` clean); reads precomputed oracle hints.
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Build.Arm64.Analyze

open LeanQbe.T LeanQbe.T.Arm64 LeanQbe.T.Examples.Kissat.Build
open scoped LeanQbe.T

namespace KissatAnalyzeFailedLiteral
fn_cert! cert armTarget armLayout armLegalTarget armLabelClean Inl.Analyze.inl.flat.f0
  (hints := Oracle.Arm64.Analyze.hint_kissat_analyze_failed_literal)
  (ext := Oracle.Arm64.Analyze.ext_kissat_analyze_failed_literal) (maxBound := 2048)
  (pruneExt := true)
end KissatAnalyzeFailedLiteral

namespace KissatAnalyzeReasonSideLiterals
fn_cert! cert armTarget armLayout armLegalTarget armLabelClean Inl.Analyze.inl.flat.f2
  (hints := Oracle.Arm64.Analyze.hint_kissat_analyze_reason_side_literals)
  (ext := Oracle.Arm64.Analyze.ext_kissat_analyze_reason_side_literals) (maxBound := 2048)
  (pruneExt := true)
end KissatAnalyzeReasonSideLiterals

end LeanQbe.T.Examples.Kissat.Build.Arm64.Analyze
