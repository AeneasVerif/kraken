module

public import LeanQbe.T.MainCertSegApi
public import LeanQbe.T.Amd64.TargLemmas
public import LeanQbe.T.Examples.Kissat.Build.Inl.Analyze
import LeanQbe.T.MainCertFlat
import LeanQbe.T.MainCertSegElab
meta import Lean
meta import LeanQbe.T.Amd64.Isa
meta import LeanQbe.T.Examples.Kissat.Build.Oracle.Amd64.Analyze

/-!
# Coalesced Heavy Function Certs `Analyze.FnG0` on SysV x64 (`2` Fns)

Zero `Spill`/`MainHints`/`Live` imports (`[H1]` clean); reads precomputed oracle hints.
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Build.Amd64.Analyze

open LeanQbe.T LeanQbe.T.Amd64 LeanQbe.T.Examples.Kissat.Build
open scoped LeanQbe.T

namespace KissatAnalyzeFailedLiteral
fn_cert! cert x64Target x64Layout x64LegalTarget x64LabelClean Inl.Analyze.inl.flat.f0
  (hints := Oracle.Amd64.Analyze.hint_kissat_analyze_failed_literal)
  (ext := Oracle.Amd64.Analyze.ext_kissat_analyze_failed_literal) (maxBound := 2048)
  (pruneExt := true)
end KissatAnalyzeFailedLiteral

namespace KissatAnalyzeReasonSideLiterals
fn_cert! cert x64Target x64Layout x64LegalTarget x64LabelClean Inl.Analyze.inl.flat.f2
  (hints := Oracle.Amd64.Analyze.hint_kissat_analyze_reason_side_literals)
  (ext := Oracle.Amd64.Analyze.ext_kissat_analyze_reason_side_literals) (maxBound := 2048)
  (pruneExt := true)
end KissatAnalyzeReasonSideLiterals

end LeanQbe.T.Examples.Kissat.Build.Amd64.Analyze
