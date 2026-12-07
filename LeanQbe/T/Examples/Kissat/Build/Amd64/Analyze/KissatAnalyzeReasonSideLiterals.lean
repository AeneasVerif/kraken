module

public import LeanQbe.T.MainCertSeg
public import LeanQbe.T.MainCertFlat
public import LeanQbe.T.Amd64.TargLemmas
public import LeanQbe.T.Examples.Kissat.Build.Inl.Analyze
import LeanQbe.T.MainCertSegElab
meta import Lean
meta import LeanQbe.T.Amd64.Isa
meta import LeanQbe.T.Examples.Kissat.Build.Oracle.Amd64.Analyze

/-!
# Isolated Heavy Function Cert `Analyze.kissat_analyze_reason_side_literals` on SysV x64
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Build.Amd64.Analyze.KissatAnalyzeReasonSideLiterals

open LeanQbe.T LeanQbe.T.Amd64 LeanQbe.T.Examples.Kissat.Build
open scoped LeanQbe.T

fn_cert! cert x64Target x64Layout x64LegalTarget x64LabelClean Inl.Analyze.inl.flat.f2
  (hints := Oracle.Amd64.Analyze.hint_kissat_analyze_reason_side_literals)
  (ext := Oracle.Amd64.Analyze.ext_kissat_analyze_reason_side_literals) (maxBound := 2048)
  (pruneExt := true)

end LeanQbe.T.Examples.Kissat.Build.Amd64.Analyze.KissatAnalyzeReasonSideLiterals
