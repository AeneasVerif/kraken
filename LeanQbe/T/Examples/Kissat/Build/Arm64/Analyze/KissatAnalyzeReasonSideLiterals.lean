module

public import LeanQbe.T.MainCertSeg
public import LeanQbe.T.MainCertFlat
public import LeanQbe.T.Arm64.TargLemmas
public import LeanQbe.T.Examples.Kissat.Build.Inl.Analyze
import LeanQbe.T.MainCertSegElab
meta import Lean
meta import LeanQbe.T.Arm64.Isa
meta import LeanQbe.T.Examples.Kissat.Build.Oracle.Arm64.Analyze

/-!
# Isolated Heavy Function Cert `Analyze.kissat_analyze_reason_side_literals` on AAPCS64 Arm64
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Build.Arm64.Analyze.KissatAnalyzeReasonSideLiterals

open LeanQbe.T LeanQbe.T.Arm64 LeanQbe.T.Examples.Kissat.Build
open scoped LeanQbe.T

fn_cert! cert armTarget armLayout armLegalTarget armLabelClean Inl.Analyze.inl.flat.f2
  (hints := Oracle.Arm64.Analyze.hint_kissat_analyze_reason_side_literals)
  (ext := Oracle.Arm64.Analyze.ext_kissat_analyze_reason_side_literals) (maxBound := 2048)
  (pruneExt := true)

end LeanQbe.T.Examples.Kissat.Build.Arm64.Analyze.KissatAnalyzeReasonSideLiterals
