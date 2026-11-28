module

public import LeanQbe.T.MainCertSeg
public import LeanQbe.T.MainCertFlat
public import LeanQbe.T.Amd64.TargLemmas
public import LeanQbe.T.Examples.Kissat.Build.Inl.Definition
import LeanQbe.T.MainCertSegElab
meta import Lean
meta import LeanQbe.T.Amd64.Isa
meta import LeanQbe.T.Examples.Kissat.Build.Oracle.Amd64.Definition

/-!
# Isolated Heavy Function Cert `Definition.full_k6_analyze_fid` on SysV x64
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Build.Amd64.Definition.FullK6AnalyzeFid

open LeanQbe.T LeanQbe.T.Amd64
open scoped LeanQbe.T

fn_cert! cert x64Target x64Layout x64LegalTarget x64LabelClean
  LeanQbe.T.Examples.Kissat.Build.Inl.Definition.inl.flat.f20
  (hints := LeanQbe.T.Examples.Kissat.Build.Oracle.Amd64.Definition.hint_full_k6_analyze_fid)
  (ext := LeanQbe.T.Examples.Kissat.Build.Oracle.Amd64.Definition.ext_full_k6_analyze_fid)
  (maxBound := 2048) (pruneExt := true)

end LeanQbe.T.Examples.Kissat.Build.Amd64.Definition.FullK6AnalyzeFid
