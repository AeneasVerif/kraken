module

public import LeanQbe.T.MainCertSeg
public import LeanQbe.T.MainCertFlat
public import LeanQbe.T.Amd64.TargLemmas
public import LeanQbe.T.Examples.Kissat.Build.Inl.Minimize
import LeanQbe.T.MainCertSegElab
meta import Lean
meta import LeanQbe.T.Amd64.Isa
meta import LeanQbe.T.Examples.Kissat.Build.Oracle.Amd64.Minimize

/-!
# Isolated Heavy Function Cert `Minimize.kissat_sort_deduced_clause` on SysV x64
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Build.Amd64.Minimize.KissatSortDeducedClause

open LeanQbe.T LeanQbe.T.Amd64 LeanQbe.T.Examples.Kissat.Build
open scoped LeanQbe.T

fn_cert! cert x64Target x64Layout x64LegalTarget x64LabelClean Inl.Minimize.inl.flat.f1
  (hints := Oracle.Amd64.Minimize.hint_kissat_sort_deduced_clause)
  (ext := Oracle.Amd64.Minimize.ext_kissat_sort_deduced_clause) (maxBound := 2048)
  (pruneExt := true)

end LeanQbe.T.Examples.Kissat.Build.Amd64.Minimize.KissatSortDeducedClause
