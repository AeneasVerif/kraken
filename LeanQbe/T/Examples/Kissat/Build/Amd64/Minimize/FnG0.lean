module

public import LeanQbe.T.MainCertSegApi
public import LeanQbe.T.Amd64.TargLemmas
public import LeanQbe.T.Examples.Kissat.Build.Inl.Minimize
import LeanQbe.T.MainCertFlat
import LeanQbe.T.MainCertSegElab
meta import Lean
meta import LeanQbe.T.Amd64.Isa
meta import LeanQbe.T.Examples.Kissat.Build.Oracle.Amd64.Minimize

/-!
# Coalesced Heavy Function Certs `Minimize.FnG0` on SysV x64 (`3` Fns)

Zero `Spill`/`MainHints`/`Live` imports (`[H1]` clean); reads precomputed oracle hints.
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Build.Amd64.Minimize

open LeanQbe.T LeanQbe.T.Amd64 LeanQbe.T.Examples.Kissat.Build
open scoped LeanQbe.T

namespace KissatSortDeducedClause
fn_cert! cert x64Target x64Layout x64LegalTarget x64LabelClean Inl.Minimize.inl.flat.f1
  (hints := Oracle.Amd64.Minimize.hint_kissat_sort_deduced_clause)
  (ext := Oracle.Amd64.Minimize.ext_kissat_sort_deduced_clause) (maxBound := 2048)
  (pruneExt := true)
end KissatSortDeducedClause

namespace KissatMinimizeLiteral
fn_cert! cert x64Target x64Layout x64LegalTarget x64LabelClean Inl.Minimize.inl.flat.f2
  (hints := Oracle.Amd64.Minimize.hint_kissat_minimize_literal)
  (ext := Oracle.Amd64.Minimize.ext_kissat_minimize_literal) (maxBound := 2048) (pruneExt := true)
end KissatMinimizeLiteral

namespace KissatShrinkAndMinimizeImpl
fn_cert! cert x64Target x64Layout x64LegalTarget x64LabelClean Inl.Minimize.inl.flat.f5
  (hints := Oracle.Amd64.Minimize.hint_kissat_shrink_and_minimize_impl)
  (ext := Oracle.Amd64.Minimize.ext_kissat_shrink_and_minimize_impl) (maxBound := 2048)
  (pruneExt := true)
end KissatShrinkAndMinimizeImpl

end LeanQbe.T.Examples.Kissat.Build.Amd64.Minimize
