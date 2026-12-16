module

public import LeanQbe.T.MainCertSegApi
public import LeanQbe.T.Amd64.TargLemmas
public import LeanQbe.T.Examples.Kissat.Build.Inl.PropSearch
import LeanQbe.T.MainCertFlat
import LeanQbe.T.MainCertSegElab
meta import Lean
meta import LeanQbe.T.Amd64.Isa
meta import LeanQbe.T.Examples.Kissat.Build.Oracle.Amd64.PropSearch

/-!
# Coalesced Heavy Function Certs `PropSearch.FnG0` on SysV x64 (`2` Fns)

Zero `Spill`/`MainHints`/`Live` imports (`[H1]` clean); reads precomputed oracle hints.
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Build.Amd64.PropSearch

open LeanQbe.T LeanQbe.T.Amd64 LeanQbe.T.Examples.Kissat.Build
open scoped LeanQbe.T

namespace KissatPropagateIgnoreHot
fn_cert! cert x64Target x64Layout x64LegalTarget x64LabelClean Inl.PropSearch.inl.flat.f3
  (hints := Oracle.Amd64.PropSearch.hint_kissat_propagate_ignore_hot)
  (ext := Oracle.Amd64.PropSearch.ext_kissat_propagate_ignore_hot) (maxBound := 2048)
  (pruneExt := true)
end KissatPropagateIgnoreHot

namespace KissatSearchPropagate
fn_cert! cert x64Target x64Layout x64LegalTarget x64LabelClean Inl.PropSearch.inl.flat.f5
  (hints := Oracle.Amd64.PropSearch.hint_kissat_search_propagate)
  (ext := Oracle.Amd64.PropSearch.ext_kissat_search_propagate) (maxBound := 2048) (pruneExt := true)
end KissatSearchPropagate

end LeanQbe.T.Examples.Kissat.Build.Amd64.PropSearch
