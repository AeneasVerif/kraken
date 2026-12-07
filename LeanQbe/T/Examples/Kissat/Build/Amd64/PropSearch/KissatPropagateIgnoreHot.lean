module

public import LeanQbe.T.MainCertSeg
public import LeanQbe.T.MainCertFlat
public import LeanQbe.T.Amd64.TargLemmas
public import LeanQbe.T.Examples.Kissat.Build.Inl.PropSearch
import LeanQbe.T.MainCertSegElab
meta import Lean
meta import LeanQbe.T.Amd64.Isa
meta import LeanQbe.T.Examples.Kissat.Build.Oracle.Amd64.PropSearch

/-!
# Isolated Heavy Function Cert `PropSearch.kissat_propagate_ignore_hot` on SysV x64
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Build.Amd64.PropSearch.KissatPropagateIgnoreHot

open LeanQbe.T LeanQbe.T.Amd64 LeanQbe.T.Examples.Kissat.Build
open scoped LeanQbe.T

fn_cert! cert x64Target x64Layout x64LegalTarget x64LabelClean Inl.PropSearch.inl.flat.f3
  (hints := Oracle.Amd64.PropSearch.hint_kissat_propagate_ignore_hot)
  (ext := Oracle.Amd64.PropSearch.ext_kissat_propagate_ignore_hot) (maxBound := 2048)
  (pruneExt := true)

end LeanQbe.T.Examples.Kissat.Build.Amd64.PropSearch.KissatPropagateIgnoreHot
