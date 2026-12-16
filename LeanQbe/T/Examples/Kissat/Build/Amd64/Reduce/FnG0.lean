module

public import LeanQbe.T.MainCertSegApi
public import LeanQbe.T.Amd64.TargLemmas
public import LeanQbe.T.Examples.Kissat.Build.Inl.Reduce
import LeanQbe.T.MainCertFlat
import LeanQbe.T.MainCertSegElab
meta import Lean
meta import LeanQbe.T.Amd64.Isa
meta import LeanQbe.T.Examples.Kissat.Build.Oracle.Amd64.Reduce

/-!
# Coalesced Heavy Function Certs `Reduce.FnG0` on SysV x64 (`2` Fns)

Zero `Spill`/`MainHints`/`Live` imports (`[H1]` clean); reads precomputed oracle hints.
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Build.Amd64.Reduce

open LeanQbe.T LeanQbe.T.Amd64 LeanQbe.T.Examples.Kissat.Build
open scoped LeanQbe.T

namespace KissatSortReducibles
fn_cert! cert x64Target x64Layout x64LegalTarget x64LabelClean Inl.Reduce.inl.flat.f2
  (hints := Oracle.Amd64.Reduce.hint_kissat_sort_reducibles)
  (ext := Oracle.Amd64.Reduce.ext_kissat_sort_reducibles) (maxBound := 2048) (pruneExt := true)
end KissatSortReducibles

namespace KissatReduce
fn_cert! cert x64Target x64Layout x64LegalTarget x64LabelClean Inl.Reduce.inl.flat.f3
  (hints := Oracle.Amd64.Reduce.hint_kissat_reduce) (ext := Oracle.Amd64.Reduce.ext_kissat_reduce)
  (maxBound := 2048) (pruneExt := true)
end KissatReduce

end LeanQbe.T.Examples.Kissat.Build.Amd64.Reduce
