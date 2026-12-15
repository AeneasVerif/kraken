module

public import LeanQbe.T.MainCertSegApi
public import LeanQbe.T.Amd64.TargLemmas
public import LeanQbe.T.Examples.Kissat.Build.Inl.Bump
import LeanQbe.T.MainCertFlat
import LeanQbe.T.MainCertSegElab
meta import Lean
meta import LeanQbe.T.Amd64.Isa
meta import LeanQbe.T.Examples.Kissat.Build.Oracle.Amd64.Bump

/-!
# Coalesced Heavy Function Certs `Bump.FnG0` on SysV x64 (`2` Fns)

Zero `Spill`/`MainHints`/`Live` imports (`[H1]` clean); reads precomputed oracle hints.
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Build.Amd64.Bump

open LeanQbe.T LeanQbe.T.Amd64 LeanQbe.T.Examples.Kissat.Build
open scoped LeanQbe.T

namespace KissatSortBumpQueue
fn_cert! cert x64Target x64Layout x64LegalTarget x64LabelClean Inl.Bump.inl.flat.f7
  (hints := Oracle.Amd64.Bump.hint_kissat_sort_bump_queue)
  (ext := Oracle.Amd64.Bump.ext_kissat_sort_bump_queue) (maxBound := 2048) (pruneExt := true)
end KissatSortBumpQueue

namespace KissatBumpAnalyzed
fn_cert! cert x64Target x64Layout x64LegalTarget x64LabelClean Inl.Bump.inl.flat.f8
  (hints := Oracle.Amd64.Bump.hint_kissat_bump_analyzed)
  (ext := Oracle.Amd64.Bump.ext_kissat_bump_analyzed) (maxBound := 2048) (pruneExt := true)
end KissatBumpAnalyzed

end LeanQbe.T.Examples.Kissat.Build.Amd64.Bump
