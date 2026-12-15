module

public import LeanQbe.T.MainCertSegApi
public import LeanQbe.T.Amd64.TargLemmas
public import LeanQbe.T.Examples.Kissat.Build.Inl.Transitive
import LeanQbe.T.MainCertFlat
import LeanQbe.T.MainCertSegElab
meta import Lean
meta import LeanQbe.T.Amd64.Isa
meta import LeanQbe.T.Examples.Kissat.Build.Oracle.Amd64.Transitive

/-!
# Coalesced Heavy Function Certs `Transitive.FnG0` on SysV x64 (`2` Fns)

Zero `Spill`/`MainHints`/`Live` imports (`[H1]` clean); reads precomputed oracle hints.
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Build.Amd64.Transitive

open LeanQbe.T LeanQbe.T.Amd64 LeanQbe.T.Examples.Kissat.Build
open scoped LeanQbe.T

namespace KissatTransitiveReduceLiteral
fn_cert! cert x64Target x64Layout x64LegalTarget x64LabelClean Inl.Transitive.inl.flat.f0
  (hints := Oracle.Amd64.Transitive.hint_kissat_transitive_reduce_literal)
  (ext := Oracle.Amd64.Transitive.ext_kissat_transitive_reduce_literal) (maxBound := 2048)
  (pruneExt := true)
end KissatTransitiveReduceLiteral

namespace KissatTransitiveSortCandidates
fn_cert! cert x64Target x64Layout x64LegalTarget x64LabelClean Inl.Transitive.inl.flat.f2
  (hints := Oracle.Amd64.Transitive.hint_kissat_transitive_sort_candidates)
  (ext := Oracle.Amd64.Transitive.ext_kissat_transitive_sort_candidates) (maxBound := 2048)
  (pruneExt := true)
end KissatTransitiveSortCandidates

end LeanQbe.T.Examples.Kissat.Build.Amd64.Transitive
