module

public import LeanQbe.T.MainCertSegApi
public import LeanQbe.T.Arm64.TargLemmas
public import LeanQbe.T.Examples.Kissat.Build.Inl.Transitive
import LeanQbe.T.MainCertFlat
import LeanQbe.T.MainCertSegElab
meta import Lean
meta import LeanQbe.T.Arm64.Isa
meta import LeanQbe.T.Examples.Kissat.Build.Oracle.Arm64.Transitive

/-!
# Coalesced Heavy Function Certs `Transitive.FnG0` on AAPCS64 Arm64 (`2` Fns)

Zero `Spill`/`MainHints`/`Live` imports (`[H1]` clean); reads precomputed oracle hints.
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Build.Arm64.Transitive

open LeanQbe.T LeanQbe.T.Arm64 LeanQbe.T.Examples.Kissat.Build
open scoped LeanQbe.T

namespace KissatTransitiveReduceLiteral
fn_cert! cert armTarget armLayout armLegalTarget armLabelClean Inl.Transitive.inl.flat.f0
  (hints := Oracle.Arm64.Transitive.hint_kissat_transitive_reduce_literal)
  (ext := Oracle.Arm64.Transitive.ext_kissat_transitive_reduce_literal) (maxBound := 2048)
  (pruneExt := true)
end KissatTransitiveReduceLiteral

namespace KissatTransitiveSortCandidates
fn_cert! cert armTarget armLayout armLegalTarget armLabelClean Inl.Transitive.inl.flat.f2
  (hints := Oracle.Arm64.Transitive.hint_kissat_transitive_sort_candidates)
  (ext := Oracle.Arm64.Transitive.ext_kissat_transitive_sort_candidates) (maxBound := 2048)
  (pruneExt := true)
end KissatTransitiveSortCandidates

end LeanQbe.T.Examples.Kissat.Build.Arm64.Transitive
