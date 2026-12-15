module

public import LeanQbe.T.MainCertSegApi
public import LeanQbe.T.Arm64.TargLemmas
public import LeanQbe.T.Examples.Kissat.Build.Inl.Forward
import LeanQbe.T.MainCertFlat
import LeanQbe.T.MainCertSegElab
meta import Lean
meta import LeanQbe.T.Arm64.Isa
meta import LeanQbe.T.Examples.Kissat.Build.Oracle.Arm64.Forward

/-!
# Coalesced Heavy Function Certs `Forward.FnG0` on AAPCS64 Arm64 (`4` Fns)

Zero `Spill`/`MainHints`/`Live` imports (`[H1]` clean); reads precomputed oracle hints.
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Build.Arm64.Forward

open LeanQbe.T LeanQbe.T.Arm64 LeanQbe.T.Examples.Kissat.Build
open scoped LeanQbe.T

namespace KissatForwardScanLiteral
fn_cert! cert armTarget armLayout armLegalTarget armLabelClean Inl.Forward.inl.flat.f3
  (hints := Oracle.Arm64.Forward.hint_kissat_forward_scan_literal)
  (ext := Oracle.Arm64.Forward.ext_kissat_forward_scan_literal) (maxBound := 2048)
  (pruneExt := true)
end KissatForwardScanLiteral

namespace KissatForwardCheckClause
fn_cert! cert armTarget armLayout armLegalTarget armLabelClean Inl.Forward.inl.flat.f4
  (hints := Oracle.Arm64.Forward.hint_kissat_forward_check_clause)
  (ext := Oracle.Arm64.Forward.ext_kissat_forward_check_clause) (maxBound := 2048)
  (pruneExt := true)
end KissatForwardCheckClause

namespace KissatForwardCollectAndSort
fn_cert! cert armTarget armLayout armLegalTarget armLabelClean Inl.Forward.inl.flat.f6
  (hints := Oracle.Arm64.Forward.hint_kissat_forward_collect_and_sort)
  (ext := Oracle.Arm64.Forward.ext_kissat_forward_collect_and_sort) (maxBound := 2048)
  (pruneExt := true)
end KissatForwardCollectAndSort

namespace KissatForwardSubsumeDuringElimination
fn_cert! cert armTarget armLayout armLegalTarget armLabelClean Inl.Forward.inl.flat.f7
  (hints := Oracle.Arm64.Forward.hint_kissat_forward_subsume_during_elimination)
  (ext := Oracle.Arm64.Forward.ext_kissat_forward_subsume_during_elimination) (maxBound := 2048)
  (pruneExt := true)
end KissatForwardSubsumeDuringElimination

end LeanQbe.T.Examples.Kissat.Build.Arm64.Forward
