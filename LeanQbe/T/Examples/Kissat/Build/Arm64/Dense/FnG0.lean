module

public import LeanQbe.T.MainCertSegApi
public import LeanQbe.T.Arm64.TargLemmas
public import LeanQbe.T.Examples.Kissat.Build.Inl.Dense
import LeanQbe.T.MainCertFlat
import LeanQbe.T.MainCertSegElab
meta import Lean
meta import LeanQbe.T.Arm64.Isa
meta import LeanQbe.T.Examples.Kissat.Build.Oracle.Arm64.Dense

/-!
# Coalesced Heavy Function Certs `Dense.FnG0` on AAPCS64 Arm64 (`2` Fns)

Zero `Spill`/`MainHints`/`Live` imports (`[H1]` clean); reads precomputed oracle hints.
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Build.Arm64.Dense

open LeanQbe.T LeanQbe.T.Arm64 LeanQbe.T.Examples.Kissat.Build
open scoped LeanQbe.T

namespace KissatDensePropagateLiteral
fn_cert! cert armTarget armLayout armLegalTarget armLabelClean Inl.Dense.inl.flat.f7
  (hints := Oracle.Arm64.Dense.hint_kissat_dense_propagate_literal)
  (ext := Oracle.Arm64.Dense.ext_kissat_dense_propagate_literal) (maxBound := 2048)
  (pruneExt := true)
end KissatDensePropagateLiteral

namespace KissatDenseFlushUnits
fn_cert! cert armTarget armLayout armLegalTarget armLabelClean Inl.Dense.inl.flat.f9
  (hints := Oracle.Arm64.Dense.hint_kissat_dense_flush_units)
  (ext := Oracle.Arm64.Dense.ext_kissat_dense_flush_units) (maxBound := 2048) (pruneExt := true)
end KissatDenseFlushUnits

end LeanQbe.T.Examples.Kissat.Build.Arm64.Dense
