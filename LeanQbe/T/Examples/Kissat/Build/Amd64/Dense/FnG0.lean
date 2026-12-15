module

public import LeanQbe.T.MainCertSegApi
public import LeanQbe.T.Amd64.TargLemmas
public import LeanQbe.T.Examples.Kissat.Build.Inl.Dense
import LeanQbe.T.MainCertFlat
import LeanQbe.T.MainCertSegElab
meta import Lean
meta import LeanQbe.T.Amd64.Isa
meta import LeanQbe.T.Examples.Kissat.Build.Oracle.Amd64.Dense

/-!
# Coalesced Heavy Function Certs `Dense.FnG0` on SysV x64 (`2` Fns)

Zero `Spill`/`MainHints`/`Live` imports (`[H1]` clean); reads precomputed oracle hints.
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Build.Amd64.Dense

open LeanQbe.T LeanQbe.T.Amd64 LeanQbe.T.Examples.Kissat.Build
open scoped LeanQbe.T

namespace KissatDensePropagateLiteral
fn_cert! cert x64Target x64Layout x64LegalTarget x64LabelClean Inl.Dense.inl.flat.f7
  (hints := Oracle.Amd64.Dense.hint_kissat_dense_propagate_literal)
  (ext := Oracle.Amd64.Dense.ext_kissat_dense_propagate_literal) (maxBound := 2048)
  (pruneExt := true)
end KissatDensePropagateLiteral

namespace KissatDenseFlushUnits
fn_cert! cert x64Target x64Layout x64LegalTarget x64LabelClean Inl.Dense.inl.flat.f9
  (hints := Oracle.Amd64.Dense.hint_kissat_dense_flush_units)
  (ext := Oracle.Amd64.Dense.ext_kissat_dense_flush_units) (maxBound := 2048) (pruneExt := true)
end KissatDenseFlushUnits

end LeanQbe.T.Examples.Kissat.Build.Amd64.Dense
