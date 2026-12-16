module

public import LeanQbe.T.MainCertSegApi
public import LeanQbe.T.Amd64.TargLemmas
public import LeanQbe.T.Examples.Kissat.Build.Inl.Float64
import LeanQbe.T.MainCertFlat
import LeanQbe.T.MainCertSegElab
meta import Lean
meta import LeanQbe.T.Amd64.Isa
meta import LeanQbe.T.Examples.Kissat.Build.Oracle.Amd64.Float64

/-!
# Coalesced Heavy Function Certs `Float64.FnG0` on SysV x64 (`3` Fns)

Zero `Spill`/`MainHints`/`Live` imports (`[H1]` clean); reads precomputed oracle hints.
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Build.Amd64.Float64

open LeanQbe.T LeanQbe.T.Amd64 LeanQbe.T.Examples.Kissat.Build
open scoped LeanQbe.T

namespace F64uMul
fn_cert! cert x64Target x64Layout x64LegalTarget x64LabelClean Inl.Float64.inl.flat.f5
  (hints := Oracle.Amd64.Float64.hint_f64u_mul) (ext := Oracle.Amd64.Float64.ext_f64u_mul)
  (maxBound := 2048) (pruneExt := true)
end F64uMul

namespace F64uDiv
fn_cert! cert x64Target x64Layout x64LegalTarget x64LabelClean Inl.Float64.inl.flat.f6
  (hints := Oracle.Amd64.Float64.hint_f64u_div) (ext := Oracle.Amd64.Float64.ext_f64u_div)
  (maxBound := 2048) (pruneExt := true)
end F64uDiv

namespace F64uInvU64
fn_cert! cert x64Target x64Layout x64LegalTarget x64LabelClean Inl.Float64.inl.flat.f7
  (hints := Oracle.Amd64.Float64.hint_f64u_inv_u64) (ext := Oracle.Amd64.Float64.ext_f64u_inv_u64)
  (maxBound := 2048) (pruneExt := true)
end F64uInvU64

end LeanQbe.T.Examples.Kissat.Build.Amd64.Float64
