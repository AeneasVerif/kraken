module

public import LeanQbe.T.MainCertSegApi
public import LeanQbe.T.Amd64.TargLemmas
public import LeanQbe.T.Examples.Kissat.Build.Inl.Lucky
import LeanQbe.T.MainCertFlat
import LeanQbe.T.MainCertSegElab
meta import Lean
meta import LeanQbe.T.Amd64.Isa
meta import LeanQbe.T.Examples.Kissat.Build.Oracle.Amd64.Lucky

/-!
# Coalesced Heavy Function Certs `Lucky.FnG0` on SysV x64 (`2` Fns)

Zero `Spill`/`MainHints`/`Live` imports (`[H1]` clean); reads precomputed oracle hints.
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Build.Amd64.Lucky

open LeanQbe.T LeanQbe.T.Amd64 LeanQbe.T.Examples.Kissat.Build
open scoped LeanQbe.T

namespace KissatLuckyOrder
fn_cert! cert x64Target x64Layout x64LegalTarget x64LabelClean Inl.Lucky.inl.flat.f0
  (hints := Oracle.Amd64.Lucky.hint_kissat_lucky_order)
  (ext := Oracle.Amd64.Lucky.ext_kissat_lucky_order) (maxBound := 2048) (pruneExt := true)
end KissatLuckyOrder

namespace KissatLuckyPolar
fn_cert! cert x64Target x64Layout x64LegalTarget x64LabelClean Inl.Lucky.inl.flat.f2
  (hints := Oracle.Amd64.Lucky.hint_kissat_lucky_polar)
  (ext := Oracle.Amd64.Lucky.ext_kissat_lucky_polar) (maxBound := 2048) (pruneExt := true)
end KissatLuckyPolar

end LeanQbe.T.Examples.Kissat.Build.Amd64.Lucky
