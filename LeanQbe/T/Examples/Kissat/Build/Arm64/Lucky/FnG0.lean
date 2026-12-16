module

public import LeanQbe.T.MainCertSegApi
public import LeanQbe.T.Arm64.TargLemmas
public import LeanQbe.T.Examples.Kissat.Build.Inl.Lucky
import LeanQbe.T.MainCertFlat
import LeanQbe.T.MainCertSegElab
meta import Lean
meta import LeanQbe.T.Arm64.Isa
meta import LeanQbe.T.Examples.Kissat.Build.Oracle.Arm64.Lucky

/-!
# Coalesced Heavy Function Certs `Lucky.FnG0` on AAPCS64 Arm64 (`2` Fns)

Zero `Spill`/`MainHints`/`Live` imports (`[H1]` clean); reads precomputed oracle hints.
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Build.Arm64.Lucky

open LeanQbe.T LeanQbe.T.Arm64 LeanQbe.T.Examples.Kissat.Build
open scoped LeanQbe.T

namespace KissatLuckyOrder
fn_cert! cert armTarget armLayout armLegalTarget armLabelClean Inl.Lucky.inl.flat.f0
  (hints := Oracle.Arm64.Lucky.hint_kissat_lucky_order)
  (ext := Oracle.Arm64.Lucky.ext_kissat_lucky_order) (maxBound := 2048) (pruneExt := true)
end KissatLuckyOrder

namespace KissatLuckyPolar
fn_cert! cert armTarget armLayout armLegalTarget armLabelClean Inl.Lucky.inl.flat.f2
  (hints := Oracle.Arm64.Lucky.hint_kissat_lucky_polar)
  (ext := Oracle.Arm64.Lucky.ext_kissat_lucky_polar) (maxBound := 2048) (pruneExt := true)
end KissatLuckyPolar

end LeanQbe.T.Examples.Kissat.Build.Arm64.Lucky
