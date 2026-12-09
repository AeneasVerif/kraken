module

public import LeanQbe.T.MainCertSegApi
public import LeanQbe.T.Amd64.TargLemmas
public import LeanQbe.T.Examples.Kissat.Build.Inl.Tiers
import LeanQbe.T.MainCertFlat
import LeanQbe.T.MainCertSegElab
meta import Lean
meta import LeanQbe.T.Amd64.Isa
meta import LeanQbe.T.Examples.Kissat.Build.Oracle.Amd64.Tiers

/-!
# Isolated Heavy Function Cert `Tiers.kissat_compute_tier_limits_mode` on SysV x64
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Build.Amd64.Tiers.KissatComputeTierLimitsMode

open LeanQbe.T LeanQbe.T.Amd64 LeanQbe.T.Examples.Kissat.Build
open scoped LeanQbe.T

fn_cert! cert x64Target x64Layout x64LegalTarget x64LabelClean Inl.Tiers.inl.flat.f4
  (hints := Oracle.Amd64.Tiers.hint_kissat_compute_tier_limits_mode)
  (ext := Oracle.Amd64.Tiers.ext_kissat_compute_tier_limits_mode) (maxBound := 2048)
  (pruneExt := true)

end LeanQbe.T.Examples.Kissat.Build.Amd64.Tiers.KissatComputeTierLimitsMode
