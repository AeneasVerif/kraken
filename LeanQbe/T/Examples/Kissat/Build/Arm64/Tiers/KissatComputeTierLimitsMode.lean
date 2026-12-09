module

public import LeanQbe.T.MainCertSegApi
public import LeanQbe.T.Arm64.TargLemmas
public import LeanQbe.T.Examples.Kissat.Build.Inl.Tiers
import LeanQbe.T.MainCertFlat
import LeanQbe.T.MainCertSegElab
meta import Lean
meta import LeanQbe.T.Arm64.Isa
meta import LeanQbe.T.Examples.Kissat.Build.Oracle.Arm64.Tiers

/-!
# Isolated Heavy Function Cert `Tiers.kissat_compute_tier_limits_mode` on AAPCS64 Arm64
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Build.Arm64.Tiers.KissatComputeTierLimitsMode

open LeanQbe.T LeanQbe.T.Arm64 LeanQbe.T.Examples.Kissat.Build
open scoped LeanQbe.T

fn_cert! cert armTarget armLayout armLegalTarget armLabelClean Inl.Tiers.inl.flat.f4
  (hints := Oracle.Arm64.Tiers.hint_kissat_compute_tier_limits_mode)
  (ext := Oracle.Arm64.Tiers.ext_kissat_compute_tier_limits_mode) (maxBound := 2048)
  (pruneExt := true)

end LeanQbe.T.Examples.Kissat.Build.Arm64.Tiers.KissatComputeTierLimitsMode
