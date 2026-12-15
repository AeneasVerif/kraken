module

public import LeanQbe.T.MainCertSegApi
public import LeanQbe.T.Arm64.TargLemmas
public import LeanQbe.T.Examples.Kissat.Build.Inl.Limits
import LeanQbe.T.MainCertFlat
import LeanQbe.T.MainCertSegElab
meta import Lean
meta import LeanQbe.T.Arm64.Isa
meta import LeanQbe.T.Examples.Kissat.Build.Oracle.Arm64.Limits

/-!
# Coalesced Heavy Function Certs `Limits.FnG0` on AAPCS64 Arm64 (`4` Fns)

Zero `Spill`/`MainHints`/`Live` imports (`[H1]` clean); reads precomputed oracle hints.
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Build.Arm64.Limits

open LeanQbe.T LeanQbe.T.Arm64 LeanQbe.T.Examples.Kissat.Build
open scoped LeanQbe.T

namespace KissatScaleDeltaProbe
fn_cert! cert armTarget armLayout armLegalTarget armLabelClean Inl.Limits.inl.flat.f3
  (hints := Oracle.Arm64.Limits.hint_kissat_scale_delta_probe)
  (ext := Oracle.Arm64.Limits.ext_kissat_scale_delta_probe) (maxBound := 2048) (pruneExt := true)
end KissatScaleDeltaProbe

namespace KissatUpdateSmooth
fn_cert! cert armTarget armLayout armLegalTarget armLabelClean Inl.Limits.inl.flat.f4
  (hints := Oracle.Arm64.Limits.hint_kissat_update_smooth)
  (ext := Oracle.Arm64.Limits.ext_kissat_update_smooth) (maxBound := 2048) (pruneExt := true)
end KissatUpdateSmooth

namespace KissatModeStateInit
fn_cert! cert armTarget armLayout armLegalTarget armLabelClean Inl.Limits.inl.flat.f15
  (hints := Oracle.Arm64.Limits.hint_kissat_mode_state_init)
  (ext := Oracle.Arm64.Limits.ext_kissat_mode_state_init) (maxBound := 2048) (pruneExt := true)
end KissatModeStateInit

namespace KissatSwapAverages
fn_cert! cert armTarget armLayout armLegalTarget armLabelClean Inl.Limits.inl.flat.f16
  (hints := Oracle.Arm64.Limits.hint_kissat_swap_averages)
  (ext := Oracle.Arm64.Limits.ext_kissat_swap_averages) (maxBound := 2048) (pruneExt := true)
end KissatSwapAverages

end LeanQbe.T.Examples.Kissat.Build.Arm64.Limits
