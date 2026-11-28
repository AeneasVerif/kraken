module

public import LeanQbe.T.MainCertSeg
public import LeanQbe.T.MainCertFlat
public import LeanQbe.T.Arm64.TargLemmas
public import LeanQbe.T.Examples.Kissat.Build.Inl.Probe
import LeanQbe.T.MainCertSegElab
meta import Lean
meta import LeanQbe.T.Arm64.Isa
meta import LeanQbe.T.Examples.Kissat.Build.Oracle.Arm64.Probe

/-!
# Isolated Heavy Function Cert `Probe.full_probe_m6` on AAPCS64 Arm64
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Build.Arm64.Probe.FullProbeM6

open LeanQbe.T LeanQbe.T.Arm64
open scoped LeanQbe.T

fn_cert! cert armTarget armLayout armLegalTarget armLabelClean
  LeanQbe.T.Examples.Kissat.Build.Inl.Probe.inl.flat.f1
  (hints := LeanQbe.T.Examples.Kissat.Build.Oracle.Arm64.Probe.hint_full_probe_m6)
  (ext := LeanQbe.T.Examples.Kissat.Build.Oracle.Arm64.Probe.ext_full_probe_m6) (maxBound := 2048)
  (pruneExt := true)

end LeanQbe.T.Examples.Kissat.Build.Arm64.Probe.FullProbeM6
