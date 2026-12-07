module

public import LeanQbe.T.MainCertSeg
public import LeanQbe.T.MainCertFlat
public import LeanQbe.T.Arm64.TargLemmas
public import LeanQbe.T.Examples.Kissat.Build.Inl.Limits
import LeanQbe.T.MainCertSegElab
meta import Lean
meta import LeanQbe.T.Arm64.Isa
meta import LeanQbe.T.Examples.Kissat.Build.Oracle.Arm64.Limits

/-!
# Declarative Subsystem Cert `Limits` on AAPCS64 Arm64

Zero `Spill` meta import; reads precomputed oracle `hints` and `ext`.
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Build.Arm64.Limits

open LeanQbe.T LeanQbe.T.Arm64
open scoped LeanQbe.T

seg_cert! cert armTarget armLayout armLegalTarget armLabelClean
  LeanQbe.T.Examples.Kissat.Build.Inl.Limits.inl.fns
  (hints := LeanQbe.T.Examples.Kissat.Build.Oracle.Arm64.Limits.hints)
  (ext := LeanQbe.T.Examples.Kissat.Build.Oracle.Arm64.Limits.ext) (chunkSize := 1) (maxDirs := 600)
  (maxBound := 2048) (pruneExt := true)
  (exclude := [
    "kissat_scale_delta_probe",
    "kissat_update_smooth",
    "kissat_mode_state_init",
    "kissat_swap_averages"])

end LeanQbe.T.Examples.Kissat.Build.Arm64.Limits
