module

public import LeanQbe.T.MainCertSeg
public import LeanQbe.T.MainCertFlat
public import LeanQbe.T.Amd64.TargLemmas
public import LeanQbe.T.Examples.Kissat.Build.Inl.Limits
import LeanQbe.T.MainCertSegElab
meta import Lean
meta import LeanQbe.T.Amd64.Isa
meta import LeanQbe.T.Examples.Kissat.Build.Oracle.Amd64.Limits

/-!
# Declarative Subsystem Cert `Limits` on SysV x64

Zero `Spill` meta import; reads precomputed oracle `hints` and `ext`.
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Build.Amd64.Limits

open LeanQbe.T LeanQbe.T.Amd64
open scoped LeanQbe.T

seg_cert! cert x64Target x64Layout x64LegalTarget x64LabelClean
  LeanQbe.T.Examples.Kissat.Build.Inl.Limits.inl.fns
  (hints := LeanQbe.T.Examples.Kissat.Build.Oracle.Amd64.Limits.hints)
  (ext := LeanQbe.T.Examples.Kissat.Build.Oracle.Amd64.Limits.ext) (chunkSize := 1) (maxDirs := 600)
  (maxBound := 2048) (pruneExt := true)
  (exclude := [
    "kissat_scale_delta_probe",
    "kissat_update_smooth",
    "kissat_mode_state_init",
    "kissat_swap_averages"])

end LeanQbe.T.Examples.Kissat.Build.Amd64.Limits
