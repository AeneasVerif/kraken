module

public import LeanQbe.T.MainCertSeg
public import LeanQbe.T.MainCertFlat
public import LeanQbe.T.Arm64.TargLemmas
public import LeanQbe.T.Examples.Kissat.Build.Inl.Sweep
import LeanQbe.T.MainCertSegElab
meta import Lean
meta import LeanQbe.T.Arm64.Isa
meta import LeanQbe.T.Examples.Kissat.Build.Oracle.Arm64.Sweep

/-!
# Declarative Subsystem Cert `Sweep` on AAPCS64 Arm64

Zero `Spill` meta import; reads precomputed oracle `hints` and `ext`.
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Build.Arm64.Sweep

open LeanQbe.T LeanQbe.T.Arm64
open scoped LeanQbe.T

seg_cert! cert armTarget armLayout armLegalTarget armLabelClean
  LeanQbe.T.Examples.Kissat.Build.Inl.Sweep.inl.fns
  (hints := LeanQbe.T.Examples.Kissat.Build.Oracle.Arm64.Sweep.hints)
  (ext := LeanQbe.T.Examples.Kissat.Build.Oracle.Arm64.Sweep.ext) (chunkSize := 1) (maxDirs := 600)
  (maxBound := 2048) (pruneExt := true)
  (exclude := [
    "full_m6_sweep_cone",
    "full_m6_sweep_flip_round",
    "full_m6_sweep_sim",
    "full_m6_sweep_units",
    "full_m6_sweep_classes",
    "full_m6_els_ar",
    "full_m6_sweep_var",
    "full_m6_sweep_vars"])

end LeanQbe.T.Examples.Kissat.Build.Arm64.Sweep
