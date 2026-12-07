module

public import LeanQbe.T.MainCertSeg
public import LeanQbe.T.MainCertFlat
public import LeanQbe.T.Amd64.TargLemmas
public import LeanQbe.T.Examples.Kissat.Build.Inl.Sweep
import LeanQbe.T.MainCertSegElab
meta import Lean
meta import LeanQbe.T.Amd64.Isa
meta import LeanQbe.T.Examples.Kissat.Build.Oracle.Amd64.Sweep

/-!
# Declarative Subsystem Cert `Sweep` on SysV x64

Zero `Spill` meta import; reads precomputed oracle `hints` and `ext`.
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Build.Amd64.Sweep

open LeanQbe.T LeanQbe.T.Amd64
open scoped LeanQbe.T

seg_cert! cert x64Target x64Layout x64LegalTarget x64LabelClean
  LeanQbe.T.Examples.Kissat.Build.Inl.Sweep.inl.fns
  (hints := LeanQbe.T.Examples.Kissat.Build.Oracle.Amd64.Sweep.hints)
  (ext := LeanQbe.T.Examples.Kissat.Build.Oracle.Amd64.Sweep.ext) (chunkSize := 1) (maxDirs := 600)
  (maxBound := 2048) (pruneExt := true)
  (exclude := [
    "kissat_sweep_add_cone",
    "kissat_sweep_randomize_phases",
    "kissat_sweep_simulate",
    "kissat_sweep_refine_partition_stack",
    "kissat_sweep_backbone_units",
    "kissat_sweep_substitute_arena",
    "kissat_sweep_substitute_literal",
    "kissat_sweep_equivalence_classes",
    "kissat_sweep_variable",
    "kissat_sweep_collect_candidates",
    "kissat_sweep_variables"])

end LeanQbe.T.Examples.Kissat.Build.Amd64.Sweep
