module

public import LeanQbe.T.MainCertSegApi
public import LeanQbe.T.Arm64.TargLemmas
public import LeanQbe.T.Examples.Kissat.Build.Inl.Gates
import LeanQbe.T.MainCertFlat
import LeanQbe.T.MainCertSegElab
meta import Lean
meta import LeanQbe.T.Arm64.Isa
meta import LeanQbe.T.Examples.Kissat.Build.Oracle.Arm64.Gates

/-!
# Declarative Subsystem Cert `Gates` on AAPCS64 Arm64

Zero `Spill` meta import; reads precomputed oracle `hints` and `ext`.
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Build.Arm64.Gates

open LeanQbe.T LeanQbe.T.Arm64
open scoped LeanQbe.T

seg_cert! cert armTarget armLayout armLegalTarget armLabelClean
  LeanQbe.T.Examples.Kissat.Build.Inl.Gates.inl.fns
  (hints := LeanQbe.T.Examples.Kissat.Build.Oracle.Arm64.Gates.hints)
  (ext := LeanQbe.T.Examples.Kissat.Build.Oracle.Arm64.Gates.ext) (chunkSize := 1) (maxDirs := 600)
  (maxBound := 2048) (pruneExt := true)
  (exclude := [
    "kissat_find_equivalence_gate_dir",
    "kissat_eliminate_variable_score",
    "kissat_elim_heap_push",
    "kissat_find_and_gate",
    "kissat_find_ite_gate_side"])

end LeanQbe.T.Examples.Kissat.Build.Arm64.Gates
