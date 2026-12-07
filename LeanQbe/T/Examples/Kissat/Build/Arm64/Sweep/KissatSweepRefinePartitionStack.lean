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
# Isolated Heavy Function Cert `Sweep.kissat_sweep_refine_partition_stack` on AAPCS64 Arm64
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Build.Arm64.Sweep.KissatSweepRefinePartitionStack

open LeanQbe.T LeanQbe.T.Arm64 LeanQbe.T.Examples.Kissat.Build
open scoped LeanQbe.T

fn_cert! cert armTarget armLayout armLegalTarget armLabelClean Inl.Sweep.inl.flat.f7
  (hints := Oracle.Arm64.Sweep.hint_kissat_sweep_refine_partition_stack)
  (ext := Oracle.Arm64.Sweep.ext_kissat_sweep_refine_partition_stack) (maxBound := 2048)
  (pruneExt := true)

end LeanQbe.T.Examples.Kissat.Build.Arm64.Sweep.KissatSweepRefinePartitionStack
