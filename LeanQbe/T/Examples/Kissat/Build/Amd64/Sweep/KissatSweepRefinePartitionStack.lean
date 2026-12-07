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
# Isolated Heavy Function Cert `Sweep.kissat_sweep_refine_partition_stack` on SysV x64
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Build.Amd64.Sweep.KissatSweepRefinePartitionStack

open LeanQbe.T LeanQbe.T.Amd64 LeanQbe.T.Examples.Kissat.Build
open scoped LeanQbe.T

fn_cert! cert x64Target x64Layout x64LegalTarget x64LabelClean Inl.Sweep.inl.flat.f7
  (hints := Oracle.Amd64.Sweep.hint_kissat_sweep_refine_partition_stack)
  (ext := Oracle.Amd64.Sweep.ext_kissat_sweep_refine_partition_stack) (maxBound := 2048)
  (pruneExt := true)

end LeanQbe.T.Examples.Kissat.Build.Amd64.Sweep.KissatSweepRefinePartitionStack
