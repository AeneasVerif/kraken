module

public import LeanQbe.T.MainCertSeg
public import LeanQbe.T.MainCertFlat
public import LeanQbe.T.Arm64.TargLemmas
public import LeanQbe.T.Examples.Kissat.Build.Inl.Gates
import LeanQbe.T.MainCertSegElab
meta import Lean
meta import LeanQbe.T.Arm64.Isa
meta import LeanQbe.T.Examples.Kissat.Build.Oracle.Arm64.Gates

/-!
# Isolated Heavy Function Cert `Gates.kissat_find_equivalence_gate_dir` on AAPCS64 Arm64
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Build.Arm64.Gates.KissatFindEquivalenceGateDir

open LeanQbe.T LeanQbe.T.Arm64 LeanQbe.T.Examples.Kissat.Build
open scoped LeanQbe.T

fn_cert! cert armTarget armLayout armLegalTarget armLabelClean Inl.Gates.inl.flat.f0
  (hints := Oracle.Arm64.Gates.hint_kissat_find_equivalence_gate_dir)
  (ext := Oracle.Arm64.Gates.ext_kissat_find_equivalence_gate_dir) (maxBound := 2048)
  (pruneExt := true)

end LeanQbe.T.Examples.Kissat.Build.Arm64.Gates.KissatFindEquivalenceGateDir
