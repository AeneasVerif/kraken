module

public import LeanQbe.T.MainCertSeg
public import LeanQbe.T.MainCertFlat
public import LeanQbe.T.Amd64.TargLemmas
public import LeanQbe.T.Examples.Kissat.Build.Inl.Gates
import LeanQbe.T.MainCertSegElab
meta import Lean
meta import LeanQbe.T.Amd64.Isa
meta import LeanQbe.T.Examples.Kissat.Build.Oracle.Amd64.Gates

/-!
# Isolated Heavy Function Cert `Gates.kissat_find_equivalence_gate_dir` on SysV x64
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Build.Amd64.Gates.KissatFindEquivalenceGateDir

open LeanQbe.T LeanQbe.T.Amd64 LeanQbe.T.Examples.Kissat.Build
open scoped LeanQbe.T

fn_cert! cert x64Target x64Layout x64LegalTarget x64LabelClean Inl.Gates.inl.flat.f0
  (hints := Oracle.Amd64.Gates.hint_kissat_find_equivalence_gate_dir)
  (ext := Oracle.Amd64.Gates.ext_kissat_find_equivalence_gate_dir) (maxBound := 2048)
  (pruneExt := true)

end LeanQbe.T.Examples.Kissat.Build.Amd64.Gates.KissatFindEquivalenceGateDir
