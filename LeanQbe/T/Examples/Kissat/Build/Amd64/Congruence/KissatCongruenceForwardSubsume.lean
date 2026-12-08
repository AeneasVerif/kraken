module

public import LeanQbe.T.MainCertSegApi
public import LeanQbe.T.Amd64.TargLemmas
public import LeanQbe.T.Examples.Kissat.Build.Inl.Congruence
import LeanQbe.T.MainCertFlat
import LeanQbe.T.MainCertSegElab
meta import Lean
meta import LeanQbe.T.Amd64.Isa
meta import LeanQbe.T.Examples.Kissat.Build.Oracle.Amd64.Congruence

/-!
# Isolated Heavy Function Cert `Congruence.kissat_congruence_forward_subsume` on SysV x64
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Build.Amd64.Congruence.KissatCongruenceForwardSubsume

open LeanQbe.T LeanQbe.T.Amd64 LeanQbe.T.Examples.Kissat.Build
open scoped LeanQbe.T

set_option maxRecDepth 2048 in
fn_cert! cert x64Target x64Layout x64LegalTarget x64LabelClean Inl.Congruence.inl.flat.f28
  (hints := Oracle.Amd64.Congruence.hint_kissat_congruence_forward_subsume)
  (ext := Oracle.Amd64.Congruence.ext_kissat_congruence_forward_subsume) (maxBound := 2048)
  (pruneExt := true)

end LeanQbe.T.Examples.Kissat.Build.Amd64.Congruence.KissatCongruenceForwardSubsume
