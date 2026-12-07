module

public import LeanQbe.T.MainCertSeg
public import LeanQbe.T.MainCertFlat
public import LeanQbe.T.Amd64.TargLemmas
public import LeanQbe.T.Examples.Kissat.Build.Inl.Forward
import LeanQbe.T.MainCertSegElab
meta import Lean
meta import LeanQbe.T.Amd64.Isa
meta import LeanQbe.T.Examples.Kissat.Build.Oracle.Amd64.Forward

/-!
# Isolated Heavy Function Cert `Forward.kissat_forward_subsume_during_elimination` on SysV x64
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Build.Amd64.Forward.KissatForwardSubsumeDuringElimination

open LeanQbe.T LeanQbe.T.Amd64 LeanQbe.T.Examples.Kissat.Build
open scoped LeanQbe.T

fn_cert! cert x64Target x64Layout x64LegalTarget x64LabelClean Inl.Forward.inl.flat.f7
  (hints := Oracle.Amd64.Forward.hint_kissat_forward_subsume_during_elimination)
  (ext := Oracle.Amd64.Forward.ext_kissat_forward_subsume_during_elimination) (maxBound := 2048)
  (pruneExt := true)

end LeanQbe.T.Examples.Kissat.Build.Amd64.Forward.KissatForwardSubsumeDuringElimination
