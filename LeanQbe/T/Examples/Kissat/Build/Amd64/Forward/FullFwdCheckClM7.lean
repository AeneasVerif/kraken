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
# Isolated Heavy Function Cert `Forward.full_fwd_check_cl_m7` on SysV x64
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Build.Amd64.Forward.FullFwdCheckClM7

open LeanQbe.T LeanQbe.T.Amd64
open scoped LeanQbe.T

fn_cert! cert x64Target x64Layout x64LegalTarget x64LabelClean
  LeanQbe.T.Examples.Kissat.Build.Inl.Forward.inl.flat.f5
  (hints := LeanQbe.T.Examples.Kissat.Build.Oracle.Amd64.Forward.hint_full_fwd_check_cl_m7)
  (ext := LeanQbe.T.Examples.Kissat.Build.Oracle.Amd64.Forward.ext_full_fwd_check_cl_m7)
  (maxBound := 2048) (pruneExt := true)

end LeanQbe.T.Examples.Kissat.Build.Amd64.Forward.FullFwdCheckClM7
