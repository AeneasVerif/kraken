module

public import LeanQbe.T.MainCertSegApi
public import LeanQbe.T.Amd64.TargLemmas
public import LeanQbe.T.Examples.Kissat.Build.Inl.Learn
import LeanQbe.T.MainCertFlat
import LeanQbe.T.MainCertSegElab
meta import Lean
meta import LeanQbe.T.Amd64.Isa
meta import LeanQbe.T.Examples.Kissat.Build.Oracle.Amd64.Learn

/-!
# Isolated Heavy Function Cert `Learn.kissat_eagerly_subsume_last_learned` on SysV x64
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Build.Amd64.Learn.KissatEagerlySubsumeLastLearned

open LeanQbe.T LeanQbe.T.Amd64 LeanQbe.T.Examples.Kissat.Build
open scoped LeanQbe.T

fn_cert! cert x64Target x64Layout x64LegalTarget x64LabelClean Inl.Learn.inl.flat.f2
  (hints := Oracle.Amd64.Learn.hint_kissat_eagerly_subsume_last_learned)
  (ext := Oracle.Amd64.Learn.ext_kissat_eagerly_subsume_last_learned) (maxBound := 2048)
  (pruneExt := true)

end LeanQbe.T.Examples.Kissat.Build.Amd64.Learn.KissatEagerlySubsumeLastLearned
