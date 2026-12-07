module

public import LeanQbe.T.MainCertSeg
public import LeanQbe.T.MainCertFlat
public import LeanQbe.T.Amd64.TargLemmas
public import LeanQbe.T.Examples.Kissat.Build.Inl.Learn
import LeanQbe.T.MainCertSegElab
meta import Lean
meta import LeanQbe.T.Amd64.Isa
meta import LeanQbe.T.Examples.Kissat.Build.Oracle.Amd64.Learn

/-!
# Isolated Heavy Function Cert `Learn.kissat_one_literal_on_conflict_level` on SysV x64
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Build.Amd64.Learn.KissatOneLiteralOnConflictLevel

open LeanQbe.T LeanQbe.T.Amd64 LeanQbe.T.Examples.Kissat.Build
open scoped LeanQbe.T

fn_cert! cert x64Target x64Layout x64LegalTarget x64LabelClean Inl.Learn.inl.flat.f1
  (hints := Oracle.Amd64.Learn.hint_kissat_one_literal_on_conflict_level)
  (ext := Oracle.Amd64.Learn.ext_kissat_one_literal_on_conflict_level) (maxBound := 2048)
  (pruneExt := true)

end LeanQbe.T.Examples.Kissat.Build.Amd64.Learn.KissatOneLiteralOnConflictLevel
