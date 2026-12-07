module

public import LeanQbe.T.MainCertSeg
public import LeanQbe.T.MainCertFlat
public import LeanQbe.T.Amd64.TargLemmas
public import LeanQbe.T.Examples.Kissat.Build.Inl.Deduce
import LeanQbe.T.MainCertSegElab
meta import Lean
meta import LeanQbe.T.Amd64.Isa
meta import LeanQbe.T.Examples.Kissat.Build.Oracle.Amd64.Deduce

/-!
# Isolated Heavy Function Cert `Deduce.kissat_large_on_the_fly_strengthen` on SysV x64
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Build.Amd64.Deduce.KissatLargeOnTheFlyStrengthen

open LeanQbe.T LeanQbe.T.Amd64 LeanQbe.T.Examples.Kissat.Build
open scoped LeanQbe.T

fn_cert! cert x64Target x64Layout x64LegalTarget x64LabelClean Inl.Deduce.inl.flat.f3
  (hints := Oracle.Amd64.Deduce.hint_kissat_large_on_the_fly_strengthen)
  (ext := Oracle.Amd64.Deduce.ext_kissat_large_on_the_fly_strengthen) (maxBound := 2048)
  (pruneExt := true)

end LeanQbe.T.Examples.Kissat.Build.Amd64.Deduce.KissatLargeOnTheFlyStrengthen
