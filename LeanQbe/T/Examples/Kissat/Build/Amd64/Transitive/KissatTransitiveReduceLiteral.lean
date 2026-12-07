module

public import LeanQbe.T.MainCertSeg
public import LeanQbe.T.MainCertFlat
public import LeanQbe.T.Amd64.TargLemmas
public import LeanQbe.T.Examples.Kissat.Build.Inl.Transitive
import LeanQbe.T.MainCertSegElab
meta import Lean
meta import LeanQbe.T.Amd64.Isa
meta import LeanQbe.T.Examples.Kissat.Build.Oracle.Amd64.Transitive

/-!
# Isolated Heavy Function Cert `Transitive.kissat_transitive_reduce_literal` on SysV x64
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Build.Amd64.Transitive.KissatTransitiveReduceLiteral

open LeanQbe.T LeanQbe.T.Amd64 LeanQbe.T.Examples.Kissat.Build
open scoped LeanQbe.T

fn_cert! cert x64Target x64Layout x64LegalTarget x64LabelClean Inl.Transitive.inl.flat.f0
  (hints := Oracle.Amd64.Transitive.hint_kissat_transitive_reduce_literal)
  (ext := Oracle.Amd64.Transitive.ext_kissat_transitive_reduce_literal) (maxBound := 2048)
  (pruneExt := true)

end LeanQbe.T.Examples.Kissat.Build.Amd64.Transitive.KissatTransitiveReduceLiteral
