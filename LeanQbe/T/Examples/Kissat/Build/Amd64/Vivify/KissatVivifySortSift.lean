module

public import LeanQbe.T.MainCertSegApi
public import LeanQbe.T.Amd64.TargLemmas
public import LeanQbe.T.Examples.Kissat.Build.Inl.Vivify
import LeanQbe.T.MainCertFlat
import LeanQbe.T.MainCertSegElab
meta import Lean
meta import LeanQbe.T.Amd64.Isa
meta import LeanQbe.T.Examples.Kissat.Build.Oracle.Amd64.Vivify

/-!
# Isolated Heavy Function Cert `Vivify.kissat_vivify_sort_sift` on SysV x64
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Build.Amd64.Vivify.KissatVivifySortSift

open LeanQbe.T LeanQbe.T.Amd64 LeanQbe.T.Examples.Kissat.Build
open scoped LeanQbe.T

set_option maxRecDepth 2048 in
fn_cert! cert x64Target x64Layout x64LegalTarget x64LabelClean Inl.Vivify.inl.flat.f18
  (hints := Oracle.Amd64.Vivify.hint_kissat_vivify_sort_sift)
  (ext := Oracle.Amd64.Vivify.ext_kissat_vivify_sort_sift) (maxBound := 2048) (pruneExt := true)

end LeanQbe.T.Examples.Kissat.Build.Amd64.Vivify.KissatVivifySortSift
