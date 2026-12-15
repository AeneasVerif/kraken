module

public import LeanQbe.T.MainCertSegApi
public import LeanQbe.T.Amd64.TargLemmas
public import LeanQbe.T.Examples.Kissat.Build.Inl.Deduce
import LeanQbe.T.MainCertFlat
import LeanQbe.T.MainCertSegElab
meta import Lean
meta import LeanQbe.T.Amd64.Isa
meta import LeanQbe.T.Examples.Kissat.Build.Oracle.Amd64.Deduce

/-!
# Coalesced Heavy Function Certs `Deduce.FnG0` on SysV x64 (`3` Fns)

Zero `Spill`/`MainHints`/`Live` imports (`[H1]` clean); reads precomputed oracle hints.
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Build.Amd64.Deduce

open LeanQbe.T LeanQbe.T.Amd64 LeanQbe.T.Examples.Kissat.Build
open scoped LeanQbe.T

namespace KissatAnalyzeReason
fn_cert! cert x64Target x64Layout x64LegalTarget x64LabelClean Inl.Deduce.inl.flat.f1
  (hints := Oracle.Amd64.Deduce.hint_kissat_analyze_reason)
  (ext := Oracle.Amd64.Deduce.ext_kissat_analyze_reason) (maxBound := 2048) (pruneExt := true)
end KissatAnalyzeReason

namespace KissatLargeOnTheFlyStrengthen
fn_cert! cert x64Target x64Layout x64LegalTarget x64LabelClean Inl.Deduce.inl.flat.f3
  (hints := Oracle.Amd64.Deduce.hint_kissat_large_on_the_fly_strengthen)
  (ext := Oracle.Amd64.Deduce.ext_kissat_large_on_the_fly_strengthen) (maxBound := 2048)
  (pruneExt := true)
end KissatLargeOnTheFlyStrengthen

namespace KissatDeduceFirstUipClause
fn_cert! cert x64Target x64Layout x64LegalTarget x64LabelClean Inl.Deduce.inl.flat.f6
  (hints := Oracle.Amd64.Deduce.hint_kissat_deduce_first_uip_clause)
  (ext := Oracle.Amd64.Deduce.ext_kissat_deduce_first_uip_clause) (maxBound := 2048)
  (pruneExt := true)
end KissatDeduceFirstUipClause

end LeanQbe.T.Examples.Kissat.Build.Amd64.Deduce
