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
# Coalesced Heavy Function Certs `Vivify.FnG0` on SysV x64 (`8` Fns)

Zero `Spill`/`MainHints`/`Live` imports (`[H1]` clean); reads precomputed oracle hints.
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Build.Amd64.Vivify

open LeanQbe.T LeanQbe.T.Amd64 LeanQbe.T.Examples.Kissat.Build
open scoped LeanQbe.T

namespace KissatVivifySimplify
fn_cert! cert x64Target x64Layout x64LegalTarget x64LabelClean Inl.Vivify.inl.flat.f2
  (hints := Oracle.Amd64.Vivify.hint_kissat_vivify_simplify)
  (ext := Oracle.Amd64.Vivify.ext_kissat_vivify_simplify) (maxBound := 2048) (pruneExt := true)
end KissatVivifySimplify

namespace KissatVivifyCommit
fn_cert! cert x64Target x64Layout x64LegalTarget x64LabelClean Inl.Vivify.inl.flat.f3
  (hints := Oracle.Amd64.Vivify.hint_kissat_vivify_commit)
  (ext := Oracle.Amd64.Vivify.ext_kissat_vivify_commit) (maxBound := 2048) (pruneExt := true)
end KissatVivifyCommit

namespace KissatVivifyMarkGarbage
fn_cert! cert x64Target x64Layout x64LegalTarget x64LabelClean Inl.Vivify.inl.flat.f4
  (hints := Oracle.Amd64.Vivify.hint_kissat_vivify_mark_garbage)
  (ext := Oracle.Amd64.Vivify.ext_kissat_vivify_mark_garbage) (maxBound := 2048) (pruneExt := true)
end KissatVivifyMarkGarbage

namespace KissatVivifyDeduce
fn_cert! cert x64Target x64Layout x64LegalTarget x64LabelClean Inl.Vivify.inl.flat.f8
  (hints := Oracle.Amd64.Vivify.hint_kissat_vivify_deduce)
  (ext := Oracle.Amd64.Vivify.ext_kissat_vivify_deduce) (maxBound := 2048) (pruneExt := true)
end KissatVivifyDeduce

namespace KissatVivifyInstantiate
fn_cert! cert x64Target x64Layout x64LegalTarget x64LabelClean Inl.Vivify.inl.flat.f11
  (hints := Oracle.Amd64.Vivify.hint_kissat_vivify_instantiate)
  (ext := Oracle.Amd64.Vivify.ext_kissat_vivify_instantiate) (maxBound := 2048) (pruneExt := true)
end KissatVivifyInstantiate

namespace KissatVivifyFinish
fn_cert! cert x64Target x64Layout x64LegalTarget x64LabelClean Inl.Vivify.inl.flat.f12
  (hints := Oracle.Amd64.Vivify.hint_kissat_vivify_finish)
  (ext := Oracle.Amd64.Vivify.ext_kissat_vivify_finish) (maxBound := 2048) (pruneExt := true)
end KissatVivifyFinish

namespace KissatVivifySortByCounts
fn_cert! cert x64Target x64Layout x64LegalTarget x64LabelClean Inl.Vivify.inl.flat.f14
  (hints := Oracle.Amd64.Vivify.hint_kissat_vivify_sort_by_counts)
  (ext := Oracle.Amd64.Vivify.ext_kissat_vivify_sort_by_counts) (maxBound := 2048)
  (pruneExt := true)
end KissatVivifySortByCounts

namespace KissatVivifyClause
fn_cert! cert x64Target x64Layout x64LegalTarget x64LabelClean Inl.Vivify.inl.flat.f15
  (hints := Oracle.Amd64.Vivify.hint_kissat_vivify_clause)
  (ext := Oracle.Amd64.Vivify.ext_kissat_vivify_clause) (maxBound := 2048) (pruneExt := true)
end KissatVivifyClause

end LeanQbe.T.Examples.Kissat.Build.Amd64.Vivify
