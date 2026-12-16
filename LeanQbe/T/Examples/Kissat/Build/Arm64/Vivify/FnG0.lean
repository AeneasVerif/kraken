module

public import LeanQbe.T.MainCertSegApi
public import LeanQbe.T.Arm64.TargLemmas
public import LeanQbe.T.Examples.Kissat.Build.Inl.Vivify
import LeanQbe.T.MainCertFlat
import LeanQbe.T.MainCertSegElab
meta import Lean
meta import LeanQbe.T.Arm64.Isa
meta import LeanQbe.T.Examples.Kissat.Build.Oracle.Arm64.Vivify

/-!
# Coalesced Heavy Function Certs `Vivify.FnG0` on AAPCS64 Arm64 (`8` Fns)

Zero `Spill`/`MainHints`/`Live` imports (`[H1]` clean); reads precomputed oracle hints.
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Build.Arm64.Vivify

open LeanQbe.T LeanQbe.T.Arm64 LeanQbe.T.Examples.Kissat.Build
open scoped LeanQbe.T

namespace KissatVivifySimplify
fn_cert! cert armTarget armLayout armLegalTarget armLabelClean Inl.Vivify.inl.flat.f2
  (hints := Oracle.Arm64.Vivify.hint_kissat_vivify_simplify)
  (ext := Oracle.Arm64.Vivify.ext_kissat_vivify_simplify) (maxBound := 2048) (pruneExt := true)
end KissatVivifySimplify

namespace KissatVivifyCommit
fn_cert! cert armTarget armLayout armLegalTarget armLabelClean Inl.Vivify.inl.flat.f3
  (hints := Oracle.Arm64.Vivify.hint_kissat_vivify_commit)
  (ext := Oracle.Arm64.Vivify.ext_kissat_vivify_commit) (maxBound := 2048) (pruneExt := true)
end KissatVivifyCommit

namespace KissatVivifyMarkGarbage
fn_cert! cert armTarget armLayout armLegalTarget armLabelClean Inl.Vivify.inl.flat.f4
  (hints := Oracle.Arm64.Vivify.hint_kissat_vivify_mark_garbage)
  (ext := Oracle.Arm64.Vivify.ext_kissat_vivify_mark_garbage) (maxBound := 2048) (pruneExt := true)
end KissatVivifyMarkGarbage

namespace KissatVivifyDeduce
fn_cert! cert armTarget armLayout armLegalTarget armLabelClean Inl.Vivify.inl.flat.f8
  (hints := Oracle.Arm64.Vivify.hint_kissat_vivify_deduce)
  (ext := Oracle.Arm64.Vivify.ext_kissat_vivify_deduce) (maxBound := 2048) (pruneExt := true)
end KissatVivifyDeduce

namespace KissatVivifyInstantiate
fn_cert! cert armTarget armLayout armLegalTarget armLabelClean Inl.Vivify.inl.flat.f11
  (hints := Oracle.Arm64.Vivify.hint_kissat_vivify_instantiate)
  (ext := Oracle.Arm64.Vivify.ext_kissat_vivify_instantiate) (maxBound := 2048) (pruneExt := true)
end KissatVivifyInstantiate

namespace KissatVivifyFinish
fn_cert! cert armTarget armLayout armLegalTarget armLabelClean Inl.Vivify.inl.flat.f12
  (hints := Oracle.Arm64.Vivify.hint_kissat_vivify_finish)
  (ext := Oracle.Arm64.Vivify.ext_kissat_vivify_finish) (maxBound := 2048) (pruneExt := true)
end KissatVivifyFinish

namespace KissatVivifySortByCounts
fn_cert! cert armTarget armLayout armLegalTarget armLabelClean Inl.Vivify.inl.flat.f14
  (hints := Oracle.Arm64.Vivify.hint_kissat_vivify_sort_by_counts)
  (ext := Oracle.Arm64.Vivify.ext_kissat_vivify_sort_by_counts) (maxBound := 2048)
  (pruneExt := true)
end KissatVivifySortByCounts

namespace KissatVivifyClause
fn_cert! cert armTarget armLayout armLegalTarget armLabelClean Inl.Vivify.inl.flat.f15
  (hints := Oracle.Arm64.Vivify.hint_kissat_vivify_clause)
  (ext := Oracle.Arm64.Vivify.ext_kissat_vivify_clause) (maxBound := 2048) (pruneExt := true)
end KissatVivifyClause

end LeanQbe.T.Examples.Kissat.Build.Arm64.Vivify
