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
# Coalesced Heavy Function Certs `Vivify.FnG1` on SysV x64 (`5` Fns)

Zero `Spill`/`MainHints`/`Live` imports (`[H1]` clean); reads precomputed oracle hints.
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Build.Amd64.Vivify

open LeanQbe.T LeanQbe.T.Amd64 LeanQbe.T.Examples.Kissat.Build
open scoped LeanQbe.T

namespace KissatVivifyCollect
fn_cert! cert x64Target x64Layout x64LegalTarget x64LabelClean Inl.Vivify.inl.flat.f17
  (hints := Oracle.Amd64.Vivify.hint_kissat_vivify_collect)
  (ext := Oracle.Amd64.Vivify.ext_kissat_vivify_collect) (maxBound := 2048) (pruneExt := true)
end KissatVivifyCollect

namespace KissatVivifySortSift
fn_cert! cert x64Target x64Layout x64LegalTarget x64LabelClean Inl.Vivify.inl.flat.f18
  (hints := Oracle.Amd64.Vivify.hint_kissat_vivify_sort_sift)
  (ext := Oracle.Amd64.Vivify.ext_kissat_vivify_sort_sift) (maxBound := 2048) (pruneExt := true)
end KissatVivifySortSift

namespace KissatVivifySortSchedule
fn_cert! cert x64Target x64Layout x64LegalTarget x64LabelClean Inl.Vivify.inl.flat.f19
  (hints := Oracle.Amd64.Vivify.hint_kissat_vivify_sort_schedule)
  (ext := Oracle.Amd64.Vivify.ext_kissat_vivify_sort_schedule) (maxBound := 2048) (pruneExt := true)
end KissatVivifySortSchedule

namespace KissatVivifyTier
fn_cert! cert x64Target x64Layout x64LegalTarget x64LabelClean Inl.Vivify.inl.flat.f20
  (hints := Oracle.Amd64.Vivify.hint_kissat_vivify_tier)
  (ext := Oracle.Amd64.Vivify.ext_kissat_vivify_tier) (maxBound := 2048) (pruneExt := true)
end KissatVivifyTier

namespace KissatVivify
fn_cert! cert x64Target x64Layout x64LegalTarget x64LabelClean Inl.Vivify.inl.flat.f21
  (hints := Oracle.Amd64.Vivify.hint_kissat_vivify) (ext := Oracle.Amd64.Vivify.ext_kissat_vivify)
  (maxBound := 2048) (pruneExt := true)
end KissatVivify

end LeanQbe.T.Examples.Kissat.Build.Amd64.Vivify
