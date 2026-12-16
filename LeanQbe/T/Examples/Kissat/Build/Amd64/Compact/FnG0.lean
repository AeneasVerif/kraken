module

public import LeanQbe.T.MainCertSegApi
public import LeanQbe.T.Amd64.TargLemmas
public import LeanQbe.T.Examples.Kissat.Build.Inl.Compact
import LeanQbe.T.MainCertFlat
import LeanQbe.T.MainCertSegElab
meta import Lean
meta import LeanQbe.T.Amd64.Isa
meta import LeanQbe.T.Examples.Kissat.Build.Oracle.Amd64.Compact

/-!
# Coalesced Heavy Function Certs `Compact.FnG0` on SysV x64 (`5` Fns)

Zero `Spill`/`MainHints`/`Live` imports (`[H1]` clean); reads precomputed oracle hints.
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Build.Amd64.Compact

open LeanQbe.T LeanQbe.T.Amd64 LeanQbe.T.Examples.Kissat.Build
open scoped LeanQbe.T

namespace KissatCompactBinaries
fn_cert! cert x64Target x64Layout x64LegalTarget x64LabelClean Inl.Compact.inl.flat.f4
  (hints := Oracle.Amd64.Compact.hint_kissat_compact_binaries)
  (ext := Oracle.Amd64.Compact.ext_kissat_compact_binaries) (maxBound := 2048) (pruneExt := true)
end KissatCompactBinaries

namespace KissatCompactArena
fn_cert! cert x64Target x64Layout x64LegalTarget x64LabelClean Inl.Compact.inl.flat.f5
  (hints := Oracle.Amd64.Compact.hint_kissat_compact_arena)
  (ext := Oracle.Amd64.Compact.ext_kissat_compact_arena) (maxBound := 2048) (pruneExt := true)
end KissatCompactArena

namespace KissatCompactVariables
fn_cert! cert x64Target x64Layout x64LegalTarget x64LabelClean Inl.Compact.inl.flat.f6
  (hints := Oracle.Amd64.Compact.hint_kissat_compact_variables)
  (ext := Oracle.Amd64.Compact.ext_kissat_compact_variables) (maxBound := 2048) (pruneExt := true)
end KissatCompactVariables

namespace KissatCompactQueue
fn_cert! cert x64Target x64Layout x64LegalTarget x64LabelClean Inl.Compact.inl.flat.f8
  (hints := Oracle.Amd64.Compact.hint_kissat_compact_queue)
  (ext := Oracle.Amd64.Compact.ext_kissat_compact_queue) (maxBound := 2048) (pruneExt := true)
end KissatCompactQueue

namespace KissatCompact
fn_cert! cert x64Target x64Layout x64LegalTarget x64LabelClean Inl.Compact.inl.flat.f10
  (hints := Oracle.Amd64.Compact.hint_kissat_compact)
  (ext := Oracle.Amd64.Compact.ext_kissat_compact) (maxBound := 2048) (pruneExt := true)
end KissatCompact

end LeanQbe.T.Examples.Kissat.Build.Amd64.Compact
