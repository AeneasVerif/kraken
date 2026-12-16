module

public import LeanQbe.T.MainCertSegApi
public import LeanQbe.T.Arm64.TargLemmas
public import LeanQbe.T.Examples.Kissat.Build.Inl.Compact
import LeanQbe.T.MainCertFlat
import LeanQbe.T.MainCertSegElab
meta import Lean
meta import LeanQbe.T.Arm64.Isa
meta import LeanQbe.T.Examples.Kissat.Build.Oracle.Arm64.Compact

/-!
# Coalesced Heavy Function Certs `Compact.FnG0` on AAPCS64 Arm64 (`5` Fns)

Zero `Spill`/`MainHints`/`Live` imports (`[H1]` clean); reads precomputed oracle hints.
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Build.Arm64.Compact

open LeanQbe.T LeanQbe.T.Arm64 LeanQbe.T.Examples.Kissat.Build
open scoped LeanQbe.T

namespace KissatCompactBinaries
fn_cert! cert armTarget armLayout armLegalTarget armLabelClean Inl.Compact.inl.flat.f4
  (hints := Oracle.Arm64.Compact.hint_kissat_compact_binaries)
  (ext := Oracle.Arm64.Compact.ext_kissat_compact_binaries) (maxBound := 2048) (pruneExt := true)
end KissatCompactBinaries

namespace KissatCompactArena
fn_cert! cert armTarget armLayout armLegalTarget armLabelClean Inl.Compact.inl.flat.f5
  (hints := Oracle.Arm64.Compact.hint_kissat_compact_arena)
  (ext := Oracle.Arm64.Compact.ext_kissat_compact_arena) (maxBound := 2048) (pruneExt := true)
end KissatCompactArena

namespace KissatCompactVariables
fn_cert! cert armTarget armLayout armLegalTarget armLabelClean Inl.Compact.inl.flat.f6
  (hints := Oracle.Arm64.Compact.hint_kissat_compact_variables)
  (ext := Oracle.Arm64.Compact.ext_kissat_compact_variables) (maxBound := 2048) (pruneExt := true)
end KissatCompactVariables

namespace KissatCompactQueue
fn_cert! cert armTarget armLayout armLegalTarget armLabelClean Inl.Compact.inl.flat.f8
  (hints := Oracle.Arm64.Compact.hint_kissat_compact_queue)
  (ext := Oracle.Arm64.Compact.ext_kissat_compact_queue) (maxBound := 2048) (pruneExt := true)
end KissatCompactQueue

namespace KissatCompact
fn_cert! cert armTarget armLayout armLegalTarget armLabelClean Inl.Compact.inl.flat.f10
  (hints := Oracle.Arm64.Compact.hint_kissat_compact)
  (ext := Oracle.Arm64.Compact.ext_kissat_compact) (maxBound := 2048) (pruneExt := true)
end KissatCompact

end LeanQbe.T.Examples.Kissat.Build.Arm64.Compact
