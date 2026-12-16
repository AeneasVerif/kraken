module

public import LeanQbe.T.MainCertSegApi
public import LeanQbe.T.Amd64.TargLemmas
public import LeanQbe.T.Examples.Kissat.Build.Inl.Internal
import LeanQbe.T.MainCertFlat
import LeanQbe.T.MainCertSegElab
meta import Lean
meta import LeanQbe.T.Amd64.Isa
meta import LeanQbe.T.Examples.Kissat.Build.Oracle.Amd64.Internal

/-!
# Coalesced Heavy Function Certs `Internal.FnG0` on SysV x64 (`3` Fns)

Zero `Spill`/`MainHints`/`Live` imports (`[H1]` clean); reads precomputed oracle hints.
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Build.Amd64.Internal

open LeanQbe.T LeanQbe.T.Amd64 LeanQbe.T.Examples.Kissat.Build
open scoped LeanQbe.T

namespace KissatZeroTablesPart1
fn_cert! cert x64Target x64Layout x64LegalTarget x64LabelClean Inl.Internal.inl.flat.f0
  (hints := Oracle.Amd64.Internal.hint_kissat_zero_tables_part1)
  (ext := Oracle.Amd64.Internal.ext_kissat_zero_tables_part1) (maxBound := 2048) (pruneExt := true)
end KissatZeroTablesPart1

namespace KissatZeroTablesPart2
fn_cert! cert x64Target x64Layout x64LegalTarget x64LabelClean Inl.Internal.inl.flat.f1
  (hints := Oracle.Amd64.Internal.hint_kissat_zero_tables_part2)
  (ext := Oracle.Amd64.Internal.ext_kissat_zero_tables_part2) (maxBound := 2048) (pruneExt := true)
end KissatZeroTablesPart2

namespace KissatInitHeader
fn_cert! cert x64Target x64Layout x64LegalTarget x64LabelClean Inl.Internal.inl.flat.f4
  (hints := Oracle.Amd64.Internal.hint_kissat_init_header)
  (ext := Oracle.Amd64.Internal.ext_kissat_init_header) (maxBound := 2048) (pruneExt := true)
end KissatInitHeader

end LeanQbe.T.Examples.Kissat.Build.Amd64.Internal
