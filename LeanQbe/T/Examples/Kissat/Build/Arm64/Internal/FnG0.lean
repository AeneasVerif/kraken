module

public import LeanQbe.T.MainCertSegApi
public import LeanQbe.T.Arm64.TargLemmas
public import LeanQbe.T.Examples.Kissat.Build.Inl.Internal
import LeanQbe.T.MainCertFlat
import LeanQbe.T.MainCertSegElab
meta import Lean
meta import LeanQbe.T.Arm64.Isa
meta import LeanQbe.T.Examples.Kissat.Build.Oracle.Arm64.Internal

/-!
# Coalesced Heavy Function Certs `Internal.FnG0` on AAPCS64 Arm64 (`3` Fns)

Zero `Spill`/`MainHints`/`Live` imports (`[H1]` clean); reads precomputed oracle hints.
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Build.Arm64.Internal

open LeanQbe.T LeanQbe.T.Arm64 LeanQbe.T.Examples.Kissat.Build
open scoped LeanQbe.T

namespace KissatZeroTablesPart1
fn_cert! cert armTarget armLayout armLegalTarget armLabelClean Inl.Internal.inl.flat.f0
  (hints := Oracle.Arm64.Internal.hint_kissat_zero_tables_part1)
  (ext := Oracle.Arm64.Internal.ext_kissat_zero_tables_part1) (maxBound := 2048) (pruneExt := true)
end KissatZeroTablesPart1

namespace KissatZeroTablesPart2
fn_cert! cert armTarget armLayout armLegalTarget armLabelClean Inl.Internal.inl.flat.f1
  (hints := Oracle.Arm64.Internal.hint_kissat_zero_tables_part2)
  (ext := Oracle.Arm64.Internal.ext_kissat_zero_tables_part2) (maxBound := 2048) (pruneExt := true)
end KissatZeroTablesPart2

namespace KissatInitHeader
fn_cert! cert armTarget armLayout armLegalTarget armLabelClean Inl.Internal.inl.flat.f4
  (hints := Oracle.Arm64.Internal.hint_kissat_init_header)
  (ext := Oracle.Arm64.Internal.ext_kissat_init_header) (maxBound := 2048) (pruneExt := true)
end KissatInitHeader

end LeanQbe.T.Examples.Kissat.Build.Arm64.Internal
