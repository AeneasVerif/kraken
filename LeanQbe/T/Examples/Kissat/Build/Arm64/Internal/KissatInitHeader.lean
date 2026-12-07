module

public import LeanQbe.T.MainCertSeg
public import LeanQbe.T.MainCertFlat
public import LeanQbe.T.Arm64.TargLemmas
public import LeanQbe.T.Examples.Kissat.Build.Inl.Internal
import LeanQbe.T.MainCertSegElab
meta import Lean
meta import LeanQbe.T.Arm64.Isa
meta import LeanQbe.T.Examples.Kissat.Build.Oracle.Arm64.Internal

/-!
# Isolated Heavy Function Cert `Internal.kissat_init_header` on AAPCS64 Arm64
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Build.Arm64.Internal.KissatInitHeader

open LeanQbe.T LeanQbe.T.Arm64 LeanQbe.T.Examples.Kissat.Build
open scoped LeanQbe.T

fn_cert! cert armTarget armLayout armLegalTarget armLabelClean Inl.Internal.inl.flat.f4
  (hints := Oracle.Arm64.Internal.hint_kissat_init_header)
  (ext := Oracle.Arm64.Internal.ext_kissat_init_header) (maxBound := 2048) (pruneExt := true)

end LeanQbe.T.Examples.Kissat.Build.Arm64.Internal.KissatInitHeader
