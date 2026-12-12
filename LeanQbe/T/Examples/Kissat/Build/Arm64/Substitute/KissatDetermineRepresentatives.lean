module

public import LeanQbe.T.MainCertSegApi
public import LeanQbe.T.Arm64.TargLemmas
public import LeanQbe.T.Examples.Kissat.Build.Inl.Substitute
import LeanQbe.T.MainCertFlat
import LeanQbe.T.MainCertSegElab
import LeanQbe.T.Examples.Kissat.Build.Arm64.BrCondToExprElab
meta import Lean
meta import LeanQbe.T.Arm64.Isa
meta import LeanQbe.T.Examples.Kissat.Build.Oracle.Arm64.Substitute

/-!
# Isolated Heavy Function Cert `Substitute.kissat_determine_representatives` on AAPCS64 Arm64
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Build.Arm64.Substitute.KissatDetermineRepresentatives

open LeanQbe.T LeanQbe.T.Arm64 LeanQbe.T.Examples.Kissat.Build
open scoped LeanQbe.T

fn_cert! cert armTarget armLayout armLegalTarget armLabelClean Inl.Substitute.inl.flat.f1
  (hints := Oracle.Arm64.Substitute.hint_kissat_determine_representatives)
  (ext := Oracle.Arm64.Substitute.ext_kissat_determine_representatives) (maxBound := 2048)
  (pruneExt := true)

end LeanQbe.T.Examples.Kissat.Build.Arm64.Substitute.KissatDetermineRepresentatives
