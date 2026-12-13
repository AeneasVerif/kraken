module

public import LeanQbe.T.MainCertSegApi
public import LeanQbe.T.Arm64.TargLemmas
public import LeanQbe.T.Examples.Kissat.Build.Inl.Definition
import LeanQbe.T.MainCertFlat
import LeanQbe.T.MainCertSegElab
import LeanQbe.T.Examples.Kissat.Build.Arm64.BrCondToExprElab
meta import Lean
meta import LeanQbe.T.Arm64.Isa
meta import LeanQbe.T.Examples.Kissat.Build.Oracle.Arm64.Definition

/-!
# Isolated Heavy Function Cert `Definition.kissat_def_kitten_shrink_and_shuffle` on AAPCS64 Arm64
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Build.Arm64.Definition.KissatDefKittenShrinkAndShuffle

open LeanQbe.T LeanQbe.T.Arm64 LeanQbe.T.Examples.Kissat.Build
open scoped LeanQbe.T

fn_cert! cert armTarget armLayout armLegalTarget armLabelClean Inl.Definition.inl.flat.f13
  (hints := Oracle.Arm64.Definition.hint_kissat_def_kitten_shrink_and_shuffle)
  (ext := Oracle.Arm64.Definition.ext_kissat_def_kitten_shrink_and_shuffle) (maxBound := 2048)
  (pruneExt := true)

end LeanQbe.T.Examples.Kissat.Build.Arm64.Definition.KissatDefKittenShrinkAndShuffle
