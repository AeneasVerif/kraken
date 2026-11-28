module

public import LeanQbe.T.MainCertSeg
public import LeanQbe.T.MainCertFlat
public import LeanQbe.T.Arm64.TargLemmas
public import LeanQbe.T.Examples.Kissat.Build.Inl.Definition
import LeanQbe.T.MainCertSegElab
meta import Lean
meta import LeanQbe.T.Arm64.Isa
meta import LeanQbe.T.Examples.Kissat.Build.Oracle.Arm64.Definition

/-!
# Isolated Heavy Function Cert `Definition.full_bve_def_k6_m7` on AAPCS64 Arm64
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Build.Arm64.Definition.FullBveDefK6M7

open LeanQbe.T LeanQbe.T.Arm64
open scoped LeanQbe.T

fn_cert! cert armTarget armLayout armLegalTarget armLabelClean
  LeanQbe.T.Examples.Kissat.Build.Inl.Definition.inl.flat.f10
  (hints := LeanQbe.T.Examples.Kissat.Build.Oracle.Arm64.Definition.hint_full_bve_def_k6_m7)
  (ext := LeanQbe.T.Examples.Kissat.Build.Oracle.Arm64.Definition.ext_full_bve_def_k6_m7)
  (maxBound := 2048) (pruneExt := true)

end LeanQbe.T.Examples.Kissat.Build.Arm64.Definition.FullBveDefK6M7
