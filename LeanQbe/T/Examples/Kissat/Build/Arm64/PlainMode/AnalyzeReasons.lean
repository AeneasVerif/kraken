/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.MainCertSegApi
public import LeanQbe.T.Arm64.TargLemmas
public import LeanQbe.T.Examples.Kissat.Build.Inl.PlainMode
import LeanQbe.T.MainCertFlat
import LeanQbe.T.MainCertSegElab
meta import Lean
meta import LeanQbe.T.Arm64.Isa
meta import LeanQbe.T.Examples.Kissat.Build.Oracle.Arm64.PlainMode

/-! # Isolated Heavy Function Cert `PlainMode.kissat_plain_analyze_reasons` on `Arm64` -/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Build.Arm64.PlainMode.AnalyzeReasons

open LeanQbe.T LeanQbe.T.Arm64 LeanQbe.T.Examples.Kissat.Build
open scoped LeanQbe.T

fn_cert! cert armTarget armLayout armLegalTarget armLabelClean Inl.PlainMode.inl.flat.f35
  (hints := Oracle.Arm64.PlainMode.hint_kissat_plain_analyze_reasons)
  (ext := Oracle.Arm64.PlainMode.ext_kissat_plain_analyze_reasons)
  (maxBound := 2048) (pruneExt := true)

end LeanQbe.T.Examples.Kissat.Build.Arm64.PlainMode.AnalyzeReasons
