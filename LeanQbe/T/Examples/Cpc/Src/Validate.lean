/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Cpc.CheckCore.Src.Validate

/-!
# Compatibility Re-Export (`Cpc.Src.Validate` → `Cpc.CheckCore.Src.Validate`)

Canonical shared C0 Pass-1 validator (`cpcValidateMod`, 42 functions) now lives in
`Cpc.CheckCore.Src.Validate`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Cpc.Src.Validate

export LeanQbe.T.Examples.Cpc.CheckCore.Src.Validate (
  cpc_validate_fns cpcValidateMod cpcValidateMod_fns cpcValidateMod_externs
  cpcValidateMod_exits cpcValidateMod_checkAcyclic cpcValidateMod_wf
)

end LeanQbe.T.Examples.Cpc.Src.Validate
