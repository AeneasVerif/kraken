/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Arm64.AsmV2.ImageCheck
import LeanQbe.T.Arm64.AsmV2.ImageCheckElab
public import LeanQbe.T.Arm64.Examples.NativeSundanceCheck.SCert
public import LeanQbe.T.Arm64.Examples.NativeSundanceCheck.SMeta
public import LeanQbe.T.Arm64.Examples.NativeSundanceCheck.SLit
meta import Lean
meta import LeanQbe.T.Arm64.AsmV2.ImageCheckElab
meta import LeanQbe.T.Arm64.Examples.NativeSundanceCheck.SCert
meta import LeanQbe.T.Arm64.Examples.NativeSundanceCheck.SMeta
meta import LeanQbe.T.Arm64.Examples.NativeSundanceCheck.SLit

/-!
# Pass-3 Kernel Walk Validation Shard 2/4 (Arm64 `NativeSundanceCheck`)
-/

set_option autoImplicit false

namespace LeanQbe.T.Arm64.Examples.NativeSundanceCheck

open LeanQbe.T.Arm64.AsmV2.ImageCheck

arm64_walk_shard wk4 := ds4 on sundanceImg using sundanceMeta at 4
arm64_walk_shard wk5 := ds5 on sundanceImg using sundanceMeta at 5

end LeanQbe.T.Arm64.Examples.NativeSundanceCheck
