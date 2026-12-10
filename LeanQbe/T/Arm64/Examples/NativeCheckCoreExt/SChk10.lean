/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Arm64.AsmV2.ImageCheck
import LeanQbe.T.Arm64.AsmV2.ImageCheckElab
public import LeanQbe.T.Arm64.Examples.NativeCheckCoreExt.SCert
public import LeanQbe.T.Arm64.Examples.NativeCheckCoreExt.SMeta
public import LeanQbe.T.Arm64.Examples.NativeCheckCoreExt.SLit
meta import Lean
meta import LeanQbe.T.Arm64.AsmV2.ImageCheckElab
meta import LeanQbe.T.Arm64.Examples.NativeCheckCoreExt.SCert
meta import LeanQbe.T.Arm64.Examples.NativeCheckCoreExt.SMeta
meta import LeanQbe.T.Arm64.Examples.NativeCheckCoreExt.SLit

/-!
# Pass-3 Kernel Validation Shard 10/12 (Arm64 `NativeCheckCoreExt`)
-/

set_option autoImplicit false

namespace LeanQbe.T.Arm64.Examples.NativeCheckCoreExt

open LeanQbe.T.Arm64.AsmV2.ImageCheck

arm64_walk_shard wk20 := ds20 on cceImg using cceMeta at 20
arm64_walk_shard wk21 := ds21 on cceImg using cceMeta at 21

end LeanQbe.T.Arm64.Examples.NativeCheckCoreExt

