/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Amd64.AsmV2.ImageCheck
import LeanQbe.T.Amd64.AsmV2.ImageCheckElab
public import LeanQbe.T.Amd64.Examples.NativeCheckCoreExt.SCert
public import LeanQbe.T.Amd64.Examples.NativeCheckCoreExt.SMeta
public import LeanQbe.T.Amd64.Examples.NativeCheckCoreExt.SEnc5
public import LeanQbe.T.Amd64.Examples.NativeCheckCoreExt.SLit
meta import Lean
meta import LeanQbe.T.Amd64.AsmV2.ImageCheckElab
meta import LeanQbe.T.Amd64.Examples.NativeCheckCoreExt.SCert
meta import LeanQbe.T.Amd64.Examples.NativeCheckCoreExt.SMeta
meta import LeanQbe.T.Amd64.Examples.NativeCheckCoreExt.SEnc5
meta import LeanQbe.T.Amd64.Examples.NativeCheckCoreExt.SLit

/-!
# Pass-3 Kernel Validation Shard 10/12 (Amd64 `NativeCheckCoreExt`)
-/

set_option autoImplicit false

namespace LeanQbe.T.Amd64.Examples.NativeCheckCoreExt

open LeanQbe.T.Amd64.AsmV2.ImageCheck

x64_check_shard chk20 := ds20 with enc20 on cceImg using cceMeta at 20
x64_check_shard chk21 := ds21 with enc21 on cceImg using cceMeta at 21

end LeanQbe.T.Amd64.Examples.NativeCheckCoreExt
