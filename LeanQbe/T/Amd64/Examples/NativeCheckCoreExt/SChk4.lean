/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Amd64.AsmV2.ImageCheck
import LeanQbe.T.Amd64.AsmV2.ImageCheckElab
public import LeanQbe.T.Amd64.Examples.NativeCheckCoreExt.SCert
public import LeanQbe.T.Amd64.Examples.NativeCheckCoreExt.SMeta
public import LeanQbe.T.Amd64.Examples.NativeCheckCoreExt.SEnc2
public import LeanQbe.T.Amd64.Examples.NativeCheckCoreExt.SLit
meta import Lean
meta import LeanQbe.T.Amd64.AsmV2.ImageCheckElab
meta import LeanQbe.T.Amd64.Examples.NativeCheckCoreExt.SCert
meta import LeanQbe.T.Amd64.Examples.NativeCheckCoreExt.SMeta
meta import LeanQbe.T.Amd64.Examples.NativeCheckCoreExt.SEnc2
meta import LeanQbe.T.Amd64.Examples.NativeCheckCoreExt.SLit

/-!
# Pass-3 Kernel Validation Shard 4/12 (Amd64 `NativeCheckCoreExt`)
-/

set_option autoImplicit false

namespace LeanQbe.T.Amd64.Examples.NativeCheckCoreExt

open LeanQbe.T.Amd64.AsmV2.ImageCheck

x64_check_shard chk8 := ds8 with enc8 on cceImg using cceMeta at 8
x64_check_shard chk9 := ds9 with enc9 on cceImg using cceMeta at 9

end LeanQbe.T.Amd64.Examples.NativeCheckCoreExt
