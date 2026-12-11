/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Arm64.AsmV2.ImageCheck
import LeanQbe.T.Arm64.AsmV2.ImageCheckElab
import LeanQbe.T.Arm64.Examples.NativeCheckCoreExt.SCert
import LeanQbe.T.Arm64.Examples.NativeCheckCoreExt.SMeta
meta import Lean
meta import LeanQbe.T.Arm64.AsmV2.ImageCheckElab
meta import LeanQbe.T.Arm64.Examples.NativeCheckCoreExt.SCert
meta import LeanQbe.T.Arm64.Examples.NativeCheckCoreExt.SMeta

/-!
# Pass-2 Encode Shard 4/6 (Arm64 `NativeCheckCoreExt`)
-/

set_option autoImplicit false

namespace LeanQbe.T.Arm64.Examples.NativeCheckCoreExt

open LeanQbe.T.Arm64.AsmV2.ImageCheck

arm64_encode_shard enc16 := ds16 from cceMeta at 16
arm64_encode_shard enc17 := ds17 from cceMeta at 17
arm64_encode_shard enc18 := ds18 from cceMeta at 18
arm64_encode_shard enc19 := ds19 from cceMeta at 19

end LeanQbe.T.Arm64.Examples.NativeCheckCoreExt
