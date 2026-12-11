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
# Pass-2 Encode Shard 3/6 (Arm64 `NativeCheckCoreExt`)
-/

set_option autoImplicit false

namespace LeanQbe.T.Arm64.Examples.NativeCheckCoreExt

open LeanQbe.T.Arm64.AsmV2.ImageCheck

arm64_encode_shard enc12 := ds12 from cceMeta at 12
arm64_encode_shard enc13 := ds13 from cceMeta at 13
arm64_encode_shard enc14 := ds14 from cceMeta at 14
arm64_encode_shard enc15 := ds15 from cceMeta at 15

end LeanQbe.T.Arm64.Examples.NativeCheckCoreExt
