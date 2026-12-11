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
# Pass-2 Encode Shard 2/6 (Arm64 `NativeCheckCoreExt`)
-/

set_option autoImplicit false

namespace LeanQbe.T.Arm64.Examples.NativeCheckCoreExt

open LeanQbe.T.Arm64.AsmV2.ImageCheck

arm64_encode_shard enc8 := ds8 from cceMeta at 8
arm64_encode_shard enc9 := ds9 from cceMeta at 9
arm64_encode_shard enc10 := ds10 from cceMeta at 10
arm64_encode_shard enc11 := ds11 from cceMeta at 11

end LeanQbe.T.Arm64.Examples.NativeCheckCoreExt
