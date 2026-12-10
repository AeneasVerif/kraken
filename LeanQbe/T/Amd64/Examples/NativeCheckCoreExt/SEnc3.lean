/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Amd64.AsmV2.ImageCheck
import LeanQbe.T.Amd64.AsmV2.ImageCheckElab
import LeanQbe.T.Amd64.Examples.NativeCheckCoreExt.SCert
import LeanQbe.T.Amd64.Examples.NativeCheckCoreExt.SMeta
meta import Lean
meta import LeanQbe.T.Amd64.AsmV2.ImageCheckElab
meta import LeanQbe.T.Amd64.Examples.NativeCheckCoreExt.SCert
meta import LeanQbe.T.Amd64.Examples.NativeCheckCoreExt.SMeta

/-!
# Pass-2 Encode Shard 3/6 (Amd64 `NativeCheckCoreExt`)
-/

set_option autoImplicit false

namespace LeanQbe.T.Amd64.Examples.NativeCheckCoreExt

open LeanQbe.T.Amd64.AsmV2.ImageCheck

x64_encode_shard enc12 := ds12 from cceMeta at 12
x64_encode_shard enc13 := ds13 from cceMeta at 13
x64_encode_shard enc14 := ds14 from cceMeta at 14
x64_encode_shard enc15 := ds15 from cceMeta at 15

end LeanQbe.T.Amd64.Examples.NativeCheckCoreExt
