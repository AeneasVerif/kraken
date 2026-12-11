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
# Pass-2 Encode Shard 1/6 (Amd64 `NativeCheckCoreExt`)
-/

set_option autoImplicit false

namespace LeanQbe.T.Amd64.Examples.NativeCheckCoreExt

open LeanQbe.T.Amd64.AsmV2.ImageCheck

x64_encode_shard enc4 := ds4 from cceMeta at 4
x64_encode_shard enc5 := ds5 from cceMeta at 5
x64_encode_shard enc6 := ds6 from cceMeta at 6
x64_encode_shard enc7 := ds7 from cceMeta at 7

end LeanQbe.T.Amd64.Examples.NativeCheckCoreExt
