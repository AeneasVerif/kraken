/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Amd64.AsmV2.ImageCheck
import LeanQbe.T.Amd64.AsmV2.ImageCheckElab
import LeanQbe.T.Amd64.Examples.NativeSundanceCheck.SCert
import LeanQbe.T.Amd64.Examples.NativeSundanceCheck.SMeta
meta import Lean
meta import LeanQbe.T.Amd64.AsmV2.ImageCheckElab
meta import LeanQbe.T.Amd64.Examples.NativeSundanceCheck.SCert
meta import LeanQbe.T.Amd64.Examples.NativeSundanceCheck.SMeta

/-!
# Pass-2 Encode Shard 0/2 (Amd64 `NativeSundanceCheck`)
-/

set_option autoImplicit false

namespace LeanQbe.T.Amd64.Examples.NativeSundanceCheck

open LeanQbe.T.Amd64.AsmV2.ImageCheck

x64_encode_shard enc0 := ds0 from sundanceMeta at 0
x64_encode_shard enc1 := ds1 from sundanceMeta at 1
x64_encode_shard enc2 := ds2 from sundanceMeta at 2
x64_encode_shard enc3 := ds3 from sundanceMeta at 3

end LeanQbe.T.Amd64.Examples.NativeSundanceCheck
