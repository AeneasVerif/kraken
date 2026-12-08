/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Arm64.AsmV2.ImageCheck
import LeanQbe.T.Arm64.AsmV2.ImageCheckElab
import LeanQbe.T.Arm64.Examples.NativeSundanceCheck.SCert
import LeanQbe.T.Arm64.Examples.NativeSundanceCheck.SMeta
meta import Lean
meta import LeanQbe.T.Arm64.AsmV2.ImageCheckElab
meta import LeanQbe.T.Arm64.Examples.NativeSundanceCheck.SCert
meta import LeanQbe.T.Arm64.Examples.NativeSundanceCheck.SMeta

/-!
# Pass-2 Encode Shard 0/2 (Arm64 `NativeSundanceCheck`)
-/

set_option autoImplicit false

namespace LeanQbe.T.Arm64.Examples.NativeSundanceCheck

open LeanQbe.T.Arm64.AsmV2.ImageCheck

arm64_encode_shard enc0 := ds0 from sundanceMeta at 0
arm64_encode_shard enc1 := ds1 from sundanceMeta at 1
arm64_encode_shard enc2 := ds2 from sundanceMeta at 2
arm64_encode_shard enc3 := ds3 from sundanceMeta at 3

end LeanQbe.T.Arm64.Examples.NativeSundanceCheck
