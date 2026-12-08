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
# Pass-2 Encode Shard 1/2 (Arm64 `NativeSundanceCheck`)
-/

set_option autoImplicit false

namespace LeanQbe.T.Arm64.Examples.NativeSundanceCheck

open LeanQbe.T.Arm64.AsmV2.ImageCheck

arm64_encode_shard enc4 := ds4 from sundanceMeta at 4
arm64_encode_shard enc5 := ds5 from sundanceMeta at 5
arm64_encode_shard enc6 := ds6 from sundanceMeta at 6
arm64_encode_shard enc7 := ds7 from sundanceMeta at 7

end LeanQbe.T.Arm64.Examples.NativeSundanceCheck
