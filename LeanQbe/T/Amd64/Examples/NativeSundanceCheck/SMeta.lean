/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Amd64.AsmV2.ImageCheck
import LeanQbe.T.Amd64.AsmV2.ImageCheckElab
import LeanQbe.T.Amd64.Examples.NativeSundanceCheck.SSk0
import LeanQbe.T.Amd64.Examples.NativeSundanceCheck.SSk1
meta import Lean
meta import LeanQbe.T.Amd64.AsmV2.ImageCheckElab
meta import LeanQbe.T.Amd64.Examples.NativeSundanceCheck.SSk0
meta import LeanQbe.T.Amd64.Examples.NativeSundanceCheck.SSk1

/-!
# Global Image Metadata & Label Table (Amd64 `NativeSundanceCheck`, `8` Shards)
-/

set_option autoImplicit false

namespace LeanQbe.T.Amd64.Examples.NativeSundanceCheck

open LeanQbe.T.Amd64.AsmV2.ImageCheck

x64_img_meta sundanceMeta := [sk0, sk1, sk2, sk3, sk4, sk5, sk6, sk7]
  exports ["sundance_check_bytes"] (sortSlices := 8)

end LeanQbe.T.Amd64.Examples.NativeSundanceCheck
