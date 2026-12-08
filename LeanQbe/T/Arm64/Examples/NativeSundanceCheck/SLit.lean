/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Arm64.AsmV2.ImageCheck
import LeanQbe.T.Arm64.AsmV2.ImageCheckElab
public import LeanQbe.T.Arm64.Examples.NativeSundanceCheck.SMeta
import LeanQbe.T.Arm64.Examples.NativeSundanceCheck.SEnc0
import LeanQbe.T.Arm64.Examples.NativeSundanceCheck.SEnc1
meta import Lean
meta import LeanQbe.T.Arm64.AsmV2.ImageCheckElab
meta import LeanQbe.T.Arm64.Examples.NativeSundanceCheck.SMeta
meta import LeanQbe.T.Arm64.Examples.NativeSundanceCheck.SEnc0
meta import LeanQbe.T.Arm64.Examples.NativeSundanceCheck.SEnc1

/-!
# Pass-2 `ImageLit` Assembly (Arm64 `NativeSundanceCheck`)
-/

set_option autoImplicit false

namespace LeanQbe.T.Arm64.Examples.NativeSundanceCheck

open LeanQbe.T.Arm64.AsmV2.ImageCheck

arm64_img_lit sundanceImg := sundanceMeta
  with [enc0, enc1, enc2, enc3, enc4, enc5, enc6, enc7]
  exports ["sundance_check_bytes"]

end LeanQbe.T.Arm64.Examples.NativeSundanceCheck
