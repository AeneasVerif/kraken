/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Amd64.AsmV2.ImageCheck
import LeanQbe.T.Amd64.AsmV2.ImageCheckElab
public import LeanQbe.T.Amd64.Examples.NativeSundanceCheck.SMeta
import LeanQbe.T.Amd64.Examples.NativeSundanceCheck.SEnc0
import LeanQbe.T.Amd64.Examples.NativeSundanceCheck.SEnc1
meta import Lean
meta import LeanQbe.T.Amd64.AsmV2.ImageCheckElab
meta import LeanQbe.T.Amd64.Examples.NativeSundanceCheck.SMeta
meta import LeanQbe.T.Amd64.Examples.NativeSundanceCheck.SEnc0
meta import LeanQbe.T.Amd64.Examples.NativeSundanceCheck.SEnc1

/-!
# Pass-2 `Nat`-Literal Image Assembly (Amd64 `NativeSundanceCheck`)
-/

set_option autoImplicit false

namespace LeanQbe.T.Amd64.Examples.NativeSundanceCheck

open LeanQbe.T.Amd64.AsmV2.ImageCheck

x64_img_lit sundanceImg := sundanceMeta
  with [enc0.rawNat, enc1.rawNat, enc2.rawNat, enc3.rawNat,
        enc4.rawNat, enc5.rawNat, enc6.rawNat, enc7.rawNat]
  exports ["sundance_check_bytes"]

end LeanQbe.T.Amd64.Examples.NativeSundanceCheck
