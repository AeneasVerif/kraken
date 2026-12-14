/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Arm64.AsmV2.ImageCheck
import LeanQbe.T.Arm64.AsmV2.ImageCheckElab
public import LeanQbe.T.Arm64.Examples.NativeCheckCoreExt.SMeta
import LeanQbe.T.Arm64.Examples.NativeCheckCoreExt.SEnc
meta import Lean
meta import LeanQbe.T.Arm64.AsmV2.ImageCheckElab
meta import LeanQbe.T.Arm64.Examples.NativeCheckCoreExt.SMeta
meta import LeanQbe.T.Arm64.Examples.NativeCheckCoreExt.SEnc

/-!
# Pass-2 `Nat`-Literal Image Assembly (Arm64 `NativeCheckCoreExt`)
-/

set_option autoImplicit false

namespace LeanQbe.T.Arm64.Examples.NativeCheckCoreExt

open LeanQbe.T.Arm64.AsmV2.ImageCheck

arm64_img_lit cceImg := cceMeta
  with [enc0, enc1, enc2, enc3, enc4, enc5, enc6,
    enc7, enc8, enc9, enc10, enc11, enc12, enc13,
    enc14, enc15, enc16, enc17, enc18, enc19,
    enc20, enc21, enc22]
  exports ["cpc_check_sundance_core_bytes", "cpc_check_phase1_core_bytes"]

end LeanQbe.T.Arm64.Examples.NativeCheckCoreExt
