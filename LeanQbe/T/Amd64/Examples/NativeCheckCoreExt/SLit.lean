/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Amd64.AsmV2.ImageCheck
import LeanQbe.T.Amd64.AsmV2.ImageCheckElab
public import LeanQbe.T.Amd64.Examples.NativeCheckCoreExt.SMeta
import LeanQbe.T.Amd64.Examples.NativeCheckCoreExt.SEnc0
import LeanQbe.T.Amd64.Examples.NativeCheckCoreExt.SEnc1
import LeanQbe.T.Amd64.Examples.NativeCheckCoreExt.SEnc2
import LeanQbe.T.Amd64.Examples.NativeCheckCoreExt.SEnc3
import LeanQbe.T.Amd64.Examples.NativeCheckCoreExt.SEnc4
import LeanQbe.T.Amd64.Examples.NativeCheckCoreExt.SEnc5
meta import Lean
meta import LeanQbe.T.Amd64.AsmV2.ImageCheckElab
meta import LeanQbe.T.Amd64.Examples.NativeCheckCoreExt.SMeta
meta import LeanQbe.T.Amd64.Examples.NativeCheckCoreExt.SEnc0
meta import LeanQbe.T.Amd64.Examples.NativeCheckCoreExt.SEnc1
meta import LeanQbe.T.Amd64.Examples.NativeCheckCoreExt.SEnc2
meta import LeanQbe.T.Amd64.Examples.NativeCheckCoreExt.SEnc3
meta import LeanQbe.T.Amd64.Examples.NativeCheckCoreExt.SEnc4
meta import LeanQbe.T.Amd64.Examples.NativeCheckCoreExt.SEnc5

/-!
# Pass-2 `Nat`-Literal Image Assembly (Amd64 `NativeCheckCoreExt`)
-/

set_option autoImplicit false

namespace LeanQbe.T.Amd64.Examples.NativeCheckCoreExt

open LeanQbe.T.Amd64.AsmV2.ImageCheck

x64_img_lit cceImg := cceMeta
  with [enc0.rawNat, enc1.rawNat, enc2.rawNat, enc3.rawNat, enc4.rawNat, enc5.rawNat, enc6.rawNat,
    enc7.rawNat, enc8.rawNat, enc9.rawNat, enc10.rawNat, enc11.rawNat, enc12.rawNat, enc13.rawNat,
    enc14.rawNat, enc15.rawNat, enc16.rawNat, enc17.rawNat, enc18.rawNat, enc19.rawNat,
    enc20.rawNat, enc21.rawNat, enc22.rawNat]
  exports ["cpc_check_sundance_core_bytes", "cpc_check_phase1_core_bytes"]

end LeanQbe.T.Amd64.Examples.NativeCheckCoreExt
