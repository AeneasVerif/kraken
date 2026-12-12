/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Amd64.AsmV2.ImageCheck
import LeanQbe.T.Amd64.AsmV2.ImageCheckElab
public import LeanQbe.T.Amd64.Examples.NativeNumOptCsc.Meta
import LeanQbe.T.Amd64.Examples.NativeNumOptCsc.Enc0
meta import Lean
meta import LeanQbe.T.Amd64.AsmV2.ImageCheckElab
meta import LeanQbe.T.Amd64.Examples.NativeNumOptCsc.Meta
meta import LeanQbe.T.Amd64.Examples.NativeNumOptCsc.Enc0

/-! # Pass-2 `Nat`-Literal Image Assembly for `bwenCscCheckerImg` -/

set_option autoImplicit false

namespace LeanQbe.T.Amd64.Examples.NativeNumOptCsc

open LeanQbe.T.Amd64.AsmV2.ImageCheck

x64_img_lit bwenCscCheckerImg := bwenCscCheckerMeta
  with [cscEnc0.rawNat, cscEnc1.rawNat, cscEnc2.rawNat]
  exports ["bwen_csc_check_bytes"]

end LeanQbe.T.Amd64.Examples.NativeNumOptCsc
