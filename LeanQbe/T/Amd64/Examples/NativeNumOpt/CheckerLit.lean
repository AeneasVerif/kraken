/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Amd64.AsmV2.ImageCheck
import LeanQbe.T.Amd64.AsmV2.ImageCheckElab
public import LeanQbe.T.Amd64.Examples.NativeNumOpt.CheckerMeta
import LeanQbe.T.Amd64.Examples.NativeNumOpt.CheckerEnc0
meta import Lean
meta import LeanQbe.T.Amd64.AsmV2.ImageCheckElab
meta import LeanQbe.T.Amd64.Examples.NativeNumOpt.CheckerMeta
meta import LeanQbe.T.Amd64.Examples.NativeNumOpt.CheckerEnc0

/-! # Pass-2 `Nat`-Literal Image Assembly for `bwenCheckerImg` -/

set_option autoImplicit false

namespace LeanQbe.T.Amd64.Examples.NativeNumOpt

open LeanQbe.T.Amd64.AsmV2.ImageCheck

x64_img_lit bwenCheckerImg := bwenCheckerMeta
  with [cEnc0.rawNat, cEnc1.rawNat, cEnc2.rawNat]
  exports ["bwen_check_bytes"]

end LeanQbe.T.Amd64.Examples.NativeNumOpt
