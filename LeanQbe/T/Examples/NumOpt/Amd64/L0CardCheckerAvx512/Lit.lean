/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Amd64.AsmV2.ImageCheck
import LeanQbe.T.Amd64.AsmV2.ImageCheckElab
public import LeanQbe.T.Examples.NumOpt.Amd64.L0CardCheckerAvx512.Meta
import LeanQbe.T.Examples.NumOpt.Amd64.L0CardCheckerAvx512.Enc
meta import Lean
meta import LeanQbe.T.Amd64.AsmV2.ImageCheckElab
meta import LeanQbe.T.Examples.NumOpt.Amd64.L0CardCheckerAvx512.Meta
meta import LeanQbe.T.Examples.NumOpt.Amd64.L0CardCheckerAvx512.Enc

/-! # Pass-2 `Nat`-Literal Image Assembly for `bwenL0CardCheckerAvx512Img` -/

set_option autoImplicit false

namespace LeanQbe.T.Examples.NumOpt.Amd64.L0CardCheckerAvx512

open LeanQbe.T.Amd64.AsmV2.ImageCheck

x64_img_lit bwenL0CardCheckerAvx512Img := bwenL0CardCheckerAvx512Meta
  with [l0c1V8Enc0.rawNat, l0c1V8Enc1.rawNat, l0c1V8Enc2.rawNat]
  exports ["bwen_l0_card_check_v8_bytes"]

end LeanQbe.T.Examples.NumOpt.Amd64.L0CardCheckerAvx512
