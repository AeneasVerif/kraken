/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Amd64.AsmV2.ImageCheck
import LeanQbe.T.Amd64.AsmV2.ImageCheckElab
import LeanQbe.T.Examples.NumOpt.Amd64.L0CardCheckerAvx512.Sk
meta import Lean
meta import LeanQbe.T.Amd64.AsmV2.ImageCheckElab
meta import LeanQbe.T.Examples.NumOpt.Amd64.L0CardCheckerAvx512.Sk

/-! # Global Image Metadata & Label Tables for `bwenL0CardCheckerAvx512Img` -/

set_option autoImplicit false

namespace LeanQbe.T.Examples.NumOpt.Amd64.L0CardCheckerAvx512

open LeanQbe.T.Amd64.AsmV2.ImageCheck

x64_img_meta bwenL0CardCheckerAvx512Meta := [skL0c1V8_0, skL0c1V8_1, skL0c1V8_2]
  exports ["bwen_l0_card_check_v8_bytes"] (sortSlices := 4)

end LeanQbe.T.Examples.NumOpt.Amd64.L0CardCheckerAvx512
