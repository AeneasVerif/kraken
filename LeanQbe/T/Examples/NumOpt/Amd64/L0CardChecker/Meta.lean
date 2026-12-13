/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Amd64.AsmV2.ImageCheck
import LeanQbe.T.Amd64.AsmV2.ImageCheckElab
import LeanQbe.T.Examples.NumOpt.Amd64.L0CardChecker.Sk
meta import Lean
meta import LeanQbe.T.Amd64.AsmV2.ImageCheckElab
meta import LeanQbe.T.Examples.NumOpt.Amd64.L0CardChecker.Sk

/-! # Global Image Metadata & Label Table for `bwenL0CardCheckerImg` (`3` Shards) -/

set_option autoImplicit false

namespace LeanQbe.T.Examples.NumOpt.Amd64.L0CardChecker

open LeanQbe.T.Amd64.AsmV2.ImageCheck

x64_img_meta bwenL0CardCheckerMeta := [skL0c1_0, skL0c1_1, skL0c1_2]
  exports ["bwen_l0_card_check_bytes"] (sortSlices := 3)

end LeanQbe.T.Examples.NumOpt.Amd64.L0CardChecker
