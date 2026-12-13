/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Amd64.AsmV2.ImageCheck
import LeanQbe.T.Amd64.AsmV2.ImageCheckElab
public import LeanQbe.T.Examples.NumOpt.Amd64.L0CardChecker.Meta
import LeanQbe.T.Examples.NumOpt.Amd64.L0CardChecker.Enc
meta import Lean
meta import LeanQbe.T.Amd64.AsmV2.ImageCheckElab
meta import LeanQbe.T.Examples.NumOpt.Amd64.L0CardChecker.Meta
meta import LeanQbe.T.Examples.NumOpt.Amd64.L0CardChecker.Enc

/-! # Pass-2 `Nat`-Literal Image Assembly for `bwenL0CardCheckerImg` -/

set_option autoImplicit false

namespace LeanQbe.T.Examples.NumOpt.Amd64.L0CardChecker

open LeanQbe.T.Amd64.AsmV2.ImageCheck

x64_img_lit bwenL0CardCheckerImg := bwenL0CardCheckerMeta
  with [l0c1Enc0.rawNat, l0c1Enc1.rawNat, l0c1Enc2.rawNat]
  exports ["bwen_l0_card_check_bytes"]

end LeanQbe.T.Examples.NumOpt.Amd64.L0CardChecker
