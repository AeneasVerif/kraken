/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Amd64.AsmV2.ImageCheck
import LeanQbe.T.Amd64.AsmV2.ImageCheckElab
import LeanQbe.T.Amd64.Examples.NativeNumOpt.Sk0
import LeanQbe.T.Amd64.Examples.NativeNumOptL0.SkL0
meta import Lean
meta import LeanQbe.T.Amd64.AsmV2.ImageCheckElab
meta import LeanQbe.T.Amd64.Examples.NativeNumOpt.Sk0
meta import LeanQbe.T.Amd64.Examples.NativeNumOptL0.SkL0

/-! # Global Image Metadata & Label Table for `bwenL0VerifiedSolverImg` (`5` Shards) -/

set_option autoImplicit false

namespace LeanQbe.T.Amd64.Examples.NativeNumOptL0

open LeanQbe.T.Amd64.AsmV2.ImageCheck

x64_img_meta bwenL0VerifiedSolverMeta :=
  [NativeNumOpt.sk0, NativeNumOpt.sk1, NativeNumOpt.sk2, skL0_0, skL0_1]
  exports ["bwen_l0_vsolv_solve_and_check_bytes"] (sortSlices := 5)

end LeanQbe.T.Amd64.Examples.NativeNumOptL0
