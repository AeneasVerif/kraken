/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Amd64.AsmV2.ImageCheck
import LeanQbe.T.Amd64.AsmV2.ImageCheckElab
import LeanQbe.T.Examples.NumOpt.Amd64.Convex.Sk
import LeanQbe.T.Examples.NumOpt.Amd64.L0.Sk
meta import Lean
meta import LeanQbe.T.Amd64.AsmV2.ImageCheckElab
meta import LeanQbe.T.Examples.NumOpt.Amd64.Convex.Sk
meta import LeanQbe.T.Examples.NumOpt.Amd64.L0.Sk

/-! # Global Image Metadata & Label Table for `bwenL0VerifiedSolverImg` (`5` Shards) -/

set_option autoImplicit false

namespace LeanQbe.T.Examples.NumOpt.Amd64.L0

open LeanQbe.T.Amd64.AsmV2.ImageCheck
x64_img_meta bwenL0VerifiedSolverMeta :=
  [Convex.sk0, Convex.sk1, Convex.sk2, skL0_0, skL0_1]
  exports ["bwen_l0_vsolv_solve_and_check_bytes", "bwen_l0_verified_solve_arena"] (sortSlices := 5)

end LeanQbe.T.Examples.NumOpt.Amd64.L0
