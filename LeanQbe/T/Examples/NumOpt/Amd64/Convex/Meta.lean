/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Amd64.AsmV2.ImageCheck
import LeanQbe.T.Amd64.AsmV2.ImageCheckElab
import LeanQbe.T.Examples.NumOpt.Amd64.Convex.Sk
meta import Lean
meta import LeanQbe.T.Amd64.AsmV2.ImageCheckElab
meta import LeanQbe.T.Examples.NumOpt.Amd64.Convex.Sk

/-! # Global Image Metadata & Label Tables for `bwenCheckerImg` & `bwenVerifiedSolverImg` -/

set_option autoImplicit false

namespace LeanQbe.T.Examples.NumOpt.Amd64.Convex

open LeanQbe.T.Amd64.AsmV2.ImageCheck
x64_img_meta bwenCheckerMeta := [sk0, sk1, sk2]
  exports ["bwen_check_bytes"] (sortSlices := 3)

x64_img_meta bwenVerifiedSolverMeta := [sk0, sk1, sk2, sk3, sk4]
  exports ["bwen_vsolv_solve_and_check_bytes", "bwen_check_bytes",
           "bwen_verified_solve_arena"] (sortSlices := 5)

end LeanQbe.T.Examples.NumOpt.Amd64.Convex
