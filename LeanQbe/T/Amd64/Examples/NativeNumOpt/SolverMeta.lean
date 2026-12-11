/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Amd64.AsmV2.ImageCheck
import LeanQbe.T.Amd64.AsmV2.ImageCheckElab
import LeanQbe.T.Amd64.Examples.NativeNumOpt.Sk0
import LeanQbe.T.Amd64.Examples.NativeNumOpt.Sk1
meta import Lean
meta import LeanQbe.T.Amd64.AsmV2.ImageCheckElab
meta import LeanQbe.T.Amd64.Examples.NativeNumOpt.Sk0
meta import LeanQbe.T.Amd64.Examples.NativeNumOpt.Sk1

/-! # Global Image Metadata & Label Table for `bwenVerifiedSolverImg` (`5` Shards) -/

set_option autoImplicit false

namespace LeanQbe.T.Amd64.Examples.NativeNumOpt

open LeanQbe.T.Amd64.AsmV2.ImageCheck

x64_img_meta bwenVerifiedSolverMeta := [sk0, sk1, sk2, sk3, sk4]
  exports ["bwen_vsolv_solve_and_check_bytes", "bwen_check_bytes"] (sortSlices := 5)

end LeanQbe.T.Amd64.Examples.NativeNumOpt
