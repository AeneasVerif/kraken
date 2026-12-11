/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Amd64.AsmV2.ImageCheck
import LeanQbe.T.Amd64.AsmV2.ImageCheckElab
import LeanQbe.T.Amd64.Examples.NativeNumOpt.Sk0
meta import Lean
meta import LeanQbe.T.Amd64.AsmV2.ImageCheckElab
meta import LeanQbe.T.Amd64.Examples.NativeNumOpt.Sk0

/-! # Global Image Metadata & Label Table for `bwenCheckerImg` (`3` Shards) -/

set_option autoImplicit false

namespace LeanQbe.T.Amd64.Examples.NativeNumOpt

open LeanQbe.T.Amd64.AsmV2.ImageCheck

x64_img_meta bwenCheckerMeta := [sk0, sk1, sk2]
  exports ["bwen_check_bytes"] (sortSlices := 3)

end LeanQbe.T.Amd64.Examples.NativeNumOpt
