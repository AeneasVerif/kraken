/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Amd64.AsmV2.ImageCheck
import LeanQbe.T.Amd64.AsmV2.ImageCheckElab
import LeanQbe.T.Examples.NumOpt.Amd64.RashomonUq.Sk
meta import Lean
meta import LeanQbe.T.Amd64.AsmV2.ImageCheckElab
meta import LeanQbe.T.Examples.NumOpt.Amd64.RashomonUq.Sk

/-! # Global Image Metadata & Label Table for `bwenRashomonUqImg` (`2` Shards) -/

set_option autoImplicit false

namespace LeanQbe.T.Examples.NumOpt.Amd64.RashomonUq

open LeanQbe.T.Amd64.AsmV2.ImageCheck

x64_img_meta bwenRashomonUqMeta := [skRuq_0, skRuq_1]
  exports ["bwen_ruq_check_bytes"] (sortSlices := 2)

end LeanQbe.T.Examples.NumOpt.Amd64.RashomonUq
