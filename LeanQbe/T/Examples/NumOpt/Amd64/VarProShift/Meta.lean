/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Amd64.AsmV2.ImageCheck
import LeanQbe.T.Amd64.AsmV2.ImageCheckElab
import LeanQbe.T.Examples.NumOpt.Amd64.VarProShift.Sk
meta import Lean
meta import LeanQbe.T.Amd64.AsmV2.ImageCheckElab
meta import LeanQbe.T.Examples.NumOpt.Amd64.VarProShift.Sk

/-! # Global Image Metadata & Label Tables for `bwenVarProShiftImg` -/

set_option autoImplicit false

namespace LeanQbe.T.Examples.NumOpt.Amd64.VarProShift

open LeanQbe.T.Amd64.AsmV2.ImageCheck

x64_img_meta bwenVarProShiftMeta := [sk0, sk1]
  exports ["bwen_varpro_shift_apply_bytes"] (sortSlices := 2)

end LeanQbe.T.Examples.NumOpt.Amd64.VarProShift
