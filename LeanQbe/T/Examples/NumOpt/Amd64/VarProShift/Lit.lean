/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Amd64.AsmV2.ImageCheck
import LeanQbe.T.Amd64.AsmV2.ImageCheckElab
public import LeanQbe.T.Examples.NumOpt.Amd64.VarProShift.Meta
import LeanQbe.T.Examples.NumOpt.Amd64.VarProShift.Enc
meta import Lean
meta import LeanQbe.T.Amd64.AsmV2.ImageCheckElab
meta import LeanQbe.T.Examples.NumOpt.Amd64.VarProShift.Meta
meta import LeanQbe.T.Examples.NumOpt.Amd64.VarProShift.Enc

/-! # Pass-2 `Nat`-Literal Image Assembly for `bwenVarProShiftImg` -/

set_option autoImplicit false

namespace LeanQbe.T.Examples.NumOpt.Amd64.VarProShift

open LeanQbe.T.Amd64.AsmV2.ImageCheck

x64_img_lit bwenVarProShiftImg := bwenVarProShiftMeta
  with [enc0.rawNat, enc1.rawNat]
  exports ["bwen_varpro_shift_apply_bytes"]

end LeanQbe.T.Examples.NumOpt.Amd64.VarProShift
