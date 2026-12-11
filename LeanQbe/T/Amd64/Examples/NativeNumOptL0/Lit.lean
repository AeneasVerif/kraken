/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Amd64.AsmV2.ImageCheck
import LeanQbe.T.Amd64.AsmV2.ImageCheckElab
public import LeanQbe.T.Amd64.Examples.NativeNumOptL0.Meta
import LeanQbe.T.Amd64.Examples.NativeNumOptL0.Enc0
import LeanQbe.T.Amd64.Examples.NativeNumOptL0.Enc1
meta import Lean
meta import LeanQbe.T.Amd64.AsmV2.ImageCheckElab
meta import LeanQbe.T.Amd64.Examples.NativeNumOptL0.Meta
meta import LeanQbe.T.Amd64.Examples.NativeNumOptL0.Enc0
meta import LeanQbe.T.Amd64.Examples.NativeNumOptL0.Enc1

/-! # Pass-2 `Nat`-Literal Image Assembly for `bwenL0VerifiedSolverImg` -/

set_option autoImplicit false

namespace LeanQbe.T.Amd64.Examples.NativeNumOptL0

open LeanQbe.T.Amd64.AsmV2.ImageCheck

x64_img_lit bwenL0VerifiedSolverImg := bwenL0VerifiedSolverMeta
  with [l0Enc0.rawNat, l0Enc1.rawNat, l0Enc2.rawNat, l0Enc3.rawNat, l0Enc4.rawNat]
  exports ["bwen_l0_vsolv_solve_and_check_bytes"]

end LeanQbe.T.Amd64.Examples.NativeNumOptL0
