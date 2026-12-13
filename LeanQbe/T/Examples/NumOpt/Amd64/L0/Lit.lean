/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Amd64.AsmV2.ImageCheck
import LeanQbe.T.Amd64.AsmV2.ImageCheckElab
public import LeanQbe.T.Examples.NumOpt.Amd64.L0.Meta
import LeanQbe.T.Examples.NumOpt.Amd64.L0.Enc
meta import Lean
meta import LeanQbe.T.Amd64.AsmV2.ImageCheckElab
meta import LeanQbe.T.Examples.NumOpt.Amd64.L0.Meta
meta import LeanQbe.T.Examples.NumOpt.Amd64.L0.Enc

/-! # Pass-2 `Nat`-Literal Image Assembly for `bwenL0VerifiedSolverImg` -/

set_option autoImplicit false

namespace LeanQbe.T.Examples.NumOpt.Amd64.L0

open LeanQbe.T.Amd64.AsmV2.ImageCheck
x64_img_lit bwenL0VerifiedSolverImg := bwenL0VerifiedSolverMeta
  with [l0Enc0.rawNat, l0Enc1.rawNat, l0Enc2.rawNat, l0Enc3.rawNat, l0Enc4.rawNat]
  exports ["bwen_l0_vsolv_solve_and_check_bytes", "bwen_l0_verified_solve_arena"]

end LeanQbe.T.Examples.NumOpt.Amd64.L0
