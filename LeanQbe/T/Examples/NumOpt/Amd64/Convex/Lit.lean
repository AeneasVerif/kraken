/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Amd64.AsmV2.ImageCheck
import LeanQbe.T.Amd64.AsmV2.ImageCheckElab
public import LeanQbe.T.Examples.NumOpt.Amd64.Convex.Meta
import LeanQbe.T.Examples.NumOpt.Amd64.Convex.Enc
meta import Lean
meta import LeanQbe.T.Amd64.AsmV2.ImageCheckElab
meta import LeanQbe.T.Examples.NumOpt.Amd64.Convex.Meta
meta import LeanQbe.T.Examples.NumOpt.Amd64.Convex.Enc

/-! # Pass-2 `Nat`-Literal Image Assembly for `bwenCheckerImg` & `bwenVerifiedSolverImg` -/

set_option autoImplicit false

namespace LeanQbe.T.Examples.NumOpt.Amd64.Convex

open LeanQbe.T.Amd64.AsmV2.ImageCheck
x64_img_lit bwenCheckerImg := bwenCheckerMeta
  with [cEnc0.rawNat, cEnc1.rawNat, cEnc2.rawNat]
  exports ["bwen_check_bytes"]

x64_img_lit bwenVerifiedSolverImg := bwenVerifiedSolverMeta
  with [sEnc0.rawNat, sEnc1.rawNat, sEnc2.rawNat, sEnc3.rawNat, sEnc4.rawNat]
  exports ["bwen_vsolv_solve_and_check_bytes", "bwen_check_bytes", "bwen_verified_solve_arena"]

end LeanQbe.T.Examples.NumOpt.Amd64.Convex
