/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Amd64.AsmV2.ImageCheck
import LeanQbe.T.Amd64.AsmV2.ImageCheckElab
public import LeanQbe.T.Amd64.Examples.NativeNumOpt.SolverMeta
import LeanQbe.T.Amd64.Examples.NativeNumOpt.SolverEnc0
import LeanQbe.T.Amd64.Examples.NativeNumOpt.SolverEnc1
meta import Lean
meta import LeanQbe.T.Amd64.AsmV2.ImageCheckElab
meta import LeanQbe.T.Amd64.Examples.NativeNumOpt.SolverMeta
meta import LeanQbe.T.Amd64.Examples.NativeNumOpt.SolverEnc0
meta import LeanQbe.T.Amd64.Examples.NativeNumOpt.SolverEnc1

/-! # Pass-2 `Nat`-Literal Image Assembly for `bwenVerifiedSolverImg` -/

set_option autoImplicit false

namespace LeanQbe.T.Amd64.Examples.NativeNumOpt

open LeanQbe.T.Amd64.AsmV2.ImageCheck

x64_img_lit bwenVerifiedSolverImg := bwenVerifiedSolverMeta
  with [sEnc0.rawNat, sEnc1.rawNat, sEnc2.rawNat, sEnc3.rawNat, sEnc4.rawNat]
  exports ["bwen_vsolv_solve_and_check_bytes", "bwen_check_bytes"]

end LeanQbe.T.Amd64.Examples.NativeNumOpt
