/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Arm64.AsmV2.ImageCheck
import LeanQbe.T.Arm64.AsmV2.ImageCheckElab
import LeanQbe.T.Arm64.Examples.NativeBvSolve.Meta
import LeanQbe.T.Arm64.Examples.NativeBvSolve.Enc0
import LeanQbe.T.Arm64.Examples.NativeBvSolve.Enc1
import LeanQbe.T.Arm64.Examples.NativeBvSolve.Enc2
import LeanQbe.T.Arm64.Examples.NativeBvSolve.Enc3
meta import Lean
meta import LeanQbe.T.Arm64.AsmV2.ImageCheckElab
meta import LeanQbe.T.Arm64.Examples.NativeBvSolve.Meta
meta import LeanQbe.T.Arm64.Examples.NativeBvSolve.Enc0
meta import LeanQbe.T.Arm64.Examples.NativeBvSolve.Enc1
meta import LeanQbe.T.Arm64.Examples.NativeBvSolve.Enc2
meta import LeanQbe.T.Arm64.Examples.NativeBvSolve.Enc3

/-!
# Pass-2 Literal Assembly for Arm64 `NativeBvSolve` (`54` Shards)
-/

set_option autoImplicit false

namespace LeanQbe.T.Arm64.Examples.NativeBvSolve

open LeanQbe.T.Arm64.AsmV2.ImageCheck

arm64_img_lit bvSolveImg := bvSolveMeta
  with
    [ enc0, enc1, enc2, enc3, enc4, enc5, enc6, enc7, enc8, enc9, enc10, enc11, enc12
    , enc13, enc14, enc15, enc16, enc17, enc18, enc19, enc20, enc21, enc22, enc23, enc24, enc25
    , enc26, enc27, enc28, enc29, enc30, enc31, enc32, enc33, enc34, enc35, enc36, enc37, enc38
    , enc39, enc40, enc41, enc42, enc43, enc44, enc45, enc46, enc47, enc48, enc49, enc50, enc51
    , enc52, enc53 ]
  exports ["bv_solve_bytes_buf"]

end LeanQbe.T.Arm64.Examples.NativeBvSolve
