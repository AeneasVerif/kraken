/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbeTest.T.Lk3cFullKernelArm64AdPlan
import LeanQbe.T.Examples.LeanKernel.FullKernelElf

/-! Arm64 `Ad` kernel-check shard `9/10` (`1` fns). -/

set_option autoImplicit false

public section

namespace LeanQbeTest.T.Lk3cFullKernelArm64AdS9

open LeanQbe.T LeanQbe.T.Arm64 LeanQbe.T.Examples.LeanKernel.FullKernelElf
open LeanQbeTest.T.Lk3cFullKernelArm64AdPlan

theorem lkFkAdArm64_cm82 :
    compileModuleGenDirectAux lkFkAdArm64Ctx lkFkAdArm64Isa 0 lkFkAdArm64_ext82 [] 0
      [lkFkAdArm64Mat.fn.f82] [lkFkAdArm64_h82] =
    .ok (lkFkAdArm64_c82, [(lkFkAdArm64Mat.fn.f82.name, lkFkAdArm64_b82)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkAdArm64Ctx lkFkAdArm64Isa 0 lkFkAdArm64_ext82 [] 0
    lkFkAdArm64Mat.fn.f82 lkFkAdArm64Mat.flat.f82 rfl
    lkFkAdArm64_h82 lkFkAdArm64_c82 lkFkAdArm64_b82 (by t_kernel_rfl)

end LeanQbeTest.T.Lk3cFullKernelArm64AdS9
