/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbeTest.T.Lk3cFullKernelArm64AdPlan
import LeanQbe.T.Examples.LeanKernel.FullKernelElf

/-! Arm64 `Ad` kernel-check shard `8/10` (`1` fns). -/

set_option autoImplicit false

public section

namespace LeanQbeTest.T.Lk3cFullKernelArm64AdS8

open LeanQbe.T LeanQbe.T.Arm64 LeanQbe.T.Examples.LeanKernel.FullKernelElf
open LeanQbeTest.T.Lk3cFullKernelArm64AdPlan

theorem lkFkAdArm64_cm81 :
    compileModuleGenDirectAux lkFkAdArm64Ctx lkFkAdArm64Isa 0 lkFkAdArm64_ext81 [] 0
      [lkFkAdArm64Mat.fn.f81] [lkFkAdArm64_h81] =
    .ok (lkFkAdArm64_c81, [(lkFkAdArm64Mat.fn.f81.name, lkFkAdArm64_b81)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkAdArm64Ctx lkFkAdArm64Isa 0 lkFkAdArm64_ext81 [] 0
    lkFkAdArm64Mat.fn.f81 lkFkAdArm64Mat.flat.f81 rfl
    lkFkAdArm64_h81 lkFkAdArm64_c81 lkFkAdArm64_b81 (by t_kernel_rfl)

end LeanQbeTest.T.Lk3cFullKernelArm64AdS8
