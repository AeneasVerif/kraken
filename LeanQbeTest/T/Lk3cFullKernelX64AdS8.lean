/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbeTest.T.Lk3cFullKernelX64AdPlan
import LeanQbe.T.Examples.LeanKernel.FullKernelElf

/-! X64 `Ad` kernel-check shard `8/10` (`1` fns). -/

set_option autoImplicit false

public section

namespace LeanQbeTest.T.Lk3cFullKernelX64AdS8

open LeanQbe.T LeanQbe.T.Amd64 LeanQbe.T.Examples.LeanKernel.FullKernelElf
open LeanQbeTest.T.Lk3cFullKernelX64AdPlan

theorem lkFkAdX64_cm81 :
    compileModuleGenDirectAux lkFkAdX64Ctx lkFkAdX64Isa 8 lkFkAdX64_ext81 [] 0
      [lkFkAdX64Mat.fn.f81] [lkFkAdX64_h81] =
    .ok (lkFkAdX64_c81, [(lkFkAdX64Mat.fn.f81.name, lkFkAdX64_b81)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkAdX64Ctx lkFkAdX64Isa 8 lkFkAdX64_ext81 [] 0
    lkFkAdX64Mat.fn.f81 lkFkAdX64Mat.flat.f81 rfl
    lkFkAdX64_h81 lkFkAdX64_c81 lkFkAdX64_b81 (by t_kernel_rfl)

end LeanQbeTest.T.Lk3cFullKernelX64AdS8
