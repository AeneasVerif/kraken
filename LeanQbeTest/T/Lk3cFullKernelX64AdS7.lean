/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbeTest.T.Lk3cFullKernelX64AdPlan
import LeanQbe.T.Examples.LeanKernel.FullKernelElf

/-! X64 `Ad` kernel-check shard `7/10` (`18` fns). -/

set_option autoImplicit false

public section

namespace LeanQbeTest.T.Lk3cFullKernelX64AdS7

open LeanQbe.T LeanQbe.T.Amd64 LeanQbe.T.Examples.LeanKernel.FullKernelElf
open LeanQbeTest.T.Lk3cFullKernelX64AdPlan

theorem lkFkAdX64_cm7 :
    compileModuleGenDirectAux lkFkAdX64Ctx lkFkAdX64Isa 8 lkFkAdX64_ext7 [] 0
      [lkFkAdX64Mat.fn.f7] [lkFkAdX64_h7] =
    .ok (lkFkAdX64_c7, [(lkFkAdX64Mat.fn.f7.name, lkFkAdX64_b7)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkAdX64Ctx lkFkAdX64Isa 8 lkFkAdX64_ext7 [] 0
    lkFkAdX64Mat.fn.f7 lkFkAdX64Mat.flat.f7 rfl
    lkFkAdX64_h7 lkFkAdX64_c7 lkFkAdX64_b7 (by t_kernel_rfl)

theorem lkFkAdX64_cm15 :
    compileModuleGenDirectAux lkFkAdX64Ctx lkFkAdX64Isa 8 lkFkAdX64_ext15 [] 0
      [lkFkAdX64Mat.fn.f15] [lkFkAdX64_h15] =
    .ok (lkFkAdX64_c15, [(lkFkAdX64Mat.fn.f15.name, lkFkAdX64_b15)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkAdX64Ctx lkFkAdX64Isa 8 lkFkAdX64_ext15 [] 0
    lkFkAdX64Mat.fn.f15 lkFkAdX64Mat.flat.f15 rfl
    lkFkAdX64_h15 lkFkAdX64_c15 lkFkAdX64_b15 (by t_kernel_rfl)

theorem lkFkAdX64_cm23 :
    compileModuleGenDirectAux lkFkAdX64Ctx lkFkAdX64Isa 8 lkFkAdX64_ext23 [] 0
      [lkFkAdX64Mat.fn.f23] [lkFkAdX64_h23] =
    .ok (lkFkAdX64_c23, [(lkFkAdX64Mat.fn.f23.name, lkFkAdX64_b23)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkAdX64Ctx lkFkAdX64Isa 8 lkFkAdX64_ext23 [] 0
    lkFkAdX64Mat.fn.f23 lkFkAdX64Mat.flat.f23 rfl
    lkFkAdX64_h23 lkFkAdX64_c23 lkFkAdX64_b23 (by t_kernel_rfl)

theorem lkFkAdX64_cm31 :
    compileModuleGenDirectAux lkFkAdX64Ctx lkFkAdX64Isa 8 lkFkAdX64_ext31 [] 0
      [lkFkAdX64Mat.fn.f31] [lkFkAdX64_h31] =
    .ok (lkFkAdX64_c31, [(lkFkAdX64Mat.fn.f31.name, lkFkAdX64_b31)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkAdX64Ctx lkFkAdX64Isa 8 lkFkAdX64_ext31 [] 0
    lkFkAdX64Mat.fn.f31 lkFkAdX64Mat.flat.f31 rfl
    lkFkAdX64_h31 lkFkAdX64_c31 lkFkAdX64_b31 (by t_kernel_rfl)

theorem lkFkAdX64_cm39 :
    compileModuleGenDirectAux lkFkAdX64Ctx lkFkAdX64Isa 8 lkFkAdX64_ext39 [] 0
      [lkFkAdX64Mat.fn.f39] [lkFkAdX64_h39] =
    .ok (lkFkAdX64_c39, [(lkFkAdX64Mat.fn.f39.name, lkFkAdX64_b39)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkAdX64Ctx lkFkAdX64Isa 8 lkFkAdX64_ext39 [] 0
    lkFkAdX64Mat.fn.f39 lkFkAdX64Mat.flat.f39 rfl
    lkFkAdX64_h39 lkFkAdX64_c39 lkFkAdX64_b39 (by t_kernel_rfl)

theorem lkFkAdX64_cm47 :
    compileModuleGenDirectAux lkFkAdX64Ctx lkFkAdX64Isa 8 lkFkAdX64_ext47 [] 0
      [lkFkAdX64Mat.fn.f47] [lkFkAdX64_h47] =
    .ok (lkFkAdX64_c47, [(lkFkAdX64Mat.fn.f47.name, lkFkAdX64_b47)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkAdX64Ctx lkFkAdX64Isa 8 lkFkAdX64_ext47 [] 0
    lkFkAdX64Mat.fn.f47 lkFkAdX64Mat.flat.f47 rfl
    lkFkAdX64_h47 lkFkAdX64_c47 lkFkAdX64_b47 (by t_kernel_rfl)

theorem lkFkAdX64_cm55 :
    compileModuleGenDirectAux lkFkAdX64Ctx lkFkAdX64Isa 8 lkFkAdX64_ext55 [] 0
      [lkFkAdX64Mat.fn.f55] [lkFkAdX64_h55] =
    .ok (lkFkAdX64_c55, [(lkFkAdX64Mat.fn.f55.name, lkFkAdX64_b55)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkAdX64Ctx lkFkAdX64Isa 8 lkFkAdX64_ext55 [] 0
    lkFkAdX64Mat.fn.f55 lkFkAdX64Mat.flat.f55 rfl
    lkFkAdX64_h55 lkFkAdX64_c55 lkFkAdX64_b55 (by t_kernel_rfl)

theorem lkFkAdX64_cm63 :
    compileModuleGenDirectAux lkFkAdX64Ctx lkFkAdX64Isa 8 lkFkAdX64_ext63 [] 0
      [lkFkAdX64Mat.fn.f63] [lkFkAdX64_h63] =
    .ok (lkFkAdX64_c63, [(lkFkAdX64Mat.fn.f63.name, lkFkAdX64_b63)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkAdX64Ctx lkFkAdX64Isa 8 lkFkAdX64_ext63 [] 0
    lkFkAdX64Mat.fn.f63 lkFkAdX64Mat.flat.f63 rfl
    lkFkAdX64_h63 lkFkAdX64_c63 lkFkAdX64_b63 (by t_kernel_rfl)

theorem lkFkAdX64_cm71 :
    compileModuleGenDirectAux lkFkAdX64Ctx lkFkAdX64Isa 8 lkFkAdX64_ext71 [] 0
      [lkFkAdX64Mat.fn.f71] [lkFkAdX64_h71] =
    .ok (lkFkAdX64_c71, [(lkFkAdX64Mat.fn.f71.name, lkFkAdX64_b71)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkAdX64Ctx lkFkAdX64Isa 8 lkFkAdX64_ext71 [] 0
    lkFkAdX64Mat.fn.f71 lkFkAdX64Mat.flat.f71 rfl
    lkFkAdX64_h71 lkFkAdX64_c71 lkFkAdX64_b71 (by t_kernel_rfl)

theorem lkFkAdX64_cm79 :
    compileModuleGenDirectAux lkFkAdX64Ctx lkFkAdX64Isa 8 lkFkAdX64_ext79 [] 0
      [lkFkAdX64Mat.fn.f79] [lkFkAdX64_h79] =
    .ok (lkFkAdX64_c79, [(lkFkAdX64Mat.fn.f79.name, lkFkAdX64_b79)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkAdX64Ctx lkFkAdX64Isa 8 lkFkAdX64_ext79 [] 0
    lkFkAdX64Mat.fn.f79 lkFkAdX64Mat.flat.f79 rfl
    lkFkAdX64_h79 lkFkAdX64_c79 lkFkAdX64_b79 (by t_kernel_rfl)

theorem lkFkAdX64_cm87 :
    compileModuleGenDirectAux lkFkAdX64Ctx lkFkAdX64Isa 8 lkFkAdX64_ext87 [] 0
      [lkFkAdX64Mat.fn.f87] [lkFkAdX64_h87] =
    .ok (lkFkAdX64_c87, [(lkFkAdX64Mat.fn.f87.name, lkFkAdX64_b87)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkAdX64Ctx lkFkAdX64Isa 8 lkFkAdX64_ext87 [] 0
    lkFkAdX64Mat.fn.f87 lkFkAdX64Mat.flat.f87 rfl
    lkFkAdX64_h87 lkFkAdX64_c87 lkFkAdX64_b87 (by t_kernel_rfl)

theorem lkFkAdX64_cm95 :
    compileModuleGenDirectAux lkFkAdX64Ctx lkFkAdX64Isa 8 lkFkAdX64_ext95 [] 0
      [lkFkAdX64Mat.fn.f95] [lkFkAdX64_h95] =
    .ok (lkFkAdX64_c95, [(lkFkAdX64Mat.fn.f95.name, lkFkAdX64_b95)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkAdX64Ctx lkFkAdX64Isa 8 lkFkAdX64_ext95 [] 0
    lkFkAdX64Mat.fn.f95 lkFkAdX64Mat.flat.f95 rfl
    lkFkAdX64_h95 lkFkAdX64_c95 lkFkAdX64_b95 (by t_kernel_rfl)

theorem lkFkAdX64_cm103 :
    compileModuleGenDirectAux lkFkAdX64Ctx lkFkAdX64Isa 8 lkFkAdX64_ext103 [] 0
      [lkFkAdX64Mat.fn.f103] [lkFkAdX64_h103] =
    .ok (lkFkAdX64_c103, [(lkFkAdX64Mat.fn.f103.name, lkFkAdX64_b103)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkAdX64Ctx lkFkAdX64Isa 8 lkFkAdX64_ext103 [] 0
    lkFkAdX64Mat.fn.f103 lkFkAdX64Mat.flat.f103 rfl
    lkFkAdX64_h103 lkFkAdX64_c103 lkFkAdX64_b103 (by t_kernel_rfl)

theorem lkFkAdX64_cm111 :
    compileModuleGenDirectAux lkFkAdX64Ctx lkFkAdX64Isa 8 lkFkAdX64_ext111 [] 0
      [lkFkAdX64Mat.fn.f111] [lkFkAdX64_h111] =
    .ok (lkFkAdX64_c111, [(lkFkAdX64Mat.fn.f111.name, lkFkAdX64_b111)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkAdX64Ctx lkFkAdX64Isa 8 lkFkAdX64_ext111 [] 0
    lkFkAdX64Mat.fn.f111 lkFkAdX64Mat.flat.f111 rfl
    lkFkAdX64_h111 lkFkAdX64_c111 lkFkAdX64_b111 (by t_kernel_rfl)

theorem lkFkAdX64_cm119 :
    compileModuleGenDirectAux lkFkAdX64Ctx lkFkAdX64Isa 8 lkFkAdX64_ext119 [] 0
      [lkFkAdX64Mat.fn.f119] [lkFkAdX64_h119] =
    .ok (lkFkAdX64_c119, [(lkFkAdX64Mat.fn.f119.name, lkFkAdX64_b119)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkAdX64Ctx lkFkAdX64Isa 8 lkFkAdX64_ext119 [] 0
    lkFkAdX64Mat.fn.f119 lkFkAdX64Mat.flat.f119 rfl
    lkFkAdX64_h119 lkFkAdX64_c119 lkFkAdX64_b119 (by t_kernel_rfl)

theorem lkFkAdX64_cm127 :
    compileModuleGenDirectAux lkFkAdX64Ctx lkFkAdX64Isa 8 lkFkAdX64_ext127 [] 0
      [lkFkAdX64Mat.fn.f127] [lkFkAdX64_h127] =
    .ok (lkFkAdX64_c127, [(lkFkAdX64Mat.fn.f127.name, lkFkAdX64_b127)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkAdX64Ctx lkFkAdX64Isa 8 lkFkAdX64_ext127 [] 0
    lkFkAdX64Mat.fn.f127 lkFkAdX64Mat.flat.f127 rfl
    lkFkAdX64_h127 lkFkAdX64_c127 lkFkAdX64_b127 (by t_kernel_rfl)

theorem lkFkAdX64_cm135 :
    compileModuleGenDirectAux lkFkAdX64Ctx lkFkAdX64Isa 8 lkFkAdX64_ext135 [] 0
      [lkFkAdX64Mat.fn.f135] [lkFkAdX64_h135] =
    .ok (lkFkAdX64_c135, [(lkFkAdX64Mat.fn.f135.name, lkFkAdX64_b135)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkAdX64Ctx lkFkAdX64Isa 8 lkFkAdX64_ext135 [] 0
    lkFkAdX64Mat.fn.f135 lkFkAdX64Mat.flat.f135 rfl
    lkFkAdX64_h135 lkFkAdX64_c135 lkFkAdX64_b135 (by t_kernel_rfl)

theorem lkFkAdX64_cm143 :
    compileModuleGenDirectAux lkFkAdX64Ctx lkFkAdX64Isa 8 lkFkAdX64_ext143 [] 0
      [lkFkAdX64Mat.fn.f143] [lkFkAdX64_h143] =
    .ok (lkFkAdX64_c143, [(lkFkAdX64Mat.fn.f143.name, lkFkAdX64_b143)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkAdX64Ctx lkFkAdX64Isa 8 lkFkAdX64_ext143 [] 0
    lkFkAdX64Mat.fn.f143 lkFkAdX64Mat.flat.f143 rfl
    lkFkAdX64_h143 lkFkAdX64_c143 lkFkAdX64_b143 (by t_kernel_rfl)

end LeanQbeTest.T.Lk3cFullKernelX64AdS7
